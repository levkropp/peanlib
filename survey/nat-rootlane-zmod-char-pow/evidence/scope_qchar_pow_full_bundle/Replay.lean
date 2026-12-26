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
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
s 4
s 5
s 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
= 2 4
imp 14 10
= 2 5
imp 16 10
= 2 6
imp 18 10
= 2 7
imp 19 20
imp 17 21
imp 15 22
imp 13 23
all 24
s 8
s 26
s 27
s 28
= 3 29
imp 30 10
all 31
imp 32 10
imp 20 10
= 2 8
imp 35 10
= 2 26
imp 37 10
= 2 27
imp 39 10
= 2 28
imp 40 41
imp 38 42
imp 36 43
imp 34 44
imp 19 45
imp 17 46
imp 15 47
imp 33 48
all 49
v n3
s 51
+ 52 2
v n4
= 53 54
imp 55 10
all 56
imp 57 10
v n2
s 59
+ 60 2
= 61 54
imp 62 10
all 63
imp 64 10
* 51 2
+ 66 0
= 67 59
= 0 59
imp 68 69
imp 65 70
imp 58 71
all 72
all 73
all 74
all 75
v n7
* 6 54
= 77 78
v n8
v n6
* 77 81
v n5
+ 82 83
= 80 84
* 6 51
+ 86 59
= 80 87
* 6 0
+ 89 2
= 83 90
= 53 6
imp 92 10
all 93
imp 94 10
= 3 6
imp 96 10
all 97
imp 98 10
= 59 2
imp 99 100
imp 95 101
imp 91 102
imp 88 103
imp 85 104
imp 79 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113
all 114
imp 115 10
imp 76 116
imp 117 10
imp 118 10
imp 50 119
imp 120 10
imp 121 10
imp 25 122
imp 123 10
* 8 83
+ 125 54
= 126 81
= 87 81
= 90 54
* 6 83
+ 130 0
= 51 131
imp 99 132
imp 95 133
imp 129 134
imp 128 135
imp 127 136
all 137
all 138
all 139
all 140
all 141
all 142
all 143
+ 86 2
* 6 59
+ 146 0
= 145 147
= 61 6
imp 149 10
all 150
imp 151 10
= 0 2
imp 99 153
imp 152 154
imp 148 155
all 156
all 157
all 158
all 159
imp 160 10
imp 144 161
imp 162 10
imp 163 10
imp 124 164
imp 165 10"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
imp 172 107
all 215
all 216
s 51
s 218
s 219
= 7 220
imp 221 83
all 222
imp 223 83
= 1 51
imp 225 83
= 1 218
imp 227 83
= 1 219
imp 228 229
imp 226 230
imp 191 231
imp 224 232
all 233
s 220
s 235
s 236
s 237
= 7 238
imp 239 83
all 240
imp 241 83
imp 229 83
= 1 220
imp 244 83
= 1 235
imp 246 83
= 1 236
imp 248 83
= 1 237
imp 249 250
imp 247 251
imp 245 252
imp 243 253
imp 228 254
imp 226 255
imp 191 256
imp 242 257
all 258
+ 51 1
= 260 5
imp 261 83
all 262
imp 263 83
= 25 69
imp 265 83
all 266
imp 267 83
imp 264 268
all 269
all 270
= 70 5
imp 272 83
all 273
imp 274 83
imp 191 107
imp 275 276
all 277
all 278
= 8 0
imp 280 83
all 281
imp 282 83
imp 283 190
all 284
* 111 1
= 286 17
imp 287 83
all 288
imp 289 83
= 286 18
imp 291 83
all 292
imp 293 83
= 286 5
imp 295 83
all 296
imp 297 83
imp 294 298
imp 290 299
all 300
all 301
all 302
imp 294 290
imp 298 304
all 305
all 306
all 307
+ 17 147
+ 0 286
= 309 310
imp 311 83
all 312
imp 313 83
imp 314 83
all 315
imp 316 83
imp 317 275
all 318
all 319
+ 17 126
v n5
* 322 5
+ 321 323
+ 17 111
* 322 1
+ 325 326
= 324 327
imp 328 83
all 329
imp 330 83
imp 331 83
all 332
imp 333 83
+ 126 323
+ 111 326
= 335 336
imp 337 83
all 338
imp 339 83
imp 340 83
all 341
imp 342 83
imp 334 343
all 344
all 345
all 346
all 347
* 126 5
+ 111 349
* 126 1
+ 17 351
= 350 352
imp 353 83
all 354
imp 355 83
imp 356 83
all 357
imp 358 83
+ 17 349
+ 111 351
= 360 361
imp 362 83
all 363
imp 364 83
imp 365 83
all 366
imp 367 83
imp 359 368
all 369
all 370
all 371
imp 343 334
all 373
all 374
all 375
all 376
imp 275 317
all 378
all 379
+ 111 17
+ 381 351
= 350 382
imp 383 83
all 384
imp 385 83
imp 386 83
all 387
imp 388 83
imp 389 298
imp 298 389
imp 391 83
imp 390 392
imp 393 83
all 394
all 395
all 396
+ 325 1
= 398 5
imp 399 83
all 400
imp 401 83
imp 185 402
imp 359 403
all 404
all 405
all 406
= 7 17
imp 408 83
all 409
imp 410 83
imp 199 411
all 412
all 413
+ 5 111
= 168 415
imp 416 83
all 417
imp 418 83
imp 419 107
imp 359 420
all 421
all 422
all 423
= 168 111
imp 425 83
all 426
imp 427 83
= 7 111
imp 429 83
all 430
imp 431 83
imp 432 103
imp 428 433
imp 359 434
all 435
all 436
all 437
s 111
+ 439 1
= 440 126
imp 441 83
all 442
imp 443 83
= 168 126
imp 445 83
all 446
imp 447 83
+ 286 5
= 449 17
= 5 17
imp 450 451
imp 448 452
imp 444 453
all 454
all 455
all 456
all 457
v n7
* 218 126
= 459 460
v n8
v n6
* 459 463
+ 464 322
= 462 465
* 218 111
+ 467 17
= 462 468
* 218 5
+ 470 1
= 322 471
= 440 218
imp 473 83
all 474
imp 475 83
= 7 218
imp 477 83
all 478
imp 479 83
= 17 1
imp 480 481
imp 476 482
imp 472 483
imp 469 484
imp 466 485
imp 461 486
all 487
all 488
all 489
all 490
all 491
all 492
all 493
all 494
all 495
imp 496 83
imp 458 497
imp 498 83
imp 499 83
imp 259 500
imp 501 83
imp 502 83
imp 234 503
imp 504 83
imp 264 196
all 506
s 126
+ 508 1
s 322
= 509 510
imp 511 83
all 512
imp 513 83
* 508 5
+ 515 111
= 516 322
* 508 1
+ 518 17
= 519 322
imp 520 203
imp 517 521
imp 514 522
all 523
all 524
all 525
all 526
all 527
all 528
= 440 322
imp 530 83
all 531
imp 532 83
* 126 111
+ 534 17
= 535 322
imp 536 83
imp 533 537
imp 538 83
= 7 322
imp 540 83
all 541
imp 542 83
+ 349 1
= 544 322
imp 545 83
imp 543 546
imp 547 83
= 111 5
imp 481 83
imp 549 550
imp 551 83
imp 548 552
imp 539 553
all 554
all 555
all 556
all 557
all 558
all 559
* 220 322
+ 561 126
= 562 463
= 468 463
= 471 126
* 218 322
+ 566 5
= 111 567
imp 480 568
imp 476 569
imp 565 570
imp 564 571
imp 563 572
all 573
all 574
all 575
all 576
all 577
all 578
all 579
+ 467 1
* 218 17
+ 582 5
= 581 583
= 168 218
imp 585 83
all 586
imp 587 83
imp 480 103
imp 588 589
imp 584 590
all 591
all 592
all 593
all 594
imp 595 83
imp 580 596
imp 597 83
hyp
mp 505 599 599
mp 580 599 599
mp 595 601 599
intro 602
mp 598 600 603
intro 604
intro 605
+ 111 470
* 218 1
+ 17 608
= 607 609
imp 610 83
all 611
imp 612 83
imp 613 83
all 614
imp 615 83
+ 126 470
= 617 609
imp 618 83
all 619
imp 620 83
imp 621 83
all 622
imp 623 83
imp 624 483
imp 616 590
all 626
spec 437 218 599
spec 627 5 628
spec 625 1 629
+ 17 467
+ 5 608
= 631 632
imp 633 83
all 634
imp 635 83
spec 614 17 599
+ 5 582
+ 1 467
= 638 639
spec 634 111 599
= 631 1
= 468 1
+ 460 5
= 644 1
+ 111 111
+ 1 646
+ 5 460
= 1 648
= 648 8
= 460 1
+ 51 51
* 652 111
* 652 126
= 654 1
* 51 111
+ 656 656
* 51 126
+ 658 658
= 659 1
+ 111 656
+ 126 658
= 662 127
spec 56 111 599
refl 661
law 665
subst 663 656 111 664 666
+ 1 658
= 659 668
refl 657
law 670
subst 669 656 111 664 671
subst 660 661 646 667 672
* 652 1
+ 55 55
= 674 675
+ 51 5
* 677 1
+ 55 59
= 678 679
all 680
spec 80 51 599
spec 681 51 682
spec 676 111 683
subst 655 657 646 673 684
* 1 126
= 460 686
= 1 652
= 652 1
+ 51 0
s 690
= 691 192
add0 51
law 693
refl 691
law 695
subst 692 690 51 694 696
addS 51 0
law 698
subst 689 691 218 697 699
refl 652
law 701
subst 688 652 218 700 702
refl 467
law 704
subst 687 218 652 703 705
subst 651 653 646 685 706
refl 639
law 708
subst 650 467 646 707 709
subst 649 639 647 710 709
+ 646 1
+ 126 126
+ 713 5
= 714 1
+ 1 111
+ 111 716
+ 126 8
+ 5 127
= 718 719
+ 322 8
+ 322 1
+ 5 722
= 721 723
all 724
spec 34 111 599
spec 725 1 726
spec 720 111 727
+ 111 112
+ 126 5
+ 126 730
= 731 127
+ 1 126
= 127 733
spec 15 111 599
spec 734 1 735
refl 729
law 737
subst 732 112 716 736 738
+ 713 1
+ 126 127
= 740 741
+ 322 5
+ 743 1
= 744 721
all 745
spec 23 111 599
spec 746 111 747
spec 742 1 748
subst 715 729 717 739 749
subst 715 717 647 728 750
= 644 13
refl 581
law 753
subst 752 467 646 707 754
subst 645 712 647 751 755
subst 645 647 639 711 756
= 1 644
subst 758 581 583 599 754
subst 643 581 639 757 759
+ 17 17
+ 5 761
= 1 468
+ 761 5
+ 646 17
= 765 1
+ 5 17
+ 17 767
+ 111 25
+ 17 112
= 769 770
all 720
spec 34 17 599
spec 772 5 773
spec 771 17 774
+ 17 18
+ 111 381
= 777 112
= 112 716
spec 15 17 599
spec 779 5 780
refl 776
law 782
subst 778 18 767 781 783
= 712 729
+ 730 1
= 786 718
all 787
spec 23 17 599
spec 788 17 789
spec 785 5 790
subst 766 776 768 784 791
subst 766 768 762 775 792
= 468 42
= 467 1
* 652 17
= 653 1
* 51 17
+ 798 798
= 657 1
+ 17 798
= 661 112
spec 56 17 599
refl 801
law 804
subst 802 798 17 803 805
+ 1 656
= 657 807
refl 799
law 809
subst 808 798 17 803 810
subst 800 801 761 806 811
spec 676 17 683
subst 797 799 761 812 813
* 1 111
= 467 815
refl 582
law 817
subst 816 218 652 703 818
subst 795 796 761 814 819
refl 583
law 821
subst 794 582 761 820 822
subst 643 764 762 793 823
subst 763 583 762 824 822
= 631 25
refl 638
law 827
subst 826 582 761 820 828
subst 642 762 583 825 829
subst 642 583 639 760 830
mp 640 641 831
intro 832
mp 636 637 833
intro 834
mp 616 630 835
mp 588 836 599
mp 480 837 599
intro 838
intro 839
intro 840
gen 841
gen 842
gen 843
gen 844
mp 595 606 845
intro 846
imp 568 550
* 218 567
+ 849 1
= 850 463
imp 851 83
imp 480 852
imp 853 83
imp 564 83
imp 476 855
imp 856 83
= 509 218
imp 858 83
all 859
imp 860 83
+ 460 111
= 862 459
imp 863 83
imp 861 864
imp 865 83
* 218 463
+ 867 17
* 218 868
+ 869 1
= 870 459
imp 871 83
imp 480 872
imp 873 83
= 126 868
= 111 1
imp 876 83
imp 875 877
imp 878 83
imp 874 879
imp 866 880
+ 510 1
= 882 218
imp 883 83
all 884
imp 885 83
+ 566 126
= 887 462
imp 888 83
imp 886 889
imp 890 83
= 471 462
imp 892 83
imp 480 893
imp 894 83
= 322 5
= 126 1
imp 897 83
imp 896 898
imp 899 83
imp 895 900
imp 891 901
all 902
v n9
= 868 904
imp 905 83
imp 476 906
imp 907 83
= 471 904
imp 909 83
imp 480 910
imp 911 83
= 463 5
imp 913 550
imp 914 83
imp 912 915
imp 908 916
all 917
all 918
v n10
= 468 920
imp 921 83
imp 476 922
imp 923 83
= 471 920
imp 925 83
imp 480 926
imp 927 83
imp 928 552
imp 924 929
all 930
all 931
all 932
v n11
= 535 934
imp 935 83
imp 533 936
imp 937 83
= 544 934
imp 939 83
imp 543 940
imp 941 83
imp 942 552
imp 938 943
all 944
all 945
all 946
all 947
spec 559 463 599
spec 948 218 949
spec 933 111 950
spec 919 17 951
spec 903 567 952
spec 881 1 953
mp 476 599 599
mp 564 955 599
intro 956
mp 857 954 957
mp 480 599 599
+ 869 5
= 960 1
+ 561 471
* 220 463
+ 963 583
= 964 1
+ 963 1
= 964 966
refl 962
law 968
subst 967 471 126 599 969
subst 965 562 463 599 970
+ 322 322
+ 322 972
+ 322 973
+ 5 974
+ 5 975
+ 1 976
= 1 964
+ 5 5
+ 1 979
+ 974 980
+ 463 463
+ 463 982
+ 463 983
+ 984 762
= 985 1
+ 5 973
+ 5 987
+ 1 988
+ 322 989
+ 17 983
+ 17 991
+ 5 992
+ 463 993
= 994 1
+ 322 988
+ 1 996
+ 463 992
+ 5 998
= 999 8
= 998 1
+ 322 987
+ 5 1002
+ 463 991
+ 17 1004
= 1005 25
+ 463 25
+ 463 1
+ 17 1008
= 1007 1009
+ 459 8
+ 459 1
+ 5 1012
= 1011 1013
all 1014
spec 34 322 599
spec 1015 5 1016
spec 1010 973 1017
refl 1003
law 1019
subst 1006 1002 975 1018 1020
spec 1010 987 1017
subst 1001 1003 976 1021 1022
refl 997
law 1024
subst 1000 996 976 1023 1025
+ 463 8
+ 5 1008
= 1027 1028
spec 1015 1 1016
spec 1029 988 1030
subst 995 997 977 1026 1031
+ 973 980
+ 322 1033
+ 983 762
+ 463 1035
= 1036 1008
= 1035 1
+ 5 972
+ 5 1039
+ 1 1040
+ 322 1041
+ 17 982
+ 17 1043
+ 5 1044
+ 463 1045
= 1046 1
+ 322 1040
+ 1 1048
+ 463 1044
+ 5 1050
= 1051 8
= 1050 1
+ 322 1039
+ 5 1054
+ 463 1043
+ 17 1056
= 1057 25
spec 1010 972 1017
refl 1055
law 1060
subst 1058 1054 987 1059 1061
spec 1010 1039 1017
subst 1053 1055 988 1062 1063
refl 1049
law 1065
subst 1052 1048 988 1064 1066
spec 1029 1040 1030
subst 1047 1049 989 1067 1068
+ 972 980
+ 322 1070
+ 982 762
+ 463 1072
= 1073 1008
= 1072 1
+ 5 322
+ 5 1076
+ 1 1077
+ 322 1078
+ 17 463
+ 17 1080
+ 5 1081
+ 463 1082
= 1083 1
+ 322 1077
+ 1 1085
+ 463 1081
+ 5 1087
= 1088 8
= 1087 1
+ 322 1076
+ 5 1091
+ 463 1080
+ 17 1093
= 1094 25
spec 1010 322 1017
refl 1092
law 1097
subst 1095 1091 1039 1096 1098
spec 1010 1076 1017
subst 1090 1092 1040 1099 1100
refl 1086
law 1102
subst 1089 1085 1040 1101 1103
spec 1029 1077 1030
subst 1084 1086 1041 1104 1105
+ 322 980
+ 322 1107
+ 463 762
+ 463 1109
= 1110 1008
= 1109 1
+ 322 979
+ 1 1113
+ 463 761
+ 5 1115
= 1116 8
= 1115 1
+ 5 743
+ 463 17
+ 17 1120
= 1121 25
+ 1 463
= 1008 1123
spec 15 322 599
spec 1124 5 1125
refl 1119
law 1127
subst 1122 743 1076 1126 1128
spec 1010 5 1017
subst 1118 1119 1077 1129 1130
refl 1114
law 1132
subst 1117 1113 1077 1131 1133
spec 1029 979 1030
subst 1112 1114 1078 1134 1135
refl 1108
law 1137
subst 1111 1107 1078 1136 1138
+ 982 1
+ 463 1008
= 1140 1141
+ 459 5
+ 1143 1
= 1144 1011
all 1145
spec 23 322 599
spec 1146 322 1147
spec 1142 980 1148
subst 1075 1108 1079 1139 1149
subst 1075 1079 1041 1106 1150
refl 1071
law 1152
subst 1074 1070 1041 1151 1153
+ 983 1
+ 463 1140
= 1155 1156
spec 1146 972 1147
spec 1157 980 1158
subst 1038 1071 1042 1154 1159
subst 1038 1042 989 1069 1160
refl 1034
law 1162
subst 1037 1033 989 1161 1163
+ 984 1
+ 463 1155
= 1165 1166
spec 1146 973 1147
spec 1167 980 1168
subst 986 1034 990 1164 1169
subst 986 990 977 1032 1170
+ 974 471
+ 984 583
= 1173 1165
= 583 1
+ 979 1
= 764 1
+ 5 13
+ 111 8
+ 5 112
= 1179 1180
all 1181
spec 34 5 599
spec 1182 1 1183
spec 32 5 1184
+ 5 8
= 776 25
= 25 42
spec 15 5 599
spec 1188 1 1189
refl 1186
law 1191
subst 1187 8 13 1190 1192
+ 761 1
+ 17 25
= 1194 1195
= 158 1179
all 1197
spec 23 5 599
spec 1198 5 1199
spec 1196 1 1200
subst 1177 1186 1178 1193 1201
subst 1177 1178 980 1185 1202
= 583 13
= 582 1
* 652 5
= 796 1
* 51 5
+ 1208 1208
= 799 1
+ 5 1208
= 801 25
spec 56 5 599
refl 1211
law 1214
subst 1212 1208 5 1213 1215
+ 1 798
= 799 1217
refl 1209
law 1219
subst 1218 1208 5 1213 1220
subst 1210 1211 979 1216 1221
spec 676 5 683
subst 1207 1209 979 1222 1223
* 1 17
= 582 1225
refl 470
law 1227
subst 1226 218 652 703 1228
subst 1205 1206 979 1224 1229
refl 471
law 1231
subst 1204 470 979 1230 1232
subst 1175 1176 980 1203 1233
refl 1172
law 1235
subst 1174 471 980 1234 1236
+ 1 583
= 964 1238
= 963 1
+ 51 652
+ 51 1241
* 1242 322
* 1242 463
= 1244 1
* 51 322
* 1241 322
+ 1246 1247
* 51 463
* 1241 463
+ 1249 1250
= 1251 1
+ 322 1247
+ 463 1250
= 1254 1008
= 1250 1
* 652 322
+ 1246 1257
* 652 463
+ 1249 1259
= 1260 1
+ 322 1257
+ 463 1259
= 1263 1008
= 1259 1
+ 1246 1246
+ 1249 1249
= 1267 1
+ 322 1246
+ 463 1249
= 1270 1008
spec 56 322 599
refl 1269
law 1273
subst 1271 1246 322 1272 1274
+ 1 1249
= 1267 1276
refl 1266
law 1278
subst 1277 1246 322 1272 1279
subst 1268 1269 972 1275 1280
spec 676 322 683
subst 1265 1266 972 1281 1282
refl 1262
law 1284
subst 1264 1257 972 1283 1285
+ 1 1259
= 1260 1287
refl 1258
law 1289
subst 1288 1246 322 1272 1290
subst 1261 1262 973 1286 1291
* 1241 1
+ 55 674
= 1293 1294
spec 681 652 682
spec 1295 322 1296
subst 1256 1258 973 1292 1297
refl 1253
law 1299
subst 1255 1247 973 1298 1300
+ 1 1250
= 1251 1302
refl 1248
law 1304
subst 1303 1246 322 1272 1305
subst 1252 1253 974 1301 1306
* 1242 1
+ 55 1293
= 1308 1309
spec 681 1241 682
spec 1310 322 1311
subst 1245 1248 974 1307 1312
* 1 463
= 963 1314
= 220 1
+ 1241 51
= 1317 1
+ 652 51
+ 51 1319
= 1320 260
+ 652 1
+ 51 260
= 1322 1323
+ 677 1
+ 51 8
= 1325 1326
all 1327
spec 23 51 599
spec 1328 51 1329
spec 1324 51 1330
refl 1320
law 1332
subst 1321 1319 1241 1331 1333
+ 1241 1
+ 51 1322
= 1335 1336
spec 1328 652 1329
spec 1337 51 1338
subst 1318 1320 1242 1334 1339
s 1241
= 1 1317
+ 1241 0
s 1343
= 1344 192
add0 1241
law 1346
refl 1344
law 1348
subst 1345 1343 1241 1347 1349
addS 1241 0
law 1351
subst 1318 1344 1341 1350 1352
refl 1317
law 1354
subst 1342 1317 1341 1353 1355
= 220 192
= 219 1
s 652
= 1 1319
= 1319 1
+ 652 0
s 1362
= 1363 192
add0 652
law 1365
refl 1363
law 1367
subst 1364 1362 652 1366 1368
addS 652 0
law 1370
subst 1361 1363 1359 1369 1371
refl 1319
law 1373
subst 1360 1319 1359 1372 1374
= 219 192
refl 219
law 1377
subst 1376 218 652 703 1378
subst 1358 1359 1319 1375 1379
subst 1358 1319 1241 1331 1380
refl 220
law 1382
subst 1357 219 1241 1381 1383
subst 1316 1341 1317 1356 1384
subst 1316 1317 1242 1340 1385
refl 561
law 1387
subst 1315 220 1242 1386 1388
subst 1240 1243 974 1313 1389
subst 1239 561 974 1390 969
subst 965 1172 981 1237 1391
subst 965 981 977 1171 1392
subst 978 962 977 1393 969
+ 976 1
+ 17 984
+ 17 1396
+ 1397 5
= 1398 1
+ 1 975
+ 5 1400
spec 32 975 1184
+ 975 1
+ 5 1403
+ 1396 5
+ 17 1405
= 1406 25
= 1405 1
+ 1 974
+ 5 1409
spec 32 974 1184
+ 974 1
+ 5 1412
+ 984 5
+ 17 1414
= 1415 25
= 1414 1
+ 1 973
+ 322 1418
spec 1029 973 1030
+ 973 1
+ 322 1421
+ 983 5
+ 463 1423
= 1424 1008
= 1423 1
+ 1 972
+ 322 1427
spec 1029 972 1030
+ 972 1
+ 322 1430
+ 982 5
+ 463 1432
= 1433 1008
= 1432 1
+ 1 322
+ 322 1436
spec 1029 322 1030
+ 322 722
+ 463 5
+ 463 1440
= 1441 1008
spec 1124 1 1125
refl 1439
law 1444
subst 1442 722 1436 1443 1445
spec 1142 1 1148
subst 1435 1439 1437 1446 1447
subst 1435 1437 1427 1438 1448
refl 1431
law 1450
subst 1434 1430 1427 1449 1451
spec 1157 1 1158
subst 1426 1431 1428 1452 1453
subst 1426 1428 1418 1429 1454
refl 1422
law 1456
subst 1425 1421 1418 1455 1457
spec 1167 1 1168
subst 1417 1422 1419 1458 1459
subst 1417 1419 1409 1420 1460
refl 1413
law 1462
subst 1416 1412 1409 1461 1463
+ 1396 1
+ 17 1165
= 1465 1466
spec 1198 974 1199
spec 1467 1 1468
subst 1408 1413 1410 1464 1469
subst 1408 1410 1400 1411 1470
refl 1404
law 1472
subst 1407 1403 1400 1471 1473
+ 1397 1
+ 17 1465
= 1475 1476
spec 1198 975 1199
spec 1477 1 1478
subst 1399 1404 1401 1474 1479
subst 1399 1401 977 1402 1480
= 960 13
= 869 1
* 652 1039
* 652 1043
= 1485 1
+ 1039 1039
+ 1043 1043
= 1488 1
+ 972 1039
+ 5 1490
+ 982 1043
+ 17 1492
= 1493 25
= 1492 1
+ 322 1054
+ 463 1056
= 1497 1008
refl 1496
law 1499
subst 1498 1054 987 1059 1500
spec 1142 1039 1148
subst 1495 1496 1002 1501 1502
subst 1495 1002 975 1018 1503
refl 1491
law 1505
subst 1494 1490 975 1504 1506
+ 1043 1
+ 17 1140
= 1508 1509
spec 1198 972 1199
spec 1510 1039 1511
subst 1489 1491 976 1507 1512
* 51 1039
+ 1514 1514
* 51 1043
+ 1516 1516
= 1517 1
+ 1039 1514
+ 1043 1516
= 1520 1508
= 1516 1
* 51 972
+ 1208 1523
* 51 982
+ 798 1525
= 1526 1
+ 5 1523
+ 17 1525
= 1529 25
= 1525 1
* 51 1008
+ 1249 55
= 1532 1533
* 51 8
+ 1208 55
= 1535 1536
all 1537
spec 74 51 599
spec 1538 322 1539
spec 1534 322 1540
subst 1531 1266 972 1281 1541
refl 1528
law 1543
subst 1530 1523 972 1542 1544
+ 1 1525
= 1526 1546
refl 1524
law 1548
subst 1547 1208 5 1213 1549
subst 1527 1528 1039 1545 1550
* 51 25
+ 798 55
= 1552 1553
spec 1538 5 1539
spec 1554 972 1555
subst 1522 1524 1039 1551 1556
refl 1519
law 1558
subst 1521 1514 1039 1557 1559
+ 1 1516
= 1517 1561
refl 1515
law 1563
subst 1562 1514 1039 1557 1564
subst 1518 1519 1487 1560 1565
spec 676 1039 683
subst 1486 1515 1487 1566 1567
subst 1486 1487 976 1513 1568
* 652 567
* 652 868
= 1571 674
= 868 1
+ 972 5
+ 982 17
= 1575 1
+ 322 743
+ 463 1120
= 1578 1008
refl 1577
law 1580
subst 1579 743 1076 1126 1581
spec 1142 5 1148
subst 1576 1577 1091 1582 1583
subst 1576 1091 1039 1096 1584
= 868 42
= 867 1
= 867 1314
refl 566
law 1589
subst 1588 218 652 703 1590
subst 1587 1257 972 1283 1591
refl 567
law 1593
subst 1586 566 972 1592 1594
subst 1573 1574 1039 1585 1595
refl 1570
law 1597
subst 1572 567 1039 1596 1598
* 1 868
= 869 1600
refl 849
law 1602
subst 1601 218 652 703 1603
subst 1483 1570 1484 1599 1604
subst 1483 1484 976 1569 1605
refl 850
law 1607
subst 1482 849 976 1606 1608
subst 961 1395 977 1481 1609
subst 961 977 962 1394 1610
subst 961 962 463 971 1611
mp 851 959 1612
intro 1613
mp 854 958 1614
mp 568 599 599
intro 1616
intro 1617
mp 848 1615 1618
intro 1619
dne 1620
intro 1621
intro 1622
intro 1623
intro 1624
intro 1625
gen 1626
gen 1627
gen 1628
gen 1629
gen 1630
gen 1631
gen 1632
mp 580 847 1633
intro 1634
= 322 192
imp 1636 83
all 1637
= 260 322
imp 1639 83
all 1640
imp 1641 83
spec 506 126 599
= 260 439
imp 1644 83
all 1645
imp 1646 83
= 260 508
imp 1648 83
all 1649
imp 1650 83
= 509 5
imp 1652 83
all 1653
imp 1654 83
imp 1655 264
imp 1651 1656
= 260 17
imp 1658 83
all 1659
imp 1660 83
imp 107 264
imp 1661 1662
all 1663
spec 124 51 599
spec 1664 167 1665
spec 1657 126 1666
= 2 111
imp 1668 83
all 1669
imp 1670 83
= 260 6
imp 1672 83
all 1673
imp 1674 83
imp 96 1675
spec 174 0 599
spec 1676 17 1677
spec 96 17 599
mp 1671 1678 1679
mp 1647 1667 1680
mp 533 599 599
intro 1682
intro 1683
mp 538 599 1684
intro 1685
dne 1686
mp 533 1681 1687
mp 1642 1643 1688
= 126 17
imp 549 83
imp 1690 1691
imp 1692 83
= 509 6
imp 1694 83
all 1695
imp 1696 83
* 192 126
+ 1698 111
= 1699 463
imp 1700 83
imp 1697 1701
imp 1702 83
* 192 17
+ 1704 5
= 1705 463
imp 1706 83
imp 172 1707
imp 1708 83
= 112 322
imp 1710 83
all 1711
imp 1712 83
= 722 111
imp 1714 83
all 1715
imp 1716 83
= 1008 5
imp 1718 83
all 1719
imp 1720 83
= 8 463
imp 1722 83
all 1723
imp 1724 83
= 322 1
imp 1725 1726
imp 1721 1727
spec 213 126 599
spec 1728 17 1729
= 440 167
imp 1731 83
all 1732
imp 1733 83
* 6 111
+ 1735 17
= 1736 459
+ 58 126
= 1738 459
= 8 126
imp 1740 83
all 1741
imp 1742 83
imp 1739 1743
imp 1737 1744
imp 1734 1745
= 509 439
imp 1747 83
all 1748
imp 1749 83
* 167 5
+ 1751 111
= 1752 462
* 167 1
+ 1754 322
= 1755 462
imp 1756 203
imp 1753 1757
imp 1750 1758
all 1759
= 882 508
imp 1761 83
all 1762
imp 1763 83
* 439 5
+ 1765 126
= 1766 904
* 439 1
+ 1768 17
= 1769 904
imp 1770 203
imp 1767 1771
imp 1764 1772
all 1773
all 1774
= 516 920
= 519 920
imp 1777 203
imp 1776 1778
imp 514 1779
all 1780
all 1781
all 1782
= 516 934
= 519 934
imp 1785 203
imp 1784 1786
imp 514 1787
all 1788
all 1789
all 1790
all 1791
spec 528 463 599
spec 1792 1 1793
spec 1783 5 1794
spec 1775 111 1795
spec 1760 17 1796
spec 1746 126 1797
mp 172 1798 599
mp 1706 1799 599
mp 1700 1800 599
mp 1717 1730 1801
= 882 167
imp 1803 83
all 1804
imp 1805 83
* 6 322
+ 1807 126
= 1808 459
+ 58 17
= 1810 459
imp 1811 1725
imp 1809 1812
imp 1806 1813
s 463
+ 1815 1
= 1816 439
imp 1817 83
all 1818
imp 1819 83
+ 1751 322
= 1821 462
+ 1754 111
= 1823 462
imp 1824 203
imp 1822 1825
imp 1820 1826
all 1827
s 459
+ 1829 1
= 1830 508
imp 1831 83
all 1832
imp 1833 83
+ 1765 463
= 1835 904
imp 1836 1771
imp 1834 1837
all 1838
all 1839
spec 1783 111 1794
spec 1840 5 1841
spec 1828 126 1842
spec 1814 17 1843
mp 1697 1844 599
mp 1700 1845 599
mp 1706 1846 599
mp 1713 1802 1847
mp 1690 599 1848
+ 1698 5
= 1699 1850
= 733 42
imp 1852 1690
= 1436 13
imp 1854 896
all 1855
spec 46 111 599
spec 1856 5 1857
spec 1853 1698 1858
= 1808 1
= 459 1
= 1736 1810
= 1 322
refl 126
law 1864
subst 1863 126 17 1848 1865
refl 1705
law 1867
subst 1862 17 126 1866 1868
= 1 1736
subst 1870 1705 463 599 1868
subst 1861 1705 1850 1869 1871
subst 1860 463 1850 1872 599
mp 1851 1859 1873
mp 549 1849 1874
intro 1875
intro 1876
mp 1706 599 599
intro 1878
intro 1879
mp 1708 599 1880
intro 1881
dne 1882
mp 1706 1877 1883
intro 1884
mp 172 599 599
intro 1886
intro 1887
mp 1708 599 1888
intro 1889
dne 1890
mp 172 1885 1891
intro 1892
= 440 5
imp 1894 83
all 1895
imp 1896 83
+ 815 17
= 1898 459
imp 1899 83
imp 1897 1900
imp 1901 83
subst 1902 322 192 599 599
mp 1709 1893 1903
intro 1904
mp 1700 599 599
intro 1906
intro 1907
mp 1702 599 1908
intro 1909
dne 1910
mp 1700 1905 1911
intro 1912
mp 1697 599 599
intro 1914
intro 1915
mp 1702 599 1916
intro 1917
dne 1918
mp 1697 1913 1919
intro 1920
= 882 5
imp 1922 83
all 1923
imp 1924 83
* 1 322
+ 1926 126
= 1927 459
imp 1928 83
imp 1925 1929
imp 1930 83
subst 1931 322 192 599 599
mp 1703 1921 1932
mp 1693 599 1933
intro 1934
gen 1935
mp 1638 1689 1936
intro 1937
dne 1938
intro 1939
intro 1940
gen 1941
gen 1942
gen 1943
gen 1944
gen 1945
gen 1946
mp 560 1635 1947
intro 1948
* 510 17
+ 1950 126
s 1951
+ 1952 1
= 1953 1951
imp 1954 83
all 1955
imp 1956 83
spec 180 516 599
* 510 5
+ 1959 111
+ 1960 1
= 1961 1951
imp 1962 83
all 1963
imp 1964 83
= 1953 1960
imp 1966 83
all 1967
imp 1968 83
* 1815 111
+ 1970 322
s 1971
+ 1972 1
* 1815 17
+ 1974 126
= 1973 1975
imp 1976 83
all 1977
imp 1978 83
+ 1975 1
= 1980 5
imp 1981 83
all 1982
imp 1983 83
= 1973 5
imp 1985 83
all 1986
imp 1987 83
imp 1984 1988
imp 1979 1989
* 1829 126
+ 1991 463
s 1992
+ 1993 1
= 1994 17
imp 1995 83
all 1996
imp 1997 83
= 1994 5
imp 1999 83
all 2000
imp 2001 83
imp 107 2002
imp 1998 2003
all 2004
s 516
spec 124 2006 599
spec 2005 519 2007
spec 1990 516 2008
+ 1950 510
+ 2010 1
= 2011 1960
imp 2012 83
all 2013
imp 2014 83
= 1953 2010
imp 2016 83
all 2017
imp 2018 83
+ 1970 1815
= 1973 2020
imp 2021 83
all 2022
imp 2023 83
+ 2020 1
= 2025 5
imp 2026 83
all 2027
imp 2028 83
imp 2029 1988
imp 2024 2030
+ 515 508
spec 2005 2032 2007
spec 2031 519 2033
+ 1950 508
+ 2035 1
= 2036 2010
imp 2037 83
all 2038
imp 2039 83
= 1953 2035
imp 2041 83
all 2042
imp 2043 83
+ 1970 510
= 1973 2045
imp 2046 83
all 2047
imp 2048 83
+ 2045 1
= 2050 5
imp 2051 83
all 2052
imp 2053 83
imp 2054 1988
imp 2049 2055
+ 515 439
spec 2005 2057 2007
spec 2056 2032 2058
= 2006 2057
= 1952 1
imp 2061 1988
spec 109 2006 599
spec 2062 2057 2063
= 1 2035
addS 515 111
law 2066
refl 2057
law 2068
subst 2065 2057 2006 2067 2069
mp 2060 2064 2070
mp 2044 2059 2071
+ 1950 1
= 2073 1950
imp 2074 83
all 2075
imp 2076 83
+ 1970 1
= 2078 1970
imp 2079 83
all 2080
imp 2081 83
+ 1970 5
= 2050 2083
imp 2084 83
all 2085
imp 2086 83
imp 1925 2087
imp 2082 2088
+ 1991 1
= 2090 1991
imp 2091 83
all 2092
imp 2093 83
+ 1991 17
+ 2095 1
+ 1991 5
= 2096 2097
imp 2098 83
all 2099
imp 2100 83
imp 107 2101
imp 2094 2102
all 2103
s 462
* 2105 322
+ 2106 1
= 2107 111
imp 2108 83
all 2109
imp 2110 83
+ 2106 17
+ 2112 1
= 2113 134
imp 2114 83
all 2115
imp 2116 83
imp 107 2117
imp 2111 2118
all 2119
all 2120
spec 143 515 599
spec 2121 515 2122
spec 2104 439 2123
spec 2089 508 2124
spec 91 515 599
mp 2077 2125 2126
mp 514 2127 599
mp 2040 2072 2128
mp 2019 2034 2129
+ 1959 1
= 2131 1960
imp 2132 83
all 2133
imp 2134 83
= 2011 1959
imp 2136 83
all 2137
imp 2138 83
= 2025 1974
imp 2140 83
all 2141
imp 2142 83
+ 1974 1
= 2144 5
imp 2145 83
all 2146
imp 2147 83
imp 2148 2029
imp 2143 2149
+ 1991 1829
+ 2151 1
= 2152 17
imp 2153 83
all 2154
imp 2155 83
= 2152 5
imp 2157 83
all 2158
imp 2159 83
imp 107 2160
imp 2156 2161
all 2162
spec 124 2032 599
spec 2163 518 2164
spec 2150 519 2165
* 510 167
+ 2167 1
= 2168 1959
imp 2169 83
all 2170
imp 2171 83
= 2011 2167
imp 2173 83
all 2174
imp 2175 83
* 1815 439
= 2025 2177
imp 2178 83
all 2179
imp 2180 83
+ 2177 1
= 2182 5
imp 2183 83
all 2184
imp 2185 83
imp 2186 2029
imp 2181 2187
* 508 6
spec 2163 2189 2164
spec 2188 518 2190
= 2032 2189
= 2010 1
imp 2193 2029
spec 109 2032 599
spec 2194 2189 2195
= 1 2167
mulS 508 5
law 2198
refl 2189
law 2200
subst 2197 2189 2032 2199 2201
mp 2192 2196 2202
mp 2176 2191 2203
= 882 510
imp 2205 83
all 2206
imp 2207 83
= 1816 1815
imp 2209 83
all 2210
imp 2211 83
* 1815 5
= 2182 2213
imp 2214 83
all 2215
imp 2216 83
imp 1897 2217
imp 2212 2218
= 1830 1829
imp 2220 83
all 2221
imp 2222 83
* 1829 17
+ 2224 1
* 1829 5
= 2225 2226
imp 2227 83
all 2228
imp 2229 83
imp 107 2230
imp 2223 2231
all 2232
+ 2105 1
= 2234 111
imp 2235 83
all 2236
imp 2237 83
* 2105 17
+ 2239 1
= 2240 147
imp 2241 83
all 2242
imp 2243 83
imp 107 2244
imp 2238 2245
all 2246
all 2247
spec 156 508 599
spec 2248 508 2249
spec 2233 6 2250
spec 2219 1 2251
spec 91 508 599
mp 2208 2252 2253
mp 185 2254 599
mp 2172 2204 2255
mp 2139 2166 2256
= 519 519
spec 2133 17 599
refl 519
law 2260
mp 2258 2259 2261
intro 2262
mp 2135 2257 2263
mp 2015 2130 2264
mp 1969 2009 2265
= 519 516
= 1960 1
imp 2268 1984
spec 109 519 599
spec 2269 516 2270
= 1 1951
refl 516
law 2273
subst 2272 516 322 599 2274
subst 2268 322 516 2275 599
mp 2267 2271 2276
mp 1965 2266 2277
mp 1957 1958 2278
intro 2279
imp 203 83
spec 413 1 599
spec 412 5 2282
mp 2281 2283 599
mp 185 2280 2284
intro 2285
dne 2286
intro 2287
intro 2288
intro 2289
gen 2290
gen 2291
gen 2292
gen 2293
gen 2294
gen 2295
mp 529 1949 2296
intro 2297
spec 197 1 599
= 0 1
imp 2300 83
imp 264 2301
spec 188 0 599
spec 2302 1 2303
mp 264 2304 599
= 1 5
refl 1
law 2307
subst 2306 1 0 599 2308
mp 2300 2305 2309
intro 2310
mp 191 2299 2311
intro 2312
gen 2313
mp 507 2298 2314
intro 2315
mp 234 599 599
mp 259 599 599
mp 458 599 599
mp 496 2319 599
intro 2320
mp 499 2318 2321
intro 2322
mp 502 2317 2323
intro 2324
mp 505 2316 2325
intro 2326
+ 322 470
= 2328 609
imp 2329 83
all 2330
imp 2331 83
imp 2332 83
all 2333
imp 2334 83
imp 480 876
imp 861 2336
imp 2335 2337
spec 627 17 628
spec 2338 1 2339
+ 111 460
= 2341 632
imp 2342 83
all 2343
imp 2344 83
spec 622 111 599
* 126 463
+ 2347 5
* 218 2348
+ 1 2349
= 631 2350
spec 2343 2348 599
= 2341 1
= 862 1
= 904 1
* 462 459
+ 2356 463
= 2357 1
+ 464 471
+ 2356 583
= 2360 1
* 460 463
+ 2362 471
* 566 459
+ 2364 583
= 2365 1
+ 2347 2347
+ 5 2367
+ 5 2368
+ 1 2369
* 322 459
+ 2371 17
* 218 2372
+ 5 2373
= 1 2374
= 2374 8
= 2373 1
+ 5 2347
* 652 2378
+ 17 2371
* 652 2380
= 2381 1
+ 2378 2378
+ 2380 2380
= 2384 1
+ 2347 2378
+ 5 2386
+ 2371 2380
+ 17 2388
= 2389 25
+ 2371 25
+ 2371 1
+ 17 2392
= 2391 2393
* 463 462
+ 2395 8
+ 2395 1
+ 5 2397
= 2396 2398
all 2399
spec 34 2347 599
spec 2400 5 2401
spec 2394 2347 2402
refl 2387
law 2404
subst 2390 2386 2368 2403 2405
+ 2380 1
= 2407 2393
spec 1198 2347 1199
spec 2408 2378 2409
subst 2385 2387 2369 2406 2410
* 51 2378
+ 2412 2412
* 51 2380
+ 2414 2414
= 2415 1
+ 2378 2412
+ 2380 2414
= 2418 2407
= 2414 1
* 51 2347
+ 1208 2421
* 51 2371
+ 798 2423
= 2424 1
+ 5 2421
+ 17 2423
= 2427 25
spec 56 2347 599
refl 2426
law 2430
subst 2428 2421 2347 2429 2431
+ 1 2423
= 2424 2433
refl 2422
law 2435
subst 2434 1208 5 1213 2436
subst 2425 2426 2378 2432 2437
spec 1554 2347 1555
subst 2420 2422 2378 2438 2439
refl 2417
law 2441
subst 2419 2412 2378 2440 2442
+ 1 2414
= 2415 2444
refl 2413
law 2446
subst 2445 2412 2378 2440 2447
subst 2416 2417 2383 2443 2448
spec 676 2378 683
subst 2382 2413 2383 2449 2450
subst 2382 2383 2369 2411 2451
* 652 2348
* 652 2372
= 2454 674
+ 1 2371
= 2392 2456
spec 15 2347 599
spec 2457 5 2458
refl 2453
law 2460
subst 2455 2348 2378 2459 2461
* 1 2372
= 2373 2463
refl 2349
law 2465
subst 2464 218 652 703 2466
subst 2377 2453 2379 2462 2467
subst 2377 2379 2369 2452 2468
refl 2350
law 2470
subst 2376 2349 2369 2469 2471
subst 2375 2350 2370 2472 2471
+ 2367 980
+ 2371 2371
+ 2475 762
= 2476 1
+ 5 2378
+ 1 2478
+ 2347 2479
+ 17 2380
+ 5 2481
+ 2371 2482
= 2483 1
+ 2347 2478
+ 1 2485
+ 2371 2481
+ 5 2487
= 2488 8
= 2487 1
spec 2394 2378 2402
subst 2490 2387 2369 2406 2491
refl 2486
law 2493
subst 2489 2485 2369 2492 2494
+ 2371 8
+ 5 2392
= 2496 2497
spec 2400 1 2401
spec 2498 2478 2499
subst 2484 2486 2370 2495 2500
+ 2347 980
+ 2347 2502
+ 2371 762
+ 2371 2504
= 2505 2392
= 2504 1
+ 2347 979
+ 1 2508
+ 2371 761
+ 5 2510
= 2511 8
= 2510 1
+ 5 2348
+ 17 2372
= 2515 25
refl 2514
law 2517
subst 2516 2348 2378 2459 2518
spec 2394 5 2402
subst 2513 2514 2478 2519 2520
refl 2509
law 2522
subst 2512 2508 2478 2521 2523
spec 2498 979 2499
subst 2507 2509 2479 2524 2525
refl 2503
law 2527
subst 2506 2502 2479 2526 2528
+ 2475 1
+ 2371 2392
= 2530 2531
+ 2395 5
+ 2533 1
= 2534 2396
all 2535
spec 23 2347 599
spec 2536 2347 2537
spec 2532 980 2538
subst 2477 2503 2480 2529 2539
subst 2477 2480 2370 2501 2540
+ 2367 471
+ 2475 583
= 2543 2530
refl 2542
law 2545
subst 2544 471 980 1234 2546
= 2365 1238
= 2364 1
* 713 463
* 972 1
+ 326 326
= 2551 2552
* 1440 1
* 463 1
+ 2555 59
= 2554 2556
all 2557
spec 80 126 599
spec 2558 126 2559
spec 2553 463 2560
* 1 459
= 2364 2562
= 566 1
= 1257 1
= 1266 1
= 1269 722
spec 56 126 599
refl 662
law 2569
subst 2567 658 126 2568 2570
+ 1 1246
= 1266 2572
refl 659
law 2574
subst 2573 658 126 2568 2575
subst 2566 662 713 2571 2576
spec 676 126 683
subst 2565 659 713 2577 2578
= 566 1926
refl 460
law 2581
subst 2580 218 652 703 2582
subst 2564 654 713 2579 2583
refl 2362
law 2585
subst 2563 460 713 2584 2586
subst 2549 2550 2367 2561 2587
refl 2363
law 2589
subst 2548 2362 2367 2588 2590
subst 2366 2542 2474 2547 2591
subst 2366 2474 2370 2541 2592
subst 2366 2370 2350 2473 2593
+ 2562 583
= 2360 2595
refl 2359
law 2597
subst 2596 459 460 599 2598
subst 2361 2363 2350 2594 2599
+ 2356 1
= 2357 2601
refl 465
law 2603
subst 2602 322 471 599 2604
subst 2358 2359 2350 2600 2605
subst 2355 465 2350 2606 599
= 1 904
refl 462
law 2609
subst 2608 462 468 599 2610
subst 2354 462 2350 2607 2611
+ 17 646
= 1 862
+ 713 111
= 2615 1
+ 111 325
+ 126 112
+ 111 127
= 2618 2619
spec 725 17 726
spec 2620 111 2621
+ 126 111
+ 126 2623
= 2624 127
spec 734 17 735
refl 777
law 2627
subst 2625 381 325 2626 2628
spec 742 17 748
subst 2616 777 2617 2629 2630
subst 2616 2617 2613 2622 2631
= 862 716
refl 468
law 2634
subst 2633 467 646 707 2635
subst 2354 765 2613 2632 2636
subst 2614 468 2613 2637 2635
= 2341 112
refl 631
law 2640
subst 2639 467 646 707 2641
subst 2353 2613 468 2638 2642
subst 2353 468 2350 2612 2643
mp 2351 2352 2644
intro 2645
mp 2345 2346 2646
intro 2647
mp 624 2340 2648
mp 476 2649 599
mp 480 2650 599
intro 2651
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
gen 2662
gen 2663
gen 2664
gen 2665
mp 496 2327 2666
intro 2667
+ 111 323
+ 126 326
= 2669 2670
imp 2671 83
all 2672
imp 2673 83
imp 2674 83
all 2675
imp 2676 83
* 463 5
+ 126 2678
+ 17 2555
= 2679 2680
imp 2681 83
all 2682
imp 2683 83
imp 2684 83
all 2685
imp 2686 83
imp 543 481
imp 533 2688
imp 2687 2689
* 459 5
+ 111 2691
* 459 1
+ 17 2693
= 2692 2694
imp 2695 83
all 2696
imp 2697 83
imp 2698 83
all 2699
imp 2700 83
= 168 463
imp 2702 83
all 2703
imp 2704 83
= 7 463
imp 2706 83
all 2707
imp 2708 83
imp 2709 103
imp 2705 2710
imp 2701 2711
all 2712
spec 437 111 599
spec 2713 5 2714
spec 2690 17 2715
spec 2675 1 599
+ 5 286
* 111 0
+ 17 2719
= 2718 2720
spec 363 0 599
= 360 1
+ 349 17
= 2724 1
* 126 0
+ 111 2726
= 1 2727
= 2727 1
+ 17 0
add0 17
law 2731
= 2727 112
mul0 111
law 2734
refl 2720
law 2736
subst 2733 2719 0 2735 2737
subst 2729 2730 17 2732 2738
subst 2728 2720 17 2739 2737
subst 2725 17 2720 2740 599
+ 815 5
= 1 2724
= 2724 42
= 351 686
spec 66 111 599
spec 2745 1 2746
refl 449
law 2748
subst 2744 286 815 2747 2749
subst 2743 449 2742 2750 2749
+ 5 815
spec 1188 815 1189
= 360 25
refl 2718
law 2755
subst 2754 286 815 2747 2756
subst 2723 2752 2742 2753 2757
subst 2723 2742 449 2751 2758
subst 2723 449 2720 2741 2759
mp 2721 2722 2760
intro 2761
mp 365 2717 2762
intro 2763
mp 2677 2716 2764
mp 448 2765 599
mp 444 2766 599
intro 2767
intro 2768
intro 2769
gen 2770
gen 2771
gen 2772
gen 2773
mp 458 2668 2774
intro 2775
= 8 111
imp 2777 83
all 2778
imp 2779 83
imp 2780 481
imp 120 2781
spec 213 5 599
spec 2782 1 2783
+ 17 326
= 335 2785
imp 2786 83
all 2787
imp 2788 83
imp 2789 83
all 2790
imp 2791 83
+ 5 126
= 440 2793
imp 2794 83
all 2795
imp 2796 83
imp 2797 120
imp 2792 2798
+ 111 2678
= 2800 2680
imp 2801 83
all 2802
imp 2803 83
imp 2804 83
all 2805
imp 2806 83
= 168 1076
imp 2808 83
all 2809
imp 2810 83
imp 2811 107
imp 2807 2812
all 2813
spec 423 17 599
spec 2814 5 2815
spec 2799 1 2816
mp 359 2817 599
= 112 415
imp 2819 83
all 2820
imp 2821 83
= 127 5
imp 2823 83
all 2824
imp 2825 83
imp 2826 1897
imp 444 2827
= 509 17
imp 2829 83
all 2830
imp 2831 83
imp 107 1655
imp 2832 2833
all 2834
spec 124 6 599
spec 2835 17 2836
spec 2828 42 2837
mp 428 2838 599
spec 2820 1 599
spec 779 1 780
mp 1188 2840 2841
intro 2842
mp 2822 2839 2843
mp 419 2818 2844
mp 107 2784 2845
= 7 325
imp 2847 83
all 2848
imp 2849 83
= 2669 2785
imp 2851 83
all 2852
imp 2853 83
imp 2854 83
all 2855
imp 2856 83
= 168 2793
imp 2858 83
all 2859
imp 2860 83
imp 2861 107
imp 2857 2862
spec 2814 1 2815
spec 2863 5 2864
+ 17 323
= 2866 2670
imp 2867 83
all 2868
imp 2869 83
imp 2870 83
all 2871
imp 2872 83
imp 2792 2873
+ 17 2678
+ 111 2555
= 2875 2876
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
imp 2807 2883
all 2884
spec 371 17 599
spec 2885 5 2886
spec 2874 1 2887
mp 359 2888 599
mp 368 2865 2889
= 112 325
imp 2891 83
all 2892
imp 2893 83
imp 2826 185
imp 448 2895
= 440 17
imp 2897 83
all 2898
imp 2899 83
imp 107 1897
imp 2900 2901
all 2902
spec 124 192 599
spec 2903 17 2904
spec 2896 767 2905
mp 432 2906 599
= 18 767
spec 2892 5 599
mp 2908 2909 781
intro 2910
mp 2894 2907 2911
mp 2850 2890 2912
mp 203 2846 2913
intro 2914
intro 2915
intro 2916
gen 2917
gen 2918
gen 2919
mp 438 2776 2920
intro 2921
= 168 17
imp 2923 83
all 2924
imp 2925 83
spec 180 5 599
+ 415 1
= 2928 17
imp 2929 83
all 2930
imp 2931 83
= 440 321
imp 2933 83
all 2934
imp 2935 83
+ 321 1
= 2937 5
imp 2938 83
all 2939
imp 2940 83
imp 2941 1897
imp 2936 2942
spec 2835 42 2836
spec 2943 5 2944
mp 419 2945 599
imp 185 2941
imp 2857 2947
+ 17 322
+ 2949 1
= 2950 5
imp 2951 83
all 2952
imp 2953 83
imp 185 2954
imp 2807 2955
all 2956
spec 406 17 599
spec 2957 1 2958
spec 2948 5 2959
mp 368 2960 2889
imp 120 83
imp 2962 432
spec 413 5 599
spec 2963 1 2964
mp 199 2965 599
mp 411 2961 2966
mp 2932 2946 2967
mp 2926 2927 2968
intro 2969
dne 2970
intro 2971
intro 2972
gen 2973
gen 2974
gen 2975
mp 424 2922 2976
intro 2977
imp 2306 83
spec 209 1 599
spec 208 5 2980
imp 2962 2780
spec 205 5 599
spec 2982 1 2983
mp 199 2984 599
mp 203 2981 2985
imp 481 120
spec 109 5 599
spec 2987 1 2988
subst 2306 1 5 599 2308
mp 103 2989 2990
mp 107 599 2991
intro 2992
mp 2979 2986 2993
intro 2994
gen 2995
gen 2996
mp 414 2978 2997
intro 2998
= 25 167
imp 3000 83
all 3001
imp 3002 83
= 112 439
imp 3004 83
all 3005
imp 3006 83
imp 1897 120
imp 3007 3008
= 127 17
imp 3010 83
all 3011
imp 3012 83
imp 107 2826
imp 3013 3014
all 3015
spec 124 5 599
spec 3016 6 3017
spec 3009 1 3018
spec 101 5 599
mp 3003 3019 3020
mp 185 3021 599
+ 111 126
+ 3023 1
= 3024 17
imp 3025 83
all 3026
imp 3027 83
= 158 17
imp 3029 83
all 3030
imp 3031 83
= 3024 134
imp 3033 83
all 3034
imp 3035 83
+ 126 322
+ 3037 1
= 3038 132
imp 3039 83
all 3040
imp 3041 83
= 133 5
imp 3043 83
all 3044
imp 3045 83
= 3038 5
imp 3047 83
all 3048
imp 3049 83
imp 3046 3050
imp 3042 3051
+ 322 463
+ 3053 1
= 3054 17
imp 3055 83
all 3056
imp 3057 83
= 3054 5
imp 3059 83
all 3060
imp 3061 83
imp 107 3062
imp 3058 3063
all 3064
spec 124 325 599
spec 3065 25 3066
spec 3052 5 3067
= 112 111
imp 3069 83
all 3070
imp 3071 83
= 127 126
imp 3073 83
all 3074
imp 3075 83
= 722 5
imp 3077 83
all 3078
imp 3079 83
= 3038 730
imp 3081 83
all 3082
imp 3083 83
imp 3080 3084
imp 3076 3085
= 722 322
imp 3087 83
all 3088
imp 3089 83
+ 322 17
+ 3091 1
= 3092 743
imp 3093 83
all 3094
imp 3095 83
imp 107 3096
imp 3090 3097
all 3098
= 1008 111
imp 3100 83
all 3101
imp 3102 83
+ 1120 1
= 3104 134
imp 3105 83
all 3106
imp 3107 83
imp 107 3108
imp 3103 3109
all 3110
all 3111
spec 143 17 599
spec 3112 17 3113
spec 3099 111 3114
spec 3086 1 3115
spec 91 17 599
mp 3072 3116 3117
= 351 5
imp 3119 83
all 3120
imp 3121 83
= 326 5
imp 3123 83
all 3124
imp 3125 83
imp 191 3080
imp 3126 3127
spec 278 111 599
spec 3128 1 3129
+ 132 326
= 335 3131
imp 3132 83
all 3133
imp 3134 83
imp 3135 83
all 3136
imp 3137 83
imp 3138 3122
imp 3122 3138
imp 3140 83
imp 3139 3141
+ 322 2678
+ 3091 2555
= 3143 3144
imp 3145 83
all 3146
imp 3147 83
imp 3148 83
all 3149
imp 3150 83
imp 3151 3126
imp 3126 3151
imp 3153 83
imp 3152 3154
imp 3155 83
+ 381 2693
= 2692 3157
imp 3158 83
all 3159
imp 3160 83
imp 3161 83
all 3162
imp 3163 83
= 2555 5
imp 3165 83
all 3166
imp 3167 83
imp 3164 3168
imp 3168 3164
imp 3170 83
imp 3169 3171
imp 3172 83
all 3173
spec 396 111 599
spec 3174 17 3175
spec 3156 1 3176
mp 3139 599 599
intro 3178
intro 3179
mp 3142 3177 3180
intro 3181
dne 3182
= 3143 2680
imp 3184 83
all 3185
imp 3186 83
imp 3187 83
all 3188
imp 3189 83
= 1 134
refl 25
law 3192
subst 3191 25 5 599 3193
subst 3190 5 25 3194 599
mp 3138 3183 3195
mp 3122 3130 3196
mp 191 3197 599
mp 2826 3118 3198
mp 3036 3068 3199
= 134 1
imp 3201 3046
spec 109 25 599
spec 3202 5 3203
mp 104 3204 599
mp 3032 3200 3205
intro 3206
imp 1655 877
spec 188 17 599
spec 3208 5 3209
mp 2900 3210 599
+ 111 0
= 3212 1
= 3212 112
refl 2730
law 3215
subst 3214 0 1 2309 3216
subst 3213 25 5 599 3217
= 1 3212
subst 3219 2730 17 2732 3216
subst 876 2730 5 3218 3220
mp 37 3211 3221
intro 3222
mp 191 3207 3223
mp 3028 599 3224
intro 3225
gen 3226
mp 106 3022 3227
intro 3228
dne 3229
intro 3230
intro 3231
gen 3232
gen 3233
gen 3234
mp 407 2999 3235
intro 3236
+ 0 351
= 360 3238
imp 3239 83
all 3240
imp 3241 83
imp 3242 83
all 3243
imp 3244 83
+ 0 326
= 2866 3246
imp 3247 83
all 3248
imp 3249 83
imp 3250 83
all 3251
imp 3252 83
imp 3253 3122
spec 319 17 599
spec 3254 1 3255
+ 381 349
+ 3212 351
= 3257 3258
imp 3259 83
all 3260
imp 3261 83
imp 3262 83
all 3263
imp 3264 83
+ 325 323
+ 2730 326
= 3266 3267
imp 3268 83
all 3269
imp 3270 83
imp 3271 83
all 3272
imp 3273 83
= 2669 3246
imp 3275 83
all 3276
imp 3277 83
imp 3278 83
all 3279
imp 3280 83
imp 3274 3281
+ 321 2678
+ 325 2555
= 3283 3284
imp 3285 83
all 3286
imp 3287 83
imp 3288 83
all 3289
imp 3290 83
= 2679 2876
imp 3292 83
all 3293
imp 3294 83
imp 3295 83
all 3296
imp 3297 83
imp 3291 3298
all 3299
+ 321 2691
+ 325 2693
= 3301 3302
imp 3303 83
all 3304
imp 3305 83
imp 3306 83
all 3307
imp 3308 83
+ 126 2691
+ 111 2693
= 3310 3311
imp 3312 83
all 3313
imp 3314 83
imp 3315 83
all 3316
imp 3317 83
imp 3309 3318
all 3319
all 3320
spec 347 17 599
spec 3321 1 3322
spec 3300 0 3323
spec 3282 5 3324
+ 2623 323
= 3326 2785
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
+ 5 0
= 1 2730
add0 5
law 3336
refl 3334
law 3338
subst 3335 3334 5 3337 3339
refl 8
law 3341
spec 2874 8 2887
mp 389 3343 599
subst 2873 8 8 3342 3344
subst 3333 5 3334 3340 3345
mp 3265 3325 3346
mp 3245 3256 3347
intro 3348
mp 390 599 3349
= 3257 361
imp 3351 83
all 3352
imp 3353 83
imp 3354 83
all 3355
imp 3356 83
+ 2623 326
= 2866 3358
imp 3359 83
all 3360
imp 3361 83
imp 3362 83
all 3363
imp 3364 83
imp 3333 3365
spec 2885 8 2886
spec 3366 5 3367
+ 126 0
+ 3369 326
= 2866 3370
imp 3371 83
all 3372
imp 3373 83
imp 3374 83
all 3375
imp 3376 83
imp 3281 3274
imp 3298 3291
all 3379
imp 3318 3309
all 3381
all 3382
spec 376 17 599
spec 3383 1 3384
spec 3380 0 3385
spec 3378 5 3386
imp 3122 3253
spec 379 17 599
spec 3388 1 3389
mp 298 3390 599
mp 3245 3387 3391
subst 3377 8 8 3342 3392
subst 3333 3334 5 3337 3393
mp 3357 3368 3394
intro 3395
mp 391 3350 3396
intro 3397
gen 3398
gen 3399
gen 3400
mp 397 3237 3401
intro 3402
= 350 3238
imp 3404 83
all 3405
imp 3406 83
imp 3407 83
all 3408
imp 3409 83
= 2720 310
imp 3411 83
all 3412
imp 3413 83
spec 3408 0 599
* 17 0
+ 5 3416
+ 0 70
= 3417 3418
spec 3412 1 599
= 2720 1
= 147 1
+ 0 147
= 1 3423
= 3423 1
+ 0 1225
spec 3 1225 599
= 3423 2
= 286 815
spec 66 17 599
spec 3429 1 3430
refl 3418
law 3432
subst 3428 70 1225 3431 3433
subst 3425 3426 1225 3427 3434
subst 3424 3418 1225 3435 3433
subst 3422 1225 3418 3436 3431
= 1 147
refl 70
law 3439
subst 3438 70 5 599 3440
subst 481 70 3418 3437 3441
= 2720 25
mul0 17
law 3444
refl 3417
law 3446
subst 3443 3416 0 3445 3447
subst 3421 3334 5 3337 3448
subst 3421 5 3418 3442 3449
mp 3419 3420 3450
intro 3451
mp 3414 3415 3452
intro 3453
mp 3410 599 3454
intro 3455
gen 3456
mp 274 599 3457
intro 3458
dne 3459
intro 3460
gen 3461
gen 3462
mp 380 3403 3463
intro 3464
+ 111 322
+ 3466 2678
+ 3023 2555
= 3467 3468
imp 3469 83
all 3470
imp 3471 83
imp 3472 83
all 3473
imp 3474 83
+ 126 463
+ 3476 2691
+ 3037 2693
= 3477 3478
imp 3479 83
all 3480
imp 3481 83
imp 3482 83
all 3483
imp 3484 83
* 463 17
+ 3466 3486
= 3487 3468
imp 3488 83
all 3489
imp 3490 83
spec 3483 5 599
spec 3489 1 599
= 3487 1
+ 17 335
+ 322 3486
+ 111 3496
= 3497 1
+ 17 336
+ 111 2679
= 3500 1
+ 1926 325
+ 3023 2678
= 1 3503
= 3503 1
+ 325 1926
* 5 463
+ 3023 3507
= 3508 1
+ 1926 111
+ 17 3510
+ 3507 1
+ 111 3512
+ 3507 112
= 3513 3514
spec 772 1926 773
spec 3515 111 3516
+ 111 1926
+ 17 3518
+ 126 3507
+ 111 3520
= 3521 112
spec 734 1926 735
refl 3519
law 3524
subst 3522 3518 3510 3523 3525
= 3024 2619
spec 788 111 789
spec 3527 1926 3528
subst 3509 3519 3511 3526 3529
subst 3509 3511 3502 3517 3530
= 3503 3024
= 2555 1314
spec 66 322 599
spec 3533 1 3534
refl 327
law 3536
subst 3532 326 1926 3535 3537
subst 3505 3506 3502 3531 3538
subst 3504 327 3502 3539 3537
= 3500 112
= 2679 1
= 2679 127
refl 336
law 3544
subst 3543 326 1926 3535 3545
subst 3542 3518 3510 3523 3546
refl 3499
law 3548
subst 3541 336 3510 3547 3549
subst 3501 3511 3502 3517 3550
subst 3501 3502 327 3540 3551
= 3497 112
refl 3495
law 3554
subst 3553 335 336 599 3555
subst 3498 3499 327 3552 3556
* 5 322
+ 3558 321
= 1 3497
+ 3558 126
+ 17 3561
* 17 463
+ 3563 1
+ 111 3564
+ 3563 112
= 3565 3566
spec 772 3558 773
spec 3567 126 3568
= 3496 1
+ 126 3558
= 722 1436
spec 15 126 599
spec 3572 3558 3573
= 3496 722
spec 3533 5 3534
refl 335
law 3577
subst 3575 323 3558 3576 3578
subst 3570 3571 3561 3574 3579
subst 3553 335 3561 3580 3555
subst 3498 3562 3559 3569 3581
subst 3560 3495 3559 3582 3555
+ 321 3558
+ 3466 3563
= 3585 1
+ 17 3571
+ 322 3563
+ 111 3588
= 3589 112
refl 3587
law 3591
subst 3590 3571 3561 3574 3592
+ 3466 1
+ 111 722
= 3594 3595
spec 788 126 789
spec 3596 3558 3597
subst 3586 3587 3562 3593 3598
subst 3586 3562 3559 3569 3599
= 3487 3594
refl 324
law 3602
subst 3601 323 3558 3576 3603
subst 3494 3584 3559 3600 3604
subst 3494 3559 3495 3583 3605
subst 3494 3495 327 3557 3606
mp 328 3493 3607
intro 3608
mp 3491 3492 3609
intro 3610
mp 3485 599 3611
intro 3612
gen 3613
mp 339 599 3614
intro 3615
dne 3616
mp 3475 599 3617
intro 3618
gen 3619
mp 342 599 3620
intro 3621
dne 3622
intro 3623
gen 3624
gen 3625
gen 3626
gen 3627
mp 377 3465 3628
intro 3629
+ 322 2555
= 2679 3631
imp 3632 83
all 3633
imp 3634 83
imp 3635 83
all 3636
imp 3637 83
spec 3636 1 599
= 352 350
spec 2672 5 599
* 322 17
+ 126 3642
= 1 3643
refl 350
law 3645
subst 3644 350 352 599 3646
mp 3640 3641 3647
intro 3648
mp 2674 3639 3649
intro 3650
mp 3638 599 3651
intro 3652
gen 3653
mp 355 599 3654
intro 3655
dne 3656
mp 2677 599 3657
intro 3658
gen 3659
mp 358 599 3660
intro 3661
dne 3662
intro 3663
gen 3664
gen 3665
gen 3666
mp 372 3630 3667
intro 3668
+ 126 2555
= 3143 3670
imp 3671 83
all 3672
imp 3673 83
imp 3674 83
all 3675
imp 3676 83
+ 463 2691
+ 322 2693
= 3678 3679
imp 3680 83
all 3681
imp 3682 83
imp 3683 83
all 3684
imp 3685 83
= 3496 3670
imp 3687 83
all 3688
imp 3689 83
spec 3684 5 599
spec 3688 1 599
= 3495 3499
+ 1 3496
+ 1 2679
= 3694 3695
= 3496 2679
imp 3696 3697
* 459 111
+ 463 3699
+ 1 3700
= 3701 13
= 3700 5
imp 3702 3703
all 3704
spec 46 335 599
spec 3705 336 3706
spec 3698 17 3707
= 1 3500
subst 3709 3499 3502 3551 3549
subst 3505 3502 3499 3710 3539
subst 3494 327 3499 3711 599
= 1 3487
subst 3713 324 3559 3605 3603
subst 3498 3559 324 3714 3582
subst 3498 324 3499 3712 3715
mp 3693 3708 3716
mp 337 3692 3717
intro 3718
mp 3690 3691 3719
intro 3720
mp 3686 599 3721
intro 3722
gen 3723
mp 330 599 3724
intro 3725
dne 3726
mp 3677 599 3727
intro 3728
gen 3729
mp 333 599 3730
intro 3731
dne 3732
intro 3733
gen 3734
gen 3735
gen 3736
gen 3737
mp 348 3669 3738
intro 3739
= 351 111
imp 3741 83
all 3742
imp 3743 83
+ 111 145
= 351 3745
imp 3746 83
all 3747
imp 3748 83
= 351 145
imp 3750 83
all 3751
imp 3752 83
= 326 730
imp 3754 83
all 3755
imp 3756 83
= 326 126
imp 3758 83
all 3759
imp 3760 83
imp 3757 3761
imp 3126 3762
= 2555 18
imp 3764 83
all 3765
imp 3766 83
= 2555 17
imp 3768 83
all 3769
imp 3770 83
imp 3767 3771
imp 3168 3772
all 3773
spec 307 111 599
spec 3774 17 3775
spec 3763 147 3776
= 147 147
spec 3751 5 599
refl 147
law 3780
mp 3778 3779 3781
intro 3782
mp 3753 3777 3783
= 286 309
spec 3747 1 599
= 349 1
= 1 3745
refl 309
law 3789
subst 3788 309 310 599 3790
+ 0 349
= 1 3792
= 3792 1
+ 0 815
spec 3 815 599
= 3792 2
refl 310
law 3798
subst 3797 286 815 2747 3799
subst 3794 3795 815 3796 3800
subst 3793 310 815 3801 3799
subst 3787 815 310 3802 2747
subst 3787 310 309 3791 3803
mp 3785 3786 3804
intro 3805
mp 3749 3784 3806
mp 3744 599 3807
intro 3808
gen 3809
mp 313 599 3810
intro 3811
dne 3812
mp 290 599 3813
intro 3814
gen 3815
mp 316 599 3816
intro 3817
dne 3818
intro 3819
gen 3820
gen 3821
mp 320 3740 3822
intro 3823
= 286 767
imp 3825 83
all 3826
imp 3827 83
= 351 17
imp 3829 83
all 3830
imp 3831 83
= 351 18
imp 3833 83
all 3834
imp 3835 83
imp 3836 3122
imp 3832 3837
= 326 17
imp 3839 83
all 3840
imp 3841 83
= 326 18
imp 3843 83
all 3844
imp 3845 83
imp 3846 3126
imp 3842 3847
all 3848
spec 302 17 599
spec 3849 1 3850
spec 3838 5 3851
mp 298 3852 599
subst 3122 8 13 1190 599
mp 3828 3853 3854
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
mp 308 3824 3860
intro 3861
= 351 381
imp 3863 83
all 3864
= 326 111
imp 3866 83
all 3867
imp 3868 83
+ 2623 1
= 3870 126
imp 3871 83
all 3872
imp 3873 83
= 17 0
= 1 111
refl 17
law 3877
subst 3876 17 0 599 3878
spec 86 126 599
subst 3168 0 17 3879 3880
intro 3881
= 112 0
imp 3883 83
all 3884
imp 3885 83
spec 284 17 599
+ 0 126
= 3024 3888
imp 3889 83
all 3890
imp 3891 83
+ 0 5
= 786 3893
imp 3894 83
all 3895
imp 3896 83
= 127 0
imp 3898 83
all 3899
imp 3900 83
imp 3897 3901
= 744 18
imp 3903 83
all 3904
imp 3905 83
= 722 17
imp 3907 83
all 3908
imp 3909 83
imp 3906 3910
all 3911
spec 165 17 599
spec 3912 0 3913
spec 3902 111 3914
= 3870 3888
imp 3916 83
all 3917
imp 3918 83
= 3024 2623
imp 3920 83
all 3921
imp 3922 83
+ 322 126
= 3038 3924
imp 3925 83
all 3926
imp 3927 83
+ 3924 1
= 3929 5
imp 3930 83
all 3931
imp 3932 83
imp 3933 3050
imp 3928 3934
+ 0 111
spec 3065 381 3066
spec 3935 3936 3937
= 325 381
= 3023 1
imp 3940 3050
spec 109 325 599
spec 3941 381 3942
= 1 2623
refl 381
law 3945
subst 3944 381 325 2626 3946
mp 3939 3943 3947
mp 3923 3938 3948
= 127 3888
imp 3950 83
all 3951
imp 3952 83
= 3929 322
imp 3954 83
all 3955
imp 3956 83
imp 3080 3933
imp 3957 3958
+ 463 322
+ 3960 1
= 3961 17
imp 3962 83
all 3963
imp 3964 83
= 3961 5
imp 3966 83
all 3967
imp 3968 83
imp 107 3969
imp 3965 3970
all 3971
spec 124 381 599
spec 3972 111 3973
spec 3959 3936 3974
mp 3874 3975 599
= 111 3936
imp 897 3080
spec 109 111 599
spec 3978 3936 3979
= 1 3888
spec 3 111 599
refl 3936
law 3983
subst 3981 3936 111 3982 3984
mp 3977 3980 3985
mp 3953 3976 3986
mp 3919 3949 3987
mp 3892 3915 3988
mp 3886 3887 3989
mp 3875 3882 3990
intro 3991
+ 323 1
= 3993 126
imp 3994 83
all 3995
imp 3996 83
= 3870 323
imp 3998 83
all 3999
imp 4000 83
= 3929 3486
imp 4002 83
all 4003
imp 4004 83
+ 3486 1
= 4006 5
imp 4007 83
all 4008
imp 4009 83
imp 4010 3933
imp 4005 4011
spec 3972 351 3973
spec 4012 111 4013
= 381 351
= 2623 1
imp 4016 3933
spec 109 381 599
spec 4017 351 4018
= 1 323
refl 351
law 4021
subst 4020 351 381 599 4022
mp 4015 4019 4023
mp 4001 4014 4024
+ 3642 1
= 4026 126
imp 4027 83
all 4028
imp 4029 83
= 3993 3642
imp 4031 83
all 4032
imp 4033 83
* 463 111
= 4006 4035
imp 4036 83
all 4037
imp 4038 83
+ 4035 1
= 4040 5
imp 4041 83
all 4042
imp 4043 83
imp 4044 4010
imp 4039 4045
+ 3699 1
= 4047 17
imp 4048 83
all 4049
imp 4050 83
= 4047 5
imp 4052 83
all 4053
imp 4054 83
imp 107 4055
imp 4051 4056
all 4057
spec 124 351 599
spec 4058 349 4059
spec 4046 111 4060
= 1008 463
imp 4062 83
all 4063
imp 4064 83
= 4006 2678
imp 4066 83
all 4067
imp 4068 83
imp 107 4069
imp 4065 4070
= 1012 459
imp 4072 83
all 4073
imp 4074 83
* 459 17
+ 4076 1
= 4077 2691
imp 4078 83
all 4079
imp 4080 83
imp 107 4081
imp 4075 4082
all 4083
+ 462 1
= 4085 111
imp 4086 83
all 4087
imp 4088 83
* 462 17
+ 4090 1
= 4091 147
imp 4092 83
all 4093
imp 4094 83
imp 107 4095
imp 4089 4096
all 4097
all 4098
spec 156 126 599
spec 4099 126 4100
spec 4084 1 4101
spec 4071 5 4102
spec 91 126 599
mp 3090 4103 4104
mp 203 4105 2985
mp 4034 4061 4106
= 349 111
= 3642 1
imp 4109 4044
spec 109 349 599
spec 4110 111 4111
mp 4108 4112 599
mp 4030 4107 4113
mp 3997 4025 4114
mp 3874 3992 4115
mp 3869 599 4116
intro 4117
= 2555 126
imp 4119 83
all 4120
imp 4121 83
spec 4120 1 599
= 2670 2623
+ 1 2678
= 4125 733
= 2678 126
imp 4126 4127
+ 1 4076
= 4129 13
= 4076 5
imp 4130 4131
all 4132
spec 46 326 599
spec 4133 111 4134
spec 4128 126 4135
= 3143 1
+ 3642 326
+ 4035 2678
= 4139 1
* 322 25
* 463 134
= 4142 1
= 4142 2555
refl 4141
law 4145
subst 4144 25 5 599 4146
subst 4143 323 2623 599 4147
= 1 4142
* 463 112
+ 4035 2555
= 4150 4151
* 459 8
+ 2691 2693
= 4153 4154
all 4155
spec 74 322 599
spec 4156 17 4157
spec 4152 1 4158
subst 4149 4141 4138 4159 4146
subst 4140 4141 2623 4148 4160
= 3143 4125
= 1 4035
refl 3642
law 4164
subst 4163 3642 126 599 4165
refl 2670
law 4167
subst 4162 126 3642 4166 4168
subst 4137 4138 2623 4161 4169
mp 4124 4136 4170
mp 3866 4123 4171
intro 4172
mp 4122 599 4173
intro 4174
gen 4175
mp 106 599 4176
intro 4177
dne 4178
mp 3869 599 4179
intro 4180
mp 199 4118 4181
intro 4182
dne 4183
mp 3869 599 4184
intro 4185
gen 4186
mp 3865 599 4187
intro 4188
dne 4189
mp 3832 599 4190
intro 4191
gen 4192
mp 289 599 4193
intro 4194
dne 4195
intro 4196
intro 4197
gen 4198
gen 4199
gen 4200
mp 303 3862 4201
intro 4202
spec 213 1 599
spec 212 0 4204
mp 283 4205 599
spec 96 1 599
mp 96 4206 4207
intro 4208
gen 4209
mp 285 4203 4210
intro 4211
+ 147 1
= 4213 17
imp 4214 83
all 4215
imp 4216 83
= 112 147
imp 4218 83
all 4219
imp 4220 83
= 127 145
imp 4222 83
all 4223
imp 4224 83
= 146 5
imp 4226 83
all 4227
imp 4228 83
imp 4229 2826
imp 4225 4230
imp 107 3080
imp 3910 4232
all 4233
spec 124 17 599
spec 4234 70 4235
spec 4231 5 4236
= 127 349
imp 4238 83
all 4239
imp 4240 83
imp 264 4241
spec 270 17 599
spec 4242 1 4243
imp 2301 264
imp 96 4245
spec 209 0 599
spec 4246 1 4247
mp 96 4248 4207
refl 0
law 4250
subst 190 0 1 599 4251
mp 190 599 4252
intro 4253
mp 2301 4249 4254
mp 264 4244 4255
mp 4221 4237 4256
imp 3422 4229
spec 109 70 599
spec 4258 5 4259
mp 272 4260 599
mp 4217 4257 4261
intro 4262
= 5 0
= 147 286
subst 4265 1 0 599 3440
subst 3422 3416 0 3445 4266
subst 481 70 0 4267 3441
mp 4264 599 4268
intro 4269
mp 191 4263 4270
mp 116 599 4271
intro 4272
gen 4273
mp 274 599 4274
intro 4275
dne 4276
intro 4277
intro 4278
gen 4279
gen 4280
mp 279 4212 4281
intro 4282
* 17 51
+ 4284 1
= 4285 69
imp 4286 83
all 4287
imp 4288 83
= 25 4284
imp 4290 83
all 4291
imp 4292 83
* 111 51
= 112 4294
imp 4295 83
all 4296
imp 4297 83
+ 4294 1
= 4299 5
imp 4300 83
all 4301
imp 4302 83
imp 4303 120
imp 4298 4304
* 5 51
spec 3016 4306 3017
spec 4305 59 4307
= 5 4306
spec 2987 4306 2988
= 1 4284
spec 53 5 599
refl 4306
law 4313
subst 4311 4306 5 4312 4314
mp 4309 4310 4315
mp 4293 4308 4316
= 25 17
imp 4318 83
all 4319
imp 4320 83
= 4299 147
imp 4322 83
all 4323
imp 4324 83
imp 264 4325
imp 3072 4326
= 146 349
imp 4328 83
all 4329
imp 4330 83
imp 107 4331
imp 3076 4332
all 4333
= 4026 147
imp 4335 83
all 4336
imp 4337 83
imp 107 4338
imp 1717 4339
all 4340
all 4341
spec 156 5 599
spec 4342 5 4343
spec 4334 51 4344
spec 4327 1 4345
spec 91 5 599
mp 4321 4346 4347
mp 264 4348 599
mp 4289 4317 4349
intro 4350
gen 4351
gen 4352
mp 271 4283 4353
intro 4354
+ 237 1
= 4356 5
imp 4357 83
all 4358
imp 4359 83
= 8 237
imp 4361 83
all 4362
imp 4363 83
spec 212 237 4204
spec 216 1 599
spec 215 237 4366
mp 242 4367 599
mp 4364 4365 4368
= 236 1
imp 4370 83
+ 236 1
= 4372 5
imp 4373 83
all 4374
imp 4375 83
imp 4371 4360
imp 4376 4377
spec 209 236 599
spec 4378 1 4379
= 235 1
imp 4381 83
+ 235 1
= 4383 5
imp 4384 83
all 4385
imp 4386 83
imp 4382 4376
imp 4387 4388
spec 209 235 599
spec 4389 1 4390
imp 1316 83
+ 220 1
= 4393 5
imp 4394 83
all 4395
imp 4396 83
imp 4392 4387
imp 4397 4398
spec 209 220 599
spec 4399 1 4400
imp 1358 83
+ 219 1
= 4403 5
imp 4404 83
all 4405
imp 4406 83
imp 4402 4397
imp 4407 4408
spec 209 219 599
spec 4409 1 4410
= 218 1
imp 4412 83
+ 218 1
= 4414 5
imp 4415 83
all 4416
imp 4417 83
imp 4413 4407
imp 4418 4419
spec 209 218 599
spec 4420 1 4421
= 51 1
imp 4423 83
imp 4424 4418
imp 264 4425
spec 209 51 599
spec 4426 1 4427
mp 264 4428 4255
refl 51
law 4430
subst 225 51 1 599 4431
mp 225 599 4432
intro 4433
mp 4424 4429 4434
mp 4418 4422 4435
refl 218
law 4437
subst 227 218 1 599 4438
mp 227 599 4439
intro 4440
mp 4413 4436 4441
mp 4407 4411 4442
subst 229 219 1 599 1378
mp 229 599 4444
intro 4445
mp 4402 4443 4446
mp 4397 4401 4447
subst 244 220 1 599 1383
mp 244 599 4449
intro 4450
mp 4392 4448 4451
mp 4387 4391 4452
refl 235
law 4454
subst 246 235 1 599 4455
mp 246 599 4456
intro 4457
mp 4382 4453 4458
mp 4376 4380 4459
refl 236
law 4461
subst 248 236 1 599 4462
mp 248 599 4463
intro 4464
mp 4371 4460 4465
mp 4360 4369 4466
intro 4467
intro 4468
intro 4469
intro 4470
intro 4471
intro 4472
intro 4473
intro 4474
gen 4475
mp 259 4355 4476
intro 4477
= 8 219
imp 4479 83
all 4480
imp 4481 83
spec 212 219 4204
spec 215 219 4366
mp 224 4484 599
mp 4482 4483 4485
mp 4407 4486 4442
intro 4487
intro 4488
intro 4489
intro 4490
gen 4491
mp 234 4478 4492
intro 4493
+ 17 51
+ 4495 1
+ 5 51
= 4496 4497
imp 4498 83
all 4499
imp 4500 83
= 786 18
imp 4502 83
all 4503
imp 4504 83
imp 4505 3013
all 4506
spec 165 5 599
spec 4507 1 4508
spec 163 51 4509
= 168 4497
imp 4511 83
all 4512
imp 4513 83
= 4496 167
imp 4515 83
all 4516
imp 4517 83
+ 111 51
+ 4519 1
= 4520 439
imp 4521 83
all 4522
imp 4523 83
= 4520 5
imp 4525 83
all 4526
imp 4527 83
imp 1897 4528
imp 4524 4529
+ 1 51
+ 126 51
+ 4532 1
= 4533 17
imp 4534 83
all 4535
imp 4536 83
= 4533 5
imp 4538 83
all 4539
imp 4540 83
imp 107 4541
imp 4537 4542
all 4543
spec 124 4497 599
spec 4544 6 4545
spec 4530 4531 4546
= 4497 6
= 4495 1
imp 4549 4528
spec 109 4497 599
spec 4550 6 4551
= 1 167
= 167 1
spec 1188 51 1189
= 1 4495
s 3334
s 2730
= 4558 192
refl 4557
law 4560
subst 4559 3334 5 3337 4561
addS 5 0
law 4563
subst 4549 4557 6 4562 4564
refl 4497
law 4566
subst 4556 4497 6 4565 4567
subst 4554 4497 677 4555 4568
refl 6
law 4570
subst 4553 6 677 4569 4571
subst 4549 677 6 4572 4555
mp 4548 4552 4573
mp 4518 4547 4574
= 7 4497
imp 4576 83
all 4577
imp 4578 83
imp 185 1897
imp 1734 4580
spec 2835 192 2836
spec 4581 4531 4582
mp 172 4583 599
= 192 4531
= 6 1
imp 4586 185
spec 109 192 599
spec 4587 4531 4588
= 1 4497
spec 15 1 599
spec 14 51 4591
refl 4531
law 4593
subst 4590 4531 260 4592 4594
= 4497 1
+ 1 0
s 4597
= 4557 192
add0 1
law 4600
refl 4598
law 4602
subst 4599 4597 1 4601 4603
addS 1 0
law 4605
subst 4596 4598 192 4604 4606
subst 4590 4531 192 4607 4594
subst 4586 4531 260 4592 4608
subst 4586 260 4531 4595 4609
mp 4585 4589 4610
mp 4579 4584 4611
mp 4514 4575 4612
mp 4501 4510 4613
intro 4614
gen 4615
gen 4616
mp 217 4494 4617
intro 4618
spec 2835 1 2836
spec 2902 5 4620
imp 550 1897
imp 120 4622
spec 209 5 599
spec 4623 1 4624
mp 107 4625 599
mp 186 4626 599
mp 185 4621 4627
mp 203 4628 599
mp 2926 2927 4629
intro 4630
dne 4631
intro 4632
intro 4633
gen 4634
gen 4635
mp 214 4619 4636
intro 4637
mp 191 2299 599
= 509 111
imp 4640 83
all 4641
imp 4642 83
spec 4641 1 599
+ 508 5
= 4645 1
= 1 132
refl 134
law 4648
subst 4647 134 17 599 4649
subst 3876 17 134 4650 3878
= 4645 127
= 1 17
refl 5
law 4654
subst 4653 5 192 599 4655
+ 51 716
+ 111 192
+ 126 6
= 1 4659
= 4659 1
+ 111 260
+ 126 677
= 4663 1
+ 51 112
+ 51 730
= 4666 260
refl 4665
law 4668
subst 4667 112 716 736 4669
+ 126 260
+ 51 127
= 4671 4672
spec 725 51 726
spec 4673 1 4674
subst 4664 4665 4657 4670 4675
= 4659 127
refl 4658
law 4678
subst 4677 192 260 4609 4679
subst 4661 4662 4657 4676 4680
subst 4660 4658 4657 4681 4679
+ 51 111
+ 4683 1
+ 51 126
+ 4685 5
= 4686 1
+ 4685 1
= 4688 4672
spec 1328 111 1329
spec 4689 1 4690
subst 4687 4665 4657 4670 4691
= 4645 13
= 508 1
spec 734 51 735
= 1 4532
= 4532 1
s 3212
s 3369
= 4699 192
add0 111
law 4701
refl 4698
law 4703
subst 4700 3212 111 4702 4704
addS 111 0
law 4706
subst 4697 4698 439 4705 4707
refl 4519
law 4709
subst 4696 4519 439 4708 4710
subst 4694 4519 4683 4695 4711
refl 440
law 4713
subst 4693 439 4683 4712 4714
subst 4646 4684 4657 4692 4715
subst 4646 4657 4658 4682 4716
subst 4652 192 5 4656 4717
subst 4646 134 17 4651 4718
mp 2897 4644 4719
intro 4720
mp 4643 599 4721
intro 4722
gen 4723
mp 195 4639 4724
intro 4725
dne 4726
mp 2900 599 4727
intro 4728
= 111 112
subst 4730 0 1 2309 3220
subst 876 25 5 599 4731
mp 37 599 4732
intro 4733
dne 4734
mp 2900 599 4735
intro 4736
mp 191 4729 4737
intro 4738
dne 4739
mp 2900 599 4740
intro 4741
gen 4742
mp 106 599 4743
intro 4744
dne 4745
intro 4746
intro 4747
gen 4748
gen 4749
mp 210 4638 4750
intro 4751
imp 185 83
= 8 167
imp 4754 83
all 4755
imp 4756 83
imp 4753 4757
all 4758
imp 205 4759
all 4760
imp 96 83
imp 4762 283
all 4763
ind 205
mp 96 599 4207
intro 4766
dne 4767
intro 4768
gen 4769
mp 4764 4765 4770
= 25 439
imp 4772 83
all 4773
imp 4774 83
= 8 508
imp 4776 83
all 4777
imp 4778 83
spec 174 1 599
spec 173 17 4780
imp 2826 83
imp 4782 1743
spec 4783 1 599
imp 2826 1697
spec 174 17 599
spec 4785 1 4786
mp 120 4787 599
subst 1655 192 5 4656 4788
mp 2900 599 4789
intro 4790
mp 2962 4784 4791
mp 2780 4781 4792
subst 4779 192 5 4656 4793
mp 4775 599 4794
intro 4795
gen 4796
mp 195 4639 4797
intro 4798
dne 4799
mp 4757 599 4800
intro 4801
= 8 439
imp 4803 83
all 4804
imp 4805 83
spec 96 6 599
subst 4806 0 1 2309 4807
mp 4757 599 4808
intro 4809
mp 191 4802 4810
intro 4811
dne 4812
intro 4813
gen 4814
intro 4815
gen 4816
mp 4761 4771 4817
mp 206 4752 4818
intro 4819
= 192 0
imp 4821 83
= 6 192
imp 4823 83
all 4824
imp 4825 83
imp 4822 4826
imp 197 4827
all 4828
= 0 0
imp 4830 83
= 0 192
imp 4832 83
all 4833
imp 4834 83
imp 4831 4835
ind 197
mp 4830 599 4251
intro 4838
dne 4839
intro 4840
mp 4836 4837 4841
= 192 192
spec 4824 1 599
refl 192
law 4845
mp 4843 4844 4846
intro 4847
intro 4848
intro 4849
gen 4850
mp 4829 4842 4851
mp 198 4820 4852
intro 4853
mp 185 4621 599
spec 109 1 599
spec 108 5 4856
subst 4653 5 1 599 4655
mp 2306 4857 4858
mp 203 4855 4859
mp 2926 2927 4860
intro 4861
intro 4862
gen 4863
gen 4864
mp 189 4854 4865
intro 4866
nz 1
law 4868
+ 5 192
= 4870 3334
+ 1 6
= 4872 4597
= 6 0
imp 4873 4874
+ 1 167
= 4876 13
= 167 5
imp 4877 4878
all 4879
spec 46 192 599
spec 4880 0 4881
spec 4875 5 4882
+ 17 6
= 4884 1
+ 167 5
= 4886 1
subst 4887 5 3334 3340 599
+ 51 13
= 1 4886
+ 51 17
+ 4891 5
= 4892 1
+ 51 18
= 4894 260
refl 1326
law 4896
subst 4895 8 13 1190 4897
+ 4891 1
+ 51 25
= 4899 4900
spec 1328 5 1329
spec 4901 1 4902
subst 4893 1326 4889 4898 4903
= 4886 13
refl 7
law 4906
subst 4905 6 677 4569 4907
subst 4887 1325 4889 4904 4908
subst 4890 7 4889 4909 4907
+ 5 260
+ 17 677
= 4912 1
+ 17 260
= 4914 4900
spec 1182 51 1183
spec 4915 1 4916
subst 4913 1326 4889 4898 4917
= 4884 25
refl 4870
law 4920
subst 4919 192 260 4609 4921
subst 4885 4911 4889 4918 4922
subst 4885 4889 7 4910 4923
subst 4885 7 3334 4888 4924
mp 4871 4883 4925
mp 4821 4869 4926
mp 83 599 4927
intro 4928
gen 4929
mp 178 599 4930
intro 4931
dne 4932
intro 4933
gen 4934
mp 181 4867 4935
intro 4936
spec 1732 1 599
+ 439 5
= 4939 192
subst 4653 5 25 3194 4655
= 4939 1
+ 51 42
s 25
s 134
= 1 4945
= 4945 1
+ 42 51
+ 415 51
= 4949 1
+ 1 4891
= 4911 1326
spec 34 1 599
spec 33 51 4953
spec 4952 17 4954
+ 1 4495
+ 5 4519
= 4957 8
spec 779 51 780
refl 4956
law 4960
subst 4958 4495 4891 4959 4961
= 2928 1180
spec 23 1 599
spec 22 17 4964
spec 4963 51 4965
subst 4950 4956 4951 4962 4966
subst 4950 4951 4943 4955 4967
s 42
= 1 4949
+ 42 0
s 4971
+ 415 0
s 4973
= 4974 192
add0 42
law 4976
refl 4972
law 4978
subst 4975 4971 42 4977 4979
addS 42 0
law 4981
subst 4950 4972 4969 4980 4982
refl 4948
law 4984
subst 4970 4948 4969 4983 4985
= 4945 192
refl 4944
law 4988
subst 4987 25 42 2841 4989
subst 4947 4969 4948 4986 4990
subst 4947 4948 4943 4968 4991
subst 4946 4944 4943 4992 4989
+ 4683 5
= 4994 1
+ 51 134
= 4996 260
refl 4900
law 4998
subst 4997 25 42 2841 4999
= 4684 4665
spec 1328 17 1329
spec 5001 1 5002
subst 4995 4900 4943 5000 5003
= 4939 13
= 439 1
= 1 4519
= 4519 1
= 4698 192
refl 4558
law 5010
subst 5009 2730 17 2732 5011
addS 17 0
law 5013
subst 5008 4558 167 5012 5014
refl 4495
law 5016
subst 5007 4495 167 5015 5017
subst 5006 4495 4891 4959 5018
refl 168
law 5020
subst 5005 167 4891 5019 5021
subst 4942 4899 4943 5004 5022
subst 4942 4943 4944 4993 5023
subst 4940 25 5 4941 5024
mp 169 4938 5025
intro 5026
mp 1734 599 5027
intro 5028
gen 5029
mp 106 599 5030
intro 5031
dne 5032
intro 5033
gen 5034
gen 5035
mp 175 4937 5036
intro 5037
spec 129 1 599
+ 112 5
= 5040 18
= 786 112
= 730 111
imp 5042 5043
= 3092 8
= 3091 5
imp 5045 5046
all 5047
spec 40 112 599
spec 5048 17 5049
spec 5044 5 5050
+ 730 17
= 5052 1
+ 1 415
+ 132 5
= 1 5055
= 5055 1
+ 321 5
= 5058 1
+ 5 716
spec 32 111 1184
+ 17 730
= 5062 25
refl 1180
law 5064
subst 5063 112 716 736 5065
+ 17 127
= 2937 5067
spec 1198 111 1199
spec 5068 1 5069
subst 5059 1180 5060 5066 5070
subst 5059 5060 5054 5061 5071
= 5055 13
spec 734 5 735
refl 158
law 5075
subst 5073 134 415 5074 5076
subst 5057 2928 5054 5072 5077
subst 5056 158 5054 5078 5076
+ 716 5
+ 2793 17
= 5081 1
+ 1 134
+ 5 132
= 5084 8
refl 5083
law 5086
subst 5085 134 415 5074 5087
+ 2793 1
= 5089 719
spec 22 111 4964
spec 5090 5 5091
subst 5082 5083 5054 5088 5092
= 5052 42
refl 5040
law 5095
subst 5094 112 716 736 5096
subst 5053 5080 5054 5093 5097
subst 5053 5054 158 5079 5098
subst 5053 158 18 599 5099
mp 5041 5051 5100
mp 113 5039 5101
intro 5102
mp 131 599 5103
intro 5104
gen 5105
mp 161 599 5106
intro 5107
dne 5108
intro 5109
gen 5110
gen 5111
gen 5112
mp 166 5038 5113
intro 5114
* 322 111
+ 5116 1
= 5117 145
imp 5118 83
all 5119
imp 5120 83
* 463 126
+ 5122 1
= 5123 5116
imp 5124 83
all 5125
imp 5126 83
* 5 111
+ 5128 351
+ 5116 5129
= 5130 145
spec 5125 5129 599
* 17 126
+ 5133 64
+ 5122 5134
= 5135 815
= 1 1120
refl 743
law 5138
subst 5137 743 126 599 5139
subst 1863 126 743 5140 1865
* 1120 5
+ 5133 5142
+ 5122 5143
* 1120 1
= 5144 5145
= 1 730
refl 112
law 5148
subst 5147 112 17 599 5149
subst 3876 17 112 5150 3878
= 5144 1
* 111 322
+ 5128 5153
+ 1926 5154
+ 64 5155
* 743 112
* 1120 730
= 1 5158
= 5158 1
* 1076 716
* 1080 2793
= 5162 1
+ 64 5128
+ 1926 5153
+ 5164 5165
* 5 17
+ 5167 5133
+ 3507 2347
+ 5168 5169
= 5170 1
+ 5128 5165
+ 64 5172
+ 5133 5169
+ 5167 5174
+ 5167 1
= 5175 5176
+ 5133 3512
+ 5133 1
+ 3507 5179
= 5178 5180
+ 5153 8
+ 5153 1
+ 5 5183
= 5182 5184
all 5185
spec 34 5128 599
spec 5186 1926 5187
spec 5181 5153 5188
refl 5173
law 5190
subst 5177 5172 5155 5189 5191
+ 5168 1
+ 5167 5179
= 5193 5194
* 17 111
+ 5196 5
+ 5197 1
+ 5196 8
= 5198 5199
all 5200
spec 23 64 599
spec 5201 5128 5202
spec 5195 5165 5203
subst 5171 5173 5156 5192 5204
* 5 716
* 322 716
+ 5206 5207
* 17 2793
* 463 2793
+ 5209 5210
= 5211 1
+ 5164 5207
+ 5168 5210
= 5214 5193
= 5210 1
+ 326 5116
+ 2678 5122
= 5218 1
+ 1926 5116
+ 3507 5122
= 5221 3512
spec 3533 111 3534
refl 5220
law 5224
subst 5222 5116 5153 5223 5225
+ 1 5122
= 5218 5227
refl 5217
law 5229
subst 5228 326 1926 3535 5230
subst 5219 5220 5165 5226 5231
* 463 8
+ 2678 2555
= 5233 5234
spec 4156 1 4157
spec 5235 111 5236
subst 5216 5217 5165 5232 5237
refl 5213
law 5239
subst 5215 5207 5165 5238 5240
+ 1 5210
= 5211 5242
= 5209 1
+ 59 5128
+ 69 5133
+ 1 5133
= 5246 5247
= 70 1225
spec 66 5 599
spec 5249 1 5250
refl 5245
law 5252
subst 5248 59 64 5251 5253
* 111 8
+ 147 286
= 5255 5256
all 5257
spec 74 5 599
spec 5258 1 5259
spec 72 111 5260
subst 5244 5245 5164 5254 5261
refl 5208
law 5263
subst 5243 5206 5164 5262 5264
subst 5212 5213 5166 5241 5265
* 1080 1
+ 70 2555
= 5267 5268
* 134 1
+ 286 59
= 5270 5271
all 5272
spec 80 5 599
spec 5273 322 5274
spec 5269 716 5275
subst 5163 5208 5166 5266 5276
subst 5163 5166 5156 5205 5277
* 1076 112
* 1080 730
= 5280 5267
refl 5279
law 5282
subst 5281 112 716 736 5283
* 1 730
= 5158 5285
refl 5157
law 5287
subst 5286 743 1076 1126 5288
subst 5160 5279 5161 5284 5289
subst 5160 5161 5156 5278 5290
subst 5159 5157 5156 5291 5288
+ 1926 5128
+ 64 5293
+ 5153 5294
+ 3507 5133
+ 5167 5296
+ 2347 5297
= 5298 1
+ 5153 5293
+ 64 5300
+ 2347 5296
+ 5167 5302
= 5303 5176
= 5302 1
+ 5153 5128
+ 1926 5306
+ 2347 5133
+ 3507 5308
= 5309 3512
+ 2347 1
+ 1 2347
= 5311 5312
spec 15 5153 599
spec 5313 5128 5314
refl 5307
law 5316
subst 5310 5306 5154 5315 5317
+ 2347 3512
+ 3507 5311
= 5319 5320
all 2498
spec 34 5153 599
spec 5322 1926 5323
spec 5321 5128 5324
subst 5305 5307 5155 5318 5325
refl 5301
law 5327
subst 5304 5300 5155 5326 5328
+ 2347 5176
+ 5167 5311
= 5330 5331
spec 5322 64 5323
spec 5332 5293 5333
subst 5299 5301 5156 5329 5334
* 743 1
+ 5128 5336
+ 5153 5337
+ 2347 5143
= 5339 5311
= 5143 1
+ 64 1926
+ 5128 5342
+ 5167 3507
+ 5133 5344
= 5345 1
+ 5128 1926
+ 64 5347
+ 5133 3507
+ 5167 5349
= 5350 5176
= 5179 5247
spec 15 5128 599
spec 5352 1926 5353
refl 5348
law 5355
subst 5351 5347 5293 5354 5356
+ 5133 5176
= 5358 5194
spec 5186 64 5187
spec 5359 1926 5360
subst 5346 5348 5294 5357 5361
= 5143 5179
= 5142 1
* 1076 1
* 1080 5
= 5366 1
+ 59 326
+ 69 2678
= 5369 1
+ 64 326
+ 5167 2678
= 5372 5176
refl 5371
law 5374
subst 5373 326 1926 3535 5375
= 5369 4125
refl 5368
law 5378
subst 5377 59 64 5251 5379
subst 5370 5371 5342 5376 5380
spec 5269 1 5275
subst 5367 5368 5342 5381 5382
= 5142 64
refl 5336
law 5385
subst 5384 743 1076 1126 5386
subst 5364 5365 5342 5383 5387
refl 5337
law 5389
subst 5363 5336 5342 5388 5390
subst 5341 5343 5294 5362 5391
refl 5338
law 5393
subst 5340 5337 5294 5392 5394
+ 1 5143
= 5144 5396
+ 5116 5337
refl 5398
law 5399
subst 5397 5116 5153 5223 5400
subst 5152 5338 5295 5395 5401
subst 5152 5295 5156 5335 5402
subst 5152 5156 5157 5292 5403
subst 5146 112 17 5151 5404
subst 5136 743 126 5141 5405
mp 5131 5132 5406
intro 5407
mp 5127 599 5408
intro 5409
gen 5410
mp 115 599 5411
intro 5412
dne 5413
mp 5121 599 5414
intro 5415
gen 5416
mp 130 599 5417
intro 5418
dne 5419
intro 5420
intro 5421
gen 5422
gen 5423
gen 5424
gen 5425
mp 157 5115 5426
intro 5427
+ 322 111
+ 5429 1
= 5430 132
imp 5431 83
all 5432
imp 5433 83
+ 463 126
+ 5435 1
= 5436 5429
imp 5437 83
all 5438
imp 5439 83
+ 5429 8
= 5441 132
spec 5438 8 599
+ 5435 18
= 5444 716
= 5444 3104
= 5444 1
+ 5 3466
+ 1 5448
+ 743 112
+ 1120 730
= 1 5451
= 5451 1
+ 1076 716
+ 1080 2793
= 5455 1
+ 1 3466
+ 5 5457
spec 32 3466 1184
+ 322 716
+ 5 5460
+ 463 2793
+ 17 5462
= 5463 25
= 5462 1
+ 1 5429
+ 5 5435
= 5467 8
spec 1124 111 1125
refl 5466
law 5470
subst 5468 5429 3466 5469 5471
spec 1029 111 1030
subst 5465 5466 5457 5472 5473
refl 5461
law 5475
subst 5464 5460 5457 5474 5476
+ 1080 1
= 5478 1009
spec 1198 322 1199
spec 5479 716 5480
subst 5456 5461 5458 5477 5481
subst 5456 5458 5449 5459 5482
+ 1076 112
+ 1080 730
= 5485 5478
refl 5484
law 5487
subst 5486 112 716 736 5488
+ 1 730
= 5451 5490
refl 5450
law 5492
subst 5491 743 1076 1126 5493
subst 5453 5484 5454 5489 5494
subst 5453 5454 5449 5483 5495
subst 5452 5450 5449 5496 5493
+ 3466 13
+ 3476 767
= 5499 1
+ 1 1076
+ 111 5501
+ 5 1080
+ 126 5503
= 5504 1
+ 111 1076
+ 1 5506
+ 126 1080
+ 5 5508
= 5509 8
+ 126 25
= 5511 5067
spec 725 5 726
spec 5512 322 5513
refl 5507
law 5515
subst 5510 5506 5448 5514 5516
spec 720 1076 727
subst 5505 5507 5449 5517 5518
+ 322 13
+ 111 5520
+ 463 767
+ 126 5522
= 5523 127
= 5522 1
+ 1 743
+ 5 1120
= 5527 8
refl 5526
law 5529
subst 5528 743 1076 1126 5530
spec 1029 5 1030
subst 5525 5526 5501 5531 5532
refl 5521
law 5534
subst 5524 5520 5501 5533 5535
+ 3476 1
+ 126 1008
= 5537 5538
spec 746 322 747
spec 5539 13 5540
subst 5500 5521 5502 5536 5541
subst 5500 5502 5449 5519 5542
+ 3466 8
+ 3476 18
= 5545 5537
refl 5544
law 5547
subst 5546 8 13 1190 5548
+ 1 18
= 5444 5550
refl 5441
law 5552
subst 5551 5429 3466 5469 5553
subst 5447 5544 5498 5549 5554
subst 5447 5498 5449 5543 5555
subst 5447 5449 5450 5497 5556
subst 5446 112 17 5151 5557
subst 5445 743 126 5141 5558
mp 5442 5443 5559
intro 5560
mp 5440 599 5561
intro 5562
gen 5563
mp 115 599 5564
intro 5565
dne 5566
mp 5434 599 5567
intro 5568
gen 5569
mp 130 599 5570
intro 5571
dne 5572
intro 5573
intro 5574
gen 5575
gen 5576
gen 5577
gen 5578
mp 144 5428 5579
intro 5580
= 718 17
spec 1715 8 599
+ 322 18
= 5584 1
= 5584 13
= 1 126
= 1 3091
refl 730
law 5589
subst 5588 730 111 599 5590
refl 111
law 5592
subst 5587 111 730 5591 5593
+ 1 2793
+ 3091 5
= 1 5596
= 5596 1
+ 2949 5
= 5599 1
+ 5 733
spec 32 126 1184
+ 17 743
= 5603 25
spec 3572 1 3573
refl 719
law 5606
subst 5604 127 733 5605 5607
+ 17 722
= 2950 5609
spec 1198 126 1199
spec 5610 1 5611
subst 5600 719 5601 5608 5612
subst 5600 5601 5595 5602 5613
= 5596 13
spec 3572 5 3573
refl 786
law 5617
subst 5615 730 2793 5616 5618
subst 5598 5089 5595 5614 5619
subst 5597 786 5595 5620 5618
+ 126 13
+ 322 767
= 5623 1
+ 5 3091
= 5625 8
refl 5490
law 5627
subst 5626 730 2793 5616 5628
all 1029
spec 34 126 599
spec 5630 1 5631
spec 724 5 5632
subst 5624 5490 5595 5629 5633
= 5584 722
refl 718
law 5636
subst 5635 8 13 1190 5637
subst 5585 5622 5595 5634 5638
subst 5585 5595 786 5621 5639
subst 5586 730 111 5594 5640
subst 5585 112 17 5151 5641
mp 5582 5583 5642
intro 5643
mp 1717 599 5644
intro 5645
gen 5646
mp 115 599 5647
intro 5648
dne 5649
mp 3013 599 5650
intro 5651
gen 5652
mp 115 599 5653
intro 5654
dne 5655
intro 5656
intro 5657
gen 5658
gen 5659
gen 5660
mp 125 5581 5661
intro 5662
= 3334 1
spec 105 0 599
= 2730 1
subst 5666 5 1 599 3337
mp 5664 5665 5667
intro 5668
intro 5669
gen 5670
gen 5671
mp 110 5663 5672
intro 5673
= 4531 192
spec 99 51 599
= 1 6
subst 5677 192 260 4609 4846
subst 4596 260 192 5678 4592
mp 5675 5676 5679
intro 5680
gen 5681
mp 102 5674 5682
intro 5683
spec 94 1 599
spec 3 1 599
mp 3 5685 5686
intro 5687
gen 5688
mp 97 5684 5689
intro 5690
= 4597 1
spec 89 0 599
mp 5692 5693 4601
intro 5694
gen 5695
mp 92 5691 5696
intro 5697
* 1 0
= 5699 0
spec 84 0 599
mul0 1
law 5702
mp 5700 5701 5703
intro 5704
gen 5705
mp 87 5698 5706
intro 5707
* 381 5
= 5709 1
* 1 18
* 5 381
= 5712 1
+ 1225 64
+ 5128 5167
= 5715 1
+ 70 64
+ 147 5167
= 5718 4213
spec 66 1 599
spec 65 5 5720
refl 5717
law 5722
subst 5719 64 59 5721 5723
+ 1 5167
= 5715 5725
spec 65 17 5720
refl 5714
law 5728
subst 5726 1225 70 5727 5729
subst 5716 5717 77 5724 5730
* 5 112
+ 5128 59
= 5732 5733
spec 74 1 599
spec 73 17 5735
spec 5734 5 5736
subst 5713 5714 77 5731 5737
* 381 1
* 1 381
= 5739 5740
spec 66 18 599
spec 5741 1 5742
subst 5710 5711 77 5738 5743
gen 5744
gen 5745
gen 5746
mp 81 5708 5747
intro 5748
* 17 4870
* 17 192
+ 69 5751
= 5750 5752
imp 72 5753
all 5754
* 5 4597
* 5 0
+ 59 5757
= 5756 5758
ind 72
* 17 3334
= 5761 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5765 5766
= 1 3416
mul0 5
law 5769
refl 5757
law 5771
subst 5768 5757 0 5770 5772
refl 5764
law 5774
subst 5767 0 5757 5773 5775
= 1 5765
add0 59
law 5778
subst 5777 5764 59 5779 5775
subst 5763 5764 5758 5776 5780
= 5761 70
refl 5756
law 5783
subst 5782 4597 1 4601 5784
subst 5762 59 5758 5781 5785
mp 5759 5760 5786
* 111 4884
= 5788 1
* 17 9
s 18
* 111 5791
= 5792 1
+ 68 17
* 111 18
+ 5795 111
= 5796 1
+ 71 17
* 111 17
+ 5799 147
+ 5800 111
= 5801 1
+ 70 17
+ 69 5803
+ 147 111
+ 5799 5805
+ 5799 1
= 5806 5807
* 111 6
= 1 5809
mulS 17 1
law 5811
refl 5751
law 5813
subst 5810 5751 5803 5812 5814
refl 5804
law 5816
subst 5808 5803 5751 5815 5817
+ 5800 1
+ 5799 4213
= 5819 5820
+ 534 5
+ 5822 1
+ 534 8
= 5823 5824
all 5825
spec 23 69 599
spec 5826 70 5827
spec 5821 17 5828
subst 5802 5804 5752 5818 5829
= 5796 716
refl 5794
law 5832
subst 5831 68 71 599 5833
subst 5797 5798 5752 5830 5834
mulS 17 8
law 5836
subst 5793 5794 5752 5835 5837
= 5788 286
addS 5 1
law 5840
refl 5750
law 5842
subst 5839 4870 9 5841 5843
subst 5789 5790 5752 5838 5844
intro 5845
gen 5846
mp 5755 5787 5847
gen 5848
gen 5849
mp 75 5749 5850
intro 5851
* 5 192
* 192 5
= 5853 5854
imp 65 5855
all 5856
= 5699 48
ind 65
= 5757 1
* 0 5
= 1 5861
spec 49 1 599
refl 48
law 5864
subst 5862 48 0 5863 5865
subst 5860 0 48 5866 5703
mp 5858 5859 5867
* 17 6
= 5869 1
+ 59 5
+ 69 17
= 5872 1
+ 64 5
* 6 17
= 1 5875
spec 62 1 599
spec 61 5 5877
refl 5854
law 5879
subst 5876 5854 5874 5878 5880
= 5872 42
refl 5871
law 5883
subst 5882 59 64 599 5884
subst 5873 5874 5854 5881 5885
mulS 5 1
law 5887
subst 5870 5871 5854 5886 5888
intro 5889
gen 5890
mp 5857 5868 5891
gen 5892
mp 67 5852 5893
intro 5894
* 6 192
+ 5853 192
= 5896 5897
imp 61 5898
all 5899
* 192 0
+ 5699 0
= 5901 5902
ind 61
* 6 0
= 5905 1
+ 5757 0
= 1 5907
add0 5699
law 5909
refl 5902
law 5911
subst 5908 5902 5699 5910 5912
= 1 5757
refl 5699
law 5915
subst 5914 5699 0 5703 5916
subst 2300 5699 5902 5913 5917
mul0 192
law 5919
subst 5906 0 5902 5918 5920
mp 5903 5904 5921
* 167 6
= 5923 1
+ 58 6
+ 1751 167
= 5926 1
+ 60 6
+ 69 5
+ 5929 167
= 5930 1
+ 60 5
s 5932
+ 5929 17
s 5934
= 5935 1
+ 5871 1
s 5937
+ 5872 5
s 5939
= 5940 1
+ 5871 192
+ 5872 6
= 5943 4872
= 1 5869
refl 5853
law 5946
subst 5945 5853 5871 5888 5947
refl 5942
law 5949
subst 5944 5871 5853 5948 5950
= 1 5943
addS 5871 1
law 5953
subst 5952 5942 5938 5954 5950
subst 5941 5942 5897 5951 5955
= 5935 192
+ 5929 1
+ 5766 5
= 5958 5959
+ 5799 5
+ 5961 1
+ 5807 5
= 5962 5963
all 5964
spec 29 59 599
spec 5965 1 5966
spec 5960 5 5967
refl 5933
law 5969
subst 5957 5932 5937 5968 5970
subst 5936 5938 5897 5956 5971
addS 60 5
law 5973
subst 5931 5933 5897 5972 5974
= 5926 4876
refl 5925
law 5977
subst 5976 58 60 599 5978
subst 5927 5928 5897 5975 5979
mulS 6 1
law 5981
subst 5924 5925 5897 5980 5982
intro 5983
gen 5984
mp 5900 5922 5985
gen 5986
mp 63 5895 5987
intro 5988
* 51 192
= 5990 192
imp 56 5991
all 5992
* 51 0
= 5994 0
ind 56
mul0 51
law 5997
mp 5995 5996 5998
* 51 6
= 6000 1
+ 55 51
+ 1208 51
= 6003 1
+ 55 0
s 6005
+ 1208 0
s 6007
= 6008 1
s 55
s 1208
= 6011 192
refl 6010
law 6013
subst 6012 55 1 599 6014
= 6008 192
add0 55
law 6017
refl 6006
law 6019
subst 6016 6005 55 6018 6020
subst 6009 6010 192 6015 6021
addS 55 0
law 6023
subst 6004 6006 192 6022 6024
mulS 51 1
law 6026
subst 6001 6002 192 6025 6027
intro 6028
gen 6029
mp 5993 5999 6030
mp 57 5989 6031
intro 6032
= 4306 1
+ 5699 1
+ 5757 5
= 6036 1
= 6036 13
refl 6035
law 6039
subst 6038 5699 0 5703 6040
subst 6037 2 1 5686 6041
mulS 1 0
law 6043
subst 6034 6035 1 6042 6044
gen 6045
mp 54 6033 6046
intro 6047
* 0 192
= 6049 0
imp 49 6050
all 6051
* 0 0
= 6053 0
ind 49
mul0 0
law 6056
mp 6054 6055 6057
* 0 6
= 6059 1
+ 48 0
+ 5861 0
= 6062 1
add0 48
law 6064
subst 6063 48 0 599 6065
mulS 0 1
law 6067
subst 6060 6061 0 6066 6068
intro 6069
gen 6070
mp 6052 6058 6071
mp 50 6048 6072
intro 6073
= 112 25
= 111 17
imp 6075 6076
= 127 8
= 126 5
imp 6078 6079
all 6080
spec 40 17 599
spec 6081 5 6082
spec 6077 1 6083
= 415 1
spec 14 5 4591
subst 6085 13 8 6086 599
subst 3201 42 8 6087 2841
mp 36 6084 6088
intro 6089
gen 6090
gen 6091
gen 6092
mp 47 6074 6093
intro 6094
+ 17 192
= 6096 4870
imp 6097 37
imp 38 6098
all 6099
= 3334 4597
imp 6101 103
ind 38
subst 5666 4597 1 4601 599
subst 481 3334 1 6104 3340
intro 6105
mp 6102 6103 6106
= 4944 9
inj 25 8
law 6109
+ 111 6
= 6111 1
subst 6112 4870 9 5841 599
= 1 6111
addS 17 1
law 6115
refl 6096
law 6117
subst 6114 6096 4944 6116 6118
subst 4947 6096 9 6113 6119
mp 6108 6110 6120
mp 36 599 6121
intro 6122
intro 6123
gen 6124
mp 6100 6107 6125
gen 6126
gen 6127
mp 41 6095 6128
intro 6129
+ 111 18
= 6131 1
+ 381 5
= 6133 1
+ 767 1
= 398 770
spec 1198 17 1199
spec 6136 1 6137
= 6133 13
refl 19
law 6140
subst 6139 18 767 781 6141
subst 6134 6135 31 6138 6142
= 1 6133
+ 381 1
= 6145 769
spec 788 5 789
spec 6146 1 6147
subst 6144 19 20 6148 6141
subst 6132 19 31 6143 6149
gen 6150
gen 6151
gen 6152
mp 35 6130 6153
intro 6154
+ 17 13
+ 134 17
= 1 6157
spec 788 1 789
spec 1197 5 6159
refl 26
law 6161
subst 6158 26 6156 6160 6162
= 6131 112
refl 20
law 6165
subst 6164 8 13 1190 6166
subst 6132 6156 26 6163 6167
subst 6134 20 26 6168 6148
gen 6169
gen 6170
gen 6171
mp 30 6155 6172
intro 6173
+ 18 192
+ 17 4870
= 6175 6176
imp 21 6177
all 6178
+ 8 0
+ 5 4597
= 6180 6181
ind 21
+ 18 0
= 6184 1
= 18 25
= 1 3334
refl 4597
law 6188
subst 6187 4597 1 4601 6189
subst 6186 1 4597 6190 3342
add0 8
law 6192
subst 6185 8 6181 6191 6193
mp 6182 6183 6194
+ 381 6
= 6196 1
s 19
s 6133
= 6199 1
s 20
s 6131
= 6202 1
+ 17 9
+ 111 5791
= 6205 112
= 1 4884
subst 6207 4870 9 5841 4921
refl 6204
law 6209
subst 6206 9 4870 6208 6210
= 1 6205
addS 17 8
law 6213
subst 6212 6204 6201 6214 6210
subst 6203 6204 6176 6211 6215
= 6199 192
refl 6198
law 6218
subst 6217 19 20 599 6219
subst 6200 6201 6176 6216 6220
addS 18 1
law 6222
subst 6197 6198 6176 6221 6223
intro 6224
gen 6225
mp 6179 6195 6226
gen 6227
gen 6228
mp 24 6174 6229
intro 6230
+ 192 5
= 4870 6232
imp 14 6233
all 6234
= 4597 2
ind 14
= 1 3893
refl 2
law 6239
subst 6238 2 1 5686 6240
subst 5664 1 2 6241 4601
mp 6236 6237 6242
= 5791 1
s 13
+ 6 17
= 1 6246
spec 11 1 599
spec 10 5 6248
refl 6232
law 6250
subst 6247 6232 6245 6249 6251
= 5791 192
refl 9
law 6254
subst 6253 8 13 599 6255
subst 6244 6245 6232 6252 6256
subst 4885 9 6232 6257 5841
intro 6258
gen 6259
mp 6235 6243 6260
gen 6261
mp 16 6231 6262
intro 6263
+ 6 192
s 4870
= 6265 6266
imp 10 6267
all 6268
+ 192 0
= 6270 4598
ind 10
+ 6 0
= 6273 1
subst 4823 1 4597 6190 4846
add0 192
law 6276
subst 6274 192 4598 6275 6277
mp 6271 6272 6278
+ 167 6
= 6280 1
s 7
s 4886
= 6283 1
s 9
s 5791
= 6286 192
refl 6285
law 6288
subst 6287 9 4870 6208 6289
= 6283 192
refl 6282
law 6292
subst 6291 7 9 599 6293
subst 6284 6285 6266 6290 6294
addS 6 1
law 6296
subst 6281 6282 6266 6295 6297
intro 6298
gen 6299
mp 6269 6279 6300
gen 6301
mp 12 6264 6302
intro 6303
+ 0 192
= 6305 192
imp 3 6306
all 6307
+ 0 0
= 6309 0
ind 3
add0 0
law 6312
mp 6310 6311 6313
+ 0 6
= 6315 1
s 2
s 3893
= 6318 192
refl 6317
law 6320
subst 6319 2 1 599 6321
addS 0 1
law 6323
subst 6316 6317 192 6322 6324
intro 6325
gen 6326
mp 6308 6314 6327
mp 4 6304 6328"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((((n0 * n3) + n2) = n1) → (n2 = n1)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((Nat.succ (Nat.succ 0)) * n4)) → ((n0 = ((n1 * n2) + n3)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n5) + n6)) → ((n3 = (((Nat.succ (Nat.succ 0)) * n7) + n8)) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n6 = n8)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + n2) = n0) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n0) → (((((Nat.succ (Nat.succ 0)) * n5) + n6) = n2) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n3 = (((Nat.succ (Nat.succ 0)) * n1) + n5)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + n2)) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = n3)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → (((n0 = 0) → False) → (((n0 = (Nat.succ 0)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((((n0 * n3) + n2) = n1) → (n2 = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n1 = ((Nat.succ (Nat.succ 0)) * n4)) → ((n0 = ((n1 * n2) + n3)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n5) + n6)) → ((n3 = (((Nat.succ (Nat.succ 0)) * n7) + n8)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) → (n6 = n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) + n2) = n0) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n0) → (((((Nat.succ (Nat.succ 0)) * n5) + n6) = n2) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ (Nat.succ 0)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) → (n3 = (((Nat.succ (Nat.succ 0)) * n1) + n5)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) → (n2 = n3)))))))))) :=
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
