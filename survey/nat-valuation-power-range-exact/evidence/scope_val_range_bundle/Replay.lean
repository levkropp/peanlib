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
+ 39 3
= 108 1
imp 109 9
all 110
imp 111 9
= 5 0
imp 112 113
= 13 0
imp 115 113
= 24 49
imp 117 9
all 118
imp 119 9
v n9
* 5 121
s 122
+ 123 3
= 124 55
imp 125 9
all 126
imp 127 9
+ 60 122
= 39 129
imp 130 9
all 131
imp 132 9
imp 133 9
imp 128 134
imp 135 9
imp 48 136
imp 120 137
all 138
all 139
v n5
s 141
* 142 5
s 143
= 74 144
imp 145 9
all 146
imp 147 9
* 3 144
+ 149 32
= 13 150
imp 151 9
all 152
imp 153 9
imp 154 9
imp 148 155
imp 156 9
imp 157 9
imp 140 158
imp 159 9
imp 160 9
imp 22 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 166 9
all 167
imp 168 9
* 3 5
= 170 32
imp 171 9
imp 169 172
imp 173 9
imp 174 9
all 175
imp 176 9
= 4 39
imp 178 9
all 179
imp 180 9
imp 115 9
* 39 3
= 183 5
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 181 189
imp 190 9
imp 177 191
imp 192 9
imp 193 9
imp 116 194
imp 195 9
imp 196 9
imp 114 197
imp 198 9
imp 199 9
all 200
imp 201 9
+ 1 3
= 203 5
imp 204 9
all 205
imp 206 9
* 32 3
= 208 13
imp 209 9
all 210
imp 211 9
imp 207 212
imp 202 213
all 214
all 215
all 216
+ 25 3
= 218 1
imp 219 9
all 220
imp 221 9
= 32 0
imp 222 223
= 39 0
imp 225 223
= 24 121
imp 227 9
all 228
imp 229 9
v n11
* 5 231
s 232
+ 233 3
= 234 55
imp 235 9
all 236
imp 237 9
+ 60 232
= 39 239
imp 240 9
all 241
imp 242 9
imp 243 9
imp 238 244
imp 245 9
imp 48 246
imp 230 247
all 248
all 249
s 49
* 251 5
s 252
= 74 253
imp 254 9
all 255
imp 256 9
* 3 253
+ 258 32
= 13 259
imp 260 9
all 261
imp 262 9
imp 263 9
imp 257 264
imp 265 9
imp 266 9
imp 250 267
imp 268 9
imp 269 9
imp 22 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
= 170 141
imp 279 9
imp 278 280
imp 281 9
imp 282 9
all 283
imp 284 9
= 4 25
imp 286 9
all 287
imp 288 9
imp 225 9
* 25 3
= 291 5
imp 292 9
all 293
imp 294 9
imp 295 9
imp 290 296
imp 289 297
imp 298 9
imp 285 299
imp 300 9
imp 301 9
imp 226 302
imp 303 9
imp 304 9
imp 224 305
imp 306 9
imp 307 9
all 308
imp 309 9
+ 13 3
= 311 32
imp 312 9
all 313
imp 314 9
imp 29 137
all 316
all 317
imp 318 91
imp 319 9
imp 320 9
imp 22 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 326 9
all 327
imp 328 9
* 5 3
= 330 39
imp 331 9
all 332
imp 333 9
imp 329 334
imp 315 335
imp 310 336
all 337
all 338
all 339
all 340
all 341
= 4 141
imp 343 9
all 344
imp 345 9
= 330 25
imp 347 9
all 348
imp 349 9
= 3 1
imp 351 9
= 3 141
imp 352 353
imp 350 354
all 355
imp 356 9
imp 346 357
imp 358 9
= 24 32
imp 360 9
all 361
imp 362 9
s 25
= 24 364
imp 365 9
all 366
imp 367 9
imp 368 137
all 369
all 370
s 75
* 372 5
s 373
= 74 374
imp 375 9
all 376
imp 377 9
* 3 374
+ 379 32
= 13 380
imp 381 9
all 382
imp 383 9
imp 384 9
imp 378 385
imp 386 9
imp 387 9
imp 371 388
imp 389 9
imp 390 9
imp 22 391
imp 392 9
imp 393 9
all 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 223 9
imp 352 9
imp 400 401
imp 402 9
imp 403 9
imp 334 404
imp 405 9
imp 399 406
imp 363 407
imp 310 408
imp 359 409
all 410
all 411
all 412
all 413
all 414
imp 415 9
imp 342 416
imp 417 9
imp 418 9
imp 217 419
imp 420 9
imp 421 9
imp 107 422
imp 423 9"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
= 70 5
imp 894 89
all 895
imp 896 89
= 311 5
imp 898 89
all 899
imp 900 89
imp 897 901
imp 315 902
all 903
all 904
all 905
* 5 569
s 907
+ 908 1
= 909 258
imp 910 89
all 911
imp 912 89
+ 263 907
= 127 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 913 919
imp 920 89
imp 251 921
imp 236 922
all 923
all 924
= 722 219
imp 926 89
all 927
imp 928 89
+ 224 112
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 929 935
imp 936 89
imp 937 89
imp 925 938
imp 939 89
imp 940 89
imp 232 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
= 1 51
imp 949 950
all 951
all 952
= 722 859
imp 954 89
all 955
imp 956 89
+ 864 112
= 17 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 957 963
imp 964 89
imp 965 89
imp 853 966
imp 967 89
imp 968 89
imp 232 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
= 169 576
imp 978 89
all 979
imp 980 89
* 5 747
s 982
+ 983 1
= 984 258
imp 985 89
all 986
imp 987 89
+ 263 982
= 127 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 988 994
imp 995 89
imp 251 996
imp 981 997
all 998
all 999
* 620 5
s 1001
= 722 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 112
= 17 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
imp 1015 89
imp 1000 1016
imp 1017 89
imp 1018 89
imp 232 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
* 1 112
= 5 1028
imp 1029 89
imp 1027 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 977 1035
all 1036
all 1037
all 1038
= 619 1002
imp 1040 89
all 1041
imp 1042 89
+ 1007 127
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1043 1049
imp 1050 89
imp 1051 89
imp 1000 1052
imp 1053 89
imp 1054 89
imp 232 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1027 104
imp 1063 1064
all 1065
all 1066
all 1067
all 1068
* 5 780
s 1070
+ 1071 1
= 1072 258
imp 1073 89
all 1074
imp 1075 89
+ 263 1070
= 127 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
imp 251 1084
imp 740 1085
all 1086
all 1087
imp 1088 834
imp 1089 89
imp 1090 89
imp 232 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
+ 747 569
= 169 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 1085
all 1105
all 1106
* 252 112
s 1108
+ 1109 1
+ 569 127
s 1111
* 1112 5
s 1113
= 1110 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 1108
= 17 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
imp 1127 89
imp 1107 1128
imp 1129 89
imp 1130 89
imp 232 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1099 1139
all 1140
all 1141
imp 845 1142
all 1143
all 1144
all 1145
= 169 747
imp 1147 89
all 1148
imp 1149 89
imp 1150 1085
all 1151
all 1152
* 846 5
s 1154
= 619 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 127
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1153 1169
imp 1170 89
imp 1171 89
imp 232 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 981 1085
all 1181
all 1182
imp 1183 1016
imp 1184 89
imp 1185 89
imp 232 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 897
imp 1180 1195
imp 132 1196
all 1197
all 1198
all 1199
all 1200
all 1201
+ 569 1
= 1203 51
imp 1204 89
all 1205
imp 1206 89
= 112 0
imp 1207 1208
= 127 0
imp 1210 1208
= 169 780
imp 1212 89
all 1213
imp 1214 89
v n11
* 5 1216
s 1217
+ 1218 1
= 1219 258
imp 1220 89
all 1221
imp 1222 89
+ 263 1217
= 127 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 251 1231
imp 1215 1232
all 1233
all 1234
s 576
* 1236 5
s 1237
= 722 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 112
= 17 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
imp 1251 89
imp 1235 1252
imp 1253 89
imp 1254 89
imp 232 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 64 252
imp 1264 89
imp 1263 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
= 217 569
imp 1271 89
all 1272
imp 1273 89
imp 1210 89
* 569 1
= 1276 5
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1275 1281
imp 1274 1282
imp 1283 89
imp 1270 1284
imp 1285 89
imp 1286 89
imp 1211 1287
imp 1288 89
imp 1289 89
imp 1209 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1099 554
imp 432 1296
imp 1295 1297
all 1298
all 1299
all 1300
all 1301
all 1302
= 169 51
imp 1304 89
all 1305
imp 1306 89
imp 1307 272
all 1308
all 1309
* 216 5
s 1311
= 722 1312
imp 1313 89
all 1314
imp 1315 89
* 1 1312
+ 1317 112
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1310 1326
imp 1327 89
imp 1328 89
imp 232 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
all 1337
= 128 51
imp 1339 89
all 1340
imp 1341 89
= 5 0
imp 1342 1343
= 17 0
imp 1345 1343
= 64 112
imp 1347 89
imp 1194 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
= 217 127
imp 1354 89
all 1355
imp 1356 89
imp 1345 89
* 127 1
= 1359 5
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1357 1365
imp 1366 89
imp 1353 1367
imp 1368 89
imp 1369 89
imp 1346 1370
imp 1371 89
imp 1372 89
imp 1344 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 302 315
imp 1378 1379
all 1380
all 1381
all 1382
= 113 51
imp 1384 89
all 1385
imp 1386 89
imp 1387 1343
= 0 0
imp 1389 1343
= 64 0
imp 1391 89
imp 1027 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 217 112
imp 1398 89
all 1399
imp 1400 89
imp 1389 89
imp 901 89
imp 1402 1403
imp 1401 1404
imp 1405 89
imp 1397 1406
imp 1407 89
imp 1408 89
imp 1390 1409
imp 1410 89
imp 1411 89
imp 1388 1412
imp 1413 89
imp 1414 1343
all 1415
all 1416
all 1417
imp 1414 89
all 1419
imp 1420 89
imp 1421 191
all 1422
all 1423
= 619 112
imp 1425 89
all 1426
imp 1427 89
s 146
+ 1429 1
= 1430 148
imp 1431 89
all 1432
imp 1433 89
imp 108 1434
imp 298 1435
imp 1428 1436
all 1437
all 1438
all 1439
all 1440
imp 845 302
all 1442
all 1443
imp 302 1444
all 1445
imp 192 108
imp 897 1447
all 1448
all 1449
= 289 252
imp 1451 89
all 1452
imp 1453 89
imp 1194 108
imp 1180 1455
imp 132 1456
imp 1454 1457
all 1458
all 1459
all 1460
all 1461
all 1462
= 217 252
imp 1464 89
all 1465
imp 1466 89
imp 1194 186
imp 1180 1468
imp 1428 1469
imp 1467 1470
all 1471
all 1472
all 1473
all 1474
all 1475
= 59 569
imp 1477 89
all 1478
imp 1479 89
imp 950 89
= 1 252
imp 1481 1482
imp 1480 1483
all 1484
imp 1485 89
imp 1467 1486
imp 1487 89
imp 850 1085
all 1489
all 1490
imp 1491 966
imp 1492 89
imp 1493 89
imp 232 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1208 89
imp 1481 89
imp 1503 1504
imp 1505 89
imp 1506 89
imp 554 1507
imp 1508 89
imp 1502 1509
imp 797 1510
imp 1295 1511
imp 1488 1512
all 1513
all 1514
all 1515
all 1516
all 1517
imp 1518 89
imp 1303 1519
imp 1520 89
imp 1521 89
imp 1383 1522
imp 1523 89
hyp
mp 893 1525 1525
mp 1383 1525 1525
mp 1303 1525 1525
mp 1518 1528 1525
intro 1529
mp 1521 1527 1530
intro 1531
mp 1524 1526 1532
intro 1533
intro 1534
+ 576 1
= 1536 51
imp 1537 89
all 1538
imp 1539 89
imp 1540 1210
= 252 0
imp 1542 1210
v n10
= 169 1544
imp 1545 89
all 1546
imp 1547 89
v n12
* 5 1549
s 1550
+ 1551 1
= 1552 258
imp 1553 89
all 1554
imp 1555 89
+ 263 1550
= 127 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 251 1564
imp 1548 1565
all 1566
all 1567
s 747
* 1569 5
s 1570
= 722 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 112
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1568 1585
imp 1586 89
imp 1587 89
imp 232 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
= 64 569
imp 1597 89
imp 1596 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 217 576
imp 1604 89
all 1605
imp 1606 89
imp 1542 89
* 576 1
= 1609 5
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1607 1615
imp 1616 89
imp 1603 1617
imp 1618 89
imp 1619 89
imp 1543 1620
imp 1621 89
imp 1622 89
imp 1541 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
= 722 127
imp 1629 89
all 1630
imp 1631 89
= 169 1236
imp 1633 89
all 1634
imp 1635 89
* 5 1544
s 1637
+ 1638 1
= 1639 258
imp 1640 89
all 1641
imp 1642 89
+ 263 1637
= 127 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
imp 251 1651
imp 1636 1652
all 1653
all 1654
s 620
* 1656 5
s 1657
= 722 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 112
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
imp 1671 89
imp 1655 1672
imp 1673 89
imp 1674 89
imp 232 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 425
imp 1632 1684
imp 1628 1685
+ 747 1
= 1687 51
imp 1688 89
all 1689
imp 1690 89
imp 1691 1542
= 569 0
imp 1693 1542
= 169 1216
imp 1695 89
all 1696
imp 1697 89
v n13
* 5 1699
s 1700
+ 1701 1
= 1702 258
imp 1703 89
all 1704
imp 1705 89
+ 263 1700
= 127 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
imp 251 1714
imp 1698 1715
all 1716
all 1717
s 780
* 1719 5
s 1720
= 722 1721
imp 1722 89
all 1723
imp 1724 89
* 1 1721
+ 1726 112
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1725 1732
imp 1733 89
imp 1734 89
imp 1718 1735
imp 1736 89
imp 1737 89
imp 232 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 64 576
imp 1747 89
imp 1746 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
= 217 747
imp 1754 89
all 1755
imp 1756 89
imp 1693 89
* 747 1
= 1759 5
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1757 1765
imp 1766 89
imp 1753 1767
imp 1768 89
imp 1769 89
imp 1694 1770
imp 1771 89
imp 1772 89
imp 1692 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
= 25 252
imp 1779 89
all 1780
imp 1781 89
imp 740 1232
all 1783
all 1784
imp 1785 834
imp 1786 89
imp 1787 89
imp 232 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 1480
imp 1782 1797
imp 1778 1798
all 1799
+ 780 1
= 1801 51
imp 1802 89
all 1803
imp 1804 89
imp 1805 1208
= 576 0
imp 1807 1208
v n14
* 5 1809
s 1810
+ 1811 1
= 1812 258
imp 1813 89
all 1814
imp 1815 89
+ 263 1810
= 127 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
imp 251 1824
imp 1215 1825
all 1826
all 1827
imp 1828 1252
imp 1829 89
imp 1830 89
imp 232 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
= 64 747
imp 1840 89
imp 1839 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
= 217 780
imp 1847 89
all 1848
imp 1849 89
imp 1807 89
* 780 1
= 1852 5
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1850 1858
imp 1859 89
imp 1846 1860
imp 1861 89
imp 1862 89
imp 1808 1863
imp 1864 89
imp 1865 89
imp 1806 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 740 1565
all 1872
all 1873
imp 1874 834
imp 1875 89
imp 1876 89
imp 232 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 59 576
imp 1886 89
all 1887
imp 1888 89
imp 1885 1889
imp 432 1890
imp 1871 1891
all 1892
all 1893
+ 1544 1
= 1895 51
imp 1896 89
all 1897
imp 1898 89
imp 1899 1208
v n15
* 5 1901
s 1902
+ 1903 1
= 1904 258
imp 1905 89
all 1906
imp 1907 89
+ 263 1902
= 127 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 251 1916
imp 1215 1917
all 1918
all 1919
imp 1920 1252
imp 1921 89
imp 1922 89
imp 232 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 1265
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
= 217 1544
imp 1937 89
all 1938
imp 1939 89
* 1544 1
= 1941 5
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1275 1946
imp 1940 1947
imp 1948 89
imp 1936 1949
imp 1950 89
imp 1951 89
imp 1211 1952
imp 1953 89
imp 1954 89
imp 1900 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 740 1715
all 1961
all 1962
imp 1963 834
imp 1964 89
imp 1965 89
imp 232 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 554
imp 432 1975
imp 1960 1976
all 1977
all 1978
all 1979
spec 1302 127 1525
spec 1980 112 1981
spec 1894 17 1982
spec 1800 6 1983
spec 1686 1 1984
mp 1295 1985 1525
mp 797 1986 1525
mp 1502 1987 1525
mp 554 1525 1988
= 169 17
imp 1990 89
all 1991
imp 1992 89
spec 181 5 1525
= 2 17
imp 1995 89
all 1996
imp 1997 89
= 722 0
imp 1999 89
all 2000
imp 2001 89
= 722 5
imp 2003 89
all 2004
imp 2005 89
imp 97 2006
imp 2002 2007
= 619 17
imp 2009 89
all 2010
imp 2011 89
= 619 5
imp 2013 89
all 2014
imp 2015 89
imp 108 2016
imp 2012 2017
all 2018
spec 125 6 1525
spec 2019 0 2020
spec 2008 5 2021
imp 1389 1208
imp 1263 1392
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1402 1281
imp 1274 2029
imp 2030 89
imp 2028 2031
imp 2032 89
imp 2033 89
imp 2023 2034
imp 2035 89
imp 2036 89
imp 1209 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1540 1343
imp 981 1565
all 2044
all 2045
imp 2046 1016
imp 2047 89
imp 2048 89
imp 232 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 1392
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1402 1614
imp 1607 2063
imp 2064 89
imp 2062 2065
imp 2066 89
imp 2067 89
imp 1390 2068
imp 2069 89
imp 2070 89
imp 2043 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 191
spec 1423 127 1525
spec 2077 17 2078
imp 1343 1210
= 64 17
imp 2081 89
imp 1596 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1343 89
imp 2088 1614
imp 1607 2089
imp 2090 89
imp 2087 2091
imp 2092 89
imp 2093 89
imp 2080 2094
imp 2095 89
imp 2096 89
imp 1541 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
subst 2102 112 0 1525 1525
mp 2042 2079 2103
subst 2006 17 0 2104 1525
mp 236 2022 2105
spec 97 5 1525
mp 1998 2106 2107
mp 1993 1994 2108
intro 2109
mp 1503 1525 2110
= 51 1
= 217 5
imp 2113 89
all 2114
imp 2115 89
imp 2112 89
imp 2116 2117
spec 189 51 1525
spec 2118 1 2119
imp 236 1085
all 2121
all 2122
imp 2123 276
imp 2124 89
imp 2125 89
imp 232 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 289 168
imp 2135 89
all 2136
imp 2137 89
= 289 356
imp 2139 89
all 2140
imp 2141 89
imp 236 1652
all 2143
all 2144
imp 2145 276
imp 2146 89
imp 2147 89
imp 232 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1683 2116
imp 2156 2157
imp 2142 2158
imp 1274 2159
= 289 618
imp 2161 89
all 2162
imp 2163 89
imp 236 1232
all 2165
all 2166
= 619 219
imp 2168 89
all 2169
imp 2170 89
+ 224 127
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 2167 2180
imp 2181 89
imp 2182 89
imp 232 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 169 1569
imp 2192 89
all 2193
imp 2194 89
imp 2195 1232
all 2196
all 2197
s 846
* 2199 5
s 2200
= 722 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 112
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 89
imp 2198 2215
imp 2216 89
imp 2217 89
imp 232 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 186
imp 2191 2227
imp 2164 2228
imp 1607 2229
all 2230
imp 236 1565
all 2232
all 2233
imp 2234 2180
imp 2235 89
imp 2236 89
imp 232 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2057 186
imp 2245 2246
imp 550 2247
imp 1757 2248
all 2249
all 2250
imp 1150 1715
all 2252
all 2253
imp 2254 1169
imp 2255 89
imp 2256 89
imp 232 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 981 1715
all 2266
all 2267
imp 2268 1016
imp 2269 89
imp 2270 89
imp 232 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 186
imp 2265 2280
imp 1428 2281
imp 1850 2282
all 2283
all 2284
all 2285
spec 1475 127 1525
spec 2286 0 2287
spec 2251 6 2288
spec 2231 51 2289
spec 2160 1 2290
mp 1467 1525 1525
intro 2292
intro 2293
mp 1487 1525 2294
intro 2295
dne 2296
mp 1467 2291 2297
spec 293 5 1525
mp 2138 2298 2299
spec 287 127 1525
mp 2134 2300 2301
mp 1502 2302 1525
mp 2116 2120 2303
= 1 5
refl 1
law 2306
subst 2305 1 51 1525 2307
mp 2112 2304 2308
intro 2309
mp 1481 2111 2310
intro 2311
mp 1506 1989 2312
intro 2313
intro 2314
intro 2315
intro 2316
intro 2317
gen 2318
gen 2319
gen 2320
gen 2321
gen 2322
mp 1518 1535 2323
intro 2324
* 17 252
+ 2326 1
= 2327 5
imp 2328 89
all 2329
imp 2330 89
= 169 2326
imp 2332 89
all 2333
imp 2334 89
* 112 569
= 722 2336
imp 2337 89
all 2338
imp 2339 89
+ 2336 1
= 2341 5
imp 2342 89
all 2343
imp 2344 89
imp 2345 2006
imp 2340 2346
* 5 127
spec 2019 2348 2020
spec 2347 1 2349
* 51 17
s 2351
+ 2352 1
= 2353 2326
imp 2354 89
all 2355
imp 2356 89
= 169 2352
imp 2358 89
all 2359
imp 2360 89
* 51 112
s 2362
= 722 2363
imp 2364 89
all 2365
imp 2366 89
+ 2363 1
= 2368 5
imp 2369 89
all 2370
imp 2371 89
imp 2372 2006
imp 2367 2373
spec 2019 219 2020
spec 2374 2348 2375
= 6 219
= 168 1
imp 2378 2006
spec 110 6 1525
spec 2379 219 2380
+ 51 5
= 1 2352
= 2352 1
+ 5 51
= 25 42
spec 15 5 1525
spec 2386 51 2387
+ 17 51
= 1 2389
= 2389 1
+ 5 0
s 2392
+ 17 0
s 2394
= 2395 193
add0 5
law 2397
refl 2393
law 2399
subst 2396 2392 5 2398 2400
addS 5 0
law 2402
subst 2391 2393 6 2401 2403
refl 2385
law 2405
subst 2390 2385 6 2404 2406
= 2352 193
spec 56 5 1525
refl 219
law 2410
subst 2408 218 5 2409 2411
subst 2384 6 2385 2407 2412
subst 2384 2385 2382 2388 2413
subst 2383 219 2382 2414 2411
subst 2378 2385 2382 2388 2407
subst 2378 2382 219 2415 2416
mp 2377 2381 2417
mp 2361 2376 2418
* 252 17
+ 2420 1
= 2421 2326
imp 2422 89
all 2423
imp 2424 89
= 2353 2420
imp 2426 89
all 2427
imp 2428 89
* 569 112
= 2368 2430
imp 2431 89
all 2432
imp 2433 89
+ 2430 1
= 2435 5
imp 2436 89
all 2437
imp 2438 89
imp 2439 2372
imp 2434 2440
* 51 127
s 2442
+ 2443 1
= 2444 17
imp 2445 89
all 2446
imp 2447 89
= 2444 5
imp 2449 89
all 2450
imp 2451 89
imp 108 2452
imp 2448 2453
all 2454
* 127 5
spec 125 219 1525
spec 2455 2456 2457
spec 2441 2348 2458
= 25 17
imp 2460 89
all 2461
imp 2462 89
* 569 5
= 2368 2464
imp 2465 89
all 2466
imp 2467 89
imp 121 2468
imp 550 2469
imp 1274 2470
* 576 5
= 2353 2472
imp 2473 89
all 2474
imp 2475 89
imp 108 2476
imp 298 2477
imp 1607 2478
all 2479
= 2353 148
imp 2481 89
all 2482
imp 2483 89
imp 108 2484
imp 298 2485
imp 1401 2486
all 2487
all 2488
spec 1440 51 1525
spec 2489 127 2490
spec 2480 5 2491
spec 2471 5 2492
mp 1467 2493 1525
imp 1215 1652
all 2495
all 2496
imp 2497 1252
imp 2498 89
imp 2499 89
imp 232 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 302
imp 1796 302
all 2510
spec 1445 127 1525
= 289 216
imp 2513 89
all 2514
imp 2515 89
imp 2116 302
imp 2516 2517
imp 108 302
imp 298 2519
all 2520
spec 125 51 1525
spec 2521 216 2522
spec 2518 127 2523
spec 102 51 1525
mp 2516 2524 2525
mp 1467 2526 1525
mp 1454 2512 2527
spec 2511 112 2528
spec 2509 5 2529
mp 1180 2530 1525
mp 298 2494 2531
spec 92 5 1525
mp 2463 2532 2533
mp 2429 2459 2534
= 2456 2348
= 2420 1
imp 2537 2439
spec 110 2456 1525
spec 2538 2348 2539
* 252 1
* 1 252
= 2541 2542
spec 66 127 1525
spec 2543 5 2544
mp 2536 2540 2545
mp 2425 2535 2546
mp 2357 2419 2547
mp 2335 2350 2548
imp 2195 1085
all 2550
all 2551
* 127 576
s 2553
+ 2554 1
= 2555 2201
imp 2556 89
all 2557
imp 2558 89
+ 2206 2553
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 2567 89
imp 2552 2568
imp 2569 89
imp 2570 89
imp 232 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
= 289 569
imp 2580 89
all 2581
imp 2582 89
+ 620 1
= 2584 127
imp 2585 89
all 2586
imp 2587 89
= 169 1719
imp 2589 89
all 2590
imp 2591 89
imp 2592 1652
all 2593
all 2594
* 252 747
s 2596
+ 2597 1
s 1236
* 2599 5
s 2600
= 2598 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 2596
= 17 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
imp 2614 89
imp 2595 2615
imp 2616 89
imp 2617 89
imp 232 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 1150 1652
all 2627
all 2628
= 722 1155
imp 2630 89
all 2631
imp 2632 89
+ 1160 112
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2641 89
imp 2629 2642
imp 2643 89
imp 2644 89
imp 232 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 2345
imp 2626 2654
imp 2588 2655
imp 2583 2656
= 289 576
imp 2658 89
all 2659
imp 2660 89
+ 846 1
= 2662 252
imp 2663 89
all 2664
imp 2665 89
s 1544
= 169 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 1232
all 2672
all 2673
s 1569
* 2675 5
s 2676
= 619 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 127
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
imp 2674 2691
imp 2692 89
imp 2693 89
imp 232 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 1263 108
imp 2702 2703
imp 2666 2704
imp 2661 2705
all 2706
= 289 747
imp 2708 89
all 2709
imp 2710 89
+ 1236 1
= 2712 112
imp 2713 89
all 2714
imp 2715 89
s 1216
= 169 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 1565
all 2722
all 2723
s 1719
* 2725 5
s 2726
= 619 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 127
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2724 2741
imp 2742 89
imp 2743 89
imp 232 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2057 108
imp 2752 2753
imp 2716 2754
imp 2711 2755
all 2756
all 2757
= 289 780
imp 2759 89
all 2760
imp 2761 89
imp 2279 108
imp 2265 2763
imp 132 2764
imp 2762 2765
all 2766
all 2767
all 2768
spec 1462 127 1525
spec 2769 356 2770
spec 2758 17 2771
spec 2707 2348 2772
spec 2657 1 2773
mp 1454 2774 2527
mp 1428 2775 1525
* 112 747
s 2777
+ 2778 1
= 2779 2601
imp 2780 89
all 2781
imp 2782 89
+ 2606 2777
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 2595 2792
imp 2793 89
imp 2794 89
imp 232 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2508 2803
imp 850 1232
all 2805
all 2806
* 112 780
s 2808
+ 2809 1
= 2810 859
imp 2811 89
all 2812
imp 2813 89
+ 864 2808
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
imp 2822 89
imp 2807 2823
imp 2824 89
imp 2825 89
imp 232 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 1796 2834
all 2835
spec 887 127 1525
spec 2836 112 2837
spec 2804 5 2838
mp 1180 2839 1525
mp 2579 2776 2840
mp 1194 2841 1525
mp 2331 2549 2842
intro 2843
intro 2844
intro 2845
intro 2846
gen 2847
gen 2848
gen 2849
gen 2850
gen 2851
mp 1476 2325 2852
intro 2853
imp 192 121
imp 901 2855
spec 1449 5 1525
spec 2856 1 2857
+ 252 1
= 2859 127
imp 2860 89
all 2861
imp 2862 89
= 2584 1238
imp 2864 89
all 2865
imp 2866 89
+ 1243 252
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 2497 2876
imp 2877 89
imp 2878 89
imp 232 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2653 901
imp 2887 2888
imp 2863 2889
= 1203 252
imp 2891 89
all 2892
imp 2893 89
imp 1548 1232
all 2895
all 2896
= 619 1571
imp 2898 89
all 2899
imp 2900 89
+ 1576 127
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 89
imp 2897 2910
imp 2911 89
imp 2912 89
imp 232 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 1263 897
imp 2921 2922
imp 2894 2923
all 2924
= 1536 112
imp 2926 89
all 2927
imp 2928 89
imp 1698 1565
all 2930
all 2931
= 619 1721
imp 2933 89
all 2934
imp 2935 89
+ 1726 127
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 89
imp 2932 2945
imp 2946 89
imp 2947 89
imp 232 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2057 897
imp 2956 2957
imp 2929 2958
all 2959
all 2960
imp 2279 897
imp 2265 2962
imp 132 2963
all 2964
all 2965
all 2966
spec 1201 127 1525
spec 2967 112 2968
spec 2961 17 2969
spec 2925 5 2970
spec 2890 1 2971
mp 132 2972 1525
mp 1180 2973 1525
mp 1194 2974 1525
mp 897 2858 2975
= 0 1
imp 2977 89
imp 302 2978
spec 189 0 1525
spec 2979 1 2980
imp 2653 302
mp 1454 2512 1525
spec 2511 17 2983
spec 2982 1 2984
mp 1194 2985 1525
mp 302 2981 2986
subst 2305 1 0 1525 2307
mp 2977 2987 2988
intro 2989
mp 192 2976 2990
intro 2991
intro 2992
intro 2993
intro 2994
gen 2995
gen 2996
gen 2997
gen 2998
gen 2999
mp 1463 2854 3000
intro 3001
+ 148 1
= 3003 17
imp 3004 89
all 3005
imp 3006 89
= 113 148
imp 3008 89
all 3009
imp 3010 89
= 128 146
imp 3012 89
all 3013
imp 3014 89
= 147 5
imp 3016 89
all 3017
imp 3018 89
imp 3019 692
imp 3015 3020
= 2859 17
imp 3022 89
all 3023
imp 3024 89
= 2859 5
imp 3026 89
all 3027
imp 3028 89
imp 108 3029
imp 3025 3030
all 3031
spec 125 17 1525
spec 3032 70 3033
spec 3021 5 3034
= 128 2456
imp 3036 89
all 3037
imp 3038 89
imp 302 3039
spec 332 17 1525
spec 3040 1 3041
imp 2978 302
imp 97 3043
spec 210 0 1525
spec 3044 1 3045
spec 97 1 1525
mp 97 3046 3047
refl 0
law 3049
subst 191 0 1 1525 3050
mp 191 1525 3051
intro 3052
mp 2978 3048 3053
mp 302 3042 3054
mp 3011 3035 3055
= 148 1
imp 3057 3019
spec 110 70 1525
spec 3058 5 3059
mp 894 3060 1525
mp 3007 3056 3061
intro 3062
= 17 1
* 17 0
mul0 17
law 3066
= 148 311
refl 70
law 3069
subst 3068 1 0 1525 3070
subst 3057 3065 0 3067 3071
= 1 148
subst 3073 70 5 1525 3070
subst 3064 70 0 3072 3074
mp 1343 1525 3075
intro 3076
mp 192 3063 3077
mp 117 1525 3078
intro 3079
gen 3080
mp 896 1525 3081
intro 3082
dne 3083
intro 3084
intro 3085
gen 3086
gen 3087
mp 1450 3002 3088
intro 3089
imp 977 302
all 3091
imp 1443 3092
all 3093
imp 949 302
all 3095
ind 1443
imp 236 830
all 3098
all 3099
imp 3100 938
imp 3101 89
imp 3102 89
imp 232 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 950
spec 952 5 1525
spec 3112 1 3113
mp 949 3114 1525
subst 2305 1 51 3115 2307
spec 92 51 1525
subst 302 51 1 3116 3117
intro 3118
gen 3119
mp 3096 3097 3120
imp 1636 997
all 3122
all 3123
imp 3124 1672
imp 3125 89
imp 3126 89
imp 232 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 1153 2642
imp 3136 89
imp 3137 89
imp 232 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
* 1 127
= 5 3147
imp 3148 89
imp 3146 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3135 3154
imp 981 1652
all 3156
all 3157
imp 3158 1016
imp 3159 89
imp 3160 89
imp 232 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
= 5 2542
imp 3170 89
imp 3169 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 1502 3176
all 3177
spec 1038 17 1525
spec 3178 5 3179
spec 3155 1 3180
mp 977 3181 1525
= 1 17
mp 1029 1525 1525
intro 3184
intro 3185
mp 1031 1525 3186
intro 3187
dne 3188
refl 5
law 3190
subst 3183 5 1028 3189 3191
spec 309 1 1525
spec 308 112 3193
imp 3146 302
spec 3195 1 1525
mp 1027 1525 1525
intro 3197
intro 3198
mp 1031 1525 3199
intro 3200
dne 3201
mp 1027 3196 3202
mp 302 3194 3203
mp 417 3204 1525
subst 302 1028 5 3192 3205
mp 298 1525 3206
intro 3207
gen 3208
mp 1034 3182 3209
intro 3210
dne 3211
intro 3212
gen 3213
intro 3214
gen 3215
mp 3094 3121 3216
intro 3217
gen 3218
mp 1446 3090 3219
intro 3220
* 618 17
+ 3222 1
= 3223 148
imp 3224 89
all 3225
imp 3226 89
= 1430 3222
imp 3228 89
all 3229
imp 3230 89
* 620 112
= 1110 3232
imp 3233 89
all 3234
imp 3235 89
+ 3232 1
= 3237 5
imp 3238 89
all 3239
imp 3240 89
= 1110 5
imp 3242 89
all 3243
imp 3244 89
imp 3241 3245
imp 3236 3246
* 569 127
s 3248
+ 3249 1
= 3250 17
imp 3251 89
all 3252
imp 3253 89
= 3250 5
imp 3255 89
all 3256
imp 3257 89
imp 108 3258
imp 3254 3259
all 3260
* 356 5
s 148
spec 125 3263 1525
spec 3261 3262 3264
spec 3247 70 3265
+ 146 51
+ 3267 1
= 3268 3222
imp 3269 89
all 3270
imp 3271 89
= 1430 3267
imp 3273 89
all 3274
imp 3275 89
+ 1108 51
= 1110 3277
imp 3278 89
all 3279
imp 3280 89
+ 3277 1
= 3282 5
imp 3283 89
all 3284
imp 3285 89
imp 3286 3245
imp 3281 3287
+ 148 51
spec 3261 3289 3264
spec 3288 3262 3290
= 3263 3289
= 1429 1
imp 3293 3245
spec 110 3263 1525
spec 3294 3289 3295
* 5 112
+ 51 3297
= 1 3267
= 3267 1
+ 3297 51
* 17 127
+ 3302 1
+ 1 3302
= 3303 3304
spec 15 3297 1525
spec 3305 51 3306
+ 1 51
= 3267 3308
= 1359 3147
spec 66 112 1525
spec 3310 5 3311
refl 3289
law 3313
subst 3309 148 3297 3312 3314
subst 3300 3301 3298 3307 3315
subst 3299 3289 3298 3316 3314
s 3297
+ 3302 51
= 1 3319
= 3319 1
+ 3297 0
s 3322
+ 3302 0
s 3324
= 3325 193
add0 3297
law 3327
refl 3323
law 3329
subst 3326 3322 3297 3328 3330
addS 3297 0
law 3332
subst 3321 3323 3318 3331 3333
refl 3301
law 3335
subst 3320 3301 3318 3334 3336
= 1429 193
refl 3263
law 3339
subst 3338 148 3297 3312 3340
subst 3293 3318 3301 3337 3341
subst 3293 3301 3298 3307 3342
subst 3293 3298 3289 3317 3343
mp 3292 3296 3344
mp 3276 3291 3345
+ 146 17
+ 3347 1
= 3348 3222
imp 3349 89
all 3350
imp 3351 89
= 3268 3347
imp 3353 89
all 3354
imp 3355 89
+ 1108 112
= 3282 3357
imp 3358 89
all 3359
imp 3360 89
+ 3357 1
= 3362 5
imp 3363 89
all 3364
imp 3365 89
imp 3366 3286
imp 3361 3367
+ 3248 51
+ 3369 1
= 3370 17
imp 3371 89
all 3372
imp 3373 89
= 3370 5
imp 3375 89
all 3376
imp 3377 89
imp 108 3378
imp 3374 3379
all 3380
+ 148 5
spec 125 3289 1525
spec 3381 3382 3383
spec 3368 3262 3384
= 147 146
imp 3386 89
all 3387
imp 3388 89
+ 1108 1
= 3390 1108
imp 3391 89
all 3392
imp 3393 89
+ 1108 5
= 3282 3395
imp 3396 89
all 3397
imp 3398 89
imp 302 3399
imp 3394 3400
+ 3248 1
= 3402 3248
imp 3403 89
all 3404
imp 3405 89
+ 3248 17
+ 3407 1
+ 3248 5
= 3408 3409
imp 3410 89
all 3411
imp 3412 89
imp 108 3413
imp 3406 3414
all 3415
* 576 252
+ 3417 1
= 3418 112
imp 3419 89
all 3420
imp 3421 89
+ 3417 17
+ 3423 1
= 3424 135
imp 3425 89
all 3426
imp 3427 89
imp 108 3428
imp 3422 3429
all 3430
all 3431
spec 144 148 1525
spec 3432 148 3433
spec 3416 51 3434
spec 3401 5 3435
spec 92 148 1525
mp 3389 3436 3437
mp 298 3438 1525
mp 3356 3385 3439
= 3382 3262
= 3347 1
imp 3442 3366
spec 110 3382 1525
spec 3443 3262 3444
+ 5 3297
= 1 3222
= 3222 1
+ 51 112
* 3449 5
+ 51 127
* 3451 17
= 3452 1
+ 218 148
+ 2351 146
= 3455 1
+ 5 148
+ 17 146
= 3458 25
refl 3457
law 3460
subst 3459 148 3297 3312 3461
+ 1 146
= 3455 3463
refl 3454
law 3465
subst 3464 218 5 2409 3466
subst 3456 3457 3446 3462 3467
* 3451 1
+ 55 1359
= 3469 3470
* 2382 1
+ 55 59
= 3472 3473
all 3474
spec 80 51 1525
spec 3475 112 3476
spec 3471 5 3477
subst 3453 3454 3446 3468 3478
* 1 17
= 3222 3480
= 618 1
+ 112 51
+ 1 127
= 128 3484
spec 15 112 1525
spec 3485 51 3486
+ 127 51
= 1 3488
= 3488 1
+ 112 0
s 3491
+ 127 0
s 3493
= 3494 193
add0 112
law 3496
refl 3492
law 3498
subst 3495 3491 112 3497 3499
addS 112 0
law 3501
subst 3490 3492 356 3500 3502
refl 3483
law 3504
subst 3489 3483 356 3503 3505
subst 3482 3483 3449 3487 3506
refl 3262
law 3508
subst 3481 356 3449 3507 3509
subst 3448 3450 3446 3479 3510
subst 3447 3262 3446 3511 3509
+ 3297 5
spec 3305 5 3306
= 3347 42
refl 3382
law 3516
subst 3515 148 3297 3312 3517
subst 3442 3513 3446 3514 3518
subst 3442 3446 3262 3512 3519
mp 3441 3445 3520
mp 3352 3440 3521
mp 3272 3346 3522
mp 3231 3266 3523
= 3237 2456
imp 3525 89
all 3526
imp 3527 89
imp 121 3528
imp 2588 3529
* 846 17
+ 3531 1
* 252 5
= 3532 3533
imp 3534 89
all 3535
imp 3536 89
imp 108 3537
imp 2666 3538
all 3539
* 1236 17
+ 3541 1
= 3542 148
imp 3543 89
all 3544
imp 3545 89
imp 108 3546
imp 2716 3547
all 3548
all 3549
spec 157 356 1525
spec 3550 17 3551
spec 3540 5 3552
spec 3530 1 3553
mp 1428 3554 1525
mp 108 3555 1525
mp 3227 3524 3556
intro 3557
intro 3558
intro 3559
gen 3560
gen 3561
gen 3562
gen 3563
mp 1441 3221 3564
intro 3565
imp 1342 1345
imp 1389 1345
imp 3146 1392
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 1402 1364
imp 1357 3574
imp 3575 89
imp 3573 3576
imp 3577 89
imp 3578 89
imp 3568 3579
imp 3580 89
imp 3581 89
imp 3567 3582
imp 3583 89
imp 3584 1345
= 2859 51
imp 3586 89
all 3587
imp 3588 89
imp 3589 1343
imp 3169 1392
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
= 2541 5
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 1402 3600
imp 1467 3601
imp 3602 89
imp 3595 3603
imp 3604 89
imp 3605 89
imp 1390 3606
imp 3607 89
imp 3608 89
imp 3590 3609
imp 3610 89
imp 3611 1343
all 3612
spec 1417 17 1525
spec 3613 5 3614
spec 3585 1 3615
mp 1414 3616 1525
mp 1343 1525 3617
intro 3618
gen 3619
mp 1420 1525 3620
intro 3621
dne 3622
intro 3623
gen 3624
gen 3625
mp 1424 3566 3626
intro 3627
mp 1389 1525 3050
intro 3629
mp 1405 1525 1525
intro 3631
intro 3632
mp 1407 1525 3633
intro 3634
dne 3635
mp 1405 3630 3636
intro 3637
mp 1397 1525 1525
intro 3639
intro 3640
mp 1407 1525 3641
intro 3642
dne 3643
mp 1397 3638 3644
intro 3645
mp 1408 1525 1525
intro 3647
intro 3648
mp 1410 1525 3649
intro 3650
dne 3651
mp 1408 3646 3652
intro 3653
mp 1390 1525 1525
intro 3655
intro 3656
mp 1410 1525 3657
intro 3658
dne 3659
mp 1390 3654 3660
intro 3661
mp 1411 1525 1525
intro 3663
intro 3664
mp 1413 1525 3665
intro 3666
dne 3667
mp 1411 3662 3668
intro 3669
mp 1388 1525 1525
intro 3671
intro 3672
mp 1413 1525 3673
intro 3674
dne 3675
mp 1388 3670 3676
intro 3677
mp 1414 3678 1525
intro 3679
gen 3680
gen 3681
gen 3682
mp 1418 3628 3683
intro 3684
imp 1307 830
all 3686
all 3687
= 2584 1312
imp 3689 89
all 3690
imp 3691 89
+ 1317 252
= 17 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 89
imp 3688 3701
imp 3702 89
imp 3703 89
imp 232 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3589 1345
imp 1208 1345
= 64 127
imp 3715 89
imp 2653 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 1503 3600
imp 1467 3722
imp 3723 89
imp 3721 3724
imp 3725 89
imp 3726 89
imp 3714 3727
imp 3728 89
imp 3729 89
imp 3713 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 1307 997
all 3736
all 3737
imp 3738 1326
imp 3739 89
imp 3740 89
imp 232 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 473
imp 298 3750
imp 3735 3751
imp 1540 1208
imp 1542 1208
imp 1215 1565
all 3755
all 3756
imp 3757 1252
imp 3758 89
imp 3759 89
imp 232 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 1598
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 1617
imp 3774 89
imp 3775 89
imp 3754 3776
imp 3777 89
imp 3778 89
imp 3753 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 740 1652
all 3785
all 3786
imp 3787 834
imp 3788 89
imp 3789 89
imp 232 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 425
imp 432 3799
imp 3784 3800
all 3801
all 3802
imp 1691 1208
imp 1215 1715
all 3805
all 3806
imp 3807 1252
imp 3808 89
imp 3809 89
imp 232 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 1265
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 1275 1764
imp 1757 3824
imp 3825 89
imp 3823 3826
imp 3827 89
imp 3828 89
imp 1211 3829
imp 3830 89
imp 3831 89
imp 3804 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 1796 554
imp 432 3838
imp 3837 3839
all 3840
all 3841
all 3842
spec 1302 17 1525
spec 3843 5 3844
spec 3803 1 3845
spec 1299 51 3846
spec 3752 17 3847
mp 1378 3848 1525
mp 302 3849 1525
spec 1337 17 1525
mp 3712 3850 3851
intro 3852
intro 3853
gen 3854
gen 3855
gen 3856
mp 1383 3685 3857
intro 3858
imp 1307 922
all 3860
all 3861
imp 3862 1326
imp 3863 89
imp 3864 89
imp 232 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
spec 56 1 1525
* 112 127
s 3875
+ 3876 1
= 3877 1312
imp 3878 89
all 3879
imp 3880 89
+ 1317 3875
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 3862 3890
imp 3891 89
imp 3892 89
imp 232 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 949 3901
spec 887 1 1525
spec 886 0 3903
spec 3902 51 3904
spec 287 1 1525
mp 287 3905 3906
subst 3873 55 1 3874 3907
gen 3908
mp 1338 3859 3909
intro 3910
= 70 252
imp 3912 89
all 3913
imp 3914 89
= 311 569
imp 3916 89
all 3917
imp 3918 89
= 1359 17
imp 3920 89
all 3921
imp 3922 89
imp 897 1363
imp 3923 3924
= 2541 17
imp 3926 89
all 3927
imp 3928 89
imp 897 3599
imp 3929 3930
all 3931
spec 905 17 1525
spec 3932 1 3933
spec 3925 252 3934
imp 1150 1232
all 3936
all 3937
= 2584 1155
imp 3939 89
all 3940
imp 3941 89
+ 1160 252
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 3950 89
imp 3938 3951
imp 3952 89
imp 3953 89
imp 232 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
= 128 252
imp 3963 89
all 3964
imp 3965 89
= 2859 569
imp 3967 89
all 3968
imp 3969 89
= 2662 1238
imp 3971 89
all 3972
imp 3973 89
+ 1243 569
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3982 89
imp 3757 3983
imp 3984 89
imp 3985 89
imp 232 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 1596 1363
imp 3994 3995
imp 3970 3996
= 1203 576
imp 3998 89
all 3999
imp 4000 89
imp 1548 1715
all 4002
all 4003
imp 4004 2910
imp 4005 89
imp 4006 89
imp 232 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 1746 897
imp 4015 4016
imp 4001 4017
all 4018
imp 1698 1825
all 4020
all 4021
imp 4022 2945
imp 4023 89
imp 4024 89
imp 232 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 981 1825
all 4034
all 4035
imp 4036 1016
imp 4037 89
imp 4038 89
imp 232 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 897
imp 4033 4048
imp 2929 4049
all 4050
all 4051
imp 1150 1917
all 4053
all 4054
imp 4055 1169
imp 4056 89
imp 4057 89
imp 232 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 981 1917
all 4067
all 4068
imp 4069 1016
imp 4070 89
imp 4071 89
imp 232 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 897
imp 4066 4081
imp 132 4082
all 4083
all 4084
all 4085
spec 1201 569 1525
spec 4086 112 4087
spec 4052 127 4088
spec 4019 17 4089
spec 3997 1 4090
mp 3966 4091 1525
mp 3962 4092 1525
mp 1263 4093 1525
mp 901 3935 4094
spec 1478 5 1525
mp 1264 4096 1525
intro 4097
mp 1480 4095 4098
intro 4099
mp 1264 1525 1525
intro 4101
intro 4102
mp 1266 1525 4103
intro 4104
dne 4105
mp 1264 4100 4106
intro 4107
mp 1263 1525 1525
intro 4109
intro 4110
mp 1266 1525 4111
intro 4112
dne 4113
mp 1263 4108 4114
intro 4115
mp 1267 4116 1525
mp 3919 1525 4117
intro 4118
gen 4119
mp 1269 1525 4120
intro 4121
dne 4122
intro 4123
mp 1283 1525 1525
intro 4125
intro 4126
mp 1285 1525 4127
intro 4128
dne 4129
mp 1283 4124 4130
intro 4131
mp 1270 1525 1525
intro 4133
intro 4134
mp 1285 1525 4135
intro 4136
dne 4137
mp 1270 4132 4138
intro 4139
mp 1286 1525 1525
intro 4141
intro 4142
mp 1288 1525 4143
intro 4144
dne 4145
mp 1286 4140 4146
intro 4147
mp 1211 1525 1525
intro 4149
intro 4150
mp 1288 1525 4151
intro 4152
dne 4153
mp 1211 4148 4154
intro 4155
mp 1289 1525 1525
intro 4157
intro 4158
mp 1291 1525 4159
intro 4160
dne 4161
mp 1289 4156 4162
intro 4163
mp 1209 1525 1525
intro 4165
intro 4166
mp 1291 1525 4167
intro 4168
dne 4169
mp 1209 4164 4170
intro 4171
mp 1292 4172 1525
mp 3915 1525 4173
intro 4174
gen 4175
mp 1294 1525 4176
intro 4177
dne 4178
intro 4179
intro 4180
intro 4181
gen 4182
gen 4183
gen 4184
gen 4185
gen 4186
mp 1303 3911 4187
intro 4188
imp 1796 89
all 4190
imp 1885 89
all 4192
imp 4193 89
spec 892 252 1525
spec 4194 1 4195
= 1359 112
imp 4197 89
all 4198
imp 4199 89
imp 1235 2876
imp 4201 89
imp 4202 89
imp 232 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
s 2430
+ 4212 1
= 4213 1238
imp 4214 89
all 4215
imp 4216 89
+ 1243 2430
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
imp 4225 89
imp 1235 4226
imp 4227 89
imp 4228 89
imp 232 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
* 576 127
s 4238
+ 4239 1
= 4240 1571
imp 4241 89
all 4242
imp 4243 89
+ 1576 4238
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 89
imp 1568 4253
imp 4254 89
imp 4255 89
imp 232 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
= 2456 1
imp 1596 4265
imp 4264 4266
imp 1718 2945
imp 4268 89
imp 4269 89
imp 232 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 1746 104
imp 4278 4279
all 4280
imp 4036 1052
imp 4282 89
imp 4283 89
imp 232 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4047 104
imp 4292 4293
all 4294
all 4295
spec 1068 569 1525
spec 4296 127 4297
spec 4281 311 4298
spec 4267 17 4299
imp 568 1565
all 4301
all 4302
s 3262
= 4240 4304
imp 4305 89
all 4306
imp 4307 89
* 1 4304
+ 4309 4238
= 17 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
imp 4317 89
imp 4303 4318
imp 4319 89
imp 4320 89
imp 232 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
+ 1216 576
= 169 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 1565
all 4335
all 4336
* 576 112
s 4338
+ 4339 1
+ 780 252
s 4341
* 4342 5
s 4343
= 4340 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 4338
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 89
imp 4337 4358
imp 4359 89
imp 4360 89
imp 232 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 2057 4369
+ 1549 569
= 169 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 1715
all 4376
all 4377
* 747 112
s 4379
+ 4380 1
+ 1544 127
s 4382
* 4383 5
s 4384
= 4381 4385
imp 4386 89
all 4387
imp 4388 89
* 1 4385
+ 4390 4379
= 17 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4389 4396
imp 4397 89
imp 4398 89
imp 4378 4399
imp 4400 89
imp 4401 89
imp 232 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 1974 4410
all 4411
= 2662 1571
imp 4413 89
all 4414
imp 4415 89
+ 1576 569
= 17 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
imp 4424 89
imp 2897 4425
imp 4426 89
imp 4427 89
imp 232 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 2932 1735
imp 4437 89
imp 4438 89
imp 232 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 740 1825
all 4448
all 4449
imp 4450 834
imp 4451 89
imp 4452 89
imp 232 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
+ 1699 569
= 169 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 1825
all 4467
all 4468
+ 1216 127
s 4470
* 4471 5
s 4472
= 1110 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 1108
= 17 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
imp 4486 89
imp 4469 4487
imp 4488 89
imp 4489 89
imp 232 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4461 4498
all 4499
all 4500
imp 4447 4501
imp 740 1917
all 4503
all 4504
imp 4505 834
imp 4506 89
imp 4507 89
imp 232 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 1104 1917
all 4517
all 4518
imp 4519 1128
imp 4520 89
imp 4521 89
imp 232 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4516 4530
all 4531
all 4532
imp 1974 4533
all 4534
spec 1145 569 1525
spec 4535 252 4536
spec 4502 112 4537
mp 4436 4538 1525
spec 4412 5 4539
spec 4370 1 4540
mp 1796 4541 1525
subst 4329 532 127 1525 4542
mp 4237 4300 4543
mp 4211 4544 1525
= 311 311
= 1359 2456
imp 4547 89
spec 4548 1 1525
refl 311
law 4550
mp 4546 4549 4551
intro 4552
subst 3599 311 17 4545 4553
mp 4200 1525 4554
intro 4555
gen 4556
mp 4191 4196 4557
intro 4558
dne 4559
mp 315 1525 4560
intro 4561
gen 4562
mp 131 1525 4563
intro 4564
dne 4565
intro 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
gen 4572
gen 4573
mp 1202 4189 4574
intro 4575
+ 747 846
= 169 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 1085
all 4582
all 4583
+ 569 618
s 4585
* 4586 5
s 4587
= 1110 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 1108
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 89
imp 4584 4602
imp 4603 89
imp 4604 89
imp 232 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 1502 4613
all 4614
imp 1141 4615
all 4616
imp 236 997
all 4618
all 4619
imp 4620 938
imp 4621 89
imp 4622 89
imp 232 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
+ 576 0
= 169 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 997
all 4637
all 4638
* 127 112
s 4640
+ 4641 1
+ 252 0
s 4643
* 4644 5
s 4645
= 4642 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 4640
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 4659 89
imp 4639 4660
imp 4661 89
imp 4662 89
imp 232 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4631 4671
all 4672
ind 1141
+ 747 0
= 169 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 1085
all 4680
all 4681
+ 569 0
s 4683
* 4684 5
s 4685
= 722 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 112
= 17 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
imp 4699 89
imp 4682 4700
imp 4701 89
imp 4702 89
imp 232 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
= 1 69
= 70 17
imp 2123 938
imp 4714 89
imp 4715 89
imp 232 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 950
spec 952 112 1525
spec 4725 1 4726
mp 4631 4727 1525
subst 2305 1 51 4728 2307
spec 53 5 1525
subst 4713 51 1 4729 4730
refl 59
law 4732
subst 4712 59 5 4731 4733
imp 568 1085
all 4735
all 4736
= 2584 4304
imp 4738 89
all 4739
imp 4740 89
+ 4309 252
= 17 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4741 4747
imp 4748 89
imp 4749 89
imp 4737 4750
imp 4751 89
imp 4752 89
imp 232 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
= 1 3491
add0 17
law 4763
refl 2394
law 4765
subst 4762 2394 17 4764 4766
subst 4761 17 2394 4767 1525
subst 4711 5 59 4734 4768
intro 4769
gen 4770
mp 4673 4674 4771
imp 3938 2642
imp 4773 89
imp 4774 89
imp 232 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
* 1 569
= 5 4784
imp 4785 89
imp 4783 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 1683 4791
imp 2807 966
imp 4793 89
imp 4794 89
imp 232 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
* 1 576
= 5 4804
imp 4805 89
imp 2057 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4803 4811
all 4812
spec 1038 127 1525
spec 4813 5 4814
spec 4792 1 4815
mp 1502 4816 1525
+ 780 1236
= 169 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 1652
all 4823
all 4824
+ 576 620
s 4826
* 4827 5
s 4828
= 3250 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 3248
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
imp 4842 89
imp 4825 4843
imp 4844 89
imp 4845 89
imp 232 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
+ 1544 1569
= 169 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 1232
all 4860
all 4861
s 4577
* 4863 5
s 4864
= 722 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 112
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 4878 89
imp 4862 4879
imp 4880 89
imp 4881 89
imp 232 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
* 311 252
* 2456 569
= 4892 1
* 112 2542
* 127 907
= 4895 1359
subst 3183 5 2542 1525 3191
refl 4894
law 4898
subst 4896 2542 5 4897 4899
* 1 854
= 1 4895
= 4895 1
* 1028 252
* 2348 1
* 5 1359
= 4905 4906
spec 86 1 1525
spec 85 112 4908
spec 4907 252 4909
= 4892 4784
spec 3310 1 3311
refl 4891
law 4913
subst 4911 311 1028 4912 4914
= 1 4892
* 2456 1
* 127 59
= 4917 4918
* 3533 1
* 252 59
= 4920 4921
all 4922
spec 86 112 1525
spec 4923 1 4924
spec 4919 252 4925
subst 4916 4891 4894 4926 4914
subst 4903 4891 4904 4915 4927
subst 4903 4904 4901 4910 4928
subst 4902 4894 4901 4929 4899
subst 4893 4904 4901 4910 4915
subst 4893 4901 4894 4930 4931
subst 4893 4894 148 4900 4932
imp 568 1232
all 4934
all 4935
* 4238 780
s 4937
+ 4938 1
= 4939 4304
imp 4940 89
all 4941
imp 4942 89
+ 4309 4937
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 4951 89
imp 4936 4952
imp 4953 89
imp 4954 89
imp 232 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
s 133
+ 127 168
+ 252 112
s 4966
= 4967 1
+ 17 127
+ 51 4969
+ 252 356
= 1 4971
= 4971 1
+ 51 17
+ 127 4974
+ 252 3449
= 4976 1
+ 51 133
+ 51 4966
= 4979 289
+ 1 252
= 2859 4981
spec 15 127 1525
spec 4982 17 4983
refl 4978
law 4985
subst 4980 133 4969 4984 4986
+ 252 289
+ 51 2859
= 4988 4989
+ 569 8
+ 5 1203
= 4991 4992
all 4993
spec 34 127 1525
spec 4994 51 4995
spec 4990 17 4996
subst 4977 4978 4970 4987 4997
= 4971 2859
= 356 1
+ 1 112
= 113 5001
spec 15 17 1525
spec 5002 51 5003
= 1 3483
= 3483 1
= 3492 193
refl 2395
law 5008
subst 5007 2394 17 4764 5009
addS 17 0
law 5011
subst 5006 2395 168 5010 5012
refl 2389
law 5014
subst 5005 2389 168 5013 5015
subst 5000 2389 4974 5004 5016
refl 4965
law 5018
subst 4999 168 4974 5017 5019
subst 4973 4975 4970 4998 5020
subst 4972 4965 4970 5021 5019
+ 4969 51
+ 112 252
+ 5024 51
= 5025 1
+ 17 3451
+ 112 289
+ 51 113
= 5028 5029
+ 127 8
+ 5 128
= 5031 5032
all 5033
spec 34 17 1525
spec 5034 51 5035
spec 5030 127 5036
+ 17 3488
+ 252 51
+ 112 5039
= 5040 113
spec 4982 51 4983
refl 5038
law 5043
subst 5041 3488 3451 5042 5044
+ 5024 1
+ 112 2859
= 5046 5047
+ 127 5
+ 5049 1
= 5050 5031
all 5051
spec 23 17 1525
spec 5052 127 5053
spec 5048 51 5054
subst 5026 5038 5027 5045 5055
subst 5026 5027 4970 5037 5056
s 4969
= 1 5025
+ 4969 0
s 5060
+ 5024 0
s 5062
= 5063 193
add0 4969
law 5065
refl 5061
law 5067
subst 5064 5060 4969 5066 5068
addS 4969 0
law 5070
subst 5026 5061 5058 5069 5071
refl 5023
law 5073
subst 5059 5023 5058 5072 5074
= 4967 193
refl 4964
law 5077
subst 5076 133 4969 4984 5078
subst 4968 5058 5023 5075 5079
subst 4968 5023 4970 5057 5080
subst 4968 4970 4965 5022 5081
+ 780 576
= 169 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 1652
all 5088
all 5089
+ 576 252
s 5091
* 5092 5
s 5093
= 4213 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 2430
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
imp 5107 89
imp 5090 5108
imp 5109 89
imp 5110 89
imp 232 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
+ 1544 747
= 169 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 1232
all 5125
all 5126
s 1100
* 5128 5
s 5129
= 722 5130
imp 5131 89
all 5132
imp 5133 89
* 1 5130
+ 5135 112
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5134 5141
imp 5142 89
imp 5143 89
imp 5127 5144
imp 5145 89
imp 5146 89
imp 232 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
s 5120
= 169 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 1232
all 5161
all 5162
s 5128
* 5164 5
s 5165
= 2810 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 2808
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
imp 5179 89
imp 5163 5180
imp 5181 89
imp 5182 89
imp 232 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5155 5191
imp 850 1565
all 5193
all 5194
* 112 1544
s 5196
+ 5197 1
= 5198 859
imp 5199 89
all 5200
imp 5201 89
+ 864 5196
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 5195 5211
imp 5212 89
imp 5213 89
imp 232 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 1885 5222
all 5223
spec 887 252 1525
spec 5224 133 5225
spec 5192 311 5226
= 4340 5130
imp 5228 89
all 5229
imp 5230 89
+ 5135 4338
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5231 5237
imp 5238 89
imp 5239 89
imp 5127 5240
imp 5241 89
imp 5242 89
imp 232 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 4783 5251
spec 5252 1 1525
mp 3169 5253 1525
mp 5119 5227 5254
subst 4963 4964 4965 5082 5255
subst 4890 4891 148 4933 5256
intro 5257
mp 3170 1525 1525
intro 5259
intro 5260
mp 3172 1525 5261
intro 5262
dne 5263
mp 3170 5258 5264
intro 5265
mp 3169 1525 1525
intro 5267
intro 5268
mp 3172 1525 5269
intro 5270
dne 5271
mp 3169 5266 5272
intro 5273
mp 3173 5274 1525
mp 4854 1525 5275
intro 5276
gen 5277
mp 3175 4817 5278
intro 5279
dne 5280
intro 5281
gen 5282
intro 5283
gen 5284
mp 4617 4772 5285
intro 5286
gen 5287
gen 5288
gen 5289
mp 1146 4576 5290
intro 5291
= 619 1658
imp 5293 89
all 5294
imp 5295 89
+ 1663 127
= 17 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
imp 5304 89
imp 3124 5305
imp 5306 89
imp 5307 89
imp 232 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 3135 104
imp 5316 5317
all 5318
all 5319
imp 1067 5320
all 5321
imp 3100 2180
imp 5323 89
imp 5324 89
imp 232 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 3111 104
imp 5333 5334
all 5335
all 5336
ind 1067
imp 4631 950
spec 952 17 1525
spec 5339 1 5340
mp 3111 5341 1525
subst 2305 1 51 5342 2307
spec 5339 5 5340
mp 5333 5344 1525
subst 3064 51 1 5343 5345
intro 5346
intro 5347
gen 5348
gen 5349
mp 5337 5338 5350
= 17 3147
imp 5352 89
imp 3146 5353
imp 5354 89
imp 5355 89
all 5356
imp 2552 2215
imp 5358 89
imp 5359 89
imp 232 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 2508 3171
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5368 5373
imp 850 1652
all 5375
all 5376
imp 5377 966
imp 5378 89
imp 5379 89
imp 232 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 981 1232
all 5389
all 5390
imp 5391 1016
imp 5392 89
imp 5393 89
imp 232 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 4786
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5388 5407
all 5408
spec 1038 112 1525
spec 5409 17 5410
spec 5374 5 5411
mp 5316 5412 1525
= 17 2542
imp 5414 89
imp 2508 5415
imp 5416 89
imp 5417 89
all 5418
= 619 2201
imp 5420 89
all 5421
imp 5422 89
+ 2206 127
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 89
imp 2552 5432
imp 5433 89
imp 5434 89
imp 232 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
= 722 2601
imp 5444 89
all 5445
imp 5446 89
+ 2606 112
= 17 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 5455 89
imp 2595 5456
imp 5457 89
imp 5458 89
imp 232 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 2897 1585
imp 5468 89
imp 5469 89
imp 232 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 4786
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5467 5483
spec 4813 112 4814
spec 5484 5 5485
mp 5443 5486 1525
= 112 17
= 127 1
* 17 569
= 5490 1
= 1 112
mp 5414 1525 1525
intro 5493
intro 5494
mp 5416 1525 5495
intro 5496
dne 5497
refl 17
law 5499
subst 5492 17 2542 5498 5500
= 5490 4784
= 619 1238
imp 5503 89
all 5504
imp 5505 89
+ 1243 127
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
imp 2497 5515
imp 5516 89
imp 5517 89
imp 232 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
= 2584 1571
imp 5527 89
all 5528
imp 5529 89
+ 1576 252
= 17 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5530 5536
imp 5537 89
imp 5538 89
imp 2897 5539
imp 5540 89
imp 5541 89
imp 232 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5478 3064
imp 5550 5551
imp 4447 104
imp 2956 5553
all 5554
spec 5555 5 1525
spec 5552 1 5556
= 112 253
imp 5558 89
imp 5526 5559
mp 5526 1525 1525
intro 5561
intro 5562
mp 5560 1525 5563
intro 5564
dne 5565
mp 5526 5557 5566
mp 2508 1525 1525
intro 5568
intro 5569
mp 5416 1525 5570
intro 5571
dne 5572
mp 2508 5567 5573
refl 253
law 5575
subst 5502 5 1 5574 5576
subst 5491 2542 17 5501 5577
mp 5558 1525 1525
intro 5579
intro 5580
mp 5560 1525 5581
intro 5582
dne 5583
subst 5489 253 17 5578 5584
mp 5488 1525 5585
intro 5586
gen 5587
mp 5419 5487 5588
intro 5589
dne 5590
mp 37 1525 5591
intro 5592
gen 5593
mp 5357 5413 5594
intro 5595
dne 5596
intro 5597
intro 5598
gen 5599
gen 5600
intro 5601
gen 5602
mp 5322 5351 5603
gen 5604
mp 1069 5292 5605
intro 5606
imp 5357 89
= 112 2542
imp 5609 89
imp 2508 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
* 620 17
s 5616
= 7 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 5
= 112 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
imp 5630 89
all 5631
= 252 244
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 242 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
all 5642
spec 393 5 1525
spec 5643 1 5644
spec 391 112 5645
= 127 4784
imp 5647 89
imp 5478 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
spec 5651 1 1525
= 127 225
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 223 5659
imp 5660 89
= 569 244
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 242 5666
imp 5667 89
= 569 1077
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 1076 5673
imp 5674 89
imp 5668 5675
imp 1150 5676
all 5677
all 5678
= 169 1155
imp 5680 89
all 5681
imp 5682 89
+ 1160 17
= 127 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
imp 5691 89
imp 5679 5692
imp 5693 89
imp 5694 89
imp 5661 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
spec 2506 17 1525
= 217 2352
imp 5702 89
all 5703
imp 5704 89
* 1 2352
+ 5706 51
= 112 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
* 256 127
s 5715
= 984 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 982
= 252 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
imp 804 5729
imp 981 5730
all 5731
all 5732
imp 5733 5631
imp 5734 89
imp 5735 89
imp 5714 5736
imp 5737 89
spec 5698 5 1525
mp 5714 1525 1525
= 722 1569
imp 5741 89
all 5742
imp 5743 89
= 7 441
imp 5745 89
all 5746
imp 5747 89
* 1 441
+ 5749 5
= 569 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
s 356
* 5758 252
s 5759
= 1072 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 1070
= 569 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5757 5773
imp 5744 5774
* 256 569
s 5776
= 1639 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 1637
= 576 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
imp 585 5790
imp 2592 5791
all 5792
spec 5793 5 1525
spec 5775 1 5794
= 1536 1236
imp 5796 89
all 5797
imp 5798 89
= 722 747
imp 5800 89
all 5801
imp 5802 89
= 1687 5
imp 5804 89
all 5805
imp 5806 89
imp 5807 2006
imp 5803 5808
spec 2019 569 2020
spec 5809 846 5810
mp 981 5811 1525
spec 102 569 1525
mp 5799 5812 5813
mp 1636 5795 5814
mp 804 5815 1525
intro 5816
intro 5817
gen 5818
gen 5819
mp 5733 1525 5820
mp 5630 5821 1525
intro 5822
mp 5735 5740 5823
intro 5824
mp 5738 5739 5825
intro 5826
mp 5700 5701 5827
intro 5828
mp 2508 1525 5829
* 1656 17
s 5831
= 909 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 907
= 112 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
= 619 5832
imp 5846 89
all 5847
imp 5848 89
+ 5837 127
= 112 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5849 5855
imp 5856 89
* 2199 112
s 5858
= 2584 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 252
= 127 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
= 7 5859
imp 5873 89
all 5874
imp 5875 89
+ 5864 5
= 127 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 5489
imp 5872 5885
* 2599 127
s 5887
= 169 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 17
= 252 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
= 7 5888
imp 5902 89
all 5903
imp 5904 89
+ 5893 5
= 252 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 104
imp 5901 5914
all 5915
= 169 441
imp 5917 89
all 5918
imp 5919 89
+ 5749 17
= 569 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5920 5926
imp 5927 89
imp 5757 104
imp 5928 5929
all 5930
all 5931
= 576 519
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 517 5937
imp 5938 89
= 576 674
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 673 5944
imp 5945 89
imp 5946 104
imp 5939 5947
all 5948
all 5949
all 5950
spec 687 17 1525
spec 5951 5 5952
spec 5932 618 5953
spec 5916 112 5954
spec 5886 2542 5955
mp 5857 5956 1525
= 2584 620
imp 5958 89
all 5959
imp 5960 89
= 2662 846
imp 5962 89
all 5963
imp 5964 89
* 846 112
s 5966
= 7 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 5
= 127 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
= 817 5859
imp 5981 89
all 5982
imp 5983 89
+ 5864 815
= 127 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5980 5992
imp 5965 5993
imp 1636 5730
all 5995
spec 5996 127 1525
spec 5994 1 5997
spec 92 618 1525
mp 5961 5998 5999
mp 5630 6000 1525
mp 5845 5957 6001
mp 5609 5830 6002
intro 6003
mp 5612 5654 6004
intro 6005
mp 5653 1525 6006
intro 6007
gen 6008
mp 5632 5646 6009
intro 6010
dne 6011
intro 6012
mp 965 1525 1525
intro 6014
intro 6015
mp 967 1525 6016
intro 6017
dne 6018
mp 965 6013 6019
intro 6020
mp 853 1525 1525
intro 6022
intro 6023
mp 967 1525 6024
intro 6025
dne 6026
mp 853 6021 6027
intro 6028
mp 968 1525 1525
intro 6030
intro 6031
mp 970 1525 6032
intro 6033
dne 6034
mp 968 6029 6035
intro 6036
mp 232 1525 1525
intro 6038
intro 6039
mp 970 1525 6040
intro 6041
dne 6042
mp 232 6037 6043
intro 6044
mp 971 6045 1525
mp 5615 1525 6046
intro 6047
gen 6048
mp 973 1525 6049
intro 6050
dne 6051
mp 5608 1525 6052
intro 6053
gen 6054
mp 976 1525 6055
intro 6056
dne 6057
intro 6058
gen 6059
gen 6060
gen 6061
mp 1039 5607 6062
intro 6063
= 5 51
= 17 51
= 619 2352
imp 6067 89
all 6068
imp 6069 89
+ 5706 127
= 112 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
= 7 2352
imp 6079 89
all 6080
imp 6081 89
+ 5706 5
= 112 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
= 112 1
imp 6090 6091
imp 6078 6092
= 169 2363
imp 6094 89
all 6095
imp 6096 89
* 1 2363
+ 6098 17
= 127 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
= 7 2363
imp 6107 89
all 6108
imp 6109 89
+ 6098 5
= 127 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6110 6116
imp 6117 89
imp 6118 104
imp 6106 6119
all 6120
= 569 519
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 517 6126
imp 6127 89
= 569 674
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 673 6133
imp 6134 89
imp 6135 104
imp 6128 6136
all 6137
all 6138
all 6139
spec 687 5 1525
spec 6140 1 6141
spec 685 0 6142
spec 6121 17 6143
spec 6093 51 6144
mp 937 6145 1525
mp 232 6146 1525
intro 6147
mp 937 1525 1525
intro 6149
intro 6150
mp 939 1525 6151
intro 6152
dne 6153
mp 937 6148 6154
intro 6155
mp 925 1525 1525
intro 6157
intro 6158
mp 939 1525 6159
intro 6160
dne 6161
mp 925 6156 6162
intro 6163
mp 940 1525 1525
intro 6165
intro 6166
mp 942 1525 6167
intro 6168
dne 6169
mp 940 6164 6170
intro 6171
mp 942 1525 6040
intro 6173
dne 6174
mp 232 6172 6175
intro 6176
mp 943 6177 1525
mp 6066 1525 6178
intro 6179
gen 6180
mp 945 1525 6181
intro 6182
dne 6183
mp 6065 1525 6184
intro 6185
gen 6186
mp 948 1525 6187
intro 6188
dne 6189
intro 6190
gen 6191
gen 6192
mp 953 6064 6193
intro 6194
= 2541 112
imp 6196 89
all 6197
imp 6198 89
= 4918 17
spec 6197 59 1525
* 252 69
= 6202 1
* 2420 5
= 6204 1
= 6204 64
refl 4917
law 6207
subst 6206 2456 112 1525 6208
subst 6205 311 17 1525 6209
= 1 6204
* 2420 1
* 252 70
= 6212 6213
* 2464 1
* 569 59
= 6215 6216
all 6217
spec 86 127 1525
spec 6218 5 6219
spec 6214 1 6220
subst 6211 4917 4918 6221 6208
subst 6203 4917 17 6210 6222
mp 6200 6201 6223
intro 6224
mp 6199 1525 6225
intro 6226
gen 6227
mp 314 1525 6228
intro 6229
dne 6230
mp 3923 1525 6231
intro 6232
gen 6233
mp 314 1525 6234
intro 6235
dne 6236
intro 6237
intro 6238
gen 6239
gen 6240
gen 6241
mp 906 6195 6242
intro 6243
imp 977 89
all 6245
imp 6246 89
imp 891 6247
all 6248
imp 949 89
all 6250
imp 6251 89
ind 891
spec 6250 51 1525
mp 287 6254 3906
intro 6255
mp 6252 6253 6256
imp 3135 89
all 6258
imp 6259 89
spec 6258 3480 1525
s 2336
+ 6262 1
= 6263 1658
imp 6264 89
all 6265
imp 6266 89
+ 1663 2336
= 17 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
imp 6275 89
imp 3124 6276
imp 6277 89
imp 6278 89
imp 232 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 1027 6287
* 112 576
s 6289
+ 6290 1
= 6291 859
imp 6292 89
all 6293
imp 6294 89
+ 864 6289
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 1491 6304
imp 6305 89
imp 6306 89
imp 232 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 1099 6315
all 6316
spec 887 17 1525
spec 6317 5 6318
spec 6288 1 6319
mp 845 6320 1525
mp 884 6261 6321
intro 6322
mp 6260 1525 6323
intro 6324
gen 6325
mp 890 1525 6326
intro 6327
dne 6328
intro 6329
gen 6330
mp 6249 6257 6331
gen 6332
mp 893 6244 6333
intro 6334
* 127 569
s 6336
+ 6337 1
= 6338 1658
imp 6339 89
all 6340
imp 6341 89
+ 1663 6336
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6342 6348
imp 6349 89
imp 6350 89
imp 3124 6351
imp 6352 89
imp 6353 89
imp 232 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
* 252 576
s 6363
+ 6364 1
= 6365 2201
imp 6366 89
all 6367
imp 6368 89
+ 2206 6363
= 17 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 89
imp 2552 6378
imp 6379 89
imp 6380 89
imp 232 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
= 7 438
imp 6390 89
all 6391
imp 6392 89
* 1 438
+ 6394 5
= 569 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
imp 6402 251
imp 2195 6403
all 6404
all 6405
imp 6406 89
imp 6377 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 585 251
imp 2592 6415
all 6416
all 6417
imp 6418 89
imp 5455 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
= 780 749
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 746 6432
imp 6433 89
imp 6434 251
imp 740 6435
all 6436
all 6437
imp 6438 89
imp 736 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
all 6447
all 6448
spec 772 5 1525
spec 6449 1 6450
spec 770 356 6451
spec 6427 3302 6452
* 569 747
s 6454
+ 6455 1
= 6456 2601
imp 6457 89
all 6458
imp 6459 89
+ 2606 6454
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6460 6466
imp 6467 89
imp 6468 89
imp 2595 6469
imp 6470 89
imp 6471 89
imp 232 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
* 576 780
s 6481
+ 6482 1
= 6483 2677
imp 6484 89
all 6485
imp 6486 89
+ 2682 6481
= 17 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6494 89
imp 6495 89
imp 2674 6496
imp 6497 89
imp 6498 89
imp 232 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
= 112 225
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 223 6512
imp 6513 89
= 252 1644
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 1643 6519
imp 6520 89
imp 5639 6521
imp 2592 6522
all 6523
all 6524
= 112 6461
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6460 6530
imp 6531 89
imp 6532 89
imp 6525 6533
imp 6534 89
imp 6535 89
imp 6514 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
spec 6505 5 1525
spec 6539 1 1525
= 217 2363
imp 6544 89
all 6545
imp 6546 89
+ 6098 51
= 127 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6547 6553
imp 6554 89
= 289 846
imp 6556 89
all 6557
imp 6558 89
= 289 1236
imp 6560 89
all 6561
imp 6562 89
= 7 2443
imp 6564 89
all 6565
imp 6566 89
* 1 2443
+ 6568 5
= 252 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
imp 6576 6090
imp 6563 6577
spec 6405 0 1525
spec 6578 51 6579
spec 293 252 1525
mp 6559 6580 6581
mp 6555 6582 1525
mp 232 1525 6583
= 5 576
imp 6585 89
* 256 252
s 6587
= 1072 6588
imp 6589 89
all 6590
imp 6591 89
* 1 6588
+ 6593 1070
= 569 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
+ 256 1
= 6602 1569
imp 6603 89
all 6604
imp 6605 89
+ 5758 1
= 6607 1719
imp 6608 89
all 6609
imp 6610 89
* 5758 569
s 6612
= 7 6613
imp 6614 89
all 6615
imp 6616 89
* 1 6613
+ 6618 5
= 576 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
* 5758 127
s 6627
= 7 6628
imp 6629 89
all 6630
imp 6631 89
* 1 6628
+ 6633 5
= 252 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
imp 6626 6641
imp 6611 6642
* 1 747
imp 756 6402
imp 2671 6645
all 6646
spec 6647 6 1525
spec 6643 6644 6648
= 6607 6
imp 6650 89
all 6651
imp 6652 89
imp 2006 6653
spec 175 6 1525
spec 6654 576 6655
mp 1150 6656 1525
mp 6606 6649 6657
= 722 780
imp 6659 89
all 6660
imp 6661 89
* 356 569
s 6663
= 7 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 5
= 576 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
= 1639 6613
imp 6678 89
all 6679
imp 6680 89
+ 6618 1637
= 576 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6681 6687
imp 6688 89
imp 6677 6689
imp 6662 6690
* 256 576
s 6692
= 1219 6693
imp 6694 89
all 6695
imp 6696 89
* 1 6693
+ 6698 1217
= 747 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6697 6704
imp 6705 89
imp 756 6706
imp 1548 6707
all 6708
spec 6709 5 1525
spec 6691 1 6710
mp 1150 6711 1525
all 6647
imp 2721 790
all 6714
all 6715
= 722 1719
imp 6717 89
all 6718
imp 6719 89
imp 681 6677
imp 6720 6721
imp 6716 6722
s 1549
= 169 6724
imp 6725 89
all 6726
imp 6727 89
* 168 780
s 6729
= 7 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 5
= 1544 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
imp 6743 756
imp 6728 6744
all 6745
all 6746
imp 6402 756
imp 2671 6748
imp 6747 6749
all 6750
* 168 1544
s 6752
= 7 6753
imp 6754 89
all 6755
imp 6756 89
* 1 6753
+ 6758 5
= 1216 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6757 6764
imp 6765 89
imp 6766 789
imp 568 6767
all 6768
all 6769
imp 585 789
imp 797 6771
imp 6770 6772
all 6773
all 6774
* 168 1216
s 6776
= 7 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 5
= 1549 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
= 1544 578
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 575 6795
imp 6796 89
imp 6790 6797
imp 568 6798
all 6799
all 6800
= 747 700
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 698 6806
imp 6807 89
imp 6808 6743
imp 797 6809
imp 6801 6810
all 6811
all 6812
all 6813
* 168 1549
s 6815
= 7 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 5
= 1699 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6829 585
imp 568 6830
all 6831
all 6832
imp 804 6766
imp 797 6834
imp 6833 6835
all 6836
all 6837
all 6838
all 6839
= 1809 782
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 779 6845
imp 6846 89
imp 6847 585
imp 568 6848
all 6849
all 6850
= 1549 578
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 575 6856
imp 6857 89
imp 804 6858
imp 797 6859
imp 6851 6860
all 6861
all 6862
all 6863
all 6864
all 6865
spec 813 252 1525
spec 6866 127 6867
spec 6840 112 6868
spec 6814 17 6869
spec 6775 1236 6870
spec 6751 5 6871
spec 6723 1 6872
mp 6713 6873 1525
mp 2195 6874 1525
mp 251 6875 1525
mp 6402 6712 6876
mp 6601 6658 6877
intro 6878
= 25 747
imp 6880 89
all 6881
imp 6882 89
imp 3064 89
imp 6884 2006
imp 121 6885
spec 210 5 1525
spec 6886 576 6887
= 722 6
imp 6889 89
all 6890
imp 6891 89
imp 6892 121
spec 325 5 1525
spec 6893 576 6894
mp 2195 6895 1525
mp 6883 6888 6896
mp 6586 6897 1525
mp 1150 6879 6898
mp 1084 1525 6899
intro 6900
* 17 1544
s 6902
+ 6903 1
s 6
* 6905 127
s 6906
= 6904 6907
imp 6908 89
all 6909
imp 6910 89
* 1 6907
+ 6912 6902
= 252 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6911 6918
imp 6919 89
subst 3183 5 576 1525 3191
* 2725 127
s 6922
= 1639 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 1637
= 252 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
* 1569 112
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 127 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
= 2712 6938
imp 6952 89
all 6953
imp 6954 89
+ 6943 576
= 127 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
+ 1569 1
* 1719 127
s 6965
= 6964 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 747
= 252 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
= 7 6966
imp 6980 89
all 6981
imp 6982 89
+ 6971 5
= 252 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6983 6989
imp 6990 89
= 576 1
imp 6991 6992
imp 6979 6993
* 2667 252
s 6995
= 169 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 17
= 569 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
= 7 6996
imp 7010 89
all 7011
imp 7012 89
+ 7001 5
= 569 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7013 7019
imp 7020 89
imp 7021 104
imp 7009 7022
all 7023
= 169 6664
imp 7025 89
all 7026
imp 7027 89
+ 6669 17
= 576 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7028 7034
imp 7035 89
imp 6677 104
imp 7036 7037
all 7038
all 7039
= 747 519
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 517 7045
imp 7046 89
= 747 674
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 673 7052
imp 7053 89
imp 7054 104
imp 7047 7055
all 7056
all 7057
all 7058
spec 687 112 1525
spec 7059 17 7060
spec 7040 576 7061
spec 7024 569 7062
spec 6994 1 7063
* 1569 252
s 7065
= 2712 7066
imp 7067 89
all 7068
imp 7069 89
* 1 7066
+ 7071 576
= 569 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 7070 7077
imp 7078 89
= 6964 1569
imp 7080 89
all 7081
imp 7082 89
+ 1719 1
= 7084 1719
imp 7085 89
all 7086
imp 7087 89
* 1719 569
s 7089
= 7 7090
imp 7091 89
all 7092
imp 7093 89
* 1 7090
+ 7095 5
= 576 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7094 7101
imp 7102 89
imp 7103 6991
imp 7088 7104
spec 6647 576 1525
spec 7105 569 7106
spec 92 1236 1525
mp 7083 7107 7108
mp 7079 7109 1525
mp 6963 7064 7110
= 169 482
imp 7112 89
all 7113
imp 7114 89
* 1 482
+ 7116 17
= 252 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
subst 7124 5 576 1525 1525
mp 6951 7111 7125
subst 6936 569 1 7126 1525
subst 6920 576 5 6921 7127
mp 1084 1525 7128
intro 7129
mp 6586 6901 7130
intro 7131
dne 7132
intro 7133
intro 7134
gen 7135
gen 7136
mp 2552 1525 7137
mp 6377 7138 1525
intro 7139
mp 6380 6584 7140
intro 7141
mp 6383 6543 7142
intro 7143
mp 6541 6542 7144
intro 7145
intro 7146
mp 6406 1525 1525
intro 7148
intro 7149
mp 6408 1525 7150
intro 7151
dne 7152
mp 6406 7147 7153
intro 7154
mp 6377 1525 1525
intro 7156
intro 7157
mp 6408 1525 7158
intro 7159
dne 7160
mp 6377 7155 7161
intro 7162
mp 6409 7163 1525
mp 6507 1525 7164
intro 7165
gen 7166
mp 6411 1525 7167
intro 7168
dne 7169
mp 6480 1525 7170
intro 7171
gen 7172
mp 6414 6453 7173
intro 7174
dne 7175
intro 7176
mp 736 1525 1525
intro 7178
intro 7179
mp 835 1525 7180
intro 7181
dne 7182
mp 736 7177 7183
intro 7184
mp 833 1525 1525
intro 7186
intro 7187
mp 835 1525 7188
intro 7189
dne 7190
mp 833 7185 7191
intro 7192
mp 836 1525 1525
intro 7194
intro 7195
mp 838 1525 7196
intro 7197
dne 7198
mp 836 7193 7199
intro 7200
mp 838 1525 6040
intro 7202
dne 7203
mp 232 7201 7204
intro 7205
mp 839 7206 1525
mp 6389 1525 7207
intro 7208
gen 7209
mp 841 1525 7210
intro 7211
dne 7212
mp 6362 1525 7213
intro 7214
gen 7215
mp 844 1525 7216
intro 7217
dne 7218
intro 7219
gen 7220
gen 7221
gen 7222
mp 888 6335 7223
intro 7224
* 356 576
s 7226
= 7 7227
imp 7228 89
all 7229
imp 7230 89
* 1 7227
+ 7232 5
= 747 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7231 7238
imp 7239 89
imp 7240 89
all 7241
imp 789 89
all 7243
imp 7244 89
= 1544 244
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 242 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
all 7255
spec 393 569 1525
spec 7256 252 7257
spec 7245 5 7258
= 169 7227
imp 7260 89
all 7261
imp 7262 89
+ 7232 17
= 747 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
* 618 747
s 7272
= 7 7273
imp 7274 89
all 7275
imp 7276 89
* 1 7273
+ 7278 5
= 780 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7277 7284
imp 7285 89
* 618 569
s 7287
= 169 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 17
= 576 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
= 7 7288
imp 7302 89
all 7303
imp 7304 89
+ 7293 5
= 576 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 104
imp 7301 7314
* 620 576
s 7316
= 169 7317
imp 7318 89
all 7319
imp 7320 89
* 1 7317
+ 7322 17
= 747 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
= 7 7317
imp 7331 89
all 7332
imp 7333 89
+ 7322 5
= 747 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7334 7340
imp 7341 89
imp 7342 104
imp 7330 7343
all 7344
* 356 747
s 7346
= 169 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 17
= 780 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
= 7 7347
imp 7361 89
all 7362
imp 7363 89
+ 7352 5
= 780 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7364 7370
imp 7371 89
imp 7372 104
imp 7360 7373
all 7374
all 7375
= 1544 519
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 517 7381
imp 7382 89
= 1544 674
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 673 7388
imp 7389 89
imp 7390 104
imp 7383 7391
all 7392
all 7393
all 7394
spec 687 252 1525
spec 7395 127 7396
spec 7376 17 7397
spec 7345 1 7398
spec 7315 5 7399
= 619 252
imp 7401 89
all 7402
imp 7403 89
imp 7286 7313
imp 7404 7405
imp 740 6744
all 7407
spec 7408 17 1525
spec 7406 1 7409
mp 1632 7410 1525
mp 7240 7411 1525
mp 5757 7400 7412
mp 5928 7413 1525
subst 7286 1 5 7414 1525
mp 7271 1525 7415
intro 7416
gen 7417
mp 7242 7259 7418
intro 7419
dne 7420
intro 7421
intro 7422
intro 7423
gen 7424
gen 7425
gen 7426
gen 7427
gen 7428
gen 7429
gen 7430
mp 814 7225 7431
intro 7432
imp 421 341
imp 302 7434
all 7435
+ 252 17
+ 7437 1
= 7438 5
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
imp 7445 89
imp 302 7446
imp 7447 89
imp 7448 89
all 7449
+ 569 112
+ 7451 1
= 7452 5
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 344 7457
imp 7458 89
imp 7459 89
imp 302 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
spec 354 113 1525
spec 7465 5 7466
imp 789 251
imp 981 7468
all 7469
all 7470
imp 7471 89
imp 1051 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 756 707
imp 740 7481
all 7482
all 7483
imp 7484 89
all 7485
= 8 252
imp 7487 89
all 7488
imp 7489 89
imp 7490 341
imp 302 7491
all 7492
= 1203 5
imp 7494 89
all 7495
imp 7496 89
imp 789 707
imp 981 7498
all 7499
all 7500
imp 7501 89
all 7502
imp 7503 89
imp 7497 7504
imp 7493 7505
imp 302 7506
= 1536 5
imp 7508 89
all 7509
imp 7510 89
imp 6743 707
imp 568 7512
all 7513
all 7514
imp 7515 89
all 7516
imp 7517 89
imp 7511 7518
imp 344 7519
imp 302 7520
all 7521
= 1216 578
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 575 7527
imp 7528 89
imp 7529 707
imp 568 7530
all 7531
all 7532
imp 7533 89
all 7534
imp 7535 89
imp 5807 7536
imp 344 7537
imp 302 7538
all 7539
all 7540
spec 720 127 1525
spec 7541 112 7542
spec 7522 17 7543
spec 7507 1 7544
mp 302 7545 1525
mp 7436 7546 1525
= 2859 7437
imp 7548 89
all 7549
imp 7550 89
= 1203 7451
imp 7552 89
all 7553
imp 7554 89
imp 7456 7497
imp 7555 7556
= 1536 17
imp 7558 89
all 7559
imp 7560 89
imp 108 7511
imp 7561 7562
all 7563
spec 125 127 1525
spec 7564 5049 7565
spec 7557 1 7566
= 5049 5049
spec 7549 5 1525
refl 5049
law 7570
mp 7568 7569 7571
intro 7572
mp 7551 7567 7573
mp 7442 7574 1525
mp 3029 7547 7575
imp 6743 251
imp 1150 7577
all 7578
all 7579
imp 7580 89
imp 3950 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
s 3232
= 619 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 127
= 5 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
= 127 6395
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 6393 7608
imp 7609 89
= 112 6395
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 6393 7615
imp 7616 89
imp 7610 7617
imp 981 7618
all 7619
all 7620
imp 7621 89
imp 7603 7622
imp 7623 89
imp 7624 89
all 7625
imp 7490 473
imp 302 7627
all 7628
= 8 569
imp 7630 89
all 7631
imp 7632 89
imp 7633 554
imp 302 7634
all 7635
* 846 127
s 7637
= 169 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 17
= 5 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
= 252 578
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 575 7656
imp 7657 89
imp 7658 592
imp 1150 7659
all 7660
all 7661
imp 7662 89
imp 7651 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 337 7668
imp 7636 7669
imp 550 7670
imp 337 425
imp 302 7672
all 7673
= 5 5921
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 5920 7679
imp 7680 89
= 569 749
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 746 7686
imp 7687 89
= 112 749
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 746 7693
imp 7694 89
imp 7688 7695
imp 568 7696
all 7697
all 7698
imp 7699 89
imp 7681 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 421 7705
imp 7674 7706
imp 417 7707
all 7708
spec 608 1 1525
spec 607 5 7710
spec 7709 112 7711
spec 7671 17 7712
mp 298 7713 1525
mp 7629 7714 1525
= 7452 17
imp 7716 89
all 7717
imp 7718 89
= 113 7451
imp 7720 89
all 7721
imp 7722 89
+ 576 127
= 128 7724
imp 7725 89
all 7726
imp 7727 89
+ 7724 1
= 7729 5
imp 7730 89
all 7731
imp 7732 89
imp 7733 692
imp 7728 7734
spec 3032 7437 3033
spec 7735 5 7736
+ 17 252
= 7738 7437
spec 7721 252 1525
spec 5002 252 5003
mp 7739 7740 7741
intro 7742
mp 7723 7737 7743
mp 7719 7744 1525
mp 117 7715 7745
imp 6766 251
imp 1215 7747
all 7748
all 7749
imp 7750 89
imp 3982 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
spec 7757 1 1525
imp 789 7617
imp 981 7761
all 7762
all 7763
imp 7764 89
imp 7603 7765
imp 7766 89
spec 7584 17 1525
mp 7603 1525 1525
= 252 6670
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 6668 7774
imp 7775 89
= 127 6670
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 6668 7781
imp 7782 89
imp 7776 7783
imp 5803 7784
= 252 749
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 746 7790
imp 7791 89
imp 7688 7792
imp 1215 7793
all 7794
spec 7795 5 1525
spec 7785 1 7796
mp 981 7797 1525
* 356 780
s 7799
= 7 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 5
= 1544 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
imp 7813 7776
imp 5803 7814
imp 6766 7688
imp 1215 7816
all 7817
spec 7818 5 1525
spec 7815 1 7819
mp 981 7820 1525
mp 789 7821 1525
mp 7610 7798 7822
intro 7823
intro 7824
gen 7825
gen 7826
mp 7764 7769 7827
intro 7828
mp 7767 7768 7829
intro 7830
mp 7586 7760 7831
intro 7832
intro 7833
mp 7621 1525 1525
intro 7835
intro 7836
mp 7623 1525 7837
intro 7838
dne 7839
mp 7621 7834 7840
intro 7841
intro 7769
intro 7843
mp 7623 1525 7844
intro 7845
dne 7846
mp 7603 7842 7847
intro 7848
mp 7624 7849 1525
mp 7759 1525 7850
intro 7851
gen 7852
mp 7626 7746 7853
intro 7854
dne 7855
mp 7589 1525 7856
intro 7857
gen 7858
mp 7486 7576 7859
intro 7860
dne 7861
intro 7862
mp 7442 1525 1525
intro 7864
intro 7865
mp 7444 1525 7866
intro 7867
dne 7868
mp 7442 7863 7869
intro 7870
mp 7436 1525 1525
intro 7872
intro 7873
mp 7444 1525 7874
intro 7875
dne 7876
mp 7436 7871 7877
intro 7878
mp 7445 1525 1525
intro 7880
intro 7881
mp 7447 1525 7882
intro 7883
dne 7884
mp 7445 7879 7885
intro 7886
mp 302 1525 1525
intro 7888
intro 7889
mp 7447 1525 7890
intro 7891
dne 7892
mp 302 7887 7893
intro 7894
mp 7448 7895 1525
mp 7480 1525 7896
intro 7897
gen 7898
mp 7450 7467 7899
intro 7900
dne 7901
gen 7902
gen 7903
gen 7904
gen 7905
mp 773 7433 7906
intro 7907
= 169 127
imp 7909 89
all 7910
imp 7911 89
imp 756 7617
imp 7912 7913
all 7914
all 7915
imp 7916 89
all 7917
imp 7918 89
imp 337 7919
all 7920
spec 7920 5 1525
mp 2463 7922 2533
intro 7923
= 169 618
imp 7925 89
all 7926
imp 7927 89
imp 7928 7913
all 7929
all 7930
imp 7931 89
all 7932
imp 7933 89
imp 480 7934
imp 7920 7935
all 7936
imp 236 708
all 7938
all 7939
imp 7940 89
all 7941
imp 7942 89
imp 1998 7943
ind 7920
= 0 244
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 242 7950
imp 7951 89
imp 6402 7952
imp 236 7953
all 7954
all 7955
spec 7941 0 1525
mp 236 2022 1525
mp 1998 7958 2107
mp 1993 1994 7959
intro 7960
dne 7961
intro 7962
intro 7963
gen 7964
gen 7965
mp 7956 7957 7966
intro 7967
intro 7968
mp 7944 7945 7969
mp 337 1525 1525
= 169 620
imp 7972 89
all 7973
imp 7974 89
imp 789 592
imp 7975 7976
all 7977
all 7978
imp 7979 89
all 7980
imp 7981 89
imp 6677 89
all 7983
imp 756 89
all 7985
imp 7986 89
= 780 244
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 242 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
all 7997
spec 393 252 1525
spec 7998 127 7999
spec 7987 5 8000
imp 6743 7695
imp 850 8002
all 8003
all 8004
imp 8005 89
all 8006
imp 8007 89
* 618 252
s 8009
= 169 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 17
= 5 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
imp 7792 7695
imp 740 8024
all 8025
all 8026
imp 8027 89
imp 8023 8028
imp 8029 89
imp 8030 89
all 8031
imp 7490 1480
imp 302 8033
all 8034
* 620 569
s 8036
= 169 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 17
= 5 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
= 569 782
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 779 8055
imp 8056 89
= 112 782
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 779 8062
imp 8063 89
imp 8057 8064
imp 981 8065
all 8066
all 8067
imp 8068 89
imp 8050 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 7490 8074
imp 8035 8075
imp 1454 8076
imp 337 1889
imp 302 8078
all 8079
= 5 7264
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 7263 8085
imp 8086 89
= 576 6736
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 6734 8092
imp 8093 89
= 112 6736
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 6734 8099
imp 8100 89
imp 8094 8101
imp 568 8102
all 8103
all 8104
imp 8105 89
imp 8087 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 7633 8111
imp 8080 8112
imp 2583 8113
all 8114
= 747 578
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 575 8120
imp 8121 89
imp 8122 592
imp 568 8123
all 8124
all 8125
imp 8126 89
imp 564 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 337 8132
imp 557 8133
imp 550 8134
all 8135
all 8136
spec 608 5 1525
spec 8137 112 8138
spec 8115 17 8139
spec 8077 1 8140
mp 417 8141 1525
= 8 576
imp 8143 89
all 8144
imp 8145 89
imp 8146 1480
imp 302 8147
spec 8148 1 1525
mp 302 8149 1525
= 128 569
imp 8151 89
all 8152
imp 8153 89
imp 3029 108
imp 1782 8155
spec 125 1 1525
spec 124 112 8157
spec 8156 252 8158
mp 421 8159 1525
mp 8154 8160 1525
mp 7633 8150 8161
intro 8162
intro 8163
gen 8164
mp 428 8142 8165
= 1536 127
imp 8167 89
all 8168
imp 8169 89
imp 5807 108
imp 6883 8171
spec 124 569 8157
spec 8172 112 8173
* 618 576
s 8175
= 7 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 5
= 747 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
= 8 747
imp 8190 89
all 8191
imp 8192 89
imp 8189 8193
= 8 780
imp 8195 89
all 8196
imp 8197 89
imp 789 8198
all 8199
= 8 1544
imp 8201 89
all 8202
imp 8203 89
imp 7252 8204
all 8205
all 8206
spec 613 569 1525
spec 8207 252 8208
spec 8200 17 8209
spec 8194 1 8210
mp 6677 8211 1525
mp 8146 8174 8212
mp 8170 8213 1525
mp 421 8166 8214
imp 6766 8064
imp 1636 8216
all 8217
all 8218
imp 8219 89
all 8220
imp 8221 89
spec 8220 1 1525
= 5 252
imp 8224 89
= 722 576
imp 8226 89
all 8227
imp 8228 89
= 569 7365
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 7364 8234
imp 8235 89
= 127 7365
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 7364 8241
imp 8242 89
imp 8236 8243
imp 8229 8244
= 252 6736
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 6734 8250
imp 8251 89
imp 8094 8252
imp 1150 8253
all 8254
spec 8255 5 1525
spec 8245 1 8256
mp 740 8257 1525
* 356 1544
s 8259
= 7 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 5
= 1216 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
imp 8273 8236
imp 8229 8274
imp 6790 8094
imp 1150 8276
all 8277
spec 8278 5 1525
spec 8275 1 8279
mp 740 8280 1525
mp 6743 8281 1525
mp 7792 8258 8282
intro 8283
= 25 569
imp 8285 89
all 8286
imp 8287 89
spec 6886 252 6887
spec 6893 252 6894
mp 850 8290 1525
mp 8288 8289 8291
mp 8225 8292 1525
mp 740 8284 8293
mp 7695 1525 8294
intro 8295
* 6 747
s 8297
= 169 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 17
= 127 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
subst 3183 5 252 1525 3191
* 846 780
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 1544 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
* 1236 747
s 8328
= 7 8329
imp 8330 89
all 8331
imp 8332 89
* 1 8329
+ 8334 5
= 127 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8333 8340
imp 8341 89
= 619 8314
imp 8343 89
all 8344
imp 8345 89
+ 8319 127
= 1544 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8346 8352
imp 8353 89
* 1236 1544
s 8355
= 2584 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 252
= 1216 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
= 7 8356
imp 8370 89
all 8371
imp 8372 89
+ 8361 5
= 1216 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 5489
imp 8369 8382
* 1569 1216
s 8384
= 169 8385
imp 8386 89
all 8387
imp 8388 89
* 1 8385
+ 8390 17
= 1549 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8389 8396
imp 8397 89
= 7 8385
imp 8399 89
all 8400
imp 8401 89
+ 8390 5
= 1549 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8402 8408
imp 8409 89
imp 8410 104
imp 8398 8411
all 8412
* 356 1549
s 8414
= 169 8415
imp 8416 89
all 8417
imp 8418 89
* 1 8415
+ 8420 17
= 1699 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8419 8426
imp 8427 89
= 7 8415
imp 8429 89
all 8430
imp 8431 89
+ 8420 5
= 1699 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
imp 8440 104
imp 8428 8441
all 8442
all 8443
= 1809 519
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 517 8449
imp 8450 89
= 1809 674
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 673 8456
imp 8457 89
imp 8458 104
imp 8451 8459
all 8460
all 8461
all 8462
spec 687 780 1525
spec 8463 747 8464
spec 8444 252 8465
spec 8413 112 8466
spec 8383 1 8467
mp 8354 8468 1525
mp 8327 8469 1525
subst 8342 112 1 8470 1525
intro 8471
* 6 1544
s 8473
= 169 8474
imp 8475 89
all 8476
imp 8477 89
* 1 8474
+ 8479 17
= 1216 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8478 8485
imp 8486 89
= 1 569
refl 252
law 8489
subst 8488 252 5 8312 8490
subst 8487 5 252 8491 1525
mp 8327 8472 8492
subst 8311 252 5 8312 8493
mp 7695 1525 8494
intro 8495
mp 8225 8296 8496
intro 8497
dne 8498
intro 8499
intro 8500
gen 8501
gen 8502
mp 8005 8223 8503
intro 8504
intro 8505
mp 8027 1525 1525
intro 8507
intro 8508
mp 8029 1525 8509
intro 8510
dne 8511
mp 8027 8506 8512
intro 8513
mp 8023 1525 1525
intro 8515
intro 8516
mp 8029 1525 8517
intro 8518
dne 8519
mp 8023 8514 8520
intro 8521
mp 8030 8522 1525
mp 8222 1525 8523
intro 8524
gen 8525
mp 8032 8215 8526
intro 8527
dne 8528
mp 8008 1525 8529
intro 8530
gen 8531
mp 7984 8001 8532
intro 8533
dne 8534
mp 7982 1525 8535
intro 8536
gen 8537
mp 7918 7971 8538
intro 8539
dne 8540
intro 8541
= 25 168
imp 8543 89
all 8544
imp 8545 89
imp 186 108
imp 8546 8547
spec 124 193 8157
spec 8548 17 8549
spec 102 1 1525
mp 102 8550 8551
mp 480 8552 1525
mp 337 8542 8553
intro 8554
intro 8555
gen 8556
mp 7937 7970 8557
mp 7921 7924 8558
intro 8559
intro 8560
intro 8561
gen 8562
gen 8563
gen 8564
gen 8565
mp 721 7908 8566
intro 8567
+ 527 5
= 8569 252
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 673 8574
imp 8575 89
+ 527 17
= 8577 252
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 517 8582
imp 8583 89
= 722 8010
imp 8585 89
all 8586
imp 8587 89
* 8010 1
+ 8589 112
= 8590 569
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8588 8595
imp 8596 89
= 7 8010
imp 8598 89
all 8599
imp 8600 89
+ 8589 5
= 8602 569
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8601 8607
imp 8608 89
imp 8609 3064
imp 8597 8610
* 8037 1
+ 8612 17
= 8613 576
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8041 8618
imp 8619 89
= 7 8037
imp 8621 89
all 8622
imp 8623 89
+ 8612 5
= 8625 576
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 104
imp 8620 8633
all 8634
= 644 747
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 643 8640
imp 8641 89
= 362 747
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 360 8647
imp 8648 89
imp 8649 104
imp 8642 8650
all 8651
all 8652
spec 663 127 1525
spec 8653 237 8654
spec 8635 5 8655
spec 8611 1 8656
+ 8015 5
= 569 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8601 8663
imp 8664 89
imp 8665 8609
* 571 1
+ 8667 5
= 8668 576
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 575 8673
imp 8674 89
imp 585 8675
all 8676
= 747 244
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 242 8682
imp 8683 89
= 376 747
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 242 8689
imp 8690 89
imp 8684 8691
all 8692
all 8693
spec 668 127 1525
spec 8694 112 8695
spec 8677 17 8696
spec 8666 5 8697
mp 526 8698 1525
mp 8584 8657 8699
spec 8666 1 8697
mp 681 8701 1525
mp 8576 8700 8702
intro 8703
intro 8704
gen 8705
gen 8706
gen 8707
gen 8708
gen 8709
mp 688 8568 8710
intro 8711
mp 242 1525 1525
intro 8713
intro 8714
mp 250 1525 8715
intro 8716
dne 8717
mp 242 1525 8718
mp 248 1525 1525
intro 8720
intro 8721
mp 250 1525 8722
intro 8723
dne 8724
spec 8579 1 1525
* 485 5
+ 8727 17
= 8728 1
refl 127
law 8730
subst 1482 127 244 1525 8731
= 8728 42
= 527 518
spec 66 238 1525
spec 8734 1 8735
refl 376
law 8737
subst 8733 375 243 8736 8738
subst 8729 244 127 8732 8739
mp 377 8726 8740
intro 8741
mp 8581 1525 8742
intro 8743
gen 8744
mp 247 8725 8745
intro 8746
dne 8747
mp 380 8719 8748
intro 8749
intro 8750
gen 8751
gen 8752
gen 8753
gen 8754
mp 669 8712 8755
intro 8756
imp 630 89
all 8758
+ 625 17
= 626 8760
= 3484 5001
= 127 112
imp 8762 8763
= 4981 13
= 252 5
imp 8765 8766
all 8767
spec 46 112 1525
spec 8768 17 8769
spec 8764 625 8770
+ 5616 127
= 8772 1
= 569 1
* 620 1
+ 8775 112
+ 5616 112
= 8776 8777
imp 337 3064
imp 121 8779
spec 214 5 1525
spec 8780 1 8781
= 722 620
imp 8783 89
all 8784
imp 8785 89
= 619 846
imp 8787 89
all 8788
imp 8789 89
+ 1001 112
= 8791 569
+ 8775 127
= 8793 569
imp 8794 204
imp 8792 8795
imp 8790 8796
= 2584 1236
imp 8798 89
all 8799
imp 8800 89
+ 1154 127
= 8802 576
* 846 1
+ 8804 252
= 8805 576
imp 8806 204
imp 8803 8807
imp 8801 8808
all 8809
= 2662 1569
imp 8811 89
all 8812
imp 8813 89
+ 1237 252
= 8815 747
* 1236 1
+ 8817 17
= 8818 747
imp 8819 204
imp 8816 8820
imp 8814 8821
all 8822
all 8823
= 619 1719
imp 8825 89
all 8826
imp 8827 89
+ 1570 112
= 8829 780
* 1569 1
+ 8831 17
= 8832 780
imp 8833 204
imp 8830 8834
imp 8828 8835
all 8836
all 8837
all 8838
= 626 1544
= 629 1544
imp 8841 204
imp 8840 8842
imp 624 8843
all 8844
all 8845
all 8846
all 8847
spec 638 252 1525
spec 8848 127 8849
spec 8839 17 8850
spec 8824 112 8851
spec 8810 1 8852
spec 8797 5 8853
mp 8786 8854 1525
mp 630 8855 1525
mp 627 8856 1525
mp 108 8782 8857
= 2584 846
imp 8859 89
all 8860
imp 8861 89
= 8772 569
= 8776 569
imp 8864 337
imp 8863 8865
imp 8862 8866
= 2662 1236
imp 8868 89
all 8869
imp 8870 89
+ 1154 252
= 8872 576
+ 8804 127
= 8874 576
imp 8875 204
imp 8873 8876
imp 8871 8877
all 8878
= 2712 1569
imp 8880 89
all 8881
imp 8882 89
+ 1237 569
= 8884 747
imp 8885 8820
imp 8883 8886
all 8887
all 8888
spec 8839 112 8850
spec 8889 17 8890
spec 8879 5 8891
spec 8867 1 8892
mp 624 8893 1525
mp 627 8894 1525
mp 630 8895 1525
mp 204 8858 8896
subst 3183 5 1 8897 3191
subst 2305 1 5 8898 2307
refl 8760
law 8900
subst 8778 5 1 8899 8901
= 1 8791
refl 629
law 8904
subst 8903 629 252 1525 8905
subst 8774 629 8760 8902 8906
subst 8773 252 8760 8907 1525
mp 8761 8771 8908
mp 5488 1525 8909
intro 8910
gen 8911
mp 8759 1525 8912
intro 8913
dne 8914
mp 37 1525 8915
intro 8916
gen 8917
mp 647 1525 8918
intro 8919
dne 8920
intro 8921
mp 655 1525 1525
intro 8923
intro 8924
mp 657 1525 8925
intro 8926
dne 8927
mp 655 8922 8928
intro 8929
mp 360 1525 1525
intro 8931
intro 8932
mp 657 1525 8933
intro 8934
dne 8935
mp 360 8930 8936
intro 8937
mp 658 8938 1525
intro 8939
mp 648 1525 1525
intro 8941
intro 8942
mp 650 1525 8943
intro 8944
dne 8945
mp 648 8940 8946
intro 8947
mp 643 1525 1525
intro 8949
intro 8950
mp 650 1525 8951
intro 8952
dne 8953
mp 643 8948 8954
intro 8955
mp 651 8956 1525
intro 8957
intro 8958
gen 8959
gen 8960
gen 8961
gen 8962
mp 664 8757 8963
intro 8964
s 8772
+ 8966 1
= 8967 8772
imp 8968 89
all 8969
imp 8970 89
spec 181 626 1525
+ 8791 1
= 8973 8772
imp 8974 89
all 8975
imp 8976 89
= 8967 8791
imp 8978 89
all 8979
imp 8980 89
+ 5966 252
s 8982
+ 8983 1
+ 3531 127
= 8984 8985
imp 8986 89
all 8987
imp 8988 89
+ 8985 1
= 8990 5
imp 8991 89
all 8992
imp 8993 89
= 8984 5
imp 8995 89
all 8996
imp 8997 89
imp 8994 8998
imp 8989 8999
* 1236 127
+ 9001 569
s 9002
+ 9003 1
= 9004 17
imp 9005 89
all 9006
imp 9007 89
= 9004 5
imp 9009 89
all 9010
imp 9011 89
imp 108 9012
imp 9008 9013
all 9014
s 626
spec 125 9016 1525
spec 9015 629 9017
spec 9000 626 9018
+ 5616 620
+ 9020 1
= 9021 8791
imp 9022 89
all 9023
imp 9024 89
= 8967 9020
imp 9026 89
all 9027
imp 9028 89
+ 5966 846
= 8984 9030
imp 9031 89
all 9032
imp 9033 89
+ 9030 1
= 9035 5
imp 9036 89
all 9037
imp 9038 89
imp 9039 8998
imp 9034 9040
+ 625 618
spec 9015 9042 9017
spec 9041 629 9043
+ 5616 618
+ 9045 1
= 9046 9020
imp 9047 89
all 9048
imp 9049 89
= 8967 9045
imp 9051 89
all 9052
imp 9053 89
+ 5966 620
= 8984 9055
imp 9056 89
all 9057
imp 9058 89
+ 9055 1
= 9060 5
imp 9061 89
all 9062
imp 9063 89
imp 9064 8998
imp 9059 9065
+ 625 356
spec 9015 9067 9017
spec 9066 9042 9068
= 9016 9067
= 8966 1
imp 9071 8998
spec 110 9016 1525
spec 9072 9067 9073
= 1 9045
addS 625 112
law 9076
refl 9067
law 9078
subst 9075 9067 9016 9077 9079
mp 9070 9074 9080
mp 9054 9069 9081
+ 5616 1
= 9083 5616
imp 9084 89
all 9085
imp 9086 89
+ 5966 1
= 9088 5966
imp 9089 89
all 9090
imp 9091 89
= 2584 5
imp 9093 89
all 9094
imp 9095 89
+ 5966 5
= 9060 9097
imp 9098 89
all 9099
imp 9100 89
imp 9096 9101
imp 9092 9102
+ 9001 1
= 9104 9001
imp 9105 89
all 9106
imp 9107 89
+ 9001 17
+ 9109 1
+ 9001 5
= 9110 9111
imp 9112 89
all 9113
imp 9114 89
imp 108 9115
imp 9108 9116
all 9117
+ 7065 1
= 9119 112
imp 9120 89
all 9121
imp 9122 89
+ 7065 17
+ 9124 1
= 9125 135
imp 9126 89
all 9127
imp 9128 89
imp 108 9129
imp 9123 9130
all 9131
all 9132
spec 144 625 1525
spec 9133 625 9134
spec 9118 356 9135
spec 9103 618 9136
spec 92 625 1525
mp 9087 9137 9138
mp 624 9139 1525
mp 9050 9082 9140
mp 9029 9044 9141
+ 1001 1
= 9143 8791
imp 9144 89
all 9145
imp 9146 89
= 9021 1001
imp 9148 89
all 9149
imp 9150 89
= 9035 3531
imp 9152 89
all 9153
imp 9154 89
= 3532 5
imp 9156 89
all 9157
imp 9158 89
imp 9159 9039
imp 9155 9160
+ 9001 1236
+ 9162 1
= 9163 17
imp 9164 89
all 9165
imp 9166 89
= 9163 5
imp 9168 89
all 9169
imp 9170 89
imp 108 9171
imp 9167 9172
all 9173
spec 125 9042 1525
spec 9174 628 9175
spec 9161 629 9176
* 620 168
+ 9178 1
= 9179 1001
imp 9180 89
all 9181
imp 9182 89
= 9021 9178
imp 9184 89
all 9185
imp 9186 89
* 846 356
= 9035 9188
imp 9189 89
all 9190
imp 9191 89
+ 9188 1
= 9193 5
imp 9194 89
all 9195
imp 9196 89
imp 9197 9039
imp 9192 9198
* 618 6
spec 9174 9200 9175
spec 9199 628 9201
= 9042 9200
= 9020 1
imp 9204 9039
spec 110 9042 1525
spec 9205 9200 9206
= 1 9178
mulS 618 5
law 9209
refl 9200
law 9211
subst 9208 9200 9042 9210 9212
mp 9203 9207 9213
mp 9187 9202 9214
= 9193 1154
imp 9216 89
all 9217
imp 9218 89
imp 2006 9219
imp 5965 9220
= 2712 1236
imp 9222 89
all 9223
imp 9224 89
= 3542 1237
imp 9226 89
all 9227
imp 9228 89
imp 108 9229
imp 9225 9230
all 9231
= 6964 112
imp 9233 89
all 9234
imp 9235 89
* 1569 17
+ 9237 1
= 9238 148
imp 9239 89
all 9240
imp 9241 89
imp 108 9242
imp 9236 9243
all 9244
all 9245
spec 157 618 1525
spec 9246 618 9247
spec 9232 6 9248
spec 9221 1 9249
mp 5961 9250 5999
mp 186 9251 1525
mp 9183 9215 9252
mp 9151 9177 9253
= 629 629
spec 9145 17 1525
mp 9255 9256 8905
intro 9257
mp 9147 9254 9258
mp 9025 9142 9259
mp 8981 9019 9260
= 629 626
= 8791 1
imp 9263 8994
spec 110 629 1525
spec 9264 626 9265
= 1 8772
refl 626
law 9268
subst 9267 626 252 1525 9269
subst 9263 252 626 9270 1525
mp 9262 9266 9271
mp 8977 9261 9272
mp 8971 8972 9273
intro 9274
imp 204 89
spec 616 1 1525
spec 615 5 9277
mp 9276 9278 1525
mp 186 9275 9279
intro 9280
dne 9281
intro 9282
intro 9283
intro 9284
gen 9285
gen 9286
gen 9287
gen 9288
gen 9289
gen 9290
mp 639 8965 9291
intro 9292
imp 2305 89
spec 210 1 1525
spec 209 5 9295
imp 345 337
spec 206 5 1525
spec 9297 1 9298
mp 200 9299 1525
mp 204 9296 9300
imp 3064 121
spec 110 5 1525
spec 9302 1 9303
subst 2305 1 5 1525 2307
mp 104 9304 9305
mp 108 1525 9306
intro 9307
mp 9294 9301 9308
intro 9309
gen 9310
gen 9311
mp 617 9293 9312
intro 9313
+ 5 243
= 9315 127
spec 1780 243 1525
* 5 485
+ 17 9318
= 9319 1
spec 2386 243 2387
subst 9320 244 127 8732 9321
mp 9316 9317 9322
intro 9323
mp 1782 1525 9324
intro 9325
gen 9326
mp 247 8725 9327
intro 9328
dne 9329
intro 9330
gen 9331
gen 9332
gen 9333
gen 9334
mp 614 9314 9335
intro 9336
= 7 127
imp 9338 89
all 9339
imp 9340 89
* 6 252
s 9342
* 9343 1
* 8010 17
s 9345
= 9344 9346
imp 9347 89
all 9348
imp 9349 89
imp 9341 9350
all 9351
imp 9352 89
all 9353
imp 204 425
imp 302 9355
all 9356
* 6 569
s 9358
* 9359 1
* 6664 17
s 9361
= 9360 9362
imp 9363 89
all 9364
imp 9365 89
imp 480 9366
all 9367
imp 9368 89
all 9369
imp 9370 89
imp 9357 9371
imp 417 9372
spec 499 17 1525
spec 9373 5 9374
mp 550 9375 1525
mp 557 9376 1525
+ 8015 112
= 5 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 8588 9383
imp 9384 89
imp 756 7695
imp 740 9386
all 9387
all 9388
imp 9389 89
imp 9385 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
s 8727
* 484 252
+ 9397 17
* 9396 9398
+ 252 9399
= 9400 519
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 517 9405
imp 9406 89
* 8037 112
s 9408
* 8036 576
+ 9410 127
* 9409 9411
+ 576 9412
= 9413 578
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 575 9418
imp 9419 89
imp 585 9420
imp 568 9421
all 9422
all 9423
imp 9424 89
imp 9407 9425
imp 9426 89
s 375
* 237 127
+ 9429 5
* 9428 9430
+ 127 9431
spec 9393 9432 1525
= 25 484
imp 9434 89
all 9435
imp 9436 89
imp 121 6892
spec 175 5 1525
spec 9438 237 9439
= 128 484
imp 9441 89
all 9442
imp 9443 89
= 25 127
imp 9445 89
all 9446
imp 9447 89
= 113 252
imp 9449 89
all 9450
imp 9451 89
imp 3029 121
imp 9452 9453
= 128 17
imp 9455 89
all 9456
imp 9457 89
imp 108 692
imp 9458 9459
all 9460
spec 125 5 1525
spec 9461 112 9462
spec 9454 237 9463
mp 9448 9464 1525
+ 2442 1
= 9466 484
imp 9467 89
all 9468
imp 9469 89
= 128 2442
imp 9471 89
all 9472
imp 9473 89
* 51 252
= 2859 9475
imp 9476 89
all 9477
imp 9478 89
+ 9475 1
= 9480 5
imp 9481 89
all 9482
imp 9483 89
imp 9484 3029
imp 9479 9485
= 1203 17
imp 9487 89
all 9488
imp 9489 89
imp 108 7497
imp 9490 9491
all 9492
spec 125 112 1525
spec 9493 2362 9494
spec 9486 237 9495
= 112 2362
imp 5489 3029
spec 110 112 1525
spec 9498 2362 9499
= 1 2442
spec 56 112 1525
refl 2362
law 9503
subst 9501 2362 112 9502 9504
mp 9497 9500 9505
mp 9474 9496 9506
= 128 127
imp 9508 89
all 9509
imp 9510 89
= 9480 625
imp 9512 89
all 9513
imp 9514 89
imp 3029 9515
imp 2164 9516
= 289 620
imp 9518 89
all 9519
imp 9520 89
+ 2351 1
= 9522 1001
imp 9523 89
all 9524
imp 9525 89
imp 108 9526
imp 9521 9527
all 9528
= 9522 148
imp 9530 89
all 9531
imp 9532 89
imp 108 9533
imp 550 9534
all 9535
all 9536
spec 157 51 1525
spec 9537 168 9538
spec 9529 112 9539
spec 9517 112 9540
spec 293 17 1525
mp 2142 9541 9542
spec 92 112 1525
mp 9511 9543 9544
mp 9470 9507 9545
mp 9444 9465 9546
mp 9437 9440 9547
mp 517 1525 9548
* 1 9430
+ 9550 127
* 9551 238
+ 9552 5
= 9432 9553
spec 9402 9551 1525
s 527
* 9556 9398
+ 252 9557
* 1 9398
+ 9559 252
* 9560 485
+ 9561 17
= 9558 9562
s 8589
* 8009 569
+ 9565 5
* 9564 9566
+ 569 9567
* 1 9566
+ 9569 569
* 9570 8010
+ 9571 5
= 9568 9572
all 9573
s 8612
* 8036 17
+ 9576 5
* 9575 9577
+ 17 9578
* 1 9577
+ 9580 17
* 9581 8037
+ 9582 5
= 9579 9583
all 9584
all 9585
spec 512 237 1525
spec 9586 127 9587
spec 9574 5 9588
spec 9563 1 9589
mp 9554 9555 9590
intro 9591
mp 9404 9549 9592
intro 9593
mp 9407 1525 9594
= 8667 9412
imp 9596 89
all 9597
imp 9598 89
* 7227 1
= 9600 5
imp 9601 89
all 9602
imp 9603 89
+ 747 5
= 9605 7264
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 7263 9610
imp 9611 89
imp 9604 9612
imp 7271 9613
+ 9565 112
* 9346 9615
= 169 7273
imp 9617 89
all 9618
imp 9619 89
+ 7278 17
= 780 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9620 9626
imp 9627 89
* 7273 1
= 9629 5
imp 9630 89
all 9631
imp 9632 89
+ 780 5
= 9634 9621
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9620 9639
imp 9640 89
imp 9633 9641
imp 9628 9642
all 9643
= 169 7800
imp 9645 89
all 9646
imp 9647 89
+ 7805 17
= 1544 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9648 9654
imp 9655 89
* 7800 1
= 9657 5
imp 9658 89
all 9659
imp 9660 89
+ 1544 5
= 9662 9649
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9648 9667
imp 9668 89
imp 9661 9669
imp 9656 9670
all 9671
all 9672
= 1216 519
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 517 9678
imp 9679 89
+ 1216 5
= 9681 519
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 517 9686
imp 9687 89
imp 531 9688
imp 9680 9689
all 9690
all 9691
all 9692
spec 545 569 1525
spec 9693 252 9694
spec 9673 5 9695
spec 9644 1 9696
spec 9614 9616 9697
mp 585 9698 1525
= 8667 9409
imp 9700 89
all 9701
imp 9702 89
* 846 576
s 9704
* 9705 127
s 9706
= 9600 9707
imp 9708 89
all 9709
imp 9710 89
* 9707 5
= 9600 9712
imp 9713 89
all 9714
imp 9715 89
imp 9711 9716
= 9629 17
imp 9718 89
all 9719
imp 9720 89
= 9629 69
imp 9722 89
all 9723
imp 9724 89
imp 9721 9725
all 9726
spec 322 9343 1525
spec 9727 9346 9728
spec 9717 9615 9729
= 7 569
imp 9731 89
all 9732
imp 9733 89
* 6 576
s 9735
* 9736 1
= 9737 9707
imp 9738 89
all 9739
imp 9740 89
imp 9734 9741
spec 9742 5 1525
mp 568 9743 1525
mp 9703 9730 9744
mp 9599 9699 9745
intro 9746
intro 9747
gen 9748
gen 9749
mp 9424 9595 9750
intro 9751
mp 9427 9433 9752
intro 9753
mp 9395 1525 9754
intro 9755
gen 9756
mp 9354 9377 9757
intro 9758
dne 9759
intro 9760
intro 9761
intro 9762
gen 9763
gen 9764
gen 9765
gen 9766
mp 609 9337 9767
intro 9768
mp 517 1525 1525
intro 9770
intro 9771
mp 525 1525 9772
intro 9773
dne 9774
mp 517 1525 9775
mp 523 1525 1525
intro 9777
intro 9778
mp 525 1525 9779
intro 9780
dne 9781
+ 569 17
= 9783 9378
imp 9784 89
all 9785
imp 9786 89
= 8589 17
imp 9788 89
all 9789
+ 576 112
+ 8042 127
= 9791 9792
imp 9793 89
all 9794
imp 9795 89
* 8 8010
+ 9797 112
= 9783 9798
spec 9794 8 1525
* 18 8037
+ 9801 127
= 5001 9802
* 5 8010
+ 9804 112
= 1 576
refl 569
law 9807
subst 9806 569 9805 1525 9808
* 17 8037
+ 9810 127
+ 9811 1
= 9812 9802
* 8037 5
= 1 9814
refl 8589
law 9816
subst 9815 8589 17 1525 9817
subst 5492 17 8589 9818 5500
+ 9811 9814
= 9820 1
* 127 252
* 1 9822
* 5 9822
+ 253 112
+ 9824 9825
+ 5 9826
+ 2542 9827
+ 9823 9828
+ 1 9829
= 1 9802
= 9802 1
+ 9824 253
+ 5 9833
+ 2542 9834
+ 9823 9835
+ 1 9836
+ 9837 112
* 252 569
* 5 9839
* 17 9839
+ 9841 5490
+ 17 9842
+ 907 9843
+ 9840 9844
+ 5 9845
+ 9846 127
= 9847 1
+ 9836 112
+ 1 9849
+ 9845 127
+ 5 9851
= 9852 8
= 9851 1
+ 9835 112
+ 9823 9855
+ 9844 127
+ 9840 9857
+ 9840 1
= 9858 9859
= 9857 1
+ 9834 112
+ 2542 9862
+ 9843 127
+ 907 9864
+ 907 1
= 9865 9866
= 9864 1
+ 9833 112
+ 5 9869
+ 9842 127
+ 17 9871
= 9872 25
+ 9842 1
+ 5490 1
+ 9841 9875
= 9874 9876
* 569 576
* 112 9878
+ 9879 5
+ 9880 1
+ 9879 8
= 9881 9882
all 9883
spec 23 9824 1525
spec 9884 253 9885
spec 9877 112 9886
refl 9870
law 9888
subst 9873 9869 9826 9887 9889
+ 9843 1
+ 17 9874
= 9891 9892
+ 112 8
= 159 9894
all 9895
spec 23 5 1525
spec 9896 9833 9897
spec 9893 112 9898
subst 9868 9870 9827 9890 9899
refl 9863
law 9901
subst 9867 9862 9827 9900 9902
+ 9844 1
+ 907 9891
= 9904 9905
* 17 576
+ 9907 5
+ 9908 1
+ 9907 8
= 9909 9910
all 9911
spec 23 2542 1525
spec 9912 9834 9913
spec 9906 112 9914
subst 9861 9863 9828 9903 9915
refl 9856
law 9917
subst 9860 9855 9828 9916 9918
+ 9845 1
+ 9840 9904
= 9920 9921
* 17 9878
+ 9923 5
+ 9924 1
+ 9923 8
= 9925 9926
all 9927
spec 23 9823 1525
spec 9928 9835 9929
spec 9922 112 9930
subst 9854 9856 9829 9919 9931
refl 9850
law 9933
subst 9853 9849 9829 9932 9934
+ 9846 1
+ 5 9920
= 9936 9937
spec 23 1 1525
spec 22 9836 9939
spec 9938 112 9940
subst 9848 9850 9830 9935 9941
= 9802 3484
= 9801 1
+ 9822 252
+ 51 9945
* 13 9946
+ 5 17
+ 9839 569
+ 51 9949
* 9948 9950
= 9951 1
+ 9823 2542
+ 1 9953
+ 9954 9834
+ 9840 907
+ 5 9956
+ 9957 9843
= 9958 1
+ 9953 9834
+ 1 9960
+ 9956 9843
+ 5 9962
= 9963 8
+ 9956 1
+ 9840 9866
= 9965 9966
spec 9928 2542 9929
spec 9967 9834 9968
refl 9961
law 9970
subst 9964 9960 9836 9969 9971
+ 9957 1
+ 5 9965
= 9973 9974
spec 22 9953 9939
spec 9975 9834 9976
subst 9959 9961 9837 9972 9977
* 1 9946
* 5 9946
+ 9979 9980
* 5 9950
* 17 9950
+ 9982 9983
= 9984 1
+ 9954 9980
+ 9957 9983
= 9987 9973
= 9983 1
* 5 51
* 5 9945
+ 9990 9991
* 17 51
* 17 9949
+ 9993 9994
= 9995 1
+ 5 9991
+ 17 9994
= 9998 25
+ 9839 1
* 17 10000
+ 9841 70
= 10001 10002
* 112 8
+ 148 311
= 10004 10005
all 10006
spec 74 5 1525
spec 10007 9822 10008
spec 10003 252 10009
refl 9997
law 10011
subst 9999 9991 9833 10010 10012
+ 1 9994
= 9995 10014
refl 9992
law 10016
subst 10015 9990 5 4730 10017
subst 9996 9997 9834 10013 10018
* 17 289
+ 9993 70
= 10020 10021
spec 10007 51 10008
spec 10022 9945 10023
subst 9989 9992 9834 10019 10024
refl 9986
law 10026
subst 9988 9980 9834 10025 10027
+ 1 9983
= 9984 10029
= 9982 1
* 1 9945
+ 52 10032
* 5 9949
+ 9990 10034
= 10035 1
+ 1 10032
+ 5 10034
= 10038 8
* 5 10000
+ 9840 59
= 10040 10041
spec 74 1 1525
spec 73 9822 10043
spec 10042 252 10044
refl 10037
law 10046
subst 10039 10032 9953 10045 10047
+ 1 10034
= 10035 10049
spec 53 1 1525
refl 10033
law 10052
subst 10050 52 1 10051 10053
subst 10036 10037 9954 10048 10054
* 5 289
+ 9990 59
= 10056 10057
spec 73 51 10043
spec 10058 9945 10059
subst 10031 10033 9954 10055 10060
refl 9981
law 10062
subst 10030 9979 9954 10061 10063
subst 9985 9986 9955 10028 10064
* 9948 1
+ 59 70
= 10066 10067
spec 80 1 1525
spec 79 5 10069
spec 10068 9946 10070
subst 9952 9981 9955 10065 10071
subst 9952 9955 9837 9978 10072
* 13 8010
* 9948 8037
= 10075 10066
= 8037 1
+ 9945 51
+ 9949 51
= 10079 1
+ 51 252
+ 9822 10081
+ 9839 289
+ 51 10000
= 10083 10084
+ 9878 8
+ 9878 1
+ 5 10087
= 10086 10088
all 10089
spec 34 9822 1525
spec 10090 51 10091
spec 10085 252 10092
+ 9822 5039
+ 569 51
+ 9839 10095
= 10096 10000
+ 1 569
= 1203 10098
spec 15 252 1525
spec 10099 51 10100
refl 10094
law 10102
subst 10097 5039 10081 10101 10103
+ 9949 1
+ 9839 1203
= 10105 10106
+ 9878 5
+ 10108 1
= 10109 10086
all 10110
spec 23 9822 1525
spec 10111 252 10112
spec 10107 51 10113
subst 10080 10094 10082 10104 10114
subst 10080 10082 9946 10093 10115
s 9945
= 1 10079
+ 9945 0
s 10119
+ 9949 0
s 10121
= 10122 193
add0 9945
law 10124
refl 10120
law 10126
subst 10123 10119 9945 10125 10127
addS 9945 0
law 10129
subst 10080 10120 10117 10128 10130
refl 10078
law 10132
subst 10118 10078 10117 10131 10133
= 8037 193
= 8036 1
* 3451 252
* 10081 569
= 10138 1
+ 252 9822
spec 10099 9822 10100
+ 9475 9822
* 51 569
+ 10143 9839
+ 1 9839
= 10144 10145
spec 56 252 1525
refl 10142
law 10148
subst 10146 9475 252 10147 10149
* 10081 1
+ 55 2541
= 10151 10152
spec 3475 127 3476
spec 10153 252 10154
subst 10139 10142 10140 10150 10155
subst 10139 10140 9945 10141 10156
= 8036 4784
= 620 1
= 1 5039
= 5039 1
= 4644 193
add0 127
law 10163
refl 3494
law 10165
subst 10162 3493 127 10164 10166
addS 127 0
law 10168
subst 10161 3494 618 10167 10169
refl 3488
law 10171
subst 10160 3488 618 10170 10172
subst 10159 3488 3451 5042 10173
refl 8009
law 10175
subst 10158 618 3451 10174 10176
subst 10136 10137 9945 10157 10177
refl 8010
law 10179
subst 10135 8009 9945 10178 10180
subst 10077 10117 10078 10134 10181
subst 10077 10078 9946 10116 10182
refl 10074
law 10184
subst 10076 8010 9946 10183 10185
= 9801 8042
spec 2386 1 2387
refl 9797
law 10189
subst 10187 8 13 10188 10190
subst 9944 10074 9947 10186 10191
subst 9944 9947 9837 10073 10192
refl 9798
law 10194
subst 9943 9797 9837 10193 10195
subst 9832 9838 9830 9942 10196
subst 9831 9798 9830 10197 10195
+ 9827 9954
+ 5490 127
+ 9841 10200
+ 17 10201
+ 10202 9957
= 10203 1
+ 2542 9826
+ 9823 10205
+ 1 10206
+ 5 10207
+ 907 10201
+ 9840 10209
+ 5 10210
+ 17 10211
= 10212 1
+ 5 10206
+ 1 10214
+ 17 10210
+ 5 10216
= 10217 8
= 10216 1
+ 5 10205
+ 9823 10220
+ 17 10209
+ 9840 10222
= 10223 9859
+ 17 9866
+ 907 25
= 10225 10226
+ 5 113
= 9894 10228
all 10229
spec 34 5 1525
spec 10230 2542 10231
spec 10227 9826 10232
refl 10221
law 10234
subst 10224 10220 9828 10233 10235
+ 17 9859
+ 9840 25
= 10237 10238
spec 10230 9823 10231
spec 10239 10205 10240
subst 10219 10221 9829 10236 10241
refl 10215
law 10243
subst 10218 10214 9829 10242 10244
spec 10230 1 10231
spec 32 10206 10246
subst 10213 10215 9830 10245 10247
+ 9826 9954
+ 5 10249
+ 10201 9957
+ 17 10251
= 10252 25
= 10251 1
+ 2542 9825
+ 9823 10255
+ 1 10256
+ 9824 10257
+ 907 10200
+ 9840 10259
+ 5 10260
+ 9841 10261
= 10262 1
+ 9824 10256
+ 1 10264
+ 9841 10260
+ 5 10266
= 10267 8
= 10266 1
+ 9824 10255
+ 9823 10270
+ 9841 10259
+ 9840 10272
= 10273 9859
+ 9841 9866
+ 9841 1
+ 907 10276
= 10275 10277
+ 9879 1
+ 5 10279
= 9882 10280
all 10281
spec 34 9824 1525
spec 10282 2542 10283
spec 10278 9825 10284
refl 10271
law 10286
subst 10274 10270 10205 10285 10287
+ 9841 9859
+ 9840 10276
= 10289 10290
spec 10282 9823 10283
spec 10291 10255 10292
subst 10269 10271 10206 10288 10293
refl 10265
law 10295
subst 10268 10264 10206 10294 10296
+ 9841 8
+ 5 10276
= 10298 10299
spec 10282 1 10283
spec 10300 10256 10301
subst 10263 10265 10207 10297 10302
+ 9825 9954
+ 9824 10304
+ 10200 9957
+ 9841 10306
= 10307 10276
= 10306 1
+ 2542 112
+ 9823 10310
+ 1 10311
+ 253 10312
+ 907 127
+ 9840 10314
+ 5 10315
+ 5490 10316
= 10317 1
+ 253 10311
+ 1 10319
+ 5490 10315
+ 5 10321
= 10322 8
= 10321 1
+ 253 10310
+ 9823 10325
+ 5490 10314
+ 9840 10327
= 10328 9859
+ 5490 9866
+ 907 9875
= 10330 10331
+ 6289 8
+ 6289 1
+ 5 10334
= 10333 10335
all 10336
spec 34 253 1525
spec 10337 2542 10338
spec 10332 112 10339
refl 10326
law 10341
subst 10329 10325 10255 10340 10342
+ 5490 9859
+ 9840 9875
= 10344 10345
spec 10337 9823 10338
spec 10346 10310 10347
subst 10324 10326 10256 10343 10348
refl 10320
law 10350
subst 10323 10319 10256 10349 10351
+ 5490 8
+ 5 9875
= 10353 10354
spec 10337 1 10338
spec 10355 10311 10356
subst 10318 10320 10257 10352 10357
+ 112 9954
+ 253 10359
+ 127 9957
+ 5490 10361
= 10362 9875
= 10361 1
+ 112 9953
+ 1 10365
+ 127 9956
+ 5 10367
= 10368 8
= 10367 1
+ 112 2542
+ 9823 10371
+ 127 907
+ 9840 10373
= 10374 9859
spec 3485 2542 3486
refl 10372
law 10377
subst 10375 10371 10310 10376 10378
+ 127 9859
+ 9840 128
= 10380 10381
+ 252 8
+ 5 2859
= 10383 10384
all 10385
spec 34 112 1525
spec 10386 9823 10387
spec 10382 2542 10388
subst 10370 10372 10311 10379 10389
refl 10366
law 10391
subst 10369 10365 10311 10390 10392
spec 10386 1 10387
spec 5033 9953 10394
subst 10364 10366 10312 10393 10395
refl 10360
law 10397
subst 10363 10359 10312 10396 10398
+ 10200 1
+ 5490 128
= 10400 10401
+ 6289 5
+ 10403 1
= 10404 10333
all 10405
spec 23 253 1525
spec 10406 112 10407
spec 10402 9954 10408
subst 10309 10360 10313 10399 10409
subst 10309 10313 10257 10358 10410
refl 10305
law 10412
subst 10308 10304 10257 10411 10413
+ 10201 1
+ 9841 10400
= 10415 10416
spec 9884 9825 9885
spec 10417 9954 10418
subst 10254 10305 10258 10414 10419
subst 10254 10258 10207 10303 10420
refl 10250
law 10422
subst 10253 10249 10207 10421 10423
+ 10202 1
+ 17 10415
= 10425 10426
spec 9896 9826 9897
spec 10427 9954 10428
subst 10204 10250 10208 10424 10429
subst 10204 10208 9830 10248 10430
+ 9827 8589
+ 10202 9814
= 10433 10425
= 9814 1
* 9946 1
* 9950 5
= 10437 1
* 9945 1
+ 55 10439
* 9949 5
+ 218 10441
= 10442 1
+ 1 10439
+ 5 10441
= 10445 8
= 10441 1
* 9822 1
+ 10448 2541
* 9839 5
+ 10450 2464
= 10451 1
+ 9823 2541
+ 9840 2464
= 10454 9859
= 1276 4784
spec 66 252 1525
spec 10456 1 10457
refl 10453
law 10459
subst 10455 2541 2542 10458 10460
+ 1 2464
= 10451 10462
= 10450 1
* 127 2542
* 252 907
= 10466 1
* 3147 252
* 253 1
* 5 2541
= 10469 10470
spec 85 127 4908
spec 10471 252 10472
* 1359 252
* 3533 569
= 10475 4784
spec 2543 1 2544
refl 10474
law 10478
subst 10476 1359 3147 10477 10479
= 1 10475
spec 6218 1 6219
spec 4922 252 10482
subst 10481 10474 10465 10483 10479
subst 10467 10474 10468 10480 10484
subst 10467 10468 9823 10473 10485
* 127 2541
* 252 2464
= 10488 2541
refl 10487
law 10490
subst 10489 2541 2542 10458 10491
* 9839 1
* 252 1276
= 10493 10494
spec 6218 252 6219
spec 10495 1 10496
subst 10464 10487 10465 10492 10497
subst 10464 10465 9823 10486 10498
refl 10449
law 10500
subst 10463 10448 9823 10499 10501
subst 10452 10453 9953 10461 10502
* 9949 1
+ 10493 1276
= 10504 10505
* 10108 1
* 9878 1
+ 10508 59
= 10507 10509
all 10510
spec 80 9822 1525
spec 10511 252 10512
spec 10506 1 10513
subst 10447 10449 9953 10503 10514
refl 10444
law 10516
subst 10446 10439 9953 10515 10517
+ 1 10441
= 10442 10519
refl 10440
law 10521
subst 10520 55 1 3874 10522
subst 10443 10444 9954 10518 10523
* 9950 1
+ 55 10504
= 10525 10526
spec 3475 9945 3476
spec 10527 1 10528
subst 10438 10440 9954 10524 10529
= 9814 64
subst 10531 8010 9946 10183 9817
subst 10435 10436 9954 10530 10532
refl 10432
law 10534
subst 10434 8589 9954 10533 10535
+ 1 9814
= 9820 10537
= 9811 1
= 9811 3484
= 9810 1
= 9810 70
refl 9804
law 10543
subst 10542 8010 9946 10183 10544
subst 10541 9980 9834 10025 10545
refl 9805
law 10547
subst 10540 9804 9834 10546 10548
subst 10539 9862 9827 9900 10549
+ 9805 8589
refl 10551
law 10552
subst 10538 9805 9827 10550 10553
subst 9821 10432 10199 10536 10554
subst 9821 10199 9830 10431 10555
subst 9821 9830 9798 10198 10556
subst 9813 8589 17 9819 10557
subst 9803 9805 569 9809 10558
mp 9799 9800 10559
intro 10560
mp 9796 1525 10561
intro 10562
gen 10563
mp 9790 1525 10564
intro 10565
dne 10566
mp 9787 1525 10567
intro 10568
gen 10569
mp 522 9782 10570
intro 10571
dne 10572
mp 536 9776 10573
intro 10574
intro 10575
intro 10576
gen 10577
gen 10578
gen 10579
gen 10580
gen 10581
mp 546 9769 10582
intro 10583
+ 4640 17
* 723 10585
+ 112 10586
= 10587 1
* 1 3297
* 17 112
* 1 10590
* 112 112
* 17 10592
* 1 10593
+ 17 10590
+ 5 10595
+ 10594 10596
+ 10591 10597
+ 10589 10598
+ 64 10599
* 5 10585
+ 10601 112
* 10602 618
+ 10603 17
= 1 10604
= 10604 1
+ 10594 10595
+ 10591 10607
+ 10589 10608
+ 64 10609
+ 10610 5
* 5 17
* 5 3302
* 5 3875
* 127 127
* 112 10615
* 5 10616
+ 112 3875
+ 10617 10618
+ 10614 10619
+ 10613 10620
+ 10612 10621
+ 10622 17
= 10623 1
+ 10609 5
+ 64 10625
+ 10621 17
+ 10612 10627
+ 10612 1
= 10628 10629
= 10627 1
+ 10608 5
+ 10589 10632
+ 10620 17
+ 10613 10634
+ 10613 1
= 10635 10636
= 10634 1
+ 10607 5
+ 10591 10639
+ 10619 17
+ 10614 10641
+ 10614 1
= 10642 10643
= 10641 1
+ 10595 5
+ 10594 10646
+ 10618 17
+ 10617 10648
+ 10617 1
= 10649 10650
= 10648 1
+ 5 10590
+ 17 10653
+ 112 25
+ 17 113
= 10655 10656
spec 5034 5 5035
spec 10657 10590 10658
+ 10590 5
+ 17 10660
+ 3875 17
+ 112 10662
= 10663 113
+ 3875 1
+ 1 3875
= 10665 10666
spec 15 10590 1525
spec 10667 5 10668
refl 10661
law 10670
subst 10664 10660 10653 10669 10671
+ 10618 1
+ 112 10665
= 10673 10674
spec 5052 10590 5053
spec 10675 5 10676
subst 10652 10661 10654 10672 10677
subst 10652 10654 10596 10659 10678
refl 10647
law 10680
subst 10651 10646 10596 10679 10681
+ 10619 1
+ 10617 10673
= 10683 10684
* 252 252
* 127 10686
* 17 10687
+ 10688 5
+ 10689 1
+ 10688 8
= 10690 10691
all 10692
spec 23 10594 1525
spec 10693 10595 10694
spec 10685 5 10695
subst 10645 10647 10597 10682 10696
refl 10640
law 10698
subst 10644 10639 10597 10697 10699
+ 10620 1
+ 10614 10683
= 10701 10702
* 17 9822
+ 10704 5
+ 10705 1
+ 10704 8
= 10706 10707
all 10708
spec 23 10591 1525
spec 10709 10607 10710
spec 10703 5 10711
subst 10638 10640 10598 10700 10712
refl 10633
law 10714
subst 10637 10632 10598 10713 10715
+ 10621 1
+ 10613 10701
= 10717 10718
* 17 854
+ 10720 5
+ 10721 1
+ 10720 8
= 10722 10723
all 10724
spec 23 10589 1525
spec 10725 10608 10726
spec 10719 5 10727
subst 10631 10633 10599 10716 10728
refl 10626
law 10730
subst 10630 10625 10599 10729 10731
+ 10622 1
+ 10612 10717
= 10733 10734
+ 10660 1
+ 10590 8
= 10736 10737
all 10738
spec 23 64 1525
spec 10739 10609 10740
spec 10735 5 10741
subst 10624 10626 10600 10732 10742
= 10604 42
= 10603 1
+ 10591 17
+ 64 10746
* 10747 3449
+ 10614 112
+ 10612 10749
* 10750 3451
= 10751 1
+ 64 10589
+ 10753 10608
+ 10612 10613
+ 10755 1
+ 10612 10636
= 10756 10757
spec 10739 10589 10740
spec 10758 10608 10759
* 64 3449
* 10746 3449
+ 10761 10762
* 10612 3451
* 10749 3451
+ 10764 10765
= 10766 1
+ 10753 10762
+ 10755 10765
= 10769 10756
= 10765 1
+ 10591 10594
+ 10772 10595
+ 10614 10617
+ 10774 1
+ 10614 10650
= 10775 10776
spec 10709 10594 10710
spec 10777 10595 10778
* 10591 3449
* 17 3449
+ 10780 10781
* 10614 3451
* 112 3451
+ 10783 10784
= 10785 1
+ 10772 10781
+ 10774 10784
= 10788 10775
= 10784 1
+ 9993 10590
* 112 51
+ 10792 3875
= 10793 10666
spec 53 17 1525
refl 10791
law 10796
subst 10794 9993 17 10795 10797
* 112 289
+ 10792 311
= 10799 10800
* 127 8
+ 2456 1359
= 10802 10803
all 10804
spec 74 17 1525
spec 10805 51 10806
spec 10801 112 10807
subst 10790 10791 10595 10798 10808
refl 10787
law 10810
subst 10789 10781 10595 10809 10811
+ 1 10784
= 10785 10813
= 10783 1
* 10591 51
* 10591 112
+ 10816 10817
* 10614 51
* 10614 127
+ 10819 10820
= 10821 1
+ 10591 10817
+ 10614 10820
= 10824 10643
= 10820 1
* 10590 112
* 1 10827
* 3875 127
* 5 10829
= 10830 59
* 3875 1
* 112 1359
= 10832 10833
all 4919
spec 86 17 1525
spec 10835 112 10836
spec 10834 112 10837
refl 10828
law 10839
subst 10831 10827 10593 10838 10840
* 10614 1
* 5 10832
= 10842 10843
spec 85 10590 4908
spec 10844 112 10845
subst 10826 10828 10594 10841 10846
refl 10823
law 10848
subst 10825 10817 10594 10847 10849
+ 1 10820
= 10821 10851
spec 53 10591 1525
refl 10818
law 10854
subst 10852 10816 10591 10853 10855
subst 10822 10823 10772 10850 10856
* 10614 289
+ 10819 10842
= 10858 10859
* 10704 8
* 10704 5
* 10704 1
+ 10862 10863
= 10861 10864
all 10865
spec 74 10591 1525
spec 10866 51 10867
spec 10860 112 10868
subst 10815 10818 10772 10857 10869
refl 10782
law 10871
subst 10814 10780 10772 10870 10872
subst 10786 10787 10773 10812 10873
* 10749 1
+ 10842 311
= 10875 10876
* 10705 1
+ 10863 59
= 10878 10879
all 10880
spec 80 10591 1525
spec 10881 17 10882
spec 10877 3449 10883
subst 10771 10782 10773 10874 10884
subst 10771 10773 10608 10779 10885
refl 10768
law 10887
subst 10770 10762 10608 10886 10888
+ 1 10765
= 10766 10890
= 10764 1
* 64 51
* 64 112
+ 10893 10894
* 10612 51
* 10612 127
+ 10896 10897
= 10898 1
+ 64 10894
+ 10612 10897
= 10901 10629
* 10612 1
* 5 70
= 10903 10904
spec 85 5 4908
spec 10905 112 10906
refl 10900
law 10908
subst 10902 10894 10589 10907 10909
+ 1 10897
= 10898 10911
spec 53 64 1525
refl 10895
law 10914
subst 10912 10893 64 10913 10915
subst 10899 10900 10753 10910 10916
* 10612 289
+ 10896 10903
= 10918 10919
* 10590 8
* 10590 5
* 10590 1
+ 10922 10923
= 10921 10924
all 10925
spec 74 64 1525
spec 10926 51 10927
spec 10920 112 10928
subst 10892 10895 10753 10917 10929
refl 10763
law 10931
subst 10891 10761 10753 10930 10932
subst 10767 10768 10754 10889 10933
* 10750 1
+ 10903 10875
= 10935 10936
* 10660 1
+ 10923 59
= 10938 10939
all 10940
spec 80 64 1525
spec 10941 10746 10942
spec 10937 3449 10943
subst 10752 10763 10754 10934 10944
subst 10752 10754 10610 10760 10945
* 10747 356
* 10750 618
= 10948 10935
refl 10947
law 10950
subst 10949 356 3449 3507 10951
* 1 618
= 10603 10953
= 10602 1
+ 64 10591
+ 10956 17
+ 10612 10614
+ 10958 1
+ 10612 10643
= 10959 10960
spec 10739 10591 10740
spec 10961 17 10962
= 10602 5001
= 10601 1
* 1 10653
* 5 25
+ 10612 59
= 10967 10968
spec 73 5 10043
spec 10969 10590 10970
= 10601 59
= 10585 1
= 10585 42
spec 3310 17 3311
refl 502
law 10976
subst 10974 406 10590 10975 10977
subst 10973 10660 10653 10669 10978
refl 505
law 10980
subst 10972 502 10653 10979 10981
subst 10965 10966 10956 10971 10982
refl 506
law 10984
subst 10964 505 10956 10983 10985
subst 10955 10957 10747 10963 10986
refl 507
law 10988
subst 10954 506 10747 10987 10989
subst 10745 10947 10748 10952 10990
subst 10745 10748 10610 10946 10991
refl 508
law 10993
subst 10744 507 10610 10992 10994
subst 10606 10611 10600 10743 10995
subst 10605 508 10600 10996 10994
+ 10594 10653
+ 10591 10998
+ 10589 10999
+ 64 11000
+ 17 11001
+ 17 3875
+ 10617 11003
+ 10614 11004
+ 10613 11005
+ 10612 11006
+ 112 11007
= 11008 1
+ 17 11000
+ 64 11010
+ 112 11006
+ 10612 11012
= 11013 10629
= 11012 1
+ 17 10999
+ 10589 11016
+ 112 11005
+ 10613 11018
= 11019 10636
= 11018 1
+ 17 10998
+ 10591 11022
+ 112 11004
+ 10614 11024
= 11025 10643
= 11024 1
+ 10594 10654
+ 112 11003
+ 10617 11029
= 11030 10650
refl 11028
law 11032
subst 11031 10654 10596 10659 11033
+ 112 10650
+ 10617 113
= 11035 11036
spec 5034 10594 5035
spec 11037 10653 11038
subst 11027 11028 10597 11034 11039
refl 11023
law 11041
subst 11026 11022 10597 11040 11042
+ 112 10643
+ 10614 113
= 11044 11045
spec 5034 10591 5035
spec 11046 10998 11047
subst 11021 11023 10598 11043 11048
refl 11017
law 11050
subst 11020 11016 10598 11049 11051
+ 112 10636
+ 10613 113
= 11053 11054
spec 5034 10589 5035
spec 11055 10999 11056
subst 11015 11017 10599 11052 11057
refl 11011
law 11059
subst 11014 11010 10599 11058 11060
+ 112 10629
+ 10612 113
= 11062 11063
spec 5034 64 5035
spec 11064 11000 11065
subst 11009 11011 10600 11061 11066
= 10587 113
= 10586 1
+ 1 1028
+ 51 11070
* 11071 10653
+ 5 2348
+ 51 11073
* 11074 11003
= 11075 1
+ 10589 10772
+ 64 11077
+ 10653 11078
+ 10613 10774
+ 10612 11080
+ 11003 11081
= 11082 1
+ 10594 10590
+ 10591 11084
+ 10589 11085
+ 64 11086
+ 5 11087
+ 10617 3875
+ 10614 11089
+ 10613 11090
+ 10612 11091
+ 17 11092
= 11093 1
+ 5 11086
+ 64 11095
+ 17 11091
+ 10612 11097
= 11098 10629
= 11097 1
+ 5 11085
+ 10589 11101
+ 17 11090
+ 10613 11103
= 11104 10636
= 11103 1
+ 5 11084
+ 10591 11107
+ 17 11089
+ 10614 11109
= 11110 10643
+ 17 10650
+ 10617 25
= 11112 11113
spec 10230 10594 10231
spec 11114 10590 11115
refl 11108
law 11117
subst 11111 11107 10998 11116 11118
+ 17 10643
+ 10614 25
= 11120 11121
spec 10230 10591 10231
spec 11122 11084 11123
subst 11106 11108 10999 11119 11124
refl 11102
law 11126
subst 11105 11101 10999 11125 11127
+ 17 10636
+ 10613 25
= 11129 11130
spec 10230 10589 10231
spec 11131 11085 11132
subst 11100 11102 11000 11128 11133
refl 11096
law 11135
subst 11099 11095 11000 11134 11136
+ 17 10629
+ 10612 25
= 11138 11139
spec 10230 64 10231
spec 11140 11086 11141
subst 11094 11096 11001 11137 11142
+ 10590 11078
+ 5 11144
+ 3875 11081
+ 17 11146
= 11147 25
= 11146 1
+ 10590 11077
+ 64 11150
+ 3875 11080
+ 10612 11152
= 11153 10629
= 11152 1
+ 10590 10772
+ 10589 11156
+ 3875 10774
+ 10613 11158
= 11159 10636
= 11158 1
+ 10590 10594
+ 10591 11162
+ 3875 10617
+ 10614 11164
= 11165 10643
spec 10667 10594 10668
refl 11163
law 11168
subst 11166 11162 11084 11167 11169
+ 3875 10643
+ 10614 10665
= 11171 11172
+ 9822 8
+ 9822 1
+ 5 11175
= 11174 11176
all 11177
spec 34 10590 1525
spec 11178 10591 11179
spec 11173 10594 11180
subst 11161 11163 11085 11170 11181
refl 11157
law 11183
subst 11160 11156 11085 11182 11184
+ 3875 10636
+ 10613 10665
= 11186 11187
spec 11178 10589 11179
spec 11188 10772 11189
subst 11155 11157 11086 11185 11190
refl 11151
law 11192
subst 11154 11150 11086 11191 11193
+ 3875 10629
+ 10612 10665
= 11195 11196
spec 11178 64 11179
spec 11197 11077 11198
subst 11149 11151 11087 11194 11199
refl 11145
law 11201
subst 11148 11144 11087 11200 11202
+ 11003 1
+ 17 10665
= 11204 11205
spec 9896 10590 9897
spec 11206 11078 11207
subst 11083 11145 11088 11203 11208
subst 11083 11088 11001 11143 11209
* 51 10653
* 11070 10653
+ 11211 11212
* 51 11003
* 11073 11003
+ 11214 11215
= 11216 1
+ 10653 11212
+ 11003 11215
= 11219 11204
= 11215 1
+ 10589 10594
+ 10956 11222
+ 10613 10617
+ 10958 11224
= 11225 1
+ 10591 11222
+ 64 11227
+ 10614 11224
+ 10612 11229
= 11230 10629
+ 10614 10636
+ 10613 10643
= 11232 11233
+ 10704 1
+ 5 11235
= 10707 11236
all 11237
spec 34 10591 1525
spec 11238 10589 11239
spec 11234 10594 11240
refl 11228
law 11242
subst 11231 11227 11077 11241 11243
spec 10961 11222 10962
subst 11226 11228 11078 11244 11245
* 1028 10653
+ 10966 11247
* 5 11003
* 2348 11003
+ 11249 11250
= 11251 1
+ 10956 11247
+ 10958 11250
= 11254 10959
= 11250 1
* 1028 5
* 1028 10590
+ 11257 11258
* 2348 17
* 2348 3875
+ 11260 11261
= 11262 1
+ 10589 11258
+ 10613 11261
= 11265 10636
= 11261 1
* 112 10590
* 1 11268
* 127 3875
* 5 11270
= 11271 59
= 11270 1
* 406 112
* 4640 127
= 11275 3147
refl 11274
law 11277
subst 11276 406 10590 10975 11278
= 1 11275
* 4640 1
* 127 311
= 11281 11282
spec 4923 17 4924
spec 11283 112 11284
subst 11280 11274 11268 11285 11278
subst 11273 11274 10827 11279 11286
subst 11273 10827 10593 10838 11287
refl 11269
law 11289
subst 11272 11268 10593 11288 11290
spec 4907 10590 4909
subst 11267 11269 10594 11291 11292
refl 11264
law 11294
subst 11266 11258 10594 11293 11295
+ 1 11261
= 11262 11297
= 11260 1
* 1 148
* 5 146
= 11301 59
refl 11300
law 11303
subst 11302 148 3297 3312 11304
spec 4907 5 4909
subst 11299 11300 10589 11305 11306
refl 11259
law 11308
subst 11298 11257 10589 11307 11309
subst 11263 11264 11222 11296 11310
* 2348 25
+ 11260 4905
= 11312 11313
* 2326 8
* 2326 5
* 2326 1
+ 11316 11317
= 11315 11318
all 11319
spec 74 1028 1525
spec 11320 5 11321
spec 11314 10590 11322
subst 11256 11259 11222 11311 11323
refl 11253
law 11325
subst 11255 11247 11222 11324 11326
+ 1 11250
= 11251 11328
refl 11248
law 11330
subst 11329 10966 10956 10971 11331
subst 11252 11253 11223 11327 11332
* 11073 1
+ 59 4905
= 11334 11335
spec 79 1028 10069
spec 11336 10653 11337
subst 11221 11248 11223 11333 11338
subst 11221 11223 11078 11246 11339
refl 11218
law 11341
subst 11220 11212 11078 11340 11342
+ 1 11215
= 11216 11344
= 11214 1
* 51 10590
+ 218 11347
* 51 3875
+ 2351 11349
= 11350 1
+ 5 11347
+ 17 11349
= 11353 25
spec 56 10590 1525
refl 11352
law 11356
subst 11354 11347 10590 11355 11357
+ 1 11349
= 11350 11359
refl 11348
law 11361
subst 11360 218 5 2409 11362
subst 11351 11352 10653 11358 11363
* 51 25
+ 2351 55
= 11365 11366
* 51 8
+ 218 55
= 11368 11369
all 11370
spec 74 51 1525
spec 11371 5 11372
spec 11367 10590 11373
subst 11346 11348 10653 11364 11374
refl 11213
law 11376
subst 11345 11211 10653 11375 11377
subst 11217 11218 11079 11343 11378
* 11074 1
+ 55 11334
= 11380 11381
spec 3475 11070 3476
spec 11382 10653 11383
subst 11076 11213 11079 11379 11384
subst 11076 11079 11001 11210 11385
* 11071 502
* 11074 10585
= 11388 11380
refl 11387
law 11390
subst 11389 502 10653 10979 11391
* 1 10585
= 10586 11393
= 723 1
+ 11070 51
+ 11073 51
= 11397 1
+ 51 1028
+ 1 11399
+ 5 289
+ 51 8
= 11401 11402
spec 34 1 1525
spec 33 51 11404
spec 11403 1028 11405
+ 1028 51
+ 1 11407
+ 2348 51
+ 5 11409
= 11410 8
+ 2348 1
+ 1 2348
= 11412 11413
spec 15 1028 1525
spec 11414 51 11415
refl 11408
law 11417
subst 11411 11407 11399 11416 11418
+ 11073 1
+ 5 11412
= 11420 11421
spec 22 1028 9939
spec 11422 51 11423
subst 11398 11408 11400 11419 11424
subst 11398 11400 11071 11406 11425
s 11070
= 1 11397
+ 11070 0
s 11429
+ 11073 0
s 11431
= 11432 193
add0 11070
law 11434
refl 11430
law 11436
subst 11433 11429 11070 11435 11437
addS 11070 0
law 11439
subst 11398 11430 11427 11438 11440
refl 11396
law 11442
subst 11428 11396 11427 11441 11443
= 723 193
= 625 1
* 3449 1
* 3451 5
= 11448 1
+ 55 311
+ 218 2456
= 11451 1
+ 1 311
+ 5 2456
= 11454 8
refl 11453
law 11456
subst 11455 311 1028 4912 11457
+ 1 2456
= 11451 11459
refl 11450
law 11461
subst 11460 55 1 3874 11462
subst 11452 11453 11070 11458 11463
spec 3471 1 3477
subst 11449 11450 11070 11464 11465
= 625 64
refl 361
law 11468
subst 11467 356 3449 3507 11469
subst 11446 11447 11070 11466 11470
refl 501
law 11472
subst 11445 361 11070 11471 11473
subst 11395 11427 11396 11444 11474
subst 11395 11396 11071 11426 11475
refl 503
law 11477
subst 11394 501 11071 11476 11478
subst 11069 11387 11072 11392 11479
subst 11069 11072 11001 11386 11480
refl 504
law 11482
subst 11068 503 11001 11481 11483
subst 10588 11002 10600 11067 11484
subst 10588 10600 508 10997 11485
gen 11486
gen 11487
gen 11488
gen 11489
mp 513 10584 11490
intro 11491
imp 480 9350
all 11493
imp 11494 89
all 11495
imp 11496 89
imp 204 11497
all 11498
spec 11498 1 1525
spec 92 1 1525
mp 92 11500 11501
intro 11502
imp 360 9350
all 11504
imp 11505 89
all 11506
imp 11507 89
imp 436 11508
imp 11498 11509
all 11510
= 7 0
imp 11512 89
all 11513
imp 11514 89
imp 11515 491
all 11516
imp 11517 89
all 11518
imp 11519 89
imp 97 11520
ind 11498
* 6 112
s 11523
* 11524 1
* 238 0
s 11526
= 11525 11527
imp 11528 89
all 11529
imp 11530 89
imp 11515 11531
all 11532
spec 11518 0 1525
spec 181 1 1525
imp 97 186
imp 236 11536
= 722 17
imp 11538 89
all 11539
imp 11540 89
imp 108 2006
imp 11541 11542
all 11543
spec 125 193 1525
spec 11544 0 11545
spec 11537 1 11546
mp 11515 11547 1525
mp 97 11548 3047
mp 180 11535 11549
intro 11550
dne 11551
intro 11552
gen 11553
mp 11533 11534 11554
intro 11555
intro 11556
mp 11521 11522 11557
spec 8548 5 8549
mp 102 11559 8551
mp 436 11560 1525
mp 204 1525 11561
= 7 618
imp 11563 89
all 11564
imp 11565 89
* 8037 17
s 11567
= 9360 11568
imp 11569 89
all 11570
imp 11571 89
imp 11566 11572
all 11573
imp 11574 89
all 11575
imp 11576 89
* 441 5
= 11578 9564
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
= 113 112
imp 11585 89
all 11586
imp 11587 89
* 571 5
= 11589 9575
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 9341 11596
imp 9511 11597
imp 8035 11598
imp 1454 11599
imp 7633 1889
imp 302 11601
all 11602
* 742 5
s 9600
= 11604 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 436 11612
imp 1782 11613
imp 11603 11614
imp 2583 11615
all 11616
= 59 747
imp 11618 89
all 11619
imp 11620 89
imp 421 11621
imp 302 11622
all 11623
* 775 5
* 7347 1
s 11626
= 11625 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 436 11634
imp 432 11635
imp 11624 11636
imp 2661 11637
all 11638
all 11639
spec 457 112 1525
spec 11640 17 11641
spec 11617 17 11642
spec 11600 5 11643
mp 417 11644 1525
mp 428 11645 1525
spec 92 17 1525
mp 11588 11646 11647
mp 797 11648 1525
= 7 620
imp 11650 89
all 11651
imp 11652 89
* 9705 17
s 11654
= 9737 11655
imp 11656 89
all 11657
imp 11658 89
imp 11653 11659
all 11660
imp 11661 89
all 11662
imp 11663 89
= 7 846
imp 11665 89
all 11666
imp 11667 89
* 8298 1
* 8329 17
s 11670
= 11669 11671
imp 11672 89
all 11673
imp 11674 89
imp 11668 11675
all 11676
imp 11677 89
all 11678
imp 11679 89
* 127 11655
+ 11681 17
* 9705 11682
s 11683
= 9737 11684
imp 11685 89
all 11686
imp 11687 89
imp 11653 11688
all 11689
* 17 9564
+ 11691 1
spec 11678 11692 1525
* 775 1
= 11694 5
imp 11695 89
all 11696
imp 11697 89
s 9814
* 9409 11699
* 112 11699
+ 11701 5
* 8037 11702
s 11703
= 1 11684
* 9705 1
s 11706
* 127 11707
+ 11708 1
* 9705 11709
s 11710
* 9707 11707
= 11711 11712
* 8329 1
s 11714
* 5 11715
+ 11716 1
* 8329 11717
s 11718
* 8329 5
s 11720
* 11721 11715
= 11719 11722
all 11723
spec 468 8037 1525
spec 11724 112 11725
spec 11713 5 11726
refl 11704
law 11728
subst 11705 11704 11700 11727 11729
= 1 127
imp 11731 89
* 9707 11655
= 9737 11733
imp 11734 89
all 11735
imp 11736 89
* 8329 252
s 11738
= 11694 11739
imp 11740 89
all 11741
imp 11742 89
* 11739 5
= 11694 11744
imp 11745 89
all 11746
imp 11747 89
imp 11743 11748
= 9657 17
imp 11750 89
all 11751
imp 11752 89
= 9657 69
imp 11754 89
all 11755
imp 11756 89
imp 11753 11757
all 11758
* 193 569
s 11760
spec 322 11761 1525
spec 11759 9409 11762
spec 11749 11699 11763
= 7 252
imp 11765 89
all 11766
imp 11767 89
= 11669 11739
imp 11769 89
all 11770
imp 11771 89
imp 9734 11772
spec 11773 1 1525
spec 209 127 9295
spec 325 1 1525
spec 324 127 11776
mp 11653 11777 1525
mp 7490 11775 11778
mp 11732 11779 1525
mp 11768 11774 11780
mp 9741 11764 11781
mp 11737 1525 11782
intro 11783
* 8329 112
s 11785
* 11739 11786
= 11669 11787
imp 11788 89
all 11789
imp 11790 89
subst 2305 1 127 1525 2307
* 846 747
s 11793
* 11794 1
= 11795 5
imp 11796 89
all 11797
imp 11798 89
* 11699 9409
= 1 11733
* 9707 1
* 1 9707
= 11802 11803
spec 66 9409 1525
spec 11804 11699 11805
refl 11700
law 11807
subst 11801 11700 11800 11806 11808
* 7317 1
= 11810 11655
imp 11811 89
all 11812
imp 11813 89
= 11795 11786
imp 11815 89
all 11816
imp 11817 89
* 11786 5
= 11795 11819
imp 11820 89
all 11821
imp 11822 89
imp 11818 11823
* 1236 780
s 11825
* 11826 1
= 11827 17
imp 11828 89
all 11829
imp 11830 89
= 11827 69
imp 11832 89
all 11833
imp 11834 89
imp 11831 11835
all 11836
spec 322 7288 1525
spec 11837 11699 11838
spec 11824 9409 11839
* 7288 17
= 11841 11699
spec 11812 17 1525
mp 11842 11843 1525
intro 11844
mp 11814 11840 11845
subst 11799 11800 11700 11809 11846
subst 11791 127 1 11792 11847
mp 11737 1525 11848
intro 11849
mp 11732 11784 11850
intro 11851
dne 11852
subst 11698 11700 11704 11730 11853
intro 11854
gen 11855
mp 11690 11693 11856
intro 11857
mp 11680 1525 11858
intro 11859
gen 11860
mp 11581 1525 11861
intro 11862
dne 11863
mp 11664 1525 11864
intro 11865
gen 11866
mp 11584 11649 11867
intro 11868
dne 11869
mp 11577 1525 11870
intro 11871
gen 11872
mp 11496 11562 11873
intro 11874
dne 11875
intro 11876
intro 11877
gen 11878
mp 11511 11558 11879
mp 11499 11503 11880
intro 11881
intro 11882
gen 11883
gen 11884
mp 500 11492 11885
intro 11886
* 17 3263
+ 11888 5
* 112 11889
s 11890
= 11891 1
* 17 17
* 5 11893
* 1 11894
+ 3480 10612
+ 11895 11896
+ 51 11897
s 406
* 11899 3263
= 1 11900
= 11900 1
+ 51 10612
+ 51 3480
* 11903 11904
+ 51 10590
* 11906 3298
= 11907 1
+ 11895 10612
+ 11904 11909
* 5 10593
+ 11911 10590
+ 3298 11912
= 11913 1
+ 3480 11909
+ 51 11915
+ 3297 11912
+ 51 11917
= 11918 289
+ 11911 1
+ 3297 11920
+ 3297 1
+ 11911 11922
= 11921 11923
+ 3302 8
+ 5 3303
= 11925 11926
all 11927
spec 34 3480 1525
spec 11928 11895 11929
spec 11924 10612 11930
refl 11916
law 11932
subst 11919 11915 11897 11931 11933
+ 3298 1
+ 51 11922
= 11935 11936
+ 2382 1
= 11938 11402
all 11939
spec 23 51 1525
spec 11940 3480 11941
spec 11937 11909 11942
subst 11914 11916 11898 11934 11943
* 51 11904
* 10612 11904
+ 11945 11946
* 51 3298
* 10590 3298
+ 11948 11949
= 11950 1
+ 11904 11946
+ 3298 11949
= 11953 11935
= 11949 1
+ 10612 11895
+ 10590 1
+ 1 10590
= 11957 11958
spec 15 10612 1525
spec 11959 11895 11960
* 10612 3480
+ 10896 11962
* 10590 51
* 10590 3297
+ 11964 11965
= 11966 1
+ 10612 11962
+ 10590 11965
= 11969 11957
= 11965 1
* 1 11893
* 5 11972
* 5 10592
* 17 11974
= 11975 1
* 64 11893
spec 10905 11893 10906
* 59 11893
* 69 10592
* 1 10592
= 11980 11981
= 70 3480
spec 66 5 1525
spec 11983 1 11984
refl 11979
law 11986
subst 11982 59 64 11985 11987
= 1 11980
* 148 1
* 112 59
= 11990 11991
all 11992
spec 86 5 1525
spec 11993 1 11994
spec 84 11893 11995
subst 11989 11979 11973 11996 11987
subst 11976 11979 11977 11988 11997
subst 11976 11977 11895 11978 11998
* 17 3480
* 5 12000
* 112 3297
* 17 12002
= 12003 70
= 12002 1
* 3480 17
* 3297 1
* 5 311
= 12007 12008
spec 85 17 4908
spec 12009 17 12010
* 70 17
* 148 112
= 12013 1028
= 311 1028
spec 66 17 1525
spec 12015 1 12016
refl 12012
law 12018
subst 12014 70 3480 12017 12019
= 1 12013
spec 10835 1 10836
spec 11992 17 12022
subst 12021 12012 12000 12023 12019
subst 12005 12012 12006 12020 12024
subst 12005 12006 11972 12011 12025
refl 12001
law 12027
subst 12004 12000 11972 12026 12028
* 17 311
= 10923 12030
spec 11993 17 11994
spec 12031 3480 12032
subst 11971 12001 11973 12029 12033
subst 11971 11973 11895 11999 12034
refl 11968
law 12036
subst 11970 11962 11895 12035 12037
+ 1 11965
= 11966 12039
spec 53 10612 1525
refl 11963
law 12042
subst 12040 10896 10612 12041 12043
subst 11967 11968 11956 12038 12044
* 10590 289
+ 11964 10923
= 12046 12047
* 3875 8
* 3875 5
+ 12050 10832
= 12049 12051
all 12052
spec 74 10612 1525
spec 12053 51 12054
spec 12048 3480 12055
subst 11955 11963 11956 12045 12056
subst 11955 11956 11909 11961 12057
refl 11952
law 12059
subst 11954 11946 11909 12058 12060
+ 1 11949
= 11950 12062
= 11948 1
* 51 51
* 51 3480
+ 12065 12066
* 51 3297
+ 12065 12068
= 12069 1
+ 51 12066
+ 51 12068
= 12072 289
spec 56 3480 1525
refl 12071
law 12075
subst 12073 12066 3480 12074 12076
+ 1 12068
= 12069 12078
spec 56 51 1525
refl 12067
law 12081
subst 12079 12065 51 12080 12082
subst 12070 12071 11904 12077 12083
* 51 289
+ 12065 55
= 12085 12086
spec 11371 51 11372
spec 12087 3480 12088
subst 12064 12067 11904 12084 12089
refl 11947
law 12091
subst 12063 11945 11904 12090 12092
subst 11951 11952 11910 12061 12093
* 11906 1
+ 55 10923
= 12095 12096
spec 3475 10612 3476
spec 12097 11904 12098
subst 11908 11947 11910 12094 12099
subst 11908 11910 11898 11944 12100
* 11903 459
* 11906 3263
= 12103 12095
= 3263 1
+ 3480 51
+ 1 3297
= 11922 12107
spec 15 3480 1525
spec 12108 51 12109
s 3480
= 1 3301
= 3301 1
+ 3480 0
s 12114
= 3323 193
add0 3480
law 12117
refl 12115
law 12119
subst 12116 12114 3480 12118 12120
addS 3480 0
law 12122
subst 12113 12115 12111 12121 12123
refl 12106
law 12125
subst 12112 12106 12111 12124 12126
= 3263 193
refl 459
law 12129
subst 12128 70 3480 12017 12130
subst 12105 12111 12106 12127 12131
subst 12105 12106 11904 12110 12132
refl 12102
law 12134
subst 12104 459 11904 12133 12135
* 1 3263
= 11900 12137
= 11899 1
+ 10612 51
spec 11959 51 11960
s 10612
+ 10590 51
= 1 12143
= 12143 1
+ 10612 0
s 12146
+ 10590 0
s 12148
= 12149 193
add0 10612
law 12151
refl 12147
law 12153
subst 12150 12146 10612 12152 12154
addS 10612 0
law 12156
subst 12145 12147 12142 12155 12157
refl 12140
law 12159
subst 12144 12140 12142 12158 12160
= 11899 193
spec 12015 5 12016
refl 464
law 12164
subst 12162 69 10612 12163 12165
subst 12139 12142 12140 12161 12166
subst 12139 12140 11903 12141 12167
refl 465
law 12169
subst 12138 464 11903 12168 12170
subst 11902 12102 11905 12136 12171
subst 11902 11905 11898 12101 12172
subst 11901 465 11898 12173 12170
+ 11897 51
+ 3297 10590
+ 11911 12176
+ 12177 51
= 12178 1
+ 51 11896
+ 11895 12180
+ 11911 289
+ 51 11920
= 12182 12183
* 17 10616
+ 12185 8
+ 12185 1
+ 5 12187
= 12186 12188
all 12189
spec 34 11895 1525
spec 12190 51 12191
spec 12184 11896 12192
+ 11896 51
+ 11895 12194
+ 12176 51
+ 11911 12196
= 12197 11920
= 12196 1
+ 3480 11903
+ 3297 289
= 12201 11936
spec 11928 51 11929
spec 12202 10612 12203
+ 3480 12140
+ 3297 12143
= 12206 11922
refl 12205
law 12208
subst 12207 12140 11903 12141 12209
+ 12176 1
+ 3297 11957
= 12211 12212
+ 3302 5
+ 12214 1
= 12215 11925
all 12216
spec 23 3480 1525
spec 12217 10612 12218
spec 12213 51 12219
subst 12199 12205 12200 12210 12220
subst 12199 12200 12180 12204 12221
refl 12195
law 12223
subst 12198 12194 12180 12222 12224
+ 12177 1
+ 11911 12211
= 12226 12227
+ 12185 5
+ 12229 1
= 12230 12186
all 12231
spec 23 11895 1525
spec 12232 11896 12233
spec 12228 51 12234
subst 12179 12195 12181 12225 12235
subst 12179 12181 11898 12193 12236
s 11897
= 1 12178
+ 11897 0
s 12240
+ 12177 0
s 12242
= 12243 193
add0 11897
law 12245
refl 12241
law 12247
subst 12244 12240 11897 12246 12248
addS 11897 0
law 12250
subst 12179 12241 12238 12249 12251
refl 12175
law 12253
subst 12239 12175 12238 12252 12254
= 11891 193
= 11890 1
* 1 10612
+ 12258 5
+ 1 12259
* 17 12260
* 5 10590
+ 12262 17
+ 5 12263
* 112 12264
= 12265 1
* 17 12259
+ 70 12267
* 112 12263
+ 148 12269
= 12270 1
+ 3480 12267
+ 3297 12269
= 12273 11922
= 12269 1
* 17 12258
+ 12276 69
* 112 12262
+ 12278 406
= 12279 1
+ 11895 69
+ 11911 406
= 12282 11920
refl 12281
law 12284
subst 12283 69 10612 12163 12285
+ 1 406
= 12279 12287
= 12278 1
* 17 10612
* 1 12290
* 5 11268
= 12292 59
= 11268 1
* 10612 17
spec 12031 17 12032
* 69 17
= 11274 1028
refl 12297
law 12299
subst 12298 69 10612 12163 12300
= 1 11274
* 406 1
* 112 70
= 12303 12304
spec 10835 5 10836
spec 12305 17 12306
subst 12302 12297 12290 12307 12300
subst 12294 12297 12295 12301 12308
subst 12294 12295 11894 12296 12309
refl 12291
law 12311
subst 12293 12290 11894 12310 12312
* 3480 10612
spec 12009 10612 12010
* 70 10612
* 148 10590
= 12317 10591
refl 12316
law 12319
subst 12318 70 3480 12017 12320
= 1 12317
spec 11992 10612 12022
subst 12322 12316 12276 12323 12320
subst 12289 12316 12314 12321 12324
subst 12289 12314 12291 12315 12325
subst 12289 12291 11895 12313 12326
refl 12277
law 12328
subst 12288 12276 11895 12327 12329
subst 12280 12281 11909 12286 12330
+ 12262 1
* 112 12332
+ 12278 311
= 12333 12334
spec 10805 12258 10806
spec 12335 5 12336
subst 12275 12277 11909 12331 12337
refl 12272
law 12339
subst 12274 12267 11909 12338 12340
+ 1 12269
= 12270 12342
refl 12268
law 12344
subst 12343 70 3480 12017 12345
subst 12271 12272 11915 12341 12346
spec 10805 1 10806
spec 10006 12259 12348
subst 12266 12268 11915 12347 12349
subst 12266 11915 11897 11931 12350
= 11890 311
= 11889 1
+ 12259 1
+ 12263 5
= 12355 1
+ 12258 13
+ 12262 8
+ 5 12332
= 12358 12359
* 17 3875
+ 12361 8
+ 12361 1
+ 5 12363
= 12362 12364
all 12365
spec 34 12258 1525
spec 12366 1 12367
spec 12360 5 12368
+ 12258 8
+ 12262 18
= 12371 12332
refl 12370
law 12373
subst 12372 8 13 10188 12374
+ 12263 1
+ 12262 25
= 12376 12377
+ 12361 5
+ 12379 1
= 12380 12362
all 12381
spec 23 12258 1525
spec 12382 5 12383
spec 12378 1 12384
subst 12356 12370 12357 12375 12385
subst 12356 12357 12260 12369 12386
= 11889 13
= 11888 1
* 5 11904
* 17 3298
= 12391 1
+ 5 12258
spec 2386 12258 2387
* 5 3480
+ 9990 12395
* 17 3297
+ 9993 12397
= 12398 1
+ 5 12395
+ 17 12397
= 12401 25
= 12397 1
* 64 17
spec 10905 17 10906
* 59 17
* 69 112
= 12407 1028
refl 12406
law 12409
subst 12408 59 64 11985 12410
= 1 12407
spec 84 17 11995
subst 12412 12406 12395 12413 12410
subst 12403 12406 12404 12411 12414
subst 12403 12404 12258 12405 12415
refl 12400
law 12417
subst 12402 12395 12258 12416 12418
+ 1 12397
= 12398 12420
refl 12396
law 12422
subst 12421 9990 5 4730 12423
subst 12399 12400 12393 12419 12424
spec 10022 3480 10023
subst 12392 12396 12393 12425 12426
subst 12392 12393 12259 12394 12427
= 11888 70
refl 460
law 12430
subst 12429 459 11904 12133 12431
subst 12389 12390 12259 12428 12432
refl 461
law 12434
subst 12388 460 12259 12433 12435
subst 12353 12354 12260 12387 12436
refl 462
law 12438
subst 12352 461 12260 12437 12439
subst 12257 12261 11897 12351 12440
refl 463
law 12442
subst 12256 462 11897 12441 12443
subst 11892 12238 12175 12255 12444
subst 11892 12175 11898 12237 12445
subst 11892 11898 465 12174 12446
gen 12447
gen 12448
gen 12449
mp 469 11887 12450
intro 12451
* 6664 5
* 7288 1
s 12454
= 12453 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
= 58 252
imp 12463 89
all 12464
spec 8034 193 1525
spec 293 1 1525
mp 293 12466 12467
= 113 127
imp 12469 89
all 12470
imp 12471 89
imp 692 186
imp 7912 12473
spec 11544 17 11545
spec 12474 112 12475
+ 193 5
= 12477 17
spec 478 5 1525
+ 6 17
= 12480 1
+ 51 13
+ 168 5
= 1 12483
= 12483 1
+ 4974 5
= 12486 1
+ 51 18
= 12488 289
refl 11402
law 12490
subst 12489 8 13 10188 12491
+ 4974 1
+ 51 25
= 12493 12494
spec 11940 5 11941
spec 12495 1 12496
subst 12487 11402 12482 12492 12497
= 12483 13
refl 7
law 12500
subst 12499 6 2382 2416 12501
subst 12485 11938 12482 12498 12502
subst 12484 7 12482 12503 12501
+ 289 5
spec 11940 1 11941
spec 11939 5 12506
= 12480 42
= 6 1
spec 15 1 1525
spec 14 51 12510
= 1 2385
= 2385 1
+ 1 0
s 12514
= 2393 193
add0 1
law 12517
refl 12515
law 12519
subst 12516 12514 1 12518 12520
addS 1 0
law 12522
subst 12513 12515 193 12521 12523
refl 3308
law 12525
subst 12512 3308 193 12524 12526
subst 12509 3308 289 12511 12527
refl 12477
law 12529
subst 12508 193 289 12528 12530
subst 12481 12505 12482 12507 12531
subst 12481 12482 7 12504 12532
subst 12481 7 17 1525 12533
mp 12478 12479 12534
intro 12535
mp 480 12476 12536
mp 12472 12537 1525
mp 9341 12468 12538
* 8176 5
s 11810
= 12540 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
* 6664 1
* 6663 6663
* 6663 12550
s 12551
= 12549 12552
imp 12553 89
all 12554
= 289 6663
imp 12556 89
all 12557
imp 12558 89
spec 404 437 1525
= 289 625
imp 12561 89
all 12562
imp 12563 89
imp 302 12564
imp 2164 12565
spec 309 168 1525
spec 12566 252 12567
mp 2142 12568 9542
mp 2583 12569 1525
mp 12559 12560 12570
* 620 747
s 12572
* 12573 5
s 11795
= 12574 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
* 618 8175
* 3222 12583
+ 12584 5
* 8176 12585
= 12586 12541
imp 12587 89
all 12588
imp 12589 89
* 356 6663
* 3262 12591
+ 12592 1
spec 12580 12593 1525
* 6664 12593
* 7288 12592
s 12596
= 12595 12597
spec 12588 12592 1525
= 12586 1
* 6664 12592
+ 12601 12549
* 8176 12584
+ 12603 12540
= 12604 1
+ 12601 12552
* 8175 8175
* 8175 12607
s 12608
+ 12603 12609
= 12610 1
* 570 12592
s 12612
+ 12601 12613
* 7226 12584
s 12615
+ 12603 12616
= 12617 1
+ 6664 570
* 12619 12592
s 12620
+ 8176 7226
* 12622 12584
s 12623
* 1 12584
s 12625
= 12624 12626
= 1 7317
= 7317 1
+ 356 168
* 12630 569
s 12631
+ 618 356
* 12633 576
s 12634
= 12635 1
+ 6663 570
s 12637
= 1 12622
+ 8176 1
+ 8175 1
s 12641
= 12640 12642
spec 11 6663 1525
spec 12643 570 12644
refl 12619
law 12646
subst 12639 12619 12638 12645 12647
= 12635 193
* 12633 1
+ 628 361
= 12650 12651
+ 620 5
* 12653 1
+ 8775 59
= 12654 12655
all 12656
spec 80 356 1525
spec 12657 168 12658
spec 12652 569 12659
refl 12632
law 12661
subst 12649 12631 12637 12660 12662
subst 12636 12638 12619 12648 12663
s 4804
= 7317 12665
+ 356 17
s 12667
= 1 12633
addS 356 17
law 12670
refl 12630
law 12672
subst 12669 12630 12668 12671 12673
= 620 193
+ 618 112
= 1 12676
refl 12667
law 12678
subst 12677 12667 127 1525 12679
refl 618
law 12681
subst 12675 127 12667 12680 12682
subst 10159 12668 12630 12674 12683
refl 7288
law 12685
subst 12666 618 12630 12684 12686
subst 12629 12632 12619 12664 12687
subst 12628 7288 12619 12688 12686
refl 12621
law 12690
subst 12627 12619 7288 12689 12691
+ 12601 12612
s 12693
+ 12603 12615
s 12695
= 12696 193
= 1 12623
* 12622 1
* 8176 1
* 7226 1
+ 12700 12701
= 12699 12702
+ 12573 5
* 12704 1
* 12573 1
+ 12706 59
= 12705 12707
all 12708
spec 80 6664 1525
spec 12709 570 12710
spec 12703 12592 12711
refl 12620
law 12713
subst 12698 12620 12693 12712 12714
refl 12694
law 12716
subst 12697 12693 12620 12715 12717
addS 12601 12612
law 12719
subst 12618 12694 12621 12718 12720
subst 12618 12621 12597 12692 12721
+ 12603 193
= 12610 12723
= 1 12615
= 12615 1
* 168 3262
* 569 12591
* 12727 12728
* 576 12583
* 1 12730
= 12731 12608
* 356 3222
= 1 12733
= 12733 1
* 168 5
* 356 12736
* 356 17
* 618 12738
= 12739 628
refl 12737
law 12741
subst 12740 12736 569 1525 12742
+ 12262 3297
+ 10612 12744
+ 5 12745
= 1 12739
= 12739 1
+ 5 10612
* 3449 12749
* 3451 10595
= 12751 1
+ 12749 12744
+ 10595 1
+ 17 11957
= 12754 12755
spec 9896 10612 9897
spec 12756 12744 12757
* 51 12749
* 112 12749
+ 12759 12760
* 51 10595
* 127 10595
+ 12762 12763
= 12764 1
+ 12749 12760
+ 10595 12763
= 12767 12754
= 12763 1
+ 3297 12262
spec 3305 12262 3306
* 112 10612
+ 148 12772
* 127 10590
+ 146 12774
= 12775 1
+ 3297 12772
+ 3302 12774
= 12778 3303
= 12774 1
* 5 406
* 17 4640
= 12782 70
refl 12781
law 12784
subst 12783 406 10590 10975 12785
* 3297 17
* 3302 1
* 17 1359
= 12788 12789
spec 11993 112 11994
spec 12790 17 12791
* 148 17
* 146 112
= 12794 1028
refl 12793
law 12796
subst 12795 148 3297 3312 12797
= 1 12794
* 146 1
* 127 70
= 12800 12801
spec 4923 5 4924
spec 12802 17 12803
subst 12799 12793 12772 12804 12797
subst 12780 12793 12787 12798 12805
subst 12780 12787 12781 12792 12806
subst 12780 12781 12262 12786 12807
refl 12777
law 12809
subst 12779 12772 12262 12808 12810
+ 1 12774
= 12775 12812
refl 12773
law 12814
subst 12813 148 3297 3312 12815
subst 12776 12777 12770 12811 12816
* 127 25
+ 146 1359
= 12818 12819
* 252 8
+ 3533 2541
= 12821 12822
all 12823
spec 74 112 1525
spec 12824 5 12825
spec 12820 10612 12826
subst 12769 12773 12770 12817 12827
subst 12769 12770 12744 12771 12828
refl 12766
law 12830
subst 12768 12760 12744 12829 12831
+ 1 12763
= 12764 12833
= 12762 1
* 51 10612
+ 218 12836
+ 2351 11347
= 12838 1
+ 5 12836
+ 17 11347
= 12841 25
spec 56 10612 1525
refl 12840
law 12844
subst 12842 12836 10612 12843 12845
+ 1 11347
= 12838 12847
refl 12837
law 12849
subst 12848 218 5 2409 12850
subst 12839 12840 12749 12846 12851
spec 11367 10612 11373
subst 12835 12837 12749 12852 12853
refl 12761
law 12855
subst 12834 12759 12749 12854 12856
subst 12765 12766 12753 12832 12857
spec 3471 12749 3477
subst 12752 12761 12753 12858 12859
subst 12752 12753 12746 12758 12860
* 3449 12736
* 3451 12738
= 12863 3469
= 12738 1
* 4974 5
* 3449 17
= 12867 1
+ 218 69
+ 2351 406
= 12870 1
+ 5 69
+ 17 406
= 12873 25
refl 12872
law 12875
subst 12874 69 10612 12163 12876
= 12870 12287
refl 12869
law 12879
subst 12878 218 5 2409 12880
subst 12871 12872 12749 12877 12881
= 11447 11450
spec 3475 17 3476
spec 12883 5 12884
subst 12868 12869 12749 12882 12885
= 12738 3480
refl 12736
law 12888
subst 12887 168 4974 5017 12889
subst 12865 12866 12749 12886 12890
refl 12862
law 12892
subst 12864 12736 12749 12891 12893
* 1 12738
= 12739 12895
subst 12896 356 3449 3507 12742
subst 12748 12862 12750 12894 12897
subst 12748 12750 12746 12861 12898
subst 12747 12737 12746 12899 12742
* 4974 3446
+ 17 3302
* 3449 12902
= 12903 1
+ 10612 12262
+ 3446 12905
+ 10590 12361
+ 12902 12907
= 12908 1
+ 3297 12905
+ 5 12910
+ 3302 12907
+ 17 12912
= 12913 25
= 12912 1
+ 10612 12770
+ 3302 12361
+ 10590 12917
= 12918 11957
refl 12916
law 12920
subst 12919 12770 12744 12771 12921
+ 3302 11957
+ 10590 3303
= 12923 12924
+ 854 8
+ 854 1
+ 5 12927
= 12926 12928
all 12929
spec 34 3297 1525
spec 12930 10612 12931
spec 12925 12262 12932
subst 12915 12916 12745 12922 12933
refl 12911
law 12935
subst 12914 12910 12745 12934 12936
+ 12902 1
+ 17 3303
= 12938 12939
spec 9896 3297 9897
spec 12940 12905 12941
subst 12909 12911 12746 12937 12942
* 51 3446
* 17 3446
+ 12944 12945
* 51 12902
* 112 12902
+ 12947 12948
= 12949 1
+ 3446 12945
+ 12902 12948
= 12952 12938
= 12948 1
+ 69 12397
* 112 3302
+ 406 12956
= 12957 1
+ 10612 12397
+ 10590 12956
= 12960 11957
= 12956 1
* 10612 112
spec 12031 112 12032
* 406 127
= 12965 3147
refl 12407
law 12967
subst 12966 69 10612 12163 12968
= 1 12965
spec 12305 112 12306
subst 12970 12407 12397 12971 12968
subst 12962 12407 12963 12969 12972
subst 12962 12963 12262 12964 12973
refl 12959
law 12975
subst 12961 12397 12262 12974 12976
+ 1 12956
= 12957 12978
refl 12955
law 12980
subst 12979 69 10612 12163 12981
subst 12958 12959 12905 12977 12982
* 112 25
+ 406 311
= 12984 12985
spec 10805 5 10806
spec 12986 3297 12987
subst 12954 12955 12905 12983 12988
refl 12951
law 12990
subst 12953 12945 12905 12989 12991
+ 1 12948
= 12949 12993
= 12947 1
+ 218 12068
* 51 3302
+ 2351 12997
= 12998 1
+ 5 12068
+ 17 12997
= 13001 25
spec 56 3297 1525
refl 13000
law 13004
subst 13002 12068 3297 13003 13005
+ 1 12997
= 12998 13007
refl 12996
law 13009
subst 13008 218 5 2409 13010
subst 12999 13000 3446 13006 13011
spec 11367 3297 11373
subst 12995 12996 3446 13012 13013
refl 12946
law 13015
subst 12994 12944 3446 13014 13016
subst 12950 12951 12906 12992 13017
spec 12883 3446 12884
subst 12904 12946 12906 13018 13019
subst 12904 12906 12746 12943 13020
* 4974 3262
* 3449 3222
= 13023 11447
refl 13022
law 13025
subst 13024 3262 3446 3511 13026
* 1 3222
= 12733 13028
refl 12727
law 13030
subst 13029 168 4974 5017 13031
subst 12735 13022 12901 13027 13032
subst 12735 12901 12746 13021 13033
subst 12735 12746 12737 12900 13034
subst 12735 12737 6663 12743 13035
subst 12734 12727 6663 13036 13031
* 8175 1
= 13038 12608
= 1 12730
= 12730 1
* 569 356
* 13042 6663
* 576 618
* 13044 8175
* 1 8175
= 13045 13046
= 1609 4804
spec 66 569 1525
spec 13048 356 13049
refl 13043
law 13051
subst 13047 13042 6663 13050 13052
= 1 13045
* 13044 1
* 576 628
= 13055 13056
* 747 5
* 13058 1
* 747 59
= 13059 13060
all 13061
spec 86 569 1525
spec 13062 356 13063
spec 13057 6663 13064
subst 13054 13043 12728 13065 13052
subst 13041 13043 12550 13053 13066
refl 12728
law 13068
subst 13040 12728 12550 13067 13069
refl 12551
law 13071
subst 13039 12550 12728 13070 13072
subst 12732 6663 12727 13037 13073
* 3222 1
* 7226 13075
* 12733 1609
= 13076 13077
* 7272 59
* 625 1759
= 13079 13080
all 13081
* 5616 59
* 1001 70
= 13083 13084
all 13085
all 13086
spec 412 168 1525
spec 13087 569 13088
spec 13082 3262 13089
spec 13078 12591 13090
subst 12726 12729 12551 13074 13091
refl 12612
law 13093
subst 12725 12612 12551 13092 13094
refl 12606
law 13096
subst 12724 12551 12612 13095 13097
subst 12611 12614 12597 12722 13098
+ 12603 1
= 12604 13100
refl 12602
law 13102
subst 13101 12549 12552 1525 13103
subst 12605 12606 12597 13099 13104
+ 12584 1
* 8176 13106
+ 12603 12700
= 13107 13108
* 12573 8
+ 12574 12706
= 13110 13111
all 13112
spec 74 6664 1525
spec 13113 12592 13114
spec 13109 1 13115
subst 12600 12602 12597 13105 13116
mp 12598 12599 13117
intro 13118
mp 12590 12594 13119
intro 13120
mp 12582 1525 13121
intro 13122
gen 13123
mp 12555 12571 13124
intro 13125
dne 13126
mp 12548 1525 13127
intro 13128
gen 13129
mp 12465 12539 13130
intro 13131
dne 13132
mp 12462 1525 13133
intro 13134
gen 13135
mp 435 1525 13136
intro 13137
dne 13138
intro 13139
intro 13140
intro 13141
intro 13142
gen 13143
gen 13144
gen 13145
gen 13146
mp 458 12452 13147
intro 13148
* 4640 69
= 13150 1
* 112 83
* 112 69
* 127 13153
= 13154 1
* 112 10904
* 146 148
= 1 13157
spec 12802 70 12803
refl 408
law 13160
subst 13158 408 13156 13159 13161
= 13154 1359
= 13153 1
* 17 148
= 1 13165
= 13165 1
= 13165 70
refl 10904
law 13169
subst 13168 70 3480 12017 13170
subst 13167 12395 12258 12416 13171
subst 13166 10904 12258 13172 13170
* 17 64
= 12772 1
* 1 69
= 12781 59
refl 13176
law 13178
subst 13177 69 10612 12163 13179
* 3480 5
spec 12009 5 12010
* 70 5
= 12793 3480
refl 13183
law 13185
subst 13184 70 3480 12017 13186
= 1 12793
spec 11992 5 12022
subst 13188 13183 13174 13189 13186
subst 13175 13183 13181 13187 13190
subst 13175 13181 13176 13182 13191
subst 13175 13176 12258 13180 13192
= 13153 311
refl 83
law 13195
subst 13194 59 64 11985 13196
subst 13164 13174 12258 13193 13197
subst 13164 12258 10904 13173 13198
refl 13152
law 13200
subst 13163 83 10904 13199 13201
subst 13155 13156 408 13162 13202
spec 11283 59 11284
subst 13151 13152 408 13203 13204
gen 13205
gen 13206
gen 13207
gen 13208
mp 413 13149 13209
intro 13210
spec 395 1 1525
mp 302 13212 1525
* 168 1
* 17 11893
s 13215
= 13214 13216
imp 13217 89
all 13218
imp 13219 89
s 59
* 6 13221
= 13222 399
spec 13218 13221 1525
s 64
* 193 13225
* 1 1
* 1 13227
s 13228
= 13226 13229
subst 3183 5 193 1525 3191
* 6 5
s 13232
* 6905 13233
= 13234 1
+ 13227 13228
+ 13227 13236
+ 13227 13237
+ 1 13238
+ 1 13239
+ 1 13240
+ 51 13241
+ 51 13242
* 193 193
* 193 13244
s 13245
* 6 6
* 6 13247
s 13248
= 1 13249
= 13249 1
+ 13242 51
+ 397 398
+ 397 13253
+ 397 13254
+ 5 13255
+ 5 13256
+ 5 13257
+ 51 13258
+ 13259 51
= 13260 1
+ 13241 51
+ 51 13262
+ 13258 51
+ 51 13264
= 13265 289
= 13264 1
+ 51 13240
+ 1 13268
spec 11403 13240 11405
+ 13240 51
+ 1 13271
+ 13257 51
+ 5 13273
= 13274 8
= 13273 1
+ 51 13239
+ 1 13277
spec 11403 13239 11405
+ 13239 51
+ 1 13280
+ 13256 51
+ 5 13282
= 13283 8
= 13282 1
+ 51 13238
+ 1 13286
spec 11403 13238 11405
+ 13238 51
+ 1 13289
+ 13255 51
+ 5 13291
= 13292 8
= 13291 1
+ 51 13237
+ 13227 13295
+ 397 289
+ 397 1
+ 51 13298
= 13297 13299
+ 11893 8
+ 11893 1
+ 5 13302
= 13301 13303
all 13304
spec 34 13227 1525
spec 13305 51 13306
spec 13300 13237 13307
+ 13237 51
+ 13227 13309
+ 13254 51
+ 397 13311
= 13312 13298
= 13311 1
+ 51 13236
+ 13227 13315
spec 13300 13236 13307
+ 13236 51
+ 13227 13318
+ 13253 51
+ 397 13320
= 13321 13298
= 13320 1
+ 51 13228
+ 13227 13324
spec 13300 13228 13307
+ 13228 51
+ 13227 13327
+ 398 51
+ 397 13329
= 13330 13298
+ 398 1
+ 1 398
= 13332 13333
spec 15 13228 1525
spec 13334 51 13335
refl 13328
law 13337
subst 13331 13327 13324 13336 13338
+ 13253 1
+ 397 13332
= 13340 13341
+ 11893 5
+ 13343 1
= 13344 13301
all 13345
spec 23 13227 1525
spec 13346 13228 13347
spec 13342 51 13348
subst 13323 13328 13325 13339 13349
subst 13323 13325 13315 13326 13350
refl 13319
law 13352
subst 13322 13318 13315 13351 13353
+ 13254 1
+ 397 13340
= 13355 13356
spec 13346 13236 13347
spec 13357 51 13358
subst 13314 13319 13316 13354 13359
subst 13314 13316 13295 13317 13360
refl 13310
law 13362
subst 13313 13309 13295 13361 13363
+ 13255 1
+ 397 13355
= 13365 13366
spec 13346 13237 13347
spec 13367 51 13368
subst 13294 13310 13296 13364 13369
subst 13294 13296 13286 13308 13370
refl 13290
law 13372
subst 13293 13289 13286 13371 13373
+ 13256 1
+ 5 13365
= 13375 13376
spec 22 13238 9939
spec 13377 51 13378
subst 13285 13290 13287 13374 13379
subst 13285 13287 13277 13288 13380
refl 13281
law 13382
subst 13284 13280 13277 13381 13383
+ 13257 1
+ 5 13375
= 13385 13386
spec 22 13239 9939
spec 13387 51 13388
subst 13276 13281 13278 13384 13389
subst 13276 13278 13268 13279 13390
refl 13272
law 13392
subst 13275 13271 13268 13391 13393
+ 13258 1
+ 5 13385
= 13395 13396
spec 22 13240 9939
spec 13397 51 13398
subst 13267 13272 13269 13394 13399
subst 13267 13269 13242 13270 13400
refl 13263
law 13402
subst 13266 13262 13242 13401 13403
+ 13259 1
+ 51 13395
= 13405 13406
spec 11940 13241 11941
spec 13407 51 13408
subst 13261 13263 13243 13404 13409
s 13242
= 1 13260
+ 13242 0
s 13413
+ 13259 0
s 13415
= 13416 193
add0 13242
law 13418
refl 13414
law 13420
subst 13417 13413 13242 13419 13421
addS 13242 0
law 13423
subst 13261 13414 13411 13422 13424
refl 13252
law 13426
subst 13412 13252 13411 13425 13427
= 13249 193
= 13248 1
+ 1 13227
+ 1 13431
+ 51 13432
* 289 13433
+ 5 397
+ 5 13435
+ 51 13436
* 2382 13437
= 13438 1
+ 1 13237
+ 13433 13440
+ 5 13254
+ 13437 13442
= 13443 1
+ 13432 13440
+ 51 13445
+ 13436 13442
+ 51 13447
= 13448 289
= 13447 1
+ 13431 13440
+ 1 13451
+ 13435 13442
+ 5 13453
= 13454 8
= 13453 1
+ 13227 13440
+ 1 13457
+ 397 13442
+ 5 13459
= 13460 8
+ 397 8
+ 5 13298
= 13462 13463
spec 13305 1 13306
spec 13464 13237 13465
refl 13458
law 13467
subst 13461 13457 13239 13466 13468
+ 13435 1
= 13470 13463
spec 22 13227 9939
spec 13471 13440 13472
subst 13456 13458 13240 13469 13473
refl 13452
law 13475
subst 13455 13451 13240 13474 13476
+ 13436 1
+ 5 13470
= 13478 13479
spec 22 13431 9939
spec 13480 13440 13481
subst 13450 13452 13241 13477 13482
refl 13446
law 13484
subst 13449 13445 13241 13483 13485
+ 13437 1
+ 51 13478
= 13487 13488
spec 11940 13432 11941
spec 13489 13440 13490
subst 13444 13446 13242 13486 13491
* 51 13433
* 1 13433
+ 13493 13494
* 51 13437
* 5 13437
+ 13496 13497
= 13498 1
+ 13433 13494
+ 13437 13497
= 13501 13487
= 13497 1
* 1 13432
+ 52 13504
* 5 13436
+ 9990 13506
= 13507 1
+ 1 13504
+ 5 13506
= 13510 8
= 13506 1
* 1 13431
+ 13227 13513
* 5 13435
+ 397 13515
= 13516 13298
* 5 8
+ 397 59
= 13518 13519
spec 73 1 10043
spec 13520 13227 13521
refl 13514
law 13523
subst 13517 13513 13236 13522 13524
spec 13520 13431 13521
subst 13512 13514 13237 13525 13526
refl 13509
law 13528
subst 13511 13504 13237 13527 13529
+ 1 13506
= 13507 13531
refl 13505
law 13533
subst 13532 52 1 10051 13534
subst 13508 13509 13440 13530 13535
spec 10058 13432 10059
subst 13503 13505 13440 13536 13537
refl 13500
law 13539
subst 13502 13494 13440 13538 13540
+ 1 13497
= 13498 13542
= 13496 1
* 51 13432
+ 12065 13545
* 51 13436
+ 12065 13547
= 13548 1
+ 51 13545
+ 51 13547
= 13551 289
= 13547 1
* 51 13431
+ 55 13554
* 51 13435
+ 218 13556
= 13557 1
+ 1 13554
+ 5 13556
= 13560 8
= 13556 1
* 51 13227
+ 55 13563
* 51 397
+ 218 13565
= 13566 1
+ 1 13563
+ 5 13565
= 13569 8
spec 56 13227 1525
refl 13568
law 13572
subst 13570 13563 13227 13571 13573
+ 1 13565
= 13566 13575
refl 13564
law 13577
subst 13576 55 1 3874 13578
subst 13567 13568 13431 13574 13579
spec 11371 1 11372
spec 11370 13227 13581
subst 13562 13564 13431 13580 13582
refl 13559
law 13584
subst 13561 13554 13431 13583 13585
+ 1 13556
= 13557 13587
refl 13555
law 13589
subst 13588 55 1 3874 13590
subst 13558 13559 13432 13586 13591
spec 11370 13431 13581
subst 13553 13555 13432 13592 13593
refl 13550
law 13595
subst 13552 13545 13432 13594 13596
+ 1 13547
= 13548 13598
refl 13546
law 13600
subst 13599 12065 51 12080 13601
subst 13549 13550 13433 13597 13602
spec 12087 13432 12088
subst 13544 13546 13433 13603 13604
refl 13495
law 13606
subst 13543 13493 13433 13605 13607
subst 13499 13500 13441 13541 13608
spec 3475 1 3476
spec 3474 13433 13610
subst 13439 13495 13441 13609 13611
subst 13439 13441 13242 13492 13612
* 289 13244
* 2382 13247
= 13615 3472
= 13247 1
* 289 289
* 2382 2382
= 13619 1
+ 289 13431
spec 11939 13431 12506
* 1 289
+ 12085 13623
* 51 2382
* 5 2382
+ 13625 13626
= 13627 1
+ 289 13623
+ 2382 13626
= 13630 11938
= 13626 1
+ 52 13227
+ 9990 397
+ 1 397
= 13634 13635
refl 13633
law 13637
subst 13636 52 1 10051 13638
spec 10058 1 10059
subst 13632 13633 13431 13639 13640
refl 13629
law 13642
subst 13631 13623 13431 13641 13643
+ 1 13626
= 13627 13645
= 13625 1
+ 12065 218
= 13648 1
+ 51 55
+ 51 218
= 13651 289
refl 13650
law 13653
subst 13652 55 1 3874 13654
+ 1 218
= 13648 13656
refl 12086
law 13658
subst 13657 12065 51 12080 13659
subst 13649 13650 289 13655 13660
spec 12087 1 12088
subst 13647 12086 289 13661 13662
refl 13624
law 13664
subst 13646 12085 289 13663 13665
subst 13628 13629 13621 13644 13666
spec 3474 289 13610
subst 13620 13624 13621 13667 13668
subst 13620 13621 13433 13622 13669
* 289 193
* 2382 6
= 13672 3472
refl 13671
law 13674
subst 13673 193 289 12528 13675
* 1 6
= 13247 13677
refl 13244
law 13679
subst 13678 193 289 12528 13680
subst 13617 13671 13618 13676 13681
subst 13617 13618 13433 13670 13682
refl 13614
law 13684
subst 13616 13244 13433 13683 13685
* 1 13247
= 13248 13687
refl 13245
law 13689
subst 13688 193 289 12528 13690
subst 13430 13614 13434 13686 13691
subst 13430 13434 13242 13613 13692
refl 13246
law 13694
subst 13429 13245 13242 13693 13695
subst 13251 13411 13252 13428 13696
subst 13251 13252 13243 13410 13697
subst 13250 13246 13243 13698 13695
+ 51 289
+ 51 13431
* 13700 13701
+ 51 2382
+ 51 13435
* 13703 13704
= 13705 1
+ 1 13440
+ 51 13707
+ 13701 13708
+ 5 13442
+ 51 13710
+ 13704 13711
= 13712 1
+ 13431 13708
+ 51 13714
+ 13435 13711
+ 51 13716
= 13717 289
= 13716 1
+ 13227 13708
+ 1 13720
+ 397 13711
+ 5 13722
= 13723 8
= 13722 1
+ 13227 13707
+ 51 13726
+ 397 13710
+ 51 13728
= 13729 289
= 13728 1
spec 13464 13440 13465
subst 13731 13458 13240 13469 13732
refl 13727
law 13734
subst 13730 13726 13240 13733 13735
spec 13300 13707 13307
subst 13725 13727 13268 13736 13737
refl 13721
law 13739
subst 13724 13720 13268 13738 13740
spec 13471 13708 13472
subst 13719 13721 13269 13741 13742
subst 13719 13269 13242 13270 13743
refl 13715
law 13745
subst 13718 13714 13242 13744 13746
+ 13704 1
+ 51 13470
= 13748 13749
spec 11940 13431 11941
spec 13750 13708 13751
subst 13713 13715 13243 13747 13752
* 51 13701
* 289 13701
+ 13754 13755
* 51 13704
* 2382 13704
+ 13757 13758
= 13759 1
+ 13701 13755
+ 13704 13758
= 13762 13748
= 13758 1
+ 1 13236
+ 13701 13765
+ 5 13253
+ 13704 13767
= 13768 1
+ 13431 13765
+ 51 13770
+ 13435 13767
+ 51 13772
= 13773 289
= 13772 1
+ 13227 13765
+ 1 13776
+ 397 13767
+ 5 13778
= 13779 8
spec 13464 13236 13465
refl 13777
law 13782
subst 13780 13776 13440 13781 13783
spec 13471 13765 13472
subst 13775 13777 13707 13784 13785
refl 13771
law 13787
subst 13774 13770 13707 13786 13788
spec 13750 13765 13751
subst 13769 13771 13708 13789 13790
* 1 13701
+ 13754 13792
* 5 13704
+ 13757 13794
= 13795 1
+ 13701 13792
+ 13704 13794
= 13798 13748
= 13794 1
+ 52 13513
+ 9990 13515
= 13802 1
+ 1 13513
+ 5 13515
= 13805 8
refl 13804
law 13807
subst 13806 13513 13236 13522 13808
+ 1 13515
= 13802 13810
refl 13801
law 13812
subst 13811 52 1 10051 13813
subst 13803 13804 13765 13809 13814
spec 10058 13431 10059
subst 13800 13801 13765 13815 13816
refl 13797
law 13818
subst 13799 13792 13765 13817 13819
+ 1 13794
= 13795 13821
= 13757 1
+ 12065 13554
+ 12065 13556
= 13825 1
+ 51 13554
+ 51 13556
= 13828 289
refl 13827
law 13830
subst 13829 13554 13431 13583 13831
= 13825 13587
refl 13824
law 13834
subst 13833 12065 51 12080 13835
subst 13826 13827 13701 13832 13836
spec 12087 13431 12088
subst 13823 13824 13701 13837 13838
refl 13793
law 13840
subst 13822 13754 13701 13839 13841
subst 13796 13797 13766 13820 13842
spec 3474 13701 13610
subst 13764 13793 13766 13843 13844
subst 13764 13766 13708 13791 13845
refl 13761
law 13847
subst 13763 13755 13708 13846 13848
+ 1 13758
= 13759 13850
refl 13756
law 13852
subst 13851 13754 13701 13839 13853
subst 13760 13761 13709 13849 13854
* 13703 1
+ 55 3472
= 13856 13857
spec 3475 289 3476
spec 13858 13701 13859
subst 13706 13756 13709 13855 13860
subst 13706 13709 13243 13753 13861
* 193 1
s 13863
* 13700 13864
* 13703 13233
= 13866 13856
= 13233 1
+ 13431 51
+ 13435 51
= 13870 1
+ 51 13227
+ 1 13872
spec 11403 13227 11405
+ 13227 51
+ 1 13875
+ 397 51
+ 5 13877
= 13878 8
= 13298 13635
spec 15 13227 1525
spec 13880 51 13881
refl 13876
law 13883
subst 13879 13875 13872 13882 13884
spec 13471 51 13472
subst 13871 13876 13873 13885 13886
subst 13871 13873 13701 13874 13887
s 13431
= 1 13870
+ 13431 0
s 13891
+ 13435 0
s 13893
= 13894 193
add0 13431
law 13896
refl 13892
law 13898
subst 13895 13891 13431 13897 13899
addS 13431 0
law 13901
subst 13871 13892 13889 13900 13902
refl 13869
law 13904
subst 13890 13869 13889 13903 13905
= 13233 193
= 13232 1
* 289 1
* 2382 5
= 13910 1
+ 55 13227
+ 218 397
= 13913 13635
refl 13912
law 13915
subst 13914 55 1 3874 13916
spec 3474 1 13610
subst 13911 13912 13431 13917 13918
= 13232 64
refl 13863
law 13921
subst 13920 193 289 12528 13922
subst 13908 13909 13431 13919 13923
refl 13864
law 13925
subst 13907 13863 13431 13924 13926
subst 13868 13889 13869 13906 13927
subst 13868 13869 13701 13888 13928
refl 13865
law 13930
subst 13867 13864 13701 13929 13931
* 1 13233
= 13234 13933
s 193
= 6905 1
+ 289 51
+ 2382 51
= 13938 1
+ 51 3308
+ 51 2385
= 13941 289
refl 13940
law 13943
subst 13942 3308 289 12511 13944
spec 11939 51 12506
subst 13939 13940 13700 13945 13946
s 289
= 1 13938
+ 289 0
s 13950
+ 2382 0
s 13952
= 13953 193
add0 289
law 13955
refl 13951
law 13957
subst 13954 13950 289 13956 13958
addS 289 0
law 13960
subst 13939 13951 13948 13959 13961
refl 13937
law 13963
subst 13949 13937 13948 13962 13964
= 6905 193
refl 13935
law 13967
subst 13966 193 289 12528 13968
subst 13936 13948 13937 13965 13969
subst 13936 13937 13700 13947 13970
* 13935 13864
refl 13972
law 13973
subst 13934 13935 13700 13971 13974
subst 13235 13865 13702 13932 13975
subst 13235 13702 13243 13862 13976
subst 13235 13243 13246 13699 13977
subst 13230 193 5 13231 13978
mp 13223 13224 13979
intro 13980
mp 13220 1525 13981
intro 13982
gen 13983
mp 196 13213 13984
intro 13985
dne 13986
intro 13987
gen 13988
mp 405 13211 13989
intro 13990
spec 198 1 1525
mp 302 2981 1525
mp 2977 13993 2988
intro 13994
mp 192 13992 13995
intro 13996
gen 13997
mp 396 13991 13998
intro 13999
imp 383 89
all 14001
= 8569 17
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 673 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
* 193 5
spec 373 14013 1525
spec 14012 17 14014
imp 681 89
all 14016
imp 14017 89
spec 14016 1 1525
imp 8576 681
* 438 1
+ 14021 5
= 14022 569
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 6393 14027
imp 14028 89
imp 14029 6402
all 14030
= 376 576
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 242 14036
imp 14037 89
= 576 244
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 242 14043
imp 14044 89
imp 14038 14045
all 14046
all 14047
spec 387 112 1525
spec 14048 17 14049
spec 14031 5 14050
spec 14020 1 14051
mp 383 14052 1525
mp 251 14019 14053
intro 14054
mp 14018 1525 14055
intro 14056
gen 14057
mp 14002 14015 14058
intro 14059
dne 14060
gen 14061
gen 14062
gen 14063
mp 394 14000 14064
intro 14065
mp 382 1525 8715
intro 14067
dne 14068
mp 242 1525 14069
mp 380 1525 1525
intro 14071
intro 14072
mp 382 1525 14073
intro 14074
dne 14075
spec 521 1 1525
= 252 1
= 1 8728
subst 14079 376 127 1525 8738
subst 14078 376 244 8739 14080
mp 245 14077 14081
intro 14082
mp 523 1525 14083
intro 14084
gen 14085
mp 379 14076 14086
intro 14087
dne 14088
mp 248 14070 14089
intro 14090
intro 14091
gen 14092
gen 14093
gen 14094
gen 14095
mp 388 14066 14096
intro 14097
= 362 168
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 360 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 372 14108
all 14109
= 7 168
imp 14111 89
all 14112
imp 14113 89
+ 13214 5
= 14115 0
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14114 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
ind 372
+ 58 0
= 14127 0
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 293 14132
imp 14133 89
spec 14123 0 1525
mp 293 1525 12467
* 193 0
+ 14137 0
= 14138 0
spec 14129 0 1525
* 6 0
+ 14141 0
= 14142 1
mul0 193
law 14144
add0 14137
law 14146
subst 14143 14137 0 14145 14147
mp 14139 14140 14148
intro 14149
mp 14131 14136 14150
intro 14151
mp 14134 14135 14152
intro 14153
mp 14125 14126 14154
+ 628 5
= 14156 356
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 11566 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
mp 366 1525 1525
intro 14167
intro 14168
mp 368 1525 14169
intro 14170
dne 14171
+ 8775 5
= 14173 618
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 11653 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
= 6 356
imp 14184 89
= 6602 618
imp 14186 89
all 14187
imp 14188 89
+ 628 168
= 14190 356
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14189 14195
imp 14196 89
spec 14181 6 1525
imp 2378 89
= 6607 5
imp 14200 89
all 14201
imp 14202 89
imp 14199 14203
imp 2006 14204
spec 210 6 1525
spec 14205 356 14206
mp 7928 14207 1525
mp 14185 14208 1525
mp 14189 1525 14209
+ 361 6
= 14211 168
spec 14192 1 1525
+ 625 168
= 14214 1
s 362
s 8760
= 14217 193
refl 14216
law 14219
subst 14218 362 17 1525 14220
addS 361 5
law 14222
subst 14215 14216 168 14221 14223
mp 14212 14213 14224
intro 14225
mp 14194 14210 14226
intro 14227
mp 14197 14198 14228
intro 14229
mp 14183 1525 14230
intro 14231
+ 628 0
= 14233 356
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 2164 14238
imp 14239 89
spec 14181 0 1525
spec 293 112 1525
mp 2164 1525 14242
* 356 193
+ 14244 0
= 14245 168
spec 14235 193 1525
+ 9200 0
= 14248 1
+ 361 356
= 9042 1
+ 64 1
+ 64 168
= 14252 14253
= 1 618
= 1 168
refl 6
law 14257
subst 14256 6 356 1525 14258
refl 356
law 14260
subst 14255 356 6 14259 14261
+ 58 6
refl 14263
law 14264
subst 14254 6 356 14262 14265
subst 14251 14211 168 14224 14266
mulS 356 1
law 14268
add0 14244
law 14270
subst 14249 14244 14250 14269 14271
subst 14249 14250 168 14267 14272
mp 14246 14247 14273
intro 14274
mp 14237 14243 14275
intro 14276
mp 14240 14241 14277
intro 14278
mp 14183 1525 14279
intro 14280
mp 14185 14232 14281
intro 14282
dne 14283
mp 14183 1525 14284
intro 14285
gen 14286
mp 365 14172 14287
intro 14288
dne 14289
intro 14290
mp 368 1525 8933
intro 14292
dne 14293
mp 360 14291 14294
mp 14166 1525 14295
intro 14296
gen 14297
mp 371 1525 14298
intro 14299
dne 14300
intro 14301
gen 14302
mp 14110 14155 14303
gen 14304
mp 374 14098 14305
intro 14306
= 8 356
imp 14308 89
all 14309
imp 14310 89
imp 14311 341
imp 302 14312
all 14313
imp 14314 345
imp 14315 89
imp 14316 89
imp 302 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 353 14322
all 14323
= 8 0
imp 14325 89
all 14326
imp 14327 89
imp 14328 341
imp 302 14329
all 14330
imp 14331 200
imp 14332 89
imp 14333 89
imp 302 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
ind 353
= 59 168
imp 14341 89
all 14342
imp 14343 89
imp 14328 14344
imp 302 14345
all 14346
imp 102 89
imp 14347 14348
imp 14349 89
imp 14350 89
imp 293 14351
imp 14352 89
spec 14337 193 1525
= 289 0
imp 14355 89
all 14356
imp 14357 89
spec 181 0 1525
spec 2521 1 2522
spec 2520 0 14360
mp 302 14361 1525
mp 14328 14362 1525
mp 14358 14359 14363
intro 14364
dne 14365
intro 14366
intro 14367
gen 14368
mp 14347 1525 14369
mp 102 14370 8551
intro 14371
mp 14350 14136 14372
intro 14373
mp 14353 14354 14374
intro 14375
mp 14339 14340 14376
= 8 618
imp 14378 89
all 14379
imp 14380 89
imp 14381 341
imp 302 14382
all 14383
imp 692 89
imp 14384 14385
imp 14386 89
imp 14387 89
imp 302 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
* 5 168
= 289 14394
imp 14395 89
all 14396
imp 14397 89
* 17 356
= 59 14399
imp 14400 89
all 14401
imp 14402 89
imp 14311 14403
imp 302 14404
all 14405
= 113 14394
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 14406 14411
imp 14412 89
imp 14413 89
imp 14398 14414
imp 14415 89
spec 14391 13677 1525
spec 308 6 3193
mp 302 14418 1525
mp 2138 14419 2299
mp 14398 1525 14420
imp 14256 89
= 70 112
imp 14423 89
all 14424
imp 14425 89
= 70 148
imp 14427 89
all 14428
imp 14429 89
imp 14426 14430
spec 322 1 1525
spec 321 5 14432
spec 14431 168 14433
imp 421 473
imp 302 14435
spec 14436 1 1525
mp 302 14437 1525
spec 324 17 11776
spec 209 168 9295
mp 14311 14440 1525
mp 14422 14441 1525
mp 360 14439 14442
mp 337 14438 14443
mp 341 14434 14444
mp 14403 1525 14445
intro 14446
= 64 14394
spec 14401 5 1525
= 3480 14399
subst 2305 1 168 1525 2307
* 1 356
= 361 14452
spec 66 168 1525
spec 14453 5 14454
subst 14450 168 1 14451 14455
mp 14448 14449 14456
intro 14457
mp 14403 1525 14458
intro 14459
mp 14422 14447 14460
intro 14461
dne 14462
intro 14463
intro 14464
gen 14465
mp 14406 1525 14466
= 8 14394
imp 14468 89
all 14469
imp 14470 89
spec 3032 1 3033
spec 9460 13677 14472
mp 121 14473 1525
spec 332 1 1525
spec 331 6 14475
mp 2138 14476 2299
mp 14471 14474 14477
mp 14410 14467 14478
intro 14479
mp 14413 14421 14480
intro 14481
mp 14416 14417 14482
intro 14483
intro 14484
mp 121 1525 1525
intro 14486
intro 14487
mp 346 1525 14488
intro 14489
dne 14490
mp 121 14485 14491
intro 14492
mp 344 1525 1525
intro 14494
intro 14495
mp 346 1525 14496
intro 14497
dne 14498
mp 344 14493 14499
intro 14500
mp 347 1525 1525
intro 14502
intro 14503
mp 349 1525 14504
intro 14505
dne 14506
mp 347 14501 14507
intro 14508
mp 349 1525 7890
intro 14510
dne 14511
mp 302 14509 14512
intro 14513
mp 350 14514 1525
mp 14393 1525 14515
intro 14516
gen 14517
mp 352 1525 14518
intro 14519
dne 14520
intro 14521
gen 14522
mp 14324 14377 14523
gen 14524
mp 355 14307 14525
intro 14526
+ 9993 1
= 14528 69
imp 14529 89
all 14530
imp 14531 89
= 25 9993
imp 14533 89
all 14534
imp 14535 89
= 113 10792
imp 14537 89
all 14538
imp 14539 89
+ 10792 1
= 14541 5
imp 14542 89
all 14543
imp 14544 89
imp 14545 121
imp 14540 14546
spec 9461 9990 9462
spec 14547 59 14548
= 5 9990
spec 9302 9990 9303
= 1 9993
refl 9990
law 14553
subst 14552 9990 5 4730 14554
mp 14550 14551 14555
mp 14536 14549 14556
= 14541 148
imp 14558 89
all 14559
imp 14560 89
imp 302 14561
imp 11588 14562
= 147 2456
imp 14564 89
all 14565
imp 14566 89
imp 108 14567
imp 9511 14568
all 14569
= 2859 112
imp 14571 89
all 14572
imp 14573 89
= 2421 148
imp 14575 89
all 14576
imp 14577 89
imp 108 14578
imp 14574 14579
all 14580
all 14581
spec 157 5 1525
spec 14582 5 14583
spec 14570 51 14584
spec 14563 1 14585
mp 2463 14586 2533
mp 302 14587 1525
mp 14532 14557 14588
intro 14589
gen 14590
gen 14591
mp 333 14527 14592
intro 14593
+ 2389 1
= 14595 2385
imp 14596 89
all 14597
imp 14598 89
= 5050 18
imp 14600 89
all 14601
imp 14602 89
imp 14603 9458
all 14604
spec 166 5 1525
spec 14605 1 14606
spec 164 51 14607
= 169 2385
imp 14609 89
all 14610
imp 14611 89
= 14595 168
imp 14613 89
all 14614
imp 14615 89
+ 3483 1
= 14617 356
imp 14618 89
all 14619
imp 14620 89
= 14617 5
imp 14622 89
all 14623
imp 14624 89
imp 2006 14625
imp 14621 14626
+ 3488 1
= 14628 17
imp 14629 89
all 14630
imp 14631 89
= 14628 5
imp 14633 89
all 14634
imp 14635 89
imp 108 14636
imp 14632 14637
all 14638
spec 125 2385 1525
spec 14639 6 14640
spec 14627 3308 14641
= 2385 6
imp 2391 14625
spec 110 2385 1525
spec 14644 6 14645
subst 14256 6 2382 2416 14258
subst 2391 2382 6 14647 2388
mp 14643 14646 14648
mp 14616 14642 14649
= 7 2385
imp 14651 89
all 14652
imp 14653 89
= 722 168
imp 14655 89
all 14656
imp 14657 89
imp 186 2006
imp 14658 14659
spec 2019 193 2020
spec 14660 3308 14661
mp 173 14662 1525
= 193 3308
imp 12509 186
spec 110 193 1525
spec 14665 3308 14666
subst 12512 3308 289 12511 12526
subst 12509 289 3308 14668 12528
mp 14664 14667 14669
mp 14654 14663 14670
mp 14612 14650 14671
mp 14599 14608 14672
intro 14673
gen 14674
gen 14675
mp 326 14594 14676
intro 14677
= 1359 406
imp 14679 89
all 14680
imp 14681 89
* 112 64
= 14683 69
spec 14680 64 1525
* 127 10612
= 14686 1
* 311 5
* 2456 17
= 14689 3480
refl 14688
law 14691
subst 14690 311 17 1525 14692
= 1 14689
spec 4919 5 4925
subst 14694 14688 14683 14695 14692
subst 14687 14688 69 14693 14696
mp 14684 14685 14697
intro 14698
mp 14682 1525 14699
intro 14700
gen 14701
mp 314 1525 14702
intro 14703
dne 14704
intro 14705
gen 14706
gen 14707
gen 14708
mp 323 14678 14709
intro 14710
+ 12065 1
= 14712 69
imp 14713 89
all 14714
imp 14715 89
= 289 12065
imp 14717 89
all 14718
imp 14719 89
= 14712 5
imp 14721 89
all 14722
imp 14723 89
imp 14724 302
imp 14720 14725
spec 2521 12065 2522
spec 14726 59 14727
= 51 12065
imp 2112 302
spec 110 51 1525
spec 14730 12065 14731
= 1 12065
refl 12065
law 14734
subst 14733 12065 51 12080 14735
mp 14729 14732 14736
mp 14720 14728 14737
= 14712 148
imp 14739 89
all 14740
imp 14741 89
imp 302 14742
imp 550 14743
= 9522 2456
imp 14745 89
all 14746
imp 14747 89
imp 108 14748
imp 417 14749
all 14750
spec 9537 5 9538
spec 14751 51 14752
spec 14744 1 14753
mp 298 14754 1525
mp 302 14755 1525
mp 14716 14738 14756
intro 14757
intro 14758
gen 14759
gen 14760
mp 310 14711 14761
intro 14762
imp 97 293
spec 175 0 1525
spec 14764 1 14765
mp 97 14766 3047
gen 14767
mp 294 14763 14768
intro 14769
= 51 225
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 223 14775
imp 14776 89
= 51 244
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
imp 242 14782
imp 14783 89
s 2348
+ 14785 1
= 14786 258
imp 14787 89
all 14788
imp 14789 89
+ 263 2348
= 51 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14790 14796
imp 14797 89
imp 14784 14798
imp 236 14799
all 14800
all 14801
imp 14777 89
imp 14802 14803
imp 14804 89
imp 14805 89
imp 14777 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
spec 285 51 1525
s 12065
= 217 14813
imp 14814 89
all 14815
imp 14816 89
* 1 14813
+ 14818 51
= 51 14819
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
imp 14817 14824
imp 14825 89
* 168 51
s 14827
= 7 14828
imp 14829 89
all 14830
imp 14831 89
* 1 14828
+ 14833 5
= 51 14834
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 14832 14839
imp 14840 89
+ 3318 1
* 256 51
s 14843
= 14842 14844
imp 14845 89
all 14846
imp 14847 89
* 1 14844
+ 14849 3297
= 51 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14848 14855
imp 14856 89
imp 14841 14857
imp 236 14858
all 14859
all 14860
imp 14826 89
imp 14861 14862
imp 14863 89
imp 14864 89
imp 14826 14865
imp 14866 89
spec 14809 51 1525
+ 216 0
= 14869 14813
spec 14815 0 1525
= 14869 1
+ 51 51
= 1 14813
= 14813 1
= 1 14873
= 14873 1
+ 51 0
s 14878
= 14879 193
add0 51
law 14881
refl 14879
law 14883
subst 14880 14878 51 14882 14884
addS 51 0
law 14886
subst 14877 14879 216 14885 14887
refl 14873
law 14889
subst 14876 14873 216 14888 14890
= 14813 193
refl 14813
law 14893
subst 14892 12065 51 12080 14894
subst 14875 216 14873 14891 14895
subst 14874 14813 14873 14896 14894
+ 14873 0
add0 14873
law 14899
= 14869 12514
refl 14869
law 14902
subst 14901 216 14873 14891 14903
subst 14872 14898 14873 14900 14904
subst 14872 14873 14813 14897 14905
mp 14870 14871 14906
intro 14907
mp 14817 1525 14908
* 0 14813
+ 14910 51
= 51 14911
spec 14821 0 1525
= 1 14911
= 14911 1
+ 0 51
spec 3 51 1525
= 14911 3308
= 14910 1
* 0 14873
spec 49 14873 1525
= 14910 48
refl 14910
law 14923
subst 14922 14813 14873 14896 14924
subst 14919 14920 0 14921 14925
refl 14911
law 14927
subst 14918 14910 0 14926 14928
subst 14915 14916 51 14917 14929
subst 14914 14911 51 14930 14928
mp 14912 14913 14931
intro 14932
mp 14823 14909 14933
intro 14934
mp 14826 1525 14935
mp 14861 1525 7966
mp 14826 14937 14935
intro 14938
mp 14864 14936 14939
intro 14940
mp 14867 14868 14941
intro 14942
mp 14811 14812 14943
intro 14944
gen 14945
mp 288 14770 14946
intro 14947
spec 2019 1 2020
spec 11543 5 14949
spec 6886 1 6887
mp 108 14951 1525
mp 187 14952 1525
mp 186 14950 14953
mp 204 14954 1525
mp 1993 1994 14955
intro 14956
dne 14957
intro 14958
intro 14959
gen 14960
gen 14961
mp 215 14948 14962
intro 14963
mp 192 13992 1525
spec 1426 1 1525
+ 618 5
= 14967 1
= 1 133
refl 135
law 14970
subst 14969 135 17 1525 14971
subst 5492 17 135 14972 5500
= 14967 128
+ 51 5001
+ 112 193
+ 127 6
= 1 14977
= 14977 1
+ 127 2382
= 14980 1
+ 51 5049
= 14982 289
spec 3485 1 3486
refl 5029
law 14985
subst 14983 113 5001 14984 14986
+ 127 289
+ 51 128
= 14988 14989
spec 10386 51 10387
spec 14990 1 14991
subst 14981 5029 14975 14987 14992
= 14977 128
refl 14976
law 14995
subst 14994 193 289 12528 14996
subst 14979 5028 14975 14993 14997
subst 14978 14976 14975 14998 14996
+ 3449 1
+ 3451 5
= 15001 1
+ 3451 1
= 15003 14989
spec 11940 112 11941
spec 15004 1 15005
subst 15002 5029 14975 14987 15006
= 14967 13
refl 722
law 15009
subst 15008 356 3449 3507 15010
subst 14968 15000 14975 15007 15011
subst 14968 14975 14976 14999 15012
subst 14974 193 5 13231 15013
subst 14968 135 17 14973 15014
mp 11538 14966 15015
intro 15016
mp 1428 1525 15017
intro 15018
gen 15019
mp 196 14965 15020
intro 15021
dne 15022
mp 11541 1525 15023
intro 15024
= 112 113
subst 15026 0 1 2988 4767
subst 6091 25 5 1525 15027
mp 37 1525 15028
intro 15029
dne 15030
mp 11541 1525 15031
intro 15032
mp 192 15025 15033
intro 15034
dne 15035
mp 11541 1525 15036
intro 15037
gen 15038
mp 107 1525 15039
intro 15040
dne 15041
intro 15042
intro 15043
gen 15044
gen 15045
mp 211 14964 15046
intro 15047
imp 186 89
= 8 168
imp 15050 89
all 15051
imp 15052 89
imp 15049 15053
all 15054
imp 206 15055
all 15056
imp 97 89
imp 15058 14328
all 15059
ind 206
mp 97 1525 3047
intro 15062
dne 15063
intro 15064
gen 15065
mp 15060 15061 15066
= 25 356
imp 15068 89
all 15069
imp 15070 89
spec 175 1 1525
spec 174 17 15072
imp 14385 421
spec 15074 1 1525
= 619 6
imp 15076 89
all 15077
imp 15078 89
imp 692 15079
spec 175 17 1525
spec 15080 1 15081
mp 121 15082 1525
subst 2016 193 5 13231 15083
mp 11541 1525 15084
intro 15085
mp 345 15075 15086
mp 337 15073 15087
subst 14381 193 5 13231 15088
mp 15071 1525 15089
intro 15090
gen 15091
mp 196 14965 15092
intro 15093
dne 15094
mp 15053 1525 15095
intro 15096
spec 97 6 1525
subst 14311 0 1 2988 15098
mp 15053 1525 15099
intro 15100
mp 192 15097 15101
intro 15102
dne 15103
intro 15104
gen 15105
intro 15106
gen 15107
mp 15057 15067 15108
mp 207 15048 15109
intro 15110
= 193 0
imp 15112 89
= 6 193
imp 15114 89
all 15115
imp 15116 89
imp 15113 15117
imp 198 15118
all 15119
= 0 193
imp 15121 89
all 15122
imp 15123 89
imp 1402 15124
ind 198
dne 3630
intro 15127
mp 15125 15126 15128
= 193 193
spec 15115 1 1525
refl 193
law 15132
mp 15130 15131 15133
intro 15134
intro 15135
intro 15136
gen 15137
mp 15120 15129 15138
mp 199 15111 15139
intro 15140
mp 186 14950 1525
spec 110 1 1525
spec 109 5 15143
subst 3183 5 1 1525 3191
mp 2305 15144 15145
mp 204 15142 15146
mp 1993 1994 15147
intro 15148
intro 15149
gen 15150
gen 15151
mp 190 15141 15152
intro 15153
nz 1
law 15155
+ 5 193
= 15157 2392
+ 1 6
= 15159 12514
= 6 0
imp 15160 15161
+ 1 168
= 15163 13
= 168 5
imp 15164 15165
all 15166
spec 46 193 1525
spec 15167 0 15168
spec 15162 5 15169
+ 17 6
= 15171 1
= 1 2394
refl 2392
law 15174
subst 15173 2392 5 2398 15175
subst 12485 5 2392 15176 1525
+ 17 2382
= 15178 1
+ 17 289
= 15180 12494
spec 10230 51 10231
spec 15181 1 15182
subst 15179 11402 12482 12492 15183
= 15171 25
refl 15157
law 15186
subst 15185 193 289 12528 15187
subst 15172 11401 12482 15184 15188
subst 15172 12482 7 12504 15189
subst 15172 7 2392 15177 15190
mp 15158 15170 15191
mp 15112 15156 15192
mp 89 1525 15193
intro 15194
gen 15195
mp 179 1525 15196
intro 15197
dne 15198
intro 15199
gen 15200
mp 182 15154 15201
intro 15202
spec 14656 1 1525
+ 356 5
= 15205 193
= 1 135
refl 25
law 15208
subst 15207 25 5 1525 15209
subst 3183 5 25 15210 3191
= 15205 1
+ 51 42
s 25
s 135
= 1 15215
= 15215 1
+ 42 51
+ 5 112
+ 15219 51
= 15220 1
+ 1 4974
spec 11403 17 11405
+ 1 2389
+ 5 3483
= 15225 8
refl 15224
law 15227
subst 15226 2389 4974 5004 15228
+ 15219 1
= 15230 10228
spec 22 17 9939
spec 15231 51 15232
subst 15221 15224 15222 15229 15233
subst 15221 15222 15213 15223 15234
s 42
= 1 15220
+ 42 0
s 15238
+ 15219 0
s 15240
= 15241 193
add0 42
law 15243
refl 15239
law 15245
subst 15242 15238 42 15244 15246
addS 42 0
law 15248
subst 15221 15239 15236 15247 15249
refl 15218
law 15251
subst 15237 15218 15236 15250 15252
= 15215 193
spec 5002 1 5003
refl 15214
law 15256
subst 15254 25 42 15255 15257
subst 15217 15236 15218 15253 15258
subst 15217 15218 15213 15235 15259
subst 15216 15214 15213 15260 15257
+ 3449 5
= 15262 1
+ 51 135
= 15264 289
refl 12494
law 15266
subst 15265 25 42 15255 15267
= 15000 5029
spec 11940 17 11941
spec 15269 1 15270
subst 15263 12494 15213 15268 15271
= 15205 13
refl 169
law 15274
subst 15273 168 4974 5017 15275
subst 15212 12493 15213 15272 15276
subst 15212 15213 15214 15261 15277
subst 15206 25 5 15211 15278
mp 170 15204 15279
intro 15280
mp 14658 1525 15281
intro 15282
gen 15283
mp 107 1525 15284
intro 15285
dne 15286
intro 15287
gen 15288
gen 15289
mp 176 15203 15290
intro 15291
spec 130 1 1525
+ 113 5
= 15294 18
= 5050 113
= 5049 112
imp 15296 15297
= 7438 8
= 7437 5
imp 15299 15300
all 15301
spec 40 113 1525
spec 15302 17 15303
spec 15298 5 15304
+ 5049 17
= 15306 1
+ 1 15219
+ 133 5
= 1 15309
= 15309 1
+ 4969 5
= 15312 1
+ 5 5001
spec 32 112 10246
+ 17 5049
= 15316 25
refl 10228
law 15318
subst 15317 113 5001 14984 15319
+ 4969 1
+ 17 128
= 15321 15322
spec 9896 112 9897
spec 15323 1 15324
subst 15313 10228 15314 15320 15325
subst 15313 15314 15308 15315 15326
= 15309 13
spec 3485 5 3486
refl 159
law 15330
subst 15328 135 15219 15329 15331
subst 15311 15230 15308 15327 15332
subst 15310 159 15308 15333 15331
+ 5001 5
+ 5 127
+ 15336 17
= 15337 1
+ 1 135
+ 5 133
= 15340 8
refl 15339
law 15342
subst 15341 135 15219 15329 15343
+ 15336 1
= 15345 5032
spec 22 112 9939
spec 15346 5 15347
subst 15338 15339 15308 15344 15348
= 15306 42
refl 15294
law 15351
subst 15350 113 5001 14984 15352
subst 15307 15335 15308 15349 15353
subst 15307 15308 159 15334 15354
subst 15307 159 18 1525 15355
mp 15295 15305 15356
mp 114 15293 15357
intro 15358
mp 132 1525 15359
intro 15360
gen 15361
mp 162 1525 15362
intro 15363
dne 15364
intro 15365
gen 15366
gen 15367
gen 15368
mp 167 15292 15369
intro 15370
= 3390 146
imp 15372 89
all 15373
imp 15374 89
= 3402 1108
imp 15376 89
all 15377
imp 15378 89
+ 3297 1359
+ 1108 15380
= 15381 146
spec 15377 15380 1525
+ 3302 64
+ 3248 15384
= 15385 1028
= 1 9783
refl 532
law 15388
subst 15387 532 127 1525 15389
subst 1482 127 532 15390 8731
* 9783 5
+ 3302 15392
+ 3248 15393
* 9783 1
= 15394 15395
= 1 5049
refl 113
law 15398
subst 15397 113 17 1525 15399
subst 5492 17 113 15400 5500
= 15394 1
+ 3297 854
+ 2542 15403
+ 64 15404
* 532 113
* 9783 5049
= 1 15407
= 15407 1
+ 5 252
* 15410 5001
+ 17 569
* 15412 15336
= 15413 1
+ 64 3297
+ 2542 854
+ 15415 15416
+ 10612 3302
+ 907 6336
+ 15418 15419
= 15420 1
+ 3297 15416
+ 64 15422
+ 3302 15419
+ 10612 15424
= 15425 10629
+ 3302 9866
+ 907 3303
= 15427 15428
spec 12930 2542 12931
spec 15429 854 15430
refl 15423
law 15432
subst 15426 15422 15404 15431 15433
+ 15418 1
+ 10612 3303
= 15435 15436
spec 10739 3297 10740
spec 15437 15416 15438
subst 15421 15423 15405 15434 15439
* 5 5001
* 252 5001
+ 15441 15442
* 17 15336
* 569 15336
+ 15444 15445
= 15446 1
+ 15415 15442
+ 15418 15445
= 15449 15435
= 15445 1
+ 2541 1108
+ 2464 3248
= 15453 1
+ 2542 1108
+ 907 3248
= 15456 9866
spec 10456 112 10457
refl 15455
law 15459
subst 15457 1108 854 15458 15460
+ 1 3248
= 15453 15462
refl 15452
law 15464
subst 15463 2541 2542 10458 15465
subst 15454 15455 15416 15461 15466
* 569 8
+ 2464 1276
= 15468 15469
* 576 8
+ 2472 1609
= 15471 15472
all 15473
spec 74 252 1525
spec 15474 1 15475
spec 15470 112 15476
subst 15451 15452 15416 15467 15477
refl 15448
law 15479
subst 15450 15442 15416 15478 15480
+ 1 15445
= 15446 15482
= 15444 1
+ 59 3297
+ 69 3302
= 15486 3304
refl 15485
law 15488
subst 15487 59 64 11985 15489
spec 10007 1 10008
spec 72 112 15491
subst 15484 15485 15415 15490 15492
refl 15443
law 15494
subst 15483 15441 15415 15493 15495
subst 15447 15448 15417 15481 15496
* 15412 1
+ 70 1276
= 15498 15499
* 135 1
+ 311 59
= 15501 15502
all 15503
spec 80 5 1525
spec 15504 252 15505
spec 15500 5001 15506
subst 15414 15443 15417 15497 15507
subst 15414 15417 15405 15440 15508
* 15410 113
* 15412 5049
= 15511 15498
refl 15510
law 15513
subst 15512 113 5001 14984 15514
* 1 5049
= 15407 15516
spec 10099 5 10100
refl 15406
law 15519
subst 15517 532 15410 15518 15520
subst 15409 15510 15411 15515 15521
subst 15409 15411 15405 15509 15522
subst 15408 15406 15405 15523 15520
+ 2542 3297
+ 64 15525
+ 854 15526
+ 907 3302
+ 10612 15528
+ 6336 15529
= 15530 1
+ 854 15525
+ 64 15532
+ 6336 15528
+ 10612 15534
= 15535 10629
= 15534 1
+ 854 3297
+ 2542 15538
+ 6336 3302
+ 907 15540
= 15541 9866
+ 6336 1
+ 1 6336
= 15543 15544
spec 15 854 1525
spec 15545 3297 15546
refl 15539
law 15548
subst 15542 15538 15403 15547 15549
+ 6336 9866
+ 907 15543
= 15551 15552
+ 6363 8
+ 6363 1
+ 5 15555
= 15554 15556
all 15557
spec 34 854 1525
spec 15558 2542 15559
spec 15553 3297 15560
subst 15537 15539 15404 15550 15561
refl 15533
law 15563
subst 15536 15532 15404 15562 15564
+ 6336 10629
+ 10612 15543
= 15566 15567
spec 15558 64 15559
spec 15568 15525 15569
subst 15531 15533 15405 15565 15570
* 532 1
+ 3297 15572
+ 854 15573
+ 6336 15393
= 15575 15543
= 15393 1
+ 64 2542
+ 3297 15578
+ 10612 907
+ 3302 15580
= 15581 1
+ 3297 2542
+ 64 15583
+ 3302 907
+ 10612 15585
= 15586 10629
spec 3305 2542 3306
refl 15584
law 15589
subst 15587 15583 15525 15588 15590
+ 3302 10629
= 15592 15436
spec 12930 64 12931
spec 15593 2542 15594
subst 15582 15584 15526 15591 15595
= 15393 3303
= 15392 1
* 15410 1
* 15412 5
= 15600 1
+ 59 2541
+ 69 2464
= 15603 1
+ 64 2541
+ 10612 2464
= 15606 10629
refl 15605
law 15608
subst 15607 2541 2542 10458 15609
= 15603 10462
refl 15602
law 15612
subst 15611 59 64 11985 15613
subst 15604 15605 15578 15610 15614
spec 15500 1 15506
subst 15601 15602 15578 15615 15616
= 15392 64
refl 15572
law 15619
subst 15618 532 15410 15518 15620
subst 15598 15599 15578 15617 15621
refl 15573
law 15623
subst 15597 15572 15578 15622 15624
subst 15577 15579 15526 15596 15625
refl 15574
law 15627
subst 15576 15573 15526 15626 15628
+ 1 15393
= 15394 15630
+ 1108 15573
refl 15632
law 15633
subst 15631 1108 854 15458 15634
subst 15402 15574 15527 15629 15635
subst 15402 15527 15405 15571 15636
subst 15402 15405 15406 15524 15637
subst 15396 113 17 15401 15638
subst 15386 532 127 15391 15639
mp 15382 15383 15640
intro 15641
mp 15379 1525 15642
intro 15643
gen 15644
mp 116 1525 15645
intro 15646
dne 15647
mp 15375 1525 15648
intro 15649
gen 15650
mp 131 1525 15651
intro 15652
dne 15653
intro 15654
intro 15655
gen 15656
gen 15657
gen 15658
gen 15659
mp 158 15371 15660
intro 15661
+ 4966 1
= 15663 133
imp 15664 89
all 15665
imp 15666 89
+ 1111 1
= 15668 4966
imp 15669 89
all 15670
imp 15671 89
+ 4966 8
= 15673 133
spec 15670 8 1525
+ 1111 18
= 15676 5001
+ 9783 1
= 15676 15678
= 15676 1
+ 5 5024
+ 1 15681
+ 532 113
+ 9783 5049
= 1 15684
= 15684 1
+ 15410 5001
+ 15412 15336
= 15688 1
+ 1 5024
+ 5 15690
spec 32 5024 10246
+ 252 5001
+ 5 15693
+ 569 15336
+ 17 15695
= 15696 25
= 15695 1
+ 1 4966
+ 5 1111
= 15700 8
spec 10099 112 10100
refl 15699
law 15703
subst 15701 4966 5024 15702 15704
+ 576 8
+ 5 1536
= 15706 15707
all 15708
spec 34 252 1525
spec 15709 1 15710
spec 4993 112 15711
subst 15698 15699 15690 15705 15712
refl 15694
law 15714
subst 15697 15693 15690 15713 15715
+ 15412 1
+ 17 1203
= 15717 15718
spec 9896 252 9897
spec 15719 5001 15720
subst 15689 15694 15691 15716 15721
subst 15689 15691 15682 15692 15722
+ 15410 113
+ 15412 5049
= 15725 15717
refl 15724
law 15727
subst 15726 113 5001 14984 15728
+ 1 5049
= 15684 15730
refl 15683
law 15732
subst 15731 532 15410 15518 15733
subst 15686 15724 15687 15729 15734
subst 15686 15687 15682 15723 15735
subst 15685 15683 15682 15736 15733
+ 5024 13
+ 127 569
+ 15739 9948
= 15740 1
+ 1 15410
+ 112 15742
+ 5 15412
+ 127 15744
= 15745 1
+ 112 15410
+ 1 15747
+ 127 15412
+ 5 15749
= 15750 8
+ 127 25
= 15752 15322
spec 10386 5 10387
spec 15753 252 15754
refl 15748
law 15756
subst 15751 15747 15681 15755 15757
spec 5033 15410 10394
subst 15746 15748 15682 15758 15759
+ 252 13
+ 112 15761
+ 569 9948
+ 127 15763
= 15764 128
= 15763 1
+ 1 532
+ 5 9783
= 15768 8
refl 15767
law 15770
subst 15769 532 15410 15518 15771
spec 4993 5 15711
subst 15766 15767 15742 15772 15773
refl 15762
law 15775
subst 15765 15761 15742 15774 15776
+ 15739 1
+ 127 1203
= 15778 15779
+ 532 1
= 15781 10383
all 15782
spec 23 112 1525
spec 15783 252 15784
spec 15780 13 15785
subst 15741 15762 15743 15777 15786
subst 15741 15743 15682 15760 15787
+ 5024 8
+ 15739 18
= 15790 15778
refl 15789
law 15792
subst 15791 8 13 10188 15793
+ 1 18
= 15676 15795
refl 15673
law 15797
subst 15796 4966 5024 15702 15798
subst 15680 15789 15738 15794 15799
subst 15680 15738 15682 15788 15800
subst 15680 15682 15683 15737 15801
subst 15679 113 17 15401 15802
subst 15677 532 127 15391 15803
mp 15674 15675 15804
intro 15805
mp 15672 1525 15806
intro 15807
gen 15808
mp 116 1525 15809
intro 15810
dne 15811
mp 15667 1525 15812
intro 15813
gen 15814
mp 131 1525 15815
intro 15816
dne 15817
intro 15818
intro 15819
gen 15820
gen 15821
gen 15822
gen 15823
mp 145 15662 15824
intro 15825
= 5031 17
spec 14572 8 1525
+ 252 18
= 15829 1
= 15829 13
= 1 7437
subst 15832 5049 112 1525 7571
refl 112
law 15834
subst 11731 112 5049 15833 15835
+ 1 15336
+ 7437 5
= 1 15838
= 15838 1
+ 7738 5
= 15841 1
+ 5 3484
spec 32 127 10246
+ 17 532
= 15845 25
spec 4982 1 4983
refl 5032
law 15848
subst 15846 128 3484 15847 15849
+ 7738 1
+ 17 2859
= 15851 15852
spec 9896 127 9897
spec 15853 1 15854
subst 15842 5032 15843 15850 15855
subst 15842 15843 15837 15844 15856
= 15838 13
spec 4982 5 4983
refl 5050
law 15860
subst 15858 5049 15336 15859 15861
subst 15840 15345 15837 15857 15862
subst 15839 5050 15837 15863 15861
+ 127 13
+ 252 9948
= 15866 1
+ 5 7437
= 15868 8
refl 15730
law 15870
subst 15869 5049 15336 15859 15871
spec 4994 1 4995
spec 10385 5 15873
subst 15867 15730 15837 15872 15874
= 15829 2859
refl 5031
law 15877
subst 15876 8 13 10188 15878
subst 15830 15865 15837 15875 15879
subst 15830 15837 5050 15864 15880
subst 15831 5049 112 15836 15881
subst 15830 113 17 15401 15882
mp 15827 15828 15883
intro 15884
mp 14574 1525 15885
intro 15886
gen 15887
mp 116 1525 15888
intro 15889
dne 15890
mp 9458 1525 15891
intro 15892
gen 15893
mp 116 1525 15894
intro 15895
dne 15896
intro 15897
intro 15898
gen 15899
gen 15900
gen 15901
mp 126 15826 15902
intro 15903
= 2392 1
spec 106 0 1525
= 2394 1
subst 15907 5 1 1525 2398
mp 15905 15906 15908
intro 15909
intro 15910
gen 15911
gen 15912
mp 111 15904 15913
intro 15914
= 3308 193
spec 100 51 1525
= 1 6
subst 15918 193 289 12528 15133
subst 12513 289 193 15919 12511
mp 15916 15917 15920
intro 15921
gen 15922
mp 103 15915 15923
intro 15924
spec 95 1 1525
spec 3 1 1525
mp 3 15926 15927
intro 15928
gen 15929
mp 98 15925 15930
intro 15931
= 12514 1
spec 90 0 1525
mp 15933 15934 12518
intro 15935
gen 15936
mp 93 15932 15937
intro 15938
* 69 193
* 5 193
* 17 15941
= 15940 15942
imp 84 15943
all 15944
* 59 0
* 1 0
* 5 15947
= 15946 15948
ind 84
* 69 0
= 15951 1
* 5 0
= 3065 70
= 1 15953
mul0 1
law 15956
refl 15947
law 15958
subst 15955 15947 0 15957 15959
refl 15953
law 15961
subst 15954 0 15947 15960 15962
= 1 3065
mul0 5
law 15965
subst 15964 15953 0 15966 15962
subst 2977 15953 15948 15963 15967
mul0 59
law 15969
subst 15952 0 15948 15968 15970
mp 15949 15950 15971
* 406 6
= 15973 1
+ 82 69
* 406 5
+ 15976 406
= 15977 1
+ 83 69
+ 13153 406
= 15980 1
+ 59 5
* 17 15982
+ 69 17
* 112 15984
= 15985 311
* 17 6
= 1 15987
mulS 5 1
law 15989
refl 15941
law 15991
subst 15988 15941 15982 15990 15992
refl 15983
law 15994
subst 15986 15982 15941 15993 15995
= 1 15985
+ 69 1
* 112 15998
+ 13153 311
= 15999 16000
spec 10805 59 10806
spec 16001 5 16002
subst 15997 15983 15979 16003 15995
subst 15981 15983 15942 15996 16004
= 15977 12287
refl 15975
law 16007
subst 16006 82 83 1525 16008
subst 15978 15979 15942 16005 16009
mulS 69 1
law 16011
subst 15974 15975 15942 16010 16012
intro 16013
gen 16014
mp 15945 15972 16015
gen 16016
gen 16017
mp 87 15939 16018
intro 16019
+ 112 17
* 16021 5
= 16022 1
* 1 18
* 5 16021
= 16025 1
+ 3480 64
+ 3297 10612
= 16028 1
+ 70 64
+ 148 10612
= 16031 3003
spec 66 1 1525
spec 65 5 16033
refl 16030
law 16035
subst 16032 64 59 16034 16036
+ 1 10612
= 16028 16038
spec 65 17 16033
refl 16027
law 16041
subst 16039 3480 70 16040 16042
subst 16029 16030 77 16037 16043
* 5 113
+ 3297 59
= 16045 16046
spec 73 17 10043
spec 16047 5 16048
subst 16026 16027 77 16044 16049
* 16021 1
* 1 16021
= 16051 16052
spec 66 18 1525
spec 16053 1 16054
subst 16023 16024 77 16050 16055
gen 16056
gen 16057
gen 16058
mp 81 16020 16059
intro 16060
* 17 15157
* 17 193
+ 69 16063
= 16062 16064
imp 72 16065
all 16066
* 5 12514
+ 59 15953
= 16068 16069
ind 72
* 17 2392
= 16072 1
= 69 1
+ 59 0
+ 69 0
= 16076 15998
refl 16075
law 16078
subst 16077 0 15953 15967 16079
= 1 16076
add0 59
law 16082
subst 16081 16075 59 16083 16079
subst 16074 16075 16069 16080 16084
= 16072 70
refl 16068
law 16087
subst 16086 12514 1 12518 16088
subst 16073 59 16069 16085 16089
mp 16070 16071 16090
* 112 15171
= 16092 1
* 17 9
s 18
* 112 16095
= 16096 1
+ 68 17
* 112 18
+ 16099 112
= 16100 1
+ 71 17
+ 406 148
+ 16103 112
= 16104 1
+ 70 17
+ 69 16106
+ 148 112
+ 406 16108
+ 406 1
= 16109 16110
* 112 6
= 1 16112
mulS 17 1
law 16114
refl 16063
law 16116
subst 16113 16063 16106 16115 16117
refl 16107
law 16119
subst 16111 16106 16063 16118 16120
+ 16103 1
+ 406 3003
= 16122 16123
+ 4640 5
+ 16125 1
+ 4640 8
= 16126 16127
all 16128
spec 23 69 1525
spec 16129 70 16130
spec 16124 17 16131
subst 16105 16107 16064 16121 16132
= 16100 5001
refl 16098
law 16135
subst 16134 68 71 1525 16136
subst 16101 16102 16064 16133 16137
mulS 17 8
law 16139
subst 16097 16098 16064 16138 16140
= 16092 311
addS 5 1
law 16143
refl 16062
law 16145
subst 16142 15157 9 16144 16146
subst 16093 16094 16064 16141 16147
intro 16148
gen 16149
mp 16067 16091 16150
gen 16151
gen 16152
mp 75 16061 16153
intro 16154
= 15941 14013
imp 65 16156
all 16157
= 15947 48
ind 65
= 15953 1
* 0 5
= 1 16162
spec 49 1 1525
refl 48
law 16165
subst 16163 48 0 16164 16166
subst 16161 0 48 16167 15957
mp 16159 16160 16168
= 15987 1
= 15984 1
+ 64 5
* 6 17
= 1 16173
spec 62 1 1525
spec 61 5 16175
refl 14013
law 16177
subst 16174 14013 16172 16176 16178
= 15984 42
refl 15982
law 16181
subst 16180 59 64 1525 16182
subst 16171 16172 14013 16179 16183
subst 16170 15982 14013 16184 15990
intro 16185
gen 16186
mp 16158 16169 16187
gen 16188
mp 67 16155 16189
intro 16190
* 6 193
+ 15941 193
= 16192 16193
imp 61 16194
all 16195
+ 15947 0
= 14137 16197
ind 61
= 14141 1
+ 15953 0
= 1 16201
add0 15947
law 16203
refl 16197
law 16205
subst 16202 16197 15947 16204 16206
subst 2977 15947 16197 16207 15960
subst 16200 0 16197 16208 14145
mp 16198 16199 16209
* 168 6
= 16211 1
+ 12736 168
= 16213 1
+ 60 6
+ 69 5
+ 16216 168
= 16217 1
+ 60 5
s 16219
+ 16216 17
s 16221
= 16222 1
+ 15982 1
s 16224
+ 15984 5
s 16226
= 16227 1
+ 15982 193
+ 15984 6
= 16230 15159
refl 16229
law 16232
subst 16231 15982 15941 15993 16233
= 1 16230
addS 15982 1
law 16236
subst 16235 16229 16225 16237 16233
subst 16228 16229 16193 16234 16238
= 16222 193
+ 16216 1
+ 15998 5
= 16241 16242
+ 502 1
+ 16110 5
= 16244 16245
all 16246
spec 29 59 1525
spec 16247 1 16248
spec 16243 5 16249
refl 16220
law 16251
subst 16240 16219 16224 16250 16252
subst 16223 16225 16193 16239 16253
addS 60 5
law 16255
subst 16218 16220 16193 16254 16256
= 16213 15163
subst 16258 58 60 1525 14265
subst 16214 16215 16193 16257 16259
mulS 6 1
law 16261
subst 16212 14263 16193 16260 16262
intro 16263
gen 16264
mp 16196 16210 16265
gen 16266
mp 63 16191 16267
intro 16268
* 51 193
= 16270 193
imp 56 16271
all 16272
* 51 0
= 16274 0
ind 56
mul0 51
law 16277
mp 16275 16276 16278
* 51 6
= 16280 1
+ 55 51
+ 218 51
= 16283 1
+ 55 0
s 16285
+ 218 0
s 16287
= 16288 1
s 55
= 219 193
refl 16290
law 16292
subst 16291 55 1 1525 16293
= 16288 193
add0 55
law 16296
refl 16286
law 16298
subst 16295 16285 55 16297 16299
subst 16289 16290 193 16294 16300
addS 55 0
law 16302
subst 16284 16286 193 16301 16303
mulS 51 1
law 16305
subst 16281 16282 193 16304 16306
intro 16307
gen 16308
mp 16273 16279 16309
mp 57 16269 16310
intro 16311
= 9990 1
+ 15947 1
+ 15953 5
= 16315 1
= 16315 13
refl 16314
law 16318
subst 16317 15947 0 15957 16319
subst 16316 2 1 15927 16320
mulS 1 0
law 16322
subst 16313 16314 1 16321 16323
gen 16324
mp 54 16312 16325
intro 16326
* 0 193
= 16328 0
imp 49 16329
all 16330
* 0 0
= 16332 0
ind 49
mul0 0
law 16335
mp 16333 16334 16336
* 0 6
= 16338 1
+ 48 0
+ 16162 0
= 16341 1
add0 48
law 16343
subst 16342 48 0 1525 16344
mulS 0 1
law 16346
subst 16339 16340 0 16345 16347
intro 16348
gen 16349
mp 16331 16337 16350
mp 50 16327 16351
intro 16352
= 113 25
imp 16354 5488
= 128 8
= 127 5
imp 16356 16357
all 16358
spec 40 17 1525
spec 16359 5 16360
spec 16355 1 16361
= 135 1
= 15219 1
spec 14 5 12510
subst 16364 13 8 16365 1525
subst 16363 42 8 16366 15255
mp 36 16362 16367
intro 16368
gen 16369
gen 16370
gen 16371
mp 47 16353 16372
intro 16373
+ 17 193
= 16375 15157
imp 16376 37
imp 38 16377
all 16378
= 2392 12514
imp 16380 104
ind 38
subst 15907 12514 1 12518 1525
subst 3064 2392 1 16383 15176
intro 16384
mp 16381 16382 16385
= 15214 9
inj 25 8
law 16388
+ 112 6
= 16390 1
subst 16391 15157 9 16144 1525
= 1 16390
addS 17 1
law 16394
refl 16375
law 16396
subst 16393 16375 15214 16395 16397
subst 15217 16375 9 16392 16398
mp 16387 16389 16399
mp 36 1525 16400
intro 16401
intro 16402
gen 16403
mp 16379 16386 16404
gen 16405
gen 16406
mp 41 16374 16407
intro 16408
+ 112 18
= 16410 1
+ 16021 5
= 16412 1
+ 9948 1
+ 17 112
+ 16415 1
= 16416 10656
spec 9896 17 9897
spec 16417 1 16418
= 16412 13
spec 5002 5 5003
refl 19
law 16422
subst 16420 18 9948 16421 16423
subst 16413 16414 31 16419 16424
= 1 16412
+ 16021 1
= 16427 10655
spec 5052 5 5053
spec 16428 1 16429
subst 16426 19 20 16430 16423
subst 16411 19 31 16425 16431
gen 16432
gen 16433
gen 16434
mp 35 16409 16435
intro 16436
+ 17 13
+ 135 17
= 1 16439
spec 5052 1 5053
spec 9895 5 16441
refl 26
law 16443
subst 16440 26 16438 16442 16444
= 16410 113
refl 20
law 16447
subst 16446 8 13 10188 16448
subst 16411 16438 26 16445 16449
subst 16413 20 26 16450 16430
gen 16451
gen 16452
gen 16453
mp 30 16437 16454
intro 16455
+ 18 193
+ 17 15157
= 16457 16458
imp 21 16459
all 16460
+ 8 0
+ 5 12514
= 16462 16463
ind 21
+ 18 0
= 16466 1
= 18 25
= 1 2392
refl 12514
law 16470
subst 16469 12514 1 12518 16471
refl 8
law 16473
subst 16468 1 12514 16472 16474
add0 8
law 16476
subst 16467 8 16463 16475 16477
mp 16464 16465 16478
+ 16021 6
= 16480 1
s 19
s 16412
= 16483 1
s 20
s 16410
= 16486 1
+ 17 9
+ 112 16095
= 16489 113
= 1 15171
subst 16491 15157 9 16144 15187
refl 16488
law 16493
subst 16490 9 15157 16492 16494
= 1 16489
addS 17 8
law 16497
subst 16496 16488 16485 16498 16494
subst 16487 16488 16458 16495 16499
= 16483 193
refl 16482
law 16502
subst 16501 19 20 1525 16503
subst 16484 16485 16458 16500 16504
addS 18 1
law 16506
subst 16481 16482 16458 16505 16507
intro 16508
gen 16509
mp 16461 16479 16510
gen 16511
gen 16512
mp 24 16456 16513
intro 16514
= 15157 12477
imp 14 16516
all 16517
= 12514 2
ind 14
+ 0 5
= 1 16521
refl 2
law 16523
subst 16522 2 1 15927 16524
subst 15905 1 2 16525 12518
mp 16519 16520 16526
= 16095 1
s 13
= 1 12480
spec 11 1 1525
spec 10 5 16531
subst 16530 12477 16529 16532 12530
= 16095 193
refl 9
law 16535
subst 16534 8 13 1525 16536
subst 16528 16529 12477 16533 16537
subst 15172 9 12477 16538 16144
intro 16539
gen 16540
mp 16518 16527 16541
gen 16542
mp 16 16515 16543
intro 16544
+ 6 193
s 15157
= 16546 16547
imp 10 16548
all 16549
+ 193 0
= 16551 12515
ind 10
+ 6 0
= 16554 1
subst 15114 1 12514 16472 15133
add0 193
law 16557
subst 16555 193 12515 16556 16558
mp 16552 16553 16559
+ 168 6
= 16561 1
s 7
s 12483
= 16564 1
s 9
s 16095
= 16567 193
refl 16566
law 16569
subst 16568 9 15157 16492 16570
= 16564 193
refl 16563
law 16573
subst 16572 7 9 1525 16574
subst 16565 16566 16547 16571 16575
addS 6 1
law 16577
subst 16562 16563 16547 16576 16578
intro 16579
gen 16580
mp 16550 16560 16581
gen 16582
mp 12 16545 16583
intro 16584
+ 0 193
= 16586 193
imp 3 16587
all 16588
+ 0 0
= 16590 0
ind 3
add0 0
law 16593
mp 16591 16592 16594
+ 0 6
= 16596 1
s 2
s 16521
= 16599 193
refl 16598
law 16601
subst 16600 2 1 1525 16602
addS 0 1
law 16604
subst 16597 16598 193 16603 16605
intro 16606
gen 16607
mp 16589 16595 16608
mp 4 16585 16609"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((((n1 = 0) → False) → (((n4 = (Nat.succ 0)) → False) → False)) → False) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 * n5) = n1)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False))))))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ (((n1 = 0) → False) ∧ ((n4 = (Nat.succ 0)) → False))))))))))))))) :=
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
