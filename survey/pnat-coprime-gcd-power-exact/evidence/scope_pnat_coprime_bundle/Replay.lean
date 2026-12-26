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
* 5 3
= 108 25
imp 109 9
all 110
imp 111 9
v n5
= 108 113
imp 114 9
all 115
imp 116 9
= 3 1
imp 117 118
imp 112 119
all 120
* 32 3
= 122 25
imp 123 9
all 124
imp 125 9
= 122 113
imp 127 9
all 128
imp 129 9
= 108 49
imp 131 9
all 132
imp 133 9
= 108 39
imp 135 9
all 136
imp 137 9
imp 112 138
imp 134 139
all 140
imp 141 9
imp 130 142
imp 143 9
imp 144 9
imp 126 145
imp 146 9
* 13 3
= 148 25
imp 149 9
all 150
imp 151 9
= 148 39
imp 153 9
all 154
imp 155 9
= 108 32
imp 157 9
all 158
imp 159 9
imp 117 160
imp 134 161
all 162
imp 163 9
imp 156 164
imp 165 9
imp 166 9
imp 152 167
imp 168 9
* 113 39
= 108 170
imp 171 9
all 172
imp 173 9
* 25 113
= 108 175
imp 176 9
all 177
imp 178 9
= 108 13
imp 180 9
all 181
imp 182 9
imp 179 183
imp 134 184
all 185
imp 186 9
imp 174 187
imp 188 9
imp 189 9
imp 112 190
imp 191 9
* 13 5
= 3 193
imp 192 194
imp 169 195
imp 147 196
imp 121 197
all 198
all 199
all 200
all 201
all 202
all 203
imp 112 118
imp 134 205
all 206
v n8
= 24 208
imp 209 9
all 210
imp 211 9
v n10
* 5 213
s 214
+ 215 3
= 216 55
imp 217 9
all 218
imp 219 9
+ 60 214
= 39 221
imp 222 9
all 223
imp 224 9
imp 225 9
imp 220 226
imp 227 9
imp 48 228
imp 212 229
all 230
all 231
+ 75 3
s 25
* 234 5
s 235
= 233 236
imp 237 9
all 238
imp 239 9
* 3 236
+ 241 39
= 13 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 240 247
imp 248 9
imp 249 9
imp 232 250
imp 251 9
imp 252 9
imp 22 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
= 24 49
imp 262 9
all 263
imp 264 9
v n9
* 5 266
s 267
+ 268 3
= 269 55
imp 270 9
all 271
imp 272 9
+ 60 267
= 39 274
imp 275 9
all 276
imp 277 9
imp 278 9
imp 273 279
imp 280 9
imp 48 281
imp 265 282
all 283
all 284
s 113
* 286 5
s 287
= 74 288
imp 289 9
all 290
imp 291 9
* 3 288
+ 293 32
= 13 294
imp 295 9
all 296
imp 297 9
imp 298 9
imp 292 299
imp 300 9
imp 301 9
imp 285 302
imp 303 9
imp 304 9
imp 22 305
imp 306 9
imp 307 9
all 308
imp 309 9
imp 310 9
all 311
imp 312 9
imp 183 118
imp 160 314
all 315
imp 313 316
imp 261 317
imp 207 318
all 319
all 320
all 321
all 322
all 323
all 324
imp 325 9
imp 204 326
imp 327 9
imp 328 9
imp 107 329
imp 330 9"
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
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
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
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
imp 262 906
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
imp 207 123
imp 927 928
all 929
all 930
= 48 5
imp 932 89
all 933
imp 934 89
imp 935 206
all 936
imp 371 119
imp 927 938
all 939
all 940
imp 231 89
all 942
imp 943 89
imp 944 206
all 945
imp 371 371
imp 102 947
all 948
imp 949 89
imp 92 950
imp 951 89
imp 952 89
imp 102 953
imp 954 89
all 955
+ 69 1
= 957 127
imp 958 89
imp 510 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 332 967
all 968
all 969
= 17 0
= 1 127
imp 971 972
+ 341 5
= 974 142
imp 975 89
all 976
imp 977 89
imp 978 89
imp 510 979
imp 980 89
imp 580 981
imp 982 89
imp 973 983
imp 984 89
imp 961 985
all 986
all 987
all 988
all 989
= 5 0
= 1 17
imp 991 992
+ 70 5
= 994 127
imp 995 89
all 996
imp 997 89
imp 998 89
imp 466 999
imp 1000 89
imp 328 1001
imp 1002 89
imp 993 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
all 1008
all 1009
imp 503 371
imp 584 1011
all 1012
imp 1013 89
imp 371 1014
imp 1015 89
imp 1016 89
imp 503 1017
imp 1018 89
imp 584 371
imp 503 1020
all 1021
imp 1022 89
imp 503 1023
imp 1024 89
imp 1025 89
imp 371 1026
imp 1027 89
imp 1019 1028
all 1029
all 1030
all 1031
= 341 18
imp 1033 89
all 1034
imp 1035 89
= 341 5
imp 1037 89
all 1038
imp 1039 89
imp 1036 1040
imp 345 1041
all 1042
all 1043
all 1044
imp 1036 345
imp 1040 1046
all 1047
all 1048
all 1049
+ 17 163
+ 0 341
= 1051 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 927
all 1060
all 1061
* 282 5
+ 142 1063
* 282 1
+ 127 1065
= 1064 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
+ 127 1063
+ 17 1065
= 1074 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
= 1064 1075
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1082 1089
imp 1073 1090
all 1091
all 1092
all 1093
all 1094
* 142 5
+ 127 1096
* 142 1
+ 17 1098
= 1097 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
+ 17 1096
+ 127 1098
= 1107 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1106 1115
all 1116
all 1117
all 1118
= 1098 127
imp 1120 89
all 1121
imp 1122 89
imp 1106 1082
imp 1123 1124
all 1125
all 1126
all 1127
all 1128
imp 927 1059
all 1130
all 1131
imp 455 371
imp 584 1133
all 1134
imp 1135 89
imp 584 1136
imp 1137 89
imp 1138 89
imp 503 1139
imp 1140 89
imp 503 1133
all 1142
imp 1143 89
imp 584 1144
imp 1145 89
imp 1146 89
imp 371 1147
imp 1148 89
imp 1141 1149
imp 1073 1150
all 1151
all 1152
all 1153
all 1154
imp 971 991
= 7 142
imp 1157 89
all 1158
imp 1159 89
+ 436 1
= 1161 142
imp 1162 89
imp 1160 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 580 1168
imp 1169 89
imp 1156 1170
imp 1171 89
imp 961 1172
all 1173
all 1174
all 1175
all 1176
imp 991 206
imp 328 964
imp 1179 89
imp 1178 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
all 1185
all 1186
= 752 282
imp 1188 89
all 1189
imp 1190 89
* 142 127
+ 1192 17
= 1193 282
imp 1194 89
imp 1191 1195
imp 1196 89
= 7 282
imp 1198 89
all 1199
imp 1200 89
+ 1096 1
= 1202 282
imp 1203 89
imp 1201 1204
imp 1205 89
= 127 5
= 17 1
imp 1208 89
imp 1207 1209
imp 1210 89
imp 1206 1211
imp 1197 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
imp 985 961
imp 1172 1220
imp 580 1221
all 1222
all 1223
all 1224
all 1225
imp 985 958
imp 1172 1227
all 1228
all 1229
all 1230
all 1231
+ 142 341
= 1051 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1005 1240
all 1241
all 1242
all 1243
= 127 0
= 5 17
imp 1245 1246
= 184 142
imp 1248 89
all 1249
imp 1250 89
+ 1098 17
= 1252 127
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 447 1259
imp 1260 89
imp 1247 1261
imp 1262 89
imp 455 1020
all 1264
imp 1265 89
imp 503 1266
imp 1267 89
imp 1268 89
imp 584 1269
imp 1270 89
imp 1149 1271
imp 1263 1272
all 1273
all 1274
all 1275
all 1276
imp 1019 89
all 1278
imp 1279 89
imp 462 1280
all 1281
all 1282
all 1283
all 1280
all 1285
imp 927 1040
imp 345 1287
all 1288
all 1289
all 1290
* 436 1
= 1292 163
imp 1293 89
all 1294
imp 1295 89
imp 927 1296
all 1297
all 1298
all 1299
imp 971 206
+ 163 1
= 1302 142
imp 1303 89
imp 1160 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 580 1309
imp 1310 89
imp 1301 1311
imp 1312 89
imp 1313 119
imp 1172 1314
all 1315
all 1316
all 1317
all 1318
= 1302 17
imp 1320 89
imp 1160 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 580 1326
imp 1327 89
imp 1301 1328
imp 1329 89
imp 1330 924
imp 345 1331
all 1332
all 1333
all 1334
imp 971 89
imp 1296 927
imp 1336 1337
all 1338
all 1339
all 1340
= 341 282
imp 1342 89
all 1343
imp 1344 89
= 341 142
imp 1346 89
all 1347
imp 1348 89
= 59 599
imp 1350 89
all 1351
imp 1352 89
imp 455 584
imp 1353 1354
all 1355
imp 1356 89
imp 1349 1357
imp 1358 89
imp 1359 89
imp 1345 1360
imp 1361 89
* 17 282
= 59 1363
imp 1364 89
all 1365
imp 1366 89
* 17 142
= 59 1368
imp 1369 89
all 1370
imp 1371 89
* 17 127
= 59 1373
imp 1374 89
all 1375
imp 1376 89
imp 1372 1377
imp 1367 1378
imp 1362 1379
all 1380
all 1381
all 1382
all 1383
all 1384
= 0 0
imp 1386 206
= 319 0
imp 1388 89
all 1389
imp 1390 89
= 7 0
imp 1392 89
all 1393
imp 1394 89
* 0 5
+ 1396 1
= 1397 17
imp 1398 89
imp 1395 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1391 1404
imp 1405 89
imp 1387 1406
imp 1407 89
imp 1408 206
all 1409
all 1410
= 70 142
imp 1412 89
all 1413
imp 1414 89
= 70 127
imp 1416 89
all 1417
imp 1418 89
imp 584 503
imp 455 1420
all 1421
imp 1422 89
imp 1419 1423
imp 1424 89
imp 1425 89
imp 1415 1426
imp 1427 89
= 957 1192
imp 1429 89
imp 510 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 328 1435
imp 1436 89
imp 1178 1437
imp 1438 89
= 1098 5
imp 1440 89
all 1441
imp 1442 89
= 1065 5
imp 1444 89
all 1445
imp 1446 89
imp 1443 927
imp 1447 1448
all 1449
imp 1450 89
imp 1040 1451
imp 1452 89
imp 1453 89
imp 1443 1454
imp 1455 89
imp 1439 1456
imp 1428 1457
all 1458
all 1459
all 1460
all 1461
imp 119 927
all 1463
all 1464
= 1 51
imp 371 1466
imp 503 1467
all 1468
= 55 17
imp 1470 89
all 1471
imp 1472 89
= 59 51
imp 1474 89
all 1475
imp 1476 89
imp 371 1477
imp 503 1478
all 1479
imp 1480 89
imp 97 1481
imp 1482 89
imp 1483 89
imp 1473 1484
imp 1485 89
imp 1469 1486
all 1487
all 1488
= 70 69
imp 1490 89
all 1491
imp 1492 89
= 59 69
imp 1494 89
all 1495
imp 1496 89
= 1292 5
imp 1498 89
all 1499
imp 1500 89
imp 927 1501
imp 1040 1502
all 1503
imp 1504 89
imp 1497 1505
imp 1506 89
imp 1507 89
imp 1493 1508
imp 1509 89
imp 1469 1510
all 1511
all 1512
imp 584 1467
all 1514
imp 503 1466
imp 455 1516
all 1517
imp 1515 1518
imp 927 1519
imp 1123 1520
all 1521
all 1522
all 1523
all 1524
= 70 282
imp 1526 89
all 1527
imp 1528 89
imp 455 503
imp 1353 1530
all 1531
imp 1532 89
imp 1415 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1353 1020
all 1539
imp 1540 89
imp 503 1541
imp 1542 89
imp 1543 89
imp 455 1544
imp 1545 89
imp 1546 581
imp 1538 1547
all 1548
all 1549
imp 1550 349
imp 349 1550
imp 1552 89
imp 1551 1553
imp 1554 89
imp 1469 1555
all 1556
all 1557
all 1558
imp 455 1466
imp 1353 1560
all 1561
= 341 599
imp 1563 89
all 1564
imp 1565 89
= 59 606
imp 1567 89
all 1568
imp 1569 89
imp 1353 584
imp 1570 1571
all 1572
imp 1573 89
imp 1345 1574
imp 1575 89
imp 1576 89
imp 1566 1577
imp 1578 89
= 70 599
imp 1580 89
all 1581
imp 1582 89
imp 1570 1530
all 1584
imp 1585 89
imp 1415 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
* 282 142
= 59 1592
imp 1593 89
all 1594
imp 1595 89
* 599 282
= 59 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 371
imp 1570 1602
all 1603
imp 1604 89
imp 1596 1605
imp 1606 89
imp 1607 89
imp 1353 1608
imp 1609 89
= 1 69
imp 1610 1611
imp 1591 1612
imp 1579 1613
imp 1562 1614
all 1615
all 1616
all 1617
all 1618
all 1619
all 1620
imp 371 1516
all 1622
imp 1469 1623
all 1624
all 1625
* 5 599
s 1627
+ 1628 1
= 1629 288
imp 1630 89
all 1631
imp 1632 89
+ 293 1627
= 142 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 281 1641
imp 266 1642
all 1643
all 1644
= 752 249
imp 1646 89
all 1647
imp 1648 89
+ 254 127
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1649 1655
imp 1656 89
imp 1657 89
imp 1645 1658
imp 1659 89
imp 1660 89
imp 262 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 1466
all 1670
all 1671
imp 1477 1466
all 1673
= 752 889
imp 1675 89
all 1676
imp 1677 89
+ 894 127
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 883 1687
imp 1688 89
imp 1689 89
imp 262 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
= 184 606
imp 1699 89
all 1700
imp 1701 89
* 5 777
s 1703
+ 1704 1
= 1705 288
imp 1706 89
all 1707
imp 1708 89
+ 293 1703
= 142 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 281 1717
imp 1702 1718
all 1719
all 1720
* 650 5
s 1722
= 752 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 127
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1721 1737
imp 1738 89
imp 1739 89
imp 262 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
* 1 127
= 5 1749
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1698 1756
all 1757
all 1758
all 1759
= 59 1192
imp 1761 89
all 1762
imp 1763 89
imp 1764 1467
all 1765
imp 1469 1766
imp 1515 1767
all 1768
all 1769
all 1770
imp 770 1718
all 1772
all 1773
imp 1774 864
imp 1775 89
imp 1776 89
imp 262 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 584 1466
imp 371 1786
all 1787
imp 1785 1788
all 1789
all 1790
imp 1469 1791
all 1792
all 1793
imp 1353 1466
imp 1570 1795
all 1796
= 184 777
imp 1798 89
all 1799
imp 1800 89
v n10
* 5 1802
s 1803
+ 1804 1
= 1805 288
imp 1806 89
all 1807
imp 1808 89
+ 293 1803
= 142 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 281 1817
imp 1801 1818
all 1819
all 1820
* 876 5
s 1822
= 649 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 142
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1821 1837
imp 1838 89
imp 1839 89
imp 262 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
* 5 810
s 1849
+ 1850 1
= 1851 288
imp 1852 89
all 1853
imp 1854 89
+ 293 1849
= 142 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 281 1863
imp 1702 1864
all 1865
all 1866
imp 1867 1737
imp 1868 89
imp 1869 89
imp 262 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 1469
imp 1848 1879
imp 1797 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
imp 1887 89
imp 1621 1888
imp 1889 89
hyp
mp 923 1891 1891
mp 1621 1891 1891
mp 1887 1893 1891
intro 1894
mp 1890 1892 1895
intro 1896
intro 1897
spec 1625 1 1891
spec 1624 5 1899
= 752 1823
imp 1901 89
all 1902
imp 1903 89
+ 1828 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1821 1913
imp 1914 89
imp 1915 89
imp 262 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 1788
v n11
* 5 1926
s 1927
+ 1928 1
= 1929 288
imp 1930 89
all 1931
imp 1932 89
+ 293 1927
= 142 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 281 1941
imp 770 1942
all 1943
all 1944
imp 1945 864
imp 1946 89
imp 1947 89
imp 262 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 371 1560
all 1957
imp 1956 1958
all 1959
imp 1353 1516
all 1961
imp 1570 1467
all 1963
v n12
* 5 1965
s 1966
+ 1967 1
= 1968 288
imp 1969 89
all 1970
imp 1971 89
+ 293 1966
= 142 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 281 1980
imp 770 1981
all 1982
all 1983
imp 1984 864
imp 1985 89
imp 1986 89
imp 262 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 1788
all 1996
all 1997
imp 1964 1998
spec 1793 142 1891
spec 1999 5 2000
imp 503 1795
all 2002
imp 1515 1788
spec 1625 5 1891
spec 2004 142 2005
= 184 810
imp 2007 89
all 2008
imp 2009 89
imp 2010 1942
all 2011
all 2012
s 606
* 2014 5
s 2015
= 752 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 127
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2013 2030
imp 2031 89
imp 2032 89
imp 262 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1570 1466
imp 371 2042
all 2043
imp 2041 2044
= 59 777
imp 2046 89
all 2047
imp 2048 89
imp 2049 1466
imp 371 2050
all 2051
imp 1995 2052
all 2053
imp 2049 1467
all 2055
v n13
* 5 2057
s 2058
+ 2059 1
= 2060 288
imp 2061 89
all 2062
imp 2063 89
+ 293 2058
= 142 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 281 2072
imp 770 2073
all 2074
all 2075
imp 2076 864
imp 2077 89
imp 2078 89
imp 262 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 1788
all 2088
all 2089
imp 2056 2090
spec 1793 282 1891
spec 2091 142 2092
mp 1797 2093 1891
spec 2054 127 2094
spec 2045 5 2095
mp 1848 2096 1891
mp 2003 2006 2097
mp 1962 2001 2098
spec 1960 17 2099
spec 1925 1 2100
mp 1878 2101 1891
mp 1623 1900 2102
intro 2103
intro 2104
intro 2105
gen 2106
gen 2107
gen 2108
gen 2109
gen 2110
gen 2111
mp 1887 1898 2112
intro 2113
imp 880 1718
all 2115
all 2116
imp 2117 1687
imp 2118 89
imp 2119 89
imp 262 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 1788
all 2129
imp 1790 2130
all 2131
imp 266 860
all 2133
all 2134
imp 2135 1658
imp 2136 89
imp 2137 89
imp 262 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 1623
all 2147
ind 1790
= 1 5
imp 266 1718
all 2151
all 2152
imp 2153 1658
imp 2154 89
imp 2155 89
imp 262 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1466
spec 1671 17 1891
spec 2165 1 2166
mp 2146 2167 1891
refl 1
law 2169
subst 2150 1 51 2168 2170
spec 1673 1 1891
mp 1477 2172 1891
intro 2173
intro 2174
gen 2175
subst 1788 51 1 2171 2176
intro 2177
gen 2178
mp 2148 2149 2179
* 1 142
= 5 2181
imp 2182 89
imp 1878 2183
imp 2184 89
imp 2185 89
all 2186
= 184 2014
imp 2188 89
all 2189
imp 2190 89
imp 2191 1864
all 2192
all 2193
s 650
* 2195 5
s 2196
= 752 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 127
= 17 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
imp 2210 89
imp 2194 2211
imp 2212 89
imp 2213 89
imp 262 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
* 1 282
= 5 2223
imp 2224 89
imp 1924 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2222 2230
imp 880 1818
all 2232
all 2233
imp 2234 1687
imp 2235 89
imp 2236 89
imp 262 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 1702 1942
all 2246
all 2247
imp 2248 1737
imp 2249 89
imp 2250 89
imp 262 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
* 1 599
= 5 2260
imp 2261 89
imp 2259 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2245 2267
all 2268
spec 1759 127 1891
spec 2269 5 2270
spec 2231 1 2271
mp 2128 2272 1891
imp 503 1560
all 2274
imp 371 1795
all 2276
refl 5
law 2278
subst 992 5 2181 1891 2279
* 127 606
= 59 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 1467
all 2286
imp 1964 2287
imp 1469 2288
spec 1770 1 1891
spec 1769 142 2290
spec 2289 127 2291
imp 1924 2277
spec 2293 1 1891
mp 1878 2294 1891
mp 1958 2292 2295
mp 1562 2296 1891
subst 2277 2181 5 2280 2297
intro 2298
mp 2182 1891 1891
intro 2300
intro 2301
mp 2184 1891 2302
intro 2303
dne 2304
mp 2182 2299 2305
intro 2306
mp 1878 1891 1891
intro 2308
intro 2309
mp 2184 1891 2310
intro 2311
dne 2312
mp 1878 2307 2313
intro 2314
mp 2185 2315 1891
mp 2275 1891 2316
intro 2317
gen 2318
mp 2187 2273 2319
intro 2320
dne 2321
intro 2322
gen 2323
intro 2324
gen 2325
mp 2132 2180 2326
intro 2327
gen 2328
gen 2329
mp 1794 2114 2330
intro 2331
imp 584 1516
spec 2333 1 1891
* 17 51
spec 53 17 1891
= 59 436
imp 2337 89
all 2338
imp 2339 89
* 127 142
= 59 2341
imp 2342 89
all 2343
imp 2344 89
= 55 142
imp 2346 89
all 2347
imp 2348 89
imp 503 1477
imp 455 2350
all 2351
imp 2352 89
imp 1473 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
= 55 282
imp 2359 89
all 2360
imp 2361 89
= 55 127
imp 2363 89
all 2364
imp 2365 89
imp 584 1477
imp 1353 2367
all 2368
imp 2369 89
imp 2366 2370
imp 2371 89
imp 2372 89
imp 2362 2373
imp 2374 89
* 142 282
= 59 2376
imp 2377 89
all 2378
imp 2379 89
* 142 51
= 59 2381
imp 2382 89
all 2383
imp 2384 89
imp 1764 2385
imp 2380 2386
imp 2375 2387
= 55 599
imp 2389 89
all 2390
imp 2391 89
imp 455 1477
imp 1570 2393
all 2394
imp 2395 89
imp 2349 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
* 17 599
= 59 2402
imp 2403 89
all 2404
imp 2405 89
= 59 2335
imp 2407 89
all 2408
imp 2409 89
imp 1372 2410
imp 2406 2411
imp 2401 2412
all 2413
= 341 606
imp 2415 89
all 2416
imp 2417 89
imp 2049 1571
all 2419
imp 2420 89
imp 1345 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
* 17 606
= 59 2427
imp 2428 89
all 2429
imp 2430 89
imp 1367 1377
imp 2431 2432
imp 2426 2433
all 2434
all 2435
= 341 777
imp 2437 89
all 2438
imp 2439 89
= 59 810
imp 2441 89
all 2442
imp 2443 89
imp 2444 1354
all 2445
imp 2446 89
imp 1349 2447
imp 2448 89
imp 2449 89
imp 2440 2450
imp 2451 89
* 17 777
= 59 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 1378
imp 2452 2458
all 2459
all 2460
all 2461
spec 1384 127 1891
spec 2462 5 2463
spec 2436 51 2464
spec 2414 17 2465
spec 2388 1 2466
imp 1353 1467
all 2468
imp 1353 1478
all 2470
imp 2471 89
imp 97 2472
imp 2473 89
imp 2474 89
imp 2362 2475
imp 2476 89
imp 2469 2477
spec 1488 127 1891
spec 2478 5 2479
mp 1518 2480 1891
mp 2358 2467 2481
= 1098 2181
spec 66 127 1891
spec 2483 17 2484
subst 927 436 1373 2485 1891
mp 2345 2482 2486
* 5 17
= 1 436
= 341 1749
spec 66 17 1891
spec 2490 5 2491
refl 69
law 2493
subst 2489 69 2488 2492 2494
= 70 163
imp 2496 89
all 2497
imp 2498 89
imp 1419 2499
spec 352 1 1891
spec 351 5 2501
spec 2500 17 2502
mp 371 2503 1891
subst 927 2488 69 2495 2504
mp 2340 2487 2505
subst 927 2335 17 2336 2506
mp 503 2334 2507
mp 371 2508 1891
intro 2509
intro 2510
gen 2511
intro 2512
intro 2513
gen 2514
gen 2515
gen 2516
mp 1771 2332 2517
intro 2518
imp 1801 1864
all 2520
all 2521
imp 2522 1913
imp 2523 89
imp 2524 89
imp 262 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
= 17 2181
imp 2534 89
imp 2533 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2010 1818
all 2541
all 2542
imp 2543 2030
imp 2544 89
imp 2545 89
imp 262 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
= 127 2223
imp 2555 89
imp 2554 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
* 650 17
s 2562
= 7 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 5
= 127 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 89
all 2577
= 282 274
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 272 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
all 2588
spec 423 5 1891
spec 2589 1 2590
spec 421 127 2591
= 184 1802
imp 2593 89
all 2594
imp 2595 89
imp 2596 1942
all 2597
all 2598
s 777
* 2600 5
s 2601
= 752 2602
imp 2603 89
all 2604
imp 2605 89
* 1 2602
+ 2607 127
= 17 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2606 2613
imp 2614 89
imp 2615 89
imp 2599 2616
imp 2617 89
imp 2618 89
imp 262 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
= 142 2260
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
spec 2632 1 1891
= 142 255
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 253 2640
imp 2641 89
= 599 274
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 272 2647
imp 2648 89
= 599 1856
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 1855 2654
imp 2655 89
imp 2649 2656
imp 1801 2657
all 2658
all 2659
= 184 1823
imp 2661 89
all 2662
imp 2663 89
+ 1828 17
= 142 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2664 2670
imp 2671 89
imp 2672 89
imp 2660 2673
imp 2674 89
imp 2675 89
imp 2642 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
spec 2552 17 1891
* 51 17
s 2683
= 247 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 51
= 127 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
* 286 142
s 2698
= 1705 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 1703
= 282 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 834 2712
imp 1702 2713
all 2714
all 2715
imp 2716 2577
imp 2717 89
imp 2718 89
imp 2697 2719
imp 2720 89
spec 2679 5 1891
mp 2697 1891 1891
= 752 2600
imp 2724 89
all 2725
imp 2726 89
= 7 471
imp 2728 89
all 2729
imp 2730 89
* 1 471
+ 2732 5
= 599 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
s 386
* 2741 282
s 2742
= 1851 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 1849
= 599 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2740 2756
imp 2727 2757
s 810
= 184 2759
imp 2760 89
all 2761
imp 2762 89
* 286 599
s 2764
= 1805 2765
imp 2766 89
all 2767
imp 2768 89
* 1 2765
+ 2770 1803
= 606 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
imp 615 2778
imp 2763 2779
all 2780
spec 2781 5 1891
spec 2758 1 2782
+ 606 1
= 2784 2014
imp 2785 89
all 2786
imp 2787 89
= 752 777
imp 2789 89
all 2790
imp 2791 89
+ 777 1
= 2793 5
imp 2794 89
all 2795
imp 2796 89
= 752 5
imp 2798 89
all 2799
imp 2800 89
imp 2797 2801
imp 2792 2802
= 649 17
imp 2804 89
all 2805
imp 2806 89
= 649 5
imp 2808 89
all 2809
imp 2810 89
imp 123 2811
imp 2807 2812
all 2813
spec 140 6 1891
spec 2814 599 2815
spec 2803 876 2816
mp 1702 2817 1891
spec 117 599 1891
mp 2788 2818 2819
mp 2191 2783 2820
mp 834 2821 1891
intro 2822
intro 2823
gen 2824
gen 2825
mp 2716 1891 2826
mp 2576 2827 1891
intro 2828
mp 2718 2723 2829
intro 2830
mp 2721 2722 2831
intro 2832
mp 2681 2682 2833
intro 2834
mp 2554 1891 2835
* 2195 17
s 2837
= 1629 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 1627
= 127 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
= 649 2838
imp 2852 89
all 2853
imp 2854 89
+ 2843 142
= 127 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
+ 650 1
s 876
* 2865 127
s 2866
= 2864 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 282
= 142 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
= 7 2867
imp 2881 89
all 2882
imp 2883 89
+ 2872 5
= 142 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
= 142 1
imp 2892 2893
imp 2880 2894
s 2014
* 2896 142
s 2897
= 184 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 17
= 282 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
= 7 2898
imp 2912 89
all 2913
imp 2914 89
+ 2903 5
= 282 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2915 2921
imp 2922 89
imp 2923 119
imp 2911 2924
all 2925
= 184 471
imp 2927 89
all 2928
imp 2929 89
+ 2732 17
= 599 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2740 119
imp 2938 2939
all 2940
all 2941
= 606 549
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 547 2947
imp 2948 89
= 606 704
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 703 2954
imp 2955 89
imp 2956 119
imp 2949 2957
all 2958
all 2959
all 2960
spec 717 17 1891
spec 2961 5 2962
spec 2942 648 2963
spec 2926 127 2964
spec 2895 2223 2965
mp 2863 2966 1891
= 2864 650
imp 2968 89
all 2969
imp 2970 89
+ 876 1
= 2972 876
imp 2973 89
all 2974
imp 2975 89
* 876 127
s 2977
= 7 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 5
= 142 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
= 847 2867
imp 2992 89
all 2993
imp 2994 89
+ 2872 845
= 142 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 2991 3003
imp 2976 3004
imp 2191 2713
all 3006
spec 3007 142 1891
spec 3005 1 3008
spec 107 648 1891
mp 2971 3009 3010
mp 2576 3011 1891
mp 2851 2967 3012
mp 2555 2836 3013
intro 3014
mp 2558 2635 3015
intro 3016
mp 2634 1891 3017
intro 3018
gen 3019
mp 2578 2592 3020
intro 3021
dne 3022
intro 3023
mp 1686 1891 1891
intro 3025
intro 3026
mp 1688 1891 3027
intro 3028
dne 3029
mp 1686 3024 3030
intro 3031
mp 883 1891 1891
intro 3033
intro 3034
mp 1688 1891 3035
intro 3036
dne 3037
mp 883 3032 3038
intro 3039
mp 1689 1891 1891
intro 3041
intro 3042
mp 1691 1891 3043
intro 3044
dne 3045
mp 1689 3040 3046
intro 3047
mp 262 1891 1891
intro 3049
intro 3050
mp 1691 1891 3051
intro 3052
dne 3053
mp 262 3048 3054
intro 3055
mp 1692 3056 1891
mp 2561 1891 3057
intro 3058
gen 3059
mp 1694 1891 3060
intro 3061
dne 3062
mp 2540 1891 3063
intro 3064
gen 3065
mp 1697 1891 3066
intro 3067
dne 3068
intro 3069
gen 3070
gen 3071
gen 3072
mp 1760 2519 3073
intro 3074
spec 940 1 1891
spec 939 51 3076
mp 1477 3077 1891
spec 97 1 1891
mp 97 3078 3079
intro 3080
gen 3081
mp 1674 3075 3082
intro 3083
= 5 51
= 17 51
= 649 2684
imp 3087 89
all 3088
imp 3089 89
+ 2689 142
= 127 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3090 3096
imp 3097 89
= 7 2684
imp 3099 89
all 3100
imp 3101 89
+ 2689 5
= 127 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
= 127 1
imp 3110 3111
imp 3098 3112
* 51 127
s 3114
= 184 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 17
= 142 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
= 7 3115
imp 3129 89
all 3130
imp 3131 89
+ 3120 5
= 142 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 119
imp 3128 3141
all 3142
= 599 549
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 547 3148
imp 3149 89
= 599 704
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 703 3155
imp 3156 89
imp 3157 119
imp 3150 3158
all 3159
all 3160
all 3161
spec 717 5 1891
spec 3162 1 3163
spec 715 0 3164
spec 3143 17 3165
spec 3113 51 3166
mp 1657 3167 1891
mp 262 3168 1891
intro 3169
mp 1657 1891 1891
intro 3171
intro 3172
mp 1659 1891 3173
intro 3174
dne 3175
mp 1657 3170 3176
intro 3177
mp 1645 1891 1891
intro 3179
intro 3180
mp 1659 1891 3181
intro 3182
dne 3183
mp 1645 3178 3184
intro 3185
mp 1660 1891 1891
intro 3187
intro 3188
mp 1662 1891 3189
intro 3190
dne 3191
mp 1660 3186 3192
intro 3193
mp 1662 1891 3051
intro 3195
dne 3196
mp 262 3194 3197
intro 3198
mp 1663 3199 1891
mp 3086 1891 3200
intro 3201
gen 3202
mp 1665 1891 3203
intro 3204
dne 3205
mp 3085 1891 3206
intro 3207
gen 3208
mp 1668 1891 3209
intro 3210
dne 3211
intro 3212
gen 3213
gen 3214
mp 1672 3084 3215
intro 3216
mp 503 2334 1891
mp 371 3218 1891
intro 3219
intro 3220
gen 3221
intro 3222
gen 3223
gen 3224
mp 1626 3217 3225
intro 3226
spec 939 69 3076
imp 1570 371
imp 503 3229
all 3230
imp 3231 89
imp 1353 3232
imp 3233 89
imp 3234 89
imp 371 3235
imp 3236 89
imp 3237 89
all 3238
spec 1285 1 1891
spec 1280 142 3240
= 70 1192
imp 3242 89
all 3243
imp 3244 89
imp 584 3229
all 3246
imp 3247 89
imp 1353 3248
imp 3249 89
imp 3250 89
imp 503 3251
imp 3252 89
imp 3253 89
all 3254
imp 455 1011
all 3256
imp 3257 89
imp 371 3258
imp 3259 89
imp 3260 89
imp 584 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
spec 1285 5 1891
spec 3266 142 3267
= 341 1592
imp 3269 89
all 3270
imp 3271 89
= 70 606
imp 3273 89
all 3274
imp 3275 89
imp 2049 503
imp 584 3277
all 3278
imp 3279 89
imp 3276 3280
imp 3281 89
imp 3282 89
imp 1419 3283
imp 3284 89
imp 2444 584
imp 455 3286
all 3287
imp 3288 89
imp 2440 3289
imp 3290 89
imp 3291 89
imp 1349 3292
imp 3293 89
imp 2049 371
imp 455 3295
all 3296
imp 3297 89
imp 1570 3298
imp 3299 89
imp 3300 89
imp 584 3301
imp 3302 89
imp 3303 1416
imp 3294 3304
= 70 810
imp 3306 89
all 3307
imp 3308 89
= 59 1802
imp 3310 89
all 3311
imp 3312 89
imp 3313 503
imp 1353 3314
all 3315
imp 3316 89
imp 3309 3317
imp 3318 89
imp 3319 89
imp 1529 3320
imp 3321 89
imp 2444 371
imp 1353 3323
all 3324
imp 3325 89
imp 2049 3326
imp 3327 89
imp 3328 89
imp 455 3329
imp 3330 89
imp 3331 581
imp 3322 3332
all 3333
* 606 599
= 341 3335
imp 3336 89
all 3337
imp 3338 89
all 3334
imp 3340 3339
imp 3339 3340
imp 3342 89
imp 3341 3343
imp 2049 2042
all 3345
imp 2444 1467
all 3347
= 70 1802
imp 3349 89
all 3350
imp 3351 89
= 59 1926
imp 3353 89
all 3354
imp 3355 89
imp 3356 503
imp 1570 3357
all 3358
imp 3359 89
imp 3352 3360
imp 3361 89
imp 3362 89
imp 1583 3363
imp 3364 89
imp 1570 1020
all 3366
imp 3367 89
imp 503 3368
imp 3369 89
imp 3370 89
imp 1353 3371
imp 3372 89
imp 3373 452
imp 3365 3374
all 3375
all 3376
* 777 5
= 1098 3378
imp 3379 89
all 3380
imp 3381 89
imp 3377 3382
imp 3382 3377
imp 3384 89
imp 3383 3385
imp 3386 89
imp 3348 3387
imp 2049 1530
all 3389
imp 3390 89
imp 1415 3391
imp 3392 89
imp 3393 89
imp 3276 3394
imp 3395 89
imp 2049 1020
all 3397
imp 3398 89
imp 503 3399
imp 3400 89
imp 3401 89
imp 1570 3402
imp 3403 89
imp 3404 1350
imp 3396 3405
all 3406
all 3407
= 1065 69
imp 3409 89
all 3410
imp 3411 89
imp 3408 3412
imp 3412 3408
imp 3414 89
imp 3413 3415
imp 3416 89
imp 1469 3417
all 3418
spec 1558 17 1891
spec 3419 599 3420
spec 3388 282 3421
mp 3346 3422 1891
mp 3342 1891 1891
intro 3424
intro 3425
mp 3344 3423 3426
intro 3427
dne 3428
* 777 606
= 59 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 584
imp 2444 3435
all 3436
imp 3437 89
imp 3339 3438
imp 3439 89
imp 3440 89
imp 2440 3441
mp 3440 1891 1891
intro 3443
intro 3444
mp 3442 1891 3445
intro 3446
dne 3447
mp 3339 1891 1891
intro 3449
intro 3450
mp 3439 3448 3451
intro 3452
dne 3453
mp 3339 3429 3454
spec 3334 5 3455
spec 3305 1 3456
mp 3285 3457 1891
mp 3253 3458 1891
* 1368 1
= 3460 1592
imp 3461 89
all 3462
imp 3463 89
= 82 1368
imp 3465 89
all 3466
imp 3467 89
= 1292 884
imp 3469 89
all 3470
imp 3471 89
* 884 1
= 3473 5
imp 3474 89
all 3475
imp 3476 89
imp 3477 1501
imp 3472 3478
* 1192 1
= 3480 17
imp 3481 89
all 3482
imp 3483 89
= 3480 5
imp 3485 89
all 3486
imp 3487 89
imp 927 3488
imp 3484 3489
all 3490
* 5 127
spec 1290 59 1891
spec 3491 3492 3493
spec 3479 1192 3494
* 161 1
= 3496 1096
imp 3497 89
all 3498
imp 3499 89
imp 927 3500
all 3501
spec 1299 5 1891
spec 3502 1 3503
spec 1297 127 3504
imp 1570 455
imp 2444 3506
= 1098 599
imp 3508 89
all 3509
imp 3510 89
all 3507
imp 3512 89
imp 3511 3513
= 1098 777
imp 3515 89
all 3516
imp 3517 89
imp 3514 89
imp 3519 89
imp 3518 3520
mp 3519 1891 1891
intro 3522
intro 3523
mp 3521 1891 3524
intro 3525
dne 3526
mp 3512 1891 1891
intro 3528
intro 3529
mp 3514 3527 3530
intro 3531
dne 3532
spec 3507 1 3533
imp 1415 1448
spec 1290 1 1891
spec 1289 17 3536
spec 3535 606 3537
mp 503 1891 1891
intro 3539
intro 3540
mp 3252 1891 3541
intro 3542
dne 3543
mp 503 3538 3544
mp 2440 1891 1891
intro 3546
intro 3547
mp 3442 1891 3548
intro 3549
dne 3550
mp 2440 3545 3551
mp 2049 3534 3552
mp 3250 1891 1891
intro 3554
intro 3555
mp 3252 1891 3556
intro 3557
dne 3558
mp 1353 1891 1891
intro 3560
intro 3561
mp 3249 3559 3562
intro 3563
dne 3564
mp 1353 3553 3565
mp 584 3505 3566
mp 3468 3495 3567
spec 2483 5 2484
* 282 127
* 3570 1
= 3571 5
imp 3572 89
all 3573
imp 3574 89
= 1 1592
= 1065 2223
spec 66 142 1891
spec 3577 127 3578
refl 1192
law 3580
subst 3576 1192 2341 3579 3581
= 3571 1063
imp 3583 89
all 3584
imp 3585 89
imp 1040 3586
* 599 17
* 3588 1
* 599 5
= 3589 3590
imp 3591 89
all 3592
imp 3593 89
imp 927 3594
all 3595
spec 1299 127 1891
spec 3596 5 3597
spec 3587 142 3598
= 70 777
imp 3600 89
all 3601
imp 3602 89
imp 2049 1353
imp 2444 3604
= 1065 606
imp 3606 89
all 3607
imp 3608 89
all 3605
imp 3610 89
imp 3609 3611
= 1065 777
imp 3613 89
all 3614
imp 3615 89
imp 3612 89
imp 3617 89
imp 3616 3618
mp 3617 1891 1891
intro 3620
intro 3621
mp 3619 1891 3622
intro 3623
dne 3624
mp 3610 1891 1891
intro 3626
intro 3627
mp 3612 3625 3628
intro 3629
dne 3630
spec 3605 5 3631
imp 1443 1040
imp 1349 3633
= 1098 17
imp 3635 89
all 3636
imp 3637 89
imp 927 1443
imp 3638 3639
all 3640
spec 1290 5 1891
spec 3641 17 3642
spec 3634 606 3643
mp 1419 1891 1891
intro 3645
intro 3646
mp 3284 1891 3647
intro 3648
dne 3649
mp 1419 3644 3650
mp 2440 3651 3551
mp 3603 3632 3652
mp 3282 1891 1891
intro 3654
intro 3655
mp 3284 1891 3656
intro 3657
dne 3658
mp 3276 1891 1891
intro 3660
intro 3661
mp 3281 3659 3662
intro 3663
dne 3664
mp 3276 3653 3665
mp 1529 3599 3666
subst 3575 2341 1192 3582 3667
subst 1601 163 3492 3569 3668
mp 3464 3568 3669
subst 1601 59 17 3459 3670
mp 3272 1891 3671
intro 3672
gen 3673
mp 3255 3268 3674
intro 3675
dne 3676
mp 3245 1891 3677
intro 3678
gen 3679
mp 3239 3241 3680
intro 3681
dne 3682
mp 2340 3228 3683
= 1292 1592
imp 3685 89
all 3686
imp 3687 89
= 1292 599
imp 3689 89
all 3690
imp 3691 89
mp 1607 1891 1891
intro 3693
intro 3694
mp 1609 1891 3695
intro 3696
dne 3697
mp 1604 1891 1891
intro 3699
intro 3700
mp 1606 3698 3701
intro 3702
dne 3703
spec 1603 69 3704
imp 1040 3488
imp 1443 3706
= 70 436
imp 3708 89
all 3709
imp 3710 89
all 3707
imp 3712 89
imp 3711 3713
= 341 436
imp 3715 89
all 3716
imp 3717 89
imp 3714 89
imp 3719 89
imp 3718 3720
all 2333
imp 455 1467
all 3723
= 1098 1096
imp 3725 89
all 3726
imp 3727 89
= 59 1096
imp 3729 89
all 3730
imp 3731 89
* 282 17
* 3733 1
= 3734 5
imp 3735 89
all 3736
imp 3737 89
imp 927 3738
imp 1447 3739
all 3740
imp 3741 89
imp 3732 3742
imp 3743 89
imp 3744 89
imp 3728 3745
imp 3746 89
imp 3724 3747
spec 1512 17 1891
spec 3748 5 3749
imp 455 1786
all 3751
imp 1964 3752
imp 1040 3753
imp 3511 3754
imp 2056 1962
imp 927 3756
imp 3609 3757
all 3758
* 599 1
= 3760 127
imp 3761 89
all 3762
imp 3763 89
imp 1570 1516
all 3765
imp 1515 3766
imp 927 3767
imp 3764 3768
all 3769
all 3770
spec 1524 17 1891
spec 3771 142 3772
spec 3759 5 3773
spec 3755 127 3774
mp 1576 1891 1891
intro 3776
intro 3777
mp 1578 1891 3778
intro 3779
dne 3780
mp 1345 1891 1891
intro 3782
intro 3783
mp 1575 3781 3784
intro 3785
dne 3786
mp 1345 3775 3787
mp 1588 1891 1891
intro 3789
intro 3790
mp 1590 1891 3791
intro 3792
dne 3793
mp 1415 1891 1891
intro 3795
intro 3796
mp 1587 3794 3797
intro 3798
dne 3799
mp 1415 3788 3800
mp 1562 3801 1891
mp 3722 3750 3802
mp 3719 1891 1891
intro 3804
intro 3805
mp 3721 3803 3806
intro 3807
dne 3808
mp 3712 1891 1891
intro 3810
intro 3811
mp 3714 3809 3812
intro 3813
dne 3814
spec 3707 282 3815
mp 1566 1891 1891
intro 3817
intro 3818
mp 1578 1891 3819
intro 3820
dne 3821
mp 1566 3816 3822
mp 1583 1891 1891
intro 3824
intro 3825
mp 1590 1891 3826
intro 3827
dne 3828
mp 1583 3823 3829
mp 3692 3705 3830
* 2341 1
= 3832 1592
imp 3833 89
all 3834
imp 3835 89
= 1292 2341
imp 3837 89
all 3838
imp 3839 89
= 3480 2376
imp 3841 89
all 3842
imp 3843 89
* 2376 1
= 3845 5
imp 3846 89
all 3847
imp 3848 89
imp 3849 3488
imp 3844 3850
* 1592 1
= 3852 17
imp 3853 89
all 3854
imp 3855 89
= 3852 5
imp 3857 89
all 3858
imp 3859 89
imp 927 3860
imp 3856 3861
all 3862
spec 1290 69 1891
spec 3863 1373 3864
spec 3851 1192 3865
= 3480 1096
imp 3867 89
all 3868
imp 3869 89
imp 1040 3870
= 3734 1063
imp 3872 89
all 3873
imp 3874 89
imp 927 3875
all 3876
spec 1299 17 1891
spec 3877 5 3878
spec 3871 127 3879
mp 1415 3880 3800
mp 3840 3866 3881
= 3852 1063
imp 3883 89
all 3884
imp 3885 89
imp 1443 3886
spec 3596 17 3597
spec 3887 142 3888
mp 1345 3889 3787
subst 3860 2341 1192 3582 3890
subst 1601 436 1373 2485 3891
mp 3836 3882 3892
mp 3688 3831 3893
mp 1501 3684 3894
intro 3895
intro 3896
intro 3897
intro 3898
gen 3899
gen 3900
gen 3901
gen 3902
gen 3903
gen 3904
mp 1621 3227 3905
intro 3906
imp 1271 89
all 3908
imp 1353 1011
all 3910
imp 3911 89
imp 371 3912
imp 3913 89
imp 3914 89
imp 455 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
spec 1285 17 1891
spec 3920 5 3921
= 1098 436
imp 3923 89
all 3924
imp 3925 89
imp 1546 89
all 3927
imp 1570 1011
all 3929
imp 3930 89
imp 371 3931
imp 3932 89
imp 3933 89
imp 1353 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
spec 1285 127 1891
spec 3939 5 3940
= 1065 1192
imp 3942 89
all 3943
imp 3944 89
imp 1570 1133
all 3946
imp 3947 89
imp 584 3948
imp 3949 89
imp 3950 89
imp 1353 3951
imp 3952 89
imp 3953 1526
imp 1579 3954
imp 1570 503
imp 2049 3956
all 3957
imp 3958 89
imp 1583 3959
imp 3960 89
imp 3961 89
imp 3276 3962
imp 3963 89
imp 1353 371
imp 2049 3965
all 3966
imp 3967 89
imp 455 3968
imp 3969 89
imp 3970 89
imp 1570 3971
imp 3972 89
imp 3973 1350
imp 3964 3974
all 3975
spec 3976 5 1891
spec 3955 1 3977
mp 1538 3978 1891
mp 1546 3979 1891
* 1373 1
= 3981 1192
imp 3982 89
all 3983
imp 3984 89
= 82 1373
imp 3986 89
all 3987
imp 3988 89
= 3832 5
imp 3990 89
all 3991
imp 3992 89
imp 3993 1501
imp 3840 3994
spec 3491 2488 3493
spec 3995 436 3996
spec 1297 17 3504
mp 1543 1891 1891
intro 3999
intro 4000
mp 1545 1891 4001
intro 4002
dne 4003
mp 1542 4004 3541
intro 4005
dne 4006
mp 503 3998 4007
mp 3989 3997 4008
mp 1535 1891 1891
intro 4010
intro 4011
mp 1537 1891 4012
intro 4013
dne 4014
mp 1534 4015 3797
intro 4016
dne 4017
spec 3834 1 1891
* 2341 5
= 4020 1
* 70 127
* 163 142
= 4023 2181
refl 4022
law 4025
subst 4024 70 142 1891 4026
* 1 1373
= 1 4023
= 4023 1
* 1 17
* 4031 127
* 3492 1
* 5 341
= 4033 4034
spec 86 1 1891
spec 85 17 4036
spec 4035 127 4037
spec 2490 1 2491
subst 4024 70 4031 4039 4026
subst 4030 4032 4028 4038 4040
subst 4029 4022 4028 4041 4026
* 17 1749
* 5 142
* 127 4044
= 4045 1
* 163 1
* 127 59
= 4047 4048
* 1096 1
* 142 59
= 4050 4051
all 4052
spec 86 17 1891
spec 4053 1 4054
spec 4049 127 4055
subst 4029 4022 4043 4056 4026
subst 4046 4022 4032 4040 4057
subst 4046 4032 4028 4038 4058
* 17 341
* 127 1096
= 4061 341
spec 2483 1 2484
refl 4060
law 4064
subst 4062 341 1749 4063 4065
* 127 1098
= 3832 4067
spec 4053 127 4054
spec 4068 1 4069
subst 4021 4060 4043 4066 4070
subst 4021 4043 4028 4059 4071
subst 4021 4028 4022 4042 4072
subst 4021 4022 1192 4027 4073
mp 3982 4019 4074
intro 4075
mp 3836 1891 4076
intro 4077
gen 4078
mp 1414 4018 4079
intro 4080
dne 4081
mp 3985 4009 4082
subst 1596 59 142 3980 4083
mp 3945 1891 4084
intro 4085
gen 4086
mp 3928 3941 4087
intro 4088
dne 4089
mp 3926 1891 4090
intro 4091
gen 4092
mp 3909 3922 4093
intro 4094
dne 4095
intro 4096
mp 1551 1891 4097
= 82 282
imp 4099 89
all 4100
imp 4101 89
= 69 1
imp 2340 4103
imp 1501 4104
spec 940 59 1891
spec 4105 142 4106
= 341 163
imp 4108 89
all 4109
imp 4110 89
= 59 163
imp 4112 89
all 4113
imp 4114 89
= 3496 5
imp 4116 89
all 4117
imp 4118 89
imp 927 4119
imp 1443 4120
all 4121
imp 4122 89
imp 4115 4123
imp 4124 89
imp 4125 89
imp 4111 4126
imp 4127 89
imp 1515 4128
spec 1512 5 1891
spec 4129 1 4130
imp 2469 3722
imp 927 4132
imp 1345 4133
imp 1964 1518
imp 927 4135
imp 3511 4136
all 4137
= 1065 127
imp 4139 89
all 4140
imp 4141 89
imp 1515 1962
imp 927 4143
imp 4142 4144
all 4145
all 4146
spec 1524 5 1891
spec 4147 127 4148
spec 4138 1 4149
spec 4134 17 4150
mp 1415 4151 4018
mp 503 4152 4007
mp 3752 4153 1891
mp 1469 4131 4154
mp 1507 1891 1891
intro 4156
intro 4157
mp 1509 4155 4158
intro 4159
dne 4160
mp 1504 1891 1891
intro 4162
intro 4163
mp 1506 4161 4164
intro 4165
dne 4166
spec 1503 142 4167
mp 1529 1891 1891
intro 4169
intro 4170
mp 1537 1891 4171
intro 4172
dne 4173
mp 1529 4168 4174
mp 455 1891 1891
intro 4176
intro 4177
mp 1545 1891 4178
intro 4179
dne 4180
mp 455 4175 4181
mp 4102 4107 4182
= 1065 1373
imp 4184 89
all 4185
imp 4186 89
= 1065 1363
imp 4188 89
all 4189
imp 4190 89
* 127 599
= 59 4192
imp 4193 89
all 4194
imp 4195 89
imp 2345 2340
imp 4196 4197
imp 1591 4198
imp 1570 584
imp 2444 4200
all 4201
imp 4202 89
imp 1566 4203
imp 4204 89
imp 4205 89
imp 2440 4206
imp 4207 89
imp 2406 1377
imp 2457 4209
imp 4208 4210
all 4211
all 4212
= 341 810
imp 4214 89
all 4215
imp 4216 89
imp 3313 1354
all 4218
imp 4219 89
imp 1349 4220
imp 4221 89
imp 4222 89
imp 4217 4223
imp 4224 89
* 17 810
= 59 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 1378
imp 4225 4231
all 4232
all 4233
all 4234
spec 1384 142 1891
spec 4235 17 4236
spec 4213 1 4237
spec 2435 5 4238
spec 4199 142 4239
mp 1546 4240 1891
= 1096 4044
spec 4189 5 1891
spec 3577 5 3578
mp 4242 4243 4244
intro 4245
mp 4191 4241 4246
= 3760 5
imp 4248 89
all 4249
imp 4250 89
= 1065 2341
imp 4252 89
all 4253
imp 4254 89
= 1065 884
imp 4256 89
all 4257
imp 4258 89
* 142 599
= 59 4260
imp 4261 89
all 4262
imp 4263 89
imp 2380 1764
imp 4264 4265
imp 1579 4266
= 1098 606
imp 4268 89
all 4269
imp 4270 89
imp 2049 3506
all 4272
imp 4273 89
imp 3511 4274
imp 4275 89
imp 4276 89
imp 4271 4277
imp 4278 89
imp 2406 1372
imp 2431 4280
imp 4279 4281
all 4282
imp 2049 584
imp 2444 4284
all 4285
imp 4286 89
imp 2418 4287
imp 4288 89
imp 4289 89
imp 2440 4290
imp 4291 89
imp 2431 1377
imp 2457 4293
imp 4292 4294
all 4295
all 4296
spec 4235 127 4236
spec 4297 5 4298
spec 4283 17 4299
spec 4267 142 4300
mp 1538 4301 1891
= 161 1368
spec 4257 17 1891
spec 3577 17 3578
mp 4303 4304 4305
intro 4306
mp 4259 4302 4307
subst 4251 436 1373 2485 1891
mp 4255 4308 4309
subst 4251 69 2488 2492 4310
mp 4187 4247 4311
mp 3412 4183 4312
intro 4313
intro 4314
gen 4315
gen 4316
intro 4317
mp 1552 4098 4318
intro 4319
intro 4320
gen 4321
gen 4322
gen 4323
mp 1559 3907 4324
intro 4325
spec 1517 1 1891
= 1065 142
imp 4328 89
all 4329
imp 4330 89
imp 4251 927
imp 1583 4332
spec 1289 142 3536
spec 4333 127 4334
mp 455 4335 1891
mp 4331 4336 1891
mp 584 4327 4337
spec 3535 5 3537
mp 503 4339 1891
mp 345 4340 1891
mp 371 4338 4341
intro 4342
intro 4343
gen 4344
intro 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 1525 4326 4352
intro 4353
= 51 0
imp 4355 99
= 319 51
imp 4357 89
all 4358
imp 4359 89
= 7 51
imp 4361 89
all 4362
imp 4363 89
* 51 69
+ 4365 1
= 4366 69
imp 4367 89
imp 4364 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4360 4373
imp 4374 89
imp 4356 4375
imp 4376 89
imp 584 2350
all 4378
imp 4379 89
imp 1473 4380
imp 4381 89
imp 4382 89
imp 2366 4383
imp 4384 89
imp 4355 206
+ 248 1
= 4387 436
imp 4388 89
imp 4364 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4360 4394
imp 4395 89
imp 4386 4396
imp 4397 89
imp 1040 927
imp 1443 4399
all 4400
imp 4401 89
imp 927 4402
imp 4403 89
imp 4404 89
imp 1040 4405
imp 4406 89
imp 4398 4407
imp 4385 4408
imp 1353 1420
all 4410
imp 4411 89
imp 1419 4412
imp 4413 89
imp 4414 89
imp 1529 4415
imp 4416 89
= 957 3570
imp 4418 89
imp 510 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 328 4424
imp 4425 89
imp 1178 4426
imp 4427 89
imp 4251 1448
all 4429
imp 4430 89
imp 1040 4431
imp 4432 89
imp 4433 89
imp 1447 4434
imp 4435 89
imp 4428 4436
imp 4417 4437
all 4438
all 4439
spec 1461 5 1891
spec 4440 1 4441
spec 1459 51 4442
spec 4409 59 4443
imp 584 1478
all 4445
imp 4446 89
imp 97 4447
imp 4448 89
imp 4449 89
imp 2366 4450
imp 4451 89
imp 1515 4452
spec 1488 5 1891
spec 4453 1 4454
mp 1469 4455 1891
mp 1486 4444 4456
* 51 59
+ 4458 0
= 4459 59
imp 4460 89
imp 4360 4461
imp 4462 89
= 69 0
imp 4355 4464
* 51 436
+ 4466 1
= 4467 436
imp 4468 89
imp 4364 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4360 4474
imp 4475 89
imp 4465 4476
imp 4477 89
imp 4370 4478
imp 4355 991
+ 2683 1
= 4481 1192
imp 4482 89
imp 4364 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4360 4488
imp 4489 89
imp 4480 4490
imp 4491 89
imp 4391 4492
all 4493
= 1161 1592
imp 4495 89
imp 1160 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 580 4501
imp 4502 89
imp 1156 4503
imp 4504 89
imp 1432 4505
all 4506
all 4507
spec 1176 59 1891
spec 4508 51 4509
spec 4494 59 4510
spec 4479 0 4511
spec 323 0 1891
mp 4360 1891 4513
+ 4365 0
= 4515 1
= 70 4031
spec 66 5 1891
spec 4517 1 4518
refl 59
law 4520
subst 1611 59 64 4519 4521
+ 64 0
add0 64
law 4524
+ 1 0
= 4515 4526
= 4365 1
* 51 64
spec 56 64 1891
= 4365 55
refl 4458
law 4532
subst 4531 59 64 4519 4533
subst 4528 4529 64 4530 4534
refl 4459
law 4536
subst 4527 4458 64 4535 4537
subst 4516 4523 64 4525 4538
subst 4516 64 59 4522 4539
mp 4460 4514 4540
intro 4541
mp 4463 4512 4542
mp 4377 4457 4543
intro 4544
gen 4545
gen 4546
mp 1513 4354 4547
intro 4548
spec 97 5 1891
mp 1473 1891 4550
mp 97 1891 3079
spec 1464 1 1891
spec 1463 51 4553
mp 1466 4554 3219
intro 4555
intro 4556
gen 4557
mp 1480 4552 4558
intro 4559
mp 1483 4551 4560
intro 4561
intro 4562
gen 4563
gen 4564
mp 1489 4549 4565
intro 4566
spec 92 5 1891
subst 1040 5 1 1891 4568
intro 4569
gen 4570
gen 4571
mp 1465 4567 4572
intro 4573
imp 991 89
mp 1425 1891 1891
intro 4576
intro 4577
mp 1427 1891 4578
intro 4579
dne 4580
mp 1424 4581 3647
intro 4582
dne 4583
= 1065 17
imp 4585 89
all 4586
imp 4587 89
spec 4586 1 1891
= 127 208
imp 4590 89
all 4591
spec 213 17 1891
mp 1336 4593 1891
= 1063 17
* 1063 208
= 4596 235
* 3588 208
* 127 208
= 4598 4599
= 3588 127
imp 4600 4601
* 606 127
* 4603 208
= 4604 236
= 4603 5
imp 4605 4606
all 4607
spec 244 1063 1891
spec 4608 17 4609
spec 4602 1 4610
= 3589 341
* 3588 142
= 4613 1
* 282 163
* 599 161
= 4616 1
= 1597 1
= 1 1192
imp 1245 971
+ 1192 1
= 4621 1597
imp 4622 89
imp 1201 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 447 4628
imp 4629 89
imp 4620 4630
imp 4631 89
= 1098 1597
imp 4633 89
all 4634
imp 4635 89
= 1065 3335
imp 4637 89
all 4638
imp 4639 89
= 142 0
imp 4641 206
= 319 282
imp 4643 89
all 4644
imp 4645 89
= 7 599
imp 4647 89
all 4648
imp 4649 89
+ 1063 1
= 4651 3335
imp 4652 89
imp 4650 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4646 4658
imp 4659 89
imp 4642 4660
imp 4661 89
imp 4662 4633
imp 4640 4663
= 3760 17
imp 4665 89
all 4666
imp 4667 89
= 282 0
imp 4669 206
= 319 599
imp 4671 89
all 4672
imp 4673 89
= 7 606
imp 4675 89
all 4676
imp 4677 89
+ 3590 1
= 4679 17
imp 4680 89
imp 4678 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4674 4686
imp 4687 89
imp 4670 4688
imp 4689 89
imp 4690 1444
imp 4668 4691
all 4692
spec 1334 127 1891
spec 4693 1592 4694
spec 4664 17 4695
* 606 5
= 1065 4697
imp 4698 89
all 4699
imp 4700 89
imp 3609 4701
= 3760 69
imp 4703 89
all 4704
imp 4705 89
imp 4668 4706
all 4707
spec 352 127 1891
spec 4708 282 4709
spec 4702 142 4710
= 1098 282
imp 4712 89
all 4713
imp 4714 89
imp 1353 455
imp 1570 4716
all 4717
imp 4718 89
imp 4715 4719
imp 4720 89
imp 4721 89
imp 3511 4722
mp 3511 1891 1891
intro 4724
intro 4725
mp 4723 1891 4726
intro 4727
dne 4728
mp 3511 4711 4729
mp 4636 4696 4730
mp 4632 4731 1891
refl 436
law 4733
subst 4619 436 1592 4732 4734
subst 4618 436 1373 2485 4735
= 4616 3760
refl 4615
law 4738
subst 4737 163 142 1891 4739
subst 4617 1592 1373 4736 4740
* 5 884
= 1 4616
* 282 3492
* 599 1368
= 4745 1
* 5 3570
* 599 142
* 17 4748
= 4749 70
= 3760 2260
spec 66 282 1891
spec 4751 127 4752
refl 4747
law 4754
subst 4750 3570 884 4753 4755
* 283 127
* 2402 1
* 17 3760
= 4758 4759
all 4049
spec 86 5 1891
spec 4761 282 4762
spec 4760 127 4763
* 1063 127
= 4613 2181
spec 4751 5 4752
refl 4765
law 4768
subst 4766 1063 283 4767 4769
= 1 4613
* 599 70
= 3589 4772
* 4697 1
* 606 59
= 4774 4775
all 4776
spec 86 282 1891
spec 4777 5 4778
spec 4773 127 4779
subst 4771 4765 4744 4780 4769
subst 4746 4765 4757 4770 4781
subst 4746 4757 4747 4764 4782
subst 4746 4747 4742 4756 4783
subst 4737 163 3492 3569 4739
subst 4617 4744 4742 4784 4785
subst 4743 4615 4742 4786 4739
* 2402 142
= 4788 1
subst 4789 4747 4742 4756 4764
subst 4614 4757 4742 4790 4770
subst 4614 4742 4615 4787 4791
subst 4614 4615 1373 4741 4792
subst 4612 127 208 1891 4793
mp 4597 4611 4794
mp 4595 1891 4795
intro 4796
gen 4797
mp 4592 4594 4798
intro 4799
dne 4800
mp 1440 4589 4801
intro 4802
mp 4588 1891 4803
intro 4804
gen 4805
mp 1418 4584 4806
intro 4807
dne 4808
mp 1443 1891 4809
mp 1427 1891 3797
intro 4811
dne 4812
spec 3636 1 1891
= 1096 17
* 1096 208
= 4816 235
* 3733 208
= 4818 4599
= 3733 127
imp 4819 4820
* 599 127
* 4822 208
= 4823 236
= 4822 5
imp 4824 4825
all 4826
spec 244 1096 1891
spec 4827 17 4828
spec 4821 1 4829
= 3734 341
* 3733 142
= 4832 1
* 161 282
= 4834 1
= 4834 2223
refl 4023
law 4837
subst 4836 163 282 1891 4838
subst 4835 1592 1373 4736 4839
* 5 2341
= 1 4834
* 3492 142
* 17 1098
= 3460 4844
spec 4761 127 4762
spec 4845 142 4846
subst 4836 163 3492 3569 4838
subst 4835 4843 4841 4847 4848
subst 4842 4023 4841 4849 4838
* 4044 127
* 1363 142
= 4852 1
* 5 1192
* 17 1592
= 4855 70
refl 4854
law 4857
subst 4856 1192 2341 3579 4858
* 1363 1
* 17 1065
= 4860 4861
spec 4761 142 4762
spec 4862 127 4863
subst 4853 4854 4841 4859 4864
= 4832 2181
* 1096 127
refl 4867
law 4868
subst 4866 1096 4044 4244 4869
subst 4833 4851 4841 4865 4870
subst 4833 4841 4023 4850 4871
subst 4833 4023 1373 4840 4872
subst 4831 127 208 1891 4873
mp 4817 4830 4874
mp 4815 1891 4875
intro 4876
gen 4877
mp 4592 4594 4878
intro 4879
dne 4880
mp 1037 4814 4881
intro 4882
mp 3638 1891 4883
intro 4884
gen 4885
mp 1414 4813 4886
intro 4887
dne 4888
mp 1040 1891 4889
= 1065 4044
imp 4891 89
all 4892
= 1065 283
imp 4894 89
all 4895
imp 4896 89
= 1065 1627
imp 4898 89
all 4899
imp 4900 89
imp 4723 89
= 1065 599
imp 4903 89
all 4904
imp 4905 89
imp 1570 1353
imp 2049 4907
all 4908
imp 4909 89
imp 4906 4910
imp 4911 89
imp 4912 89
imp 3609 4913
imp 4914 89
imp 2406 1367
imp 2431 4916
imp 4915 4917
= 3760 777
imp 4919 89
all 4920
imp 4921 89
= 3760 606
imp 4923 89
all 4924
imp 4925 89
imp 2049 1570
imp 2444 4927
all 4928
imp 4929 89
imp 4926 4930
imp 4931 89
imp 4932 89
imp 4922 4933
imp 4934 89
imp 2431 2406
imp 2457 4936
imp 4935 4937
all 4938
imp 3313 3286
all 4940
imp 4941 89
imp 2440 4942
imp 4943 89
imp 4944 89
imp 4217 4945
imp 4946 89
imp 2457 1377
imp 4230 4948
imp 4947 4949
all 4950
all 4951
= 341 1802
imp 4953 89
all 4954
imp 4955 89
imp 3356 1354
all 4957
imp 4958 89
imp 1349 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
* 17 1802
= 59 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 1378
imp 4964 4970
all 4971
all 4972
all 4973
spec 1384 282 1891
spec 4974 142 4975
spec 4952 127 4976
spec 4939 1 4977
spec 4918 142 4978
mp 4902 4979 1891
spec 4751 1 4752
= 1 3590
refl 1065
law 4983
subst 4982 1065 5 1891 4984
subst 1208 1065 2223 4981 4985
subst 4251 5 2223 4986 1891
mp 4901 4980 4987
spec 4895 1 1891
spec 3577 1 3578
mp 2483 4989 4990
intro 4991
mp 4897 4988 4992
spec 1121 1 1891
= 282 208
imp 4995 89
all 4996
imp 4641 89
spec 213 142 1891
mp 4998 4999 1891
= 1096 127
= 4816 4599
* 142 208
= 4818 5003
= 3733 142
imp 5004 5005
spec 4827 127 4828
spec 5006 1 5007
= 3734 1098
* 3733 599
= 5010 1
* 1592 5
* 1597 17
= 5013 1
* 3335 5
* 3430 17
= 5016 1
* 606 3590
* 606 17
* 777 5019
= 5020 1
* 606 1363
* 777 4192
= 5023 1
* 5019 282
* 777 127
* 5026 599
= 5027 2260
refl 5025
law 5029
subst 5028 5019 127 1891 5030
* 282 606
* 17 5032
= 1 5027
= 5027 1
* 2427 282
* 127 777
* 5037 599
= 5038 1
* 606 282
* 17 5040
* 777 599
* 127 5042
= 5043 341
* 777 1
* 1 777
= 5045 5046
spec 66 606 1891
spec 5047 282 5048
refl 5041
law 5050
subst 5044 5040 5032 5049 5051
* 5037 1
* 127 5045
= 5053 5054
spec 4053 606 4054
spec 5055 282 5056
subst 5039 5041 5033 5052 5057
spec 5047 17 5048
subst 5028 5019 2427 5059 5030
subst 5035 5036 5033 5058 5060
subst 5034 5025 5033 5061 5030
* 5026 1
* 777 341
= 5063 5064
* 810 5
* 5066 1
* 810 59
= 5067 5068
all 5069
spec 86 606 1891
spec 5070 17 5071
spec 5065 282 5072
subst 5034 5025 5022 5073 5030
subst 5024 5025 5036 5060 5074
subst 5024 5036 5041 5057 5075
subst 5024 5041 5033 5052 5076
subst 5024 5033 5025 5062 5077
subst 5024 5025 884 5031 5078
= 5020 5045
refl 5018
law 5081
subst 5080 3590 1363 1891 5082
subst 5021 5022 884 5079 5083
* 599 606
* 5 5085
= 1 5020
* 606 1627
* 777 2427
= 5089 1
* 5 3335
* 17 3430
= 5092 70
spec 5047 599 5048
refl 5091
law 5095
subst 5093 3335 5085 5094 5096
* 845 599
* 2453 1
* 17 5045
= 5099 5100
spec 4761 606 4762
spec 5101 599 5102
* 4697 599
* 777 17
* 5105 606
* 1 606
= 5106 5107
spec 5047 5 5048
refl 5104
law 5110
subst 5108 4697 845 5109 5111
= 1 5106
* 5105 1
* 777 70
= 5114 5115
spec 5070 5 5071
spec 5116 599 5117
subst 5113 5104 5088 5118 5111
subst 5090 5104 5098 5112 5119
subst 5090 5098 5091 5103 5120
subst 5090 5091 5086 5097 5121
* 606 1
= 5123 5107
spec 66 599 1891
spec 5124 5 5125
subst 5080 3590 1627 5126 5082
subst 5021 5088 5086 5122 5127
subst 5087 5018 5086 5128 5082
* 5085 5
* 606 777
* 5131 17
= 5132 1
* 599 845
* 606 2453
= 5135 1
* 1627 606
* 2427 1
* 17 5123
= 5138 5139
spec 4761 599 4762
spec 5140 606 5141
* 3590 606
* 5019 777
= 5144 5046
refl 5143
law 5146
subst 5145 3590 1627 5126 5147
= 1 5144
* 5019 1
* 606 70
= 5150 5151
* 3378 1
* 777 59
= 5153 5154
all 5155
spec 86 599 1891
spec 5156 5 5157
spec 5152 606 5158
subst 5149 5143 5134 5159 5147
subst 5136 5143 5137 5148 5160
subst 5136 5137 5086 5142 5161
* 599 4697
* 606 5105
= 5164 5123
refl 5163
law 5166
subst 5165 4697 845 5109 5167
* 5131 1
* 606 5045
= 5169 5170
spec 5156 606 5157
spec 5171 5 5172
subst 5133 5163 5134 5168 5173
subst 5133 5134 5086 5162 5174
= 5016 4031
refl 5015
law 5177
subst 5176 3335 5085 5094 5178
subst 5017 5130 5086 5175 5179
subst 5017 5086 5018 5129 5180
subst 5017 5018 884 5084 5181
= 5013 4031
imp 4669 4641
+ 1597 1
= 5185 3430
imp 5186 89
imp 4678 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 4674 5192
imp 5193 89
imp 5184 5194
imp 5195 89
= 3760 3430
imp 5197 89
all 5198
imp 5199 89
* 810 777
= 5123 5201
imp 5202 89
all 5203
imp 5204 89
= 599 0
imp 5206 206
= 319 606
imp 5208 89
all 5209
imp 5210 89
= 7 777
imp 5212 89
all 5213
imp 5214 89
+ 4697 1
= 5216 5201
imp 5217 89
imp 5215 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5211 5223
imp 5224 89
imp 5207 5225
imp 5226 89
imp 5227 5197
imp 5205 5228
= 5045 17
imp 5230 89
all 5231
imp 5232 89
= 606 0
imp 5234 206
= 319 777
imp 5236 89
all 5237
imp 5238 89
= 7 810
imp 5240 89
all 5241
imp 5242 89
+ 3378 1
= 5244 17
imp 5245 89
imp 5243 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5239 5251
imp 5252 89
imp 5235 5253
imp 5254 89
= 5123 5
imp 5255 5256
imp 5233 5257
all 5258
spec 1334 282 1891
spec 5259 3335 5260
spec 5229 142 5261
= 5123 810
imp 5263 89
all 5264
imp 5265 89
= 5123 5066
imp 5267 89
all 5268
imp 5269 89
imp 5266 5270
= 5045 69
imp 5272 89
all 5273
imp 5274 89
imp 5233 5275
all 5276
spec 352 282 1891
spec 5277 606 5278
spec 5271 599 5279
mp 4922 1891 1891
intro 5281
intro 5282
mp 4934 1891 5283
intro 5284
dne 5285
mp 4922 5280 5286
mp 5200 5262 5287
mp 5196 5288 1891
refl 5012
law 5290
subst 5183 1592 3335 5289 5291
subst 5014 5015 884 5182 5292
* 5 2376
= 1 5013
* 2376 5
* 282 599
* 5297 17
= 5298 1
* 142 283
* 282 2402
= 5301 1
* 4044 282
spec 4862 282 4863
* 1096 282
= 5010 2260
refl 5305
law 5307
subst 5306 1096 4044 4244 5308
= 1 5010
* 282 70
= 3734 5311
* 3590 1
* 599 59
= 5313 5314
all 5315
spec 86 142 1891
spec 5316 5 5317
spec 5312 282 5318
subst 5310 5305 5300 5319 5308
subst 5302 5305 5303 5309 5320
subst 5302 5303 5294 5304 5321
* 142 1063
* 282 3588
= 5324 1065
refl 5323
law 5326
subst 5325 1063 283 4767 5327
* 5297 1
* 282 3760
= 5329 5330
spec 5316 282 5317
spec 5331 5 5332
subst 5299 5323 5300 5328 5333
subst 5299 5300 5294 5322 5334
spec 4751 142 4752
subst 5183 1592 2376 5336 5291
subst 5014 5296 5294 5335 5337
subst 5295 5012 5294 5338 5291
subst 5011 5303 5294 5304 5309
subst 5011 5294 5012 5339 5340
subst 5011 5012 884 5293 5341
subst 5009 282 208 1891 5342
mp 5002 5008 5343
mp 5001 1891 5344
intro 5345
gen 5346
mp 4997 5000 5347
intro 5348
dne 5349
mp 342 4994 5350
intro 5351
mp 1123 1891 5352
intro 5353
gen 5354
mp 4893 4993 5355
intro 5356
dne 5357
mp 345 1891 5358
intro 5359
gen 5360
mp 1446 1891 5361
intro 5362
dne 5363
intro 5364
intro 5365
gen 5366
mp 1450 4890 5367
intro 5368
mp 1453 4810 5369
intro 5370
mp 1456 1891 5371
intro 5372
imp 1447 927
imp 4251 5374
all 5375
imp 5376 89
imp 1443 5377
imp 5378 89
imp 5379 89
imp 1447 5380
imp 5381 89
= 1397 1192
imp 5383 89
imp 1395 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 1391 5389
imp 5390 89
imp 1387 5391
imp 5392 89
= 1397 1592
imp 5394 89
imp 1395 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 1391 5400
imp 5401 89
imp 1387 5402
imp 5403 89
imp 5404 206
spec 1410 436 1891
spec 5405 1 5406
imp 206 991
+ 2488 1
= 5409 1592
imp 5410 89
imp 466 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 332 5416
imp 5417 89
imp 5408 5418
imp 5419 89
subst 5420 5 0 1891 1891
mp 5393 5407 5421
subst 2150 1 0 5422 2170
= 341 0
imp 5424 89
all 5425
imp 5426 89
imp 1443 935
imp 1447 5428
all 5429
imp 5430 89
imp 5427 5431
imp 5432 89
= 1098 0
imp 5434 89
all 5435
imp 5436 89
spec 102 127 1891
mp 5437 1891 5438
spec 102 17 1891
mp 5427 1891 5440
imp 4251 1443
imp 3511 5442
imp 927 1447
imp 4588 5444
all 5445
spec 1290 17 1891
spec 5446 142 5447
spec 5443 1 5448
mp 1361 1891 3784
intro 5450
dne 5451
mp 1345 5449 5452
mp 1447 5453 1891
subst 371 17 0 1891 5454
intro 5455
intro 5456
gen 5457
mp 5430 5441 5458
intro 5459
mp 5433 5439 5460
intro 5461
subst 5382 0 1 5423 5462
mp 1456 1891 5463
intro 5464
mp 4575 5373 5465
intro 5466
dne 5467
intro 5468
intro 5469
gen 5470
gen 5471
gen 5472
gen 5473
mp 1462 4574 5474
intro 5475
mp 1387 1891 1891
intro 5477
intro 5478
mp 1407 1891 5479
intro 5480
dne 5481
refl 0
law 5483
mp 1386 5482 5484
intro 5485
gen 5486
gen 5487
mp 1411 5476 5488
intro 5489
= 59 884
imp 5491 89
all 5492
imp 5493 89
* 142 606
= 59 5495
imp 5496 89
all 5497
imp 5498 89
imp 4264 371
imp 5499 5500
all 5501
imp 5502 89
imp 5494 5503
imp 5504 89
imp 5505 89
imp 4196 5506
imp 5507 89
imp 5508 89
all 5509
* 282 777
= 59 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 1011
all 5516
imp 5517 89
imp 371 5518
imp 5519 89
imp 5520 89
imp 5499 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
spec 1285 4044 1891
spec 5526 3492 5527
= 70 2341
imp 5529 89
all 5530
imp 5531 89
= 341 884
imp 5533 89
all 5534
imp 5535 89
= 341 4192
imp 5537 89
all 5538
imp 5539 89
mp 5505 1891 1891
intro 5541
intro 5542
mp 5507 1891 5543
intro 5544
dne 5545
mp 5502 1891 1891
intro 5547
intro 5548
mp 5504 5546 5549
intro 5550
dne 5551
spec 5501 17 5552
= 1363 1363
spec 5538 282 1891
refl 1363
law 5556
mp 5554 5555 5557
intro 5558
mp 5540 5553 5559
= 1368 1368
spec 5534 142 1891
refl 1368
law 5563
mp 5561 5562 5564
intro 5565
mp 5536 5560 5566
= 341 2376
imp 5568 89
all 5569
imp 5570 89
= 70 2376
imp 5572 89
all 5573
imp 5574 89
imp 1040 1443
imp 1123 5576
spec 5446 5 5447
spec 5577 2341 5578
= 341 4260
imp 5580 89
all 5581
imp 5582 89
= 341 5495
imp 5584 89
all 5585
imp 5586 89
= 59 5032
imp 5588 89
all 5589
imp 5590 89
imp 5591 503
imp 5515 5592
= 70 4260
imp 5594 89
all 5595
imp 5596 89
all 5593
imp 5598 89
imp 5597 5599
= 70 5495
imp 5601 89
all 5602
imp 5603 89
imp 5600 89
imp 5605 89
imp 5604 5606
mp 5605 1891 1891
intro 5608
intro 5609
mp 5607 1891 5610
intro 5611
dne 5612
mp 5598 1891 1891
intro 5614
intro 5615
mp 5600 5613 5616
intro 5617
dne 5618
spec 5593 17 5619
mp 5587 5620 1891
mp 5583 5621 1891
mp 345 5579 5622
= 59 5297
imp 5624 89
all 5625
imp 5626 89
spec 3596 1 3597
spec 3876 142 5628
mp 4912 1891 1891
intro 5630
intro 5631
mp 4914 1891 5632
intro 5633
dne 5634
mp 4909 1891 1891
intro 5636
intro 5637
mp 4911 5635 5638
intro 5639
dne 5640
spec 4908 1 5641
= 4050 5495
imp 5643 89
all 5644
imp 5645 89
imp 1245 89
imp 3875 927
imp 4998 5648
imp 4669 89
imp 3594 927
imp 5650 5651
all 5652
spec 1340 127 1891
spec 5653 1 5654
spec 5649 599 5655
mp 5647 5656 1891
= 1 1096
refl 341
law 5659
subst 5658 341 5 1891 5660
mp 5604 1891 1891
intro 5662
intro 5663
mp 5607 1891 5664
intro 5665
dne 5666
subst 5515 5 341 5661 5667
mp 5646 5657 5668
mp 1570 5642 5669
= 4050 4260
imp 5671 89
all 5672
imp 5673 89
spec 5649 282 5655
mp 5647 5675 1891
mp 5597 1891 1891
intro 5677
intro 5678
mp 5600 5613 5679
intro 5680
dne 5681
subst 5591 5 341 5661 5682
mp 5674 5676 5683
mp 1353 5670 5684
mp 455 5629 5685
subst 5627 341 5 1891 5686
mp 5575 5623 5687
mp 5571 1891 5688
intro 5689
gen 5690
mp 1039 5567 5691
intro 5692
dne 5693
mp 5532 1891 5694
intro 5695
gen 5696
mp 5510 5528 5697
intro 5698
dne 5699
mp 1377 1891 5700
intro 5701
= 1 1373
= 1749 0
subst 992 5 0 1891 2279
spec 49 17 1891
subst 5704 0 5 5705 5706
refl 2488
law 5708
subst 5703 2488 0 5707 5709
spec 102 1 1891
subst 927 0 2488 5710 5711
mp 1377 1891 5712
intro 5713
mp 4575 5702 5714
intro 5715
dne 5716
intro 5717
intro 5718
intro 5719
gen 5720
gen 5721
gen 5722
gen 5723
gen 5724
mp 1385 5490 5725
intro 5726
spec 343 1 1891
= 142 208
imp 5729 89
all 5730
spec 213 127 1891
mp 5647 5732 1891
= 163 17
* 163 208
= 5735 235
* 161 208
= 5737 4599
= 161 127
imp 5738 5739
* 3570 208
= 5741 236
= 3570 5
imp 5742 5743
all 5744
spec 244 163 1891
spec 5745 17 5746
spec 5740 1 5747
= 3496 341
* 1192 5
* 1592 17
= 5751 1
subst 5752 161 1368 4305 1891
= 1 5751
* 2376 17
= 5755 1
* 142 1363
= 5757 1
* 142 70
= 3496 5759
* 1063 1
* 282 59
= 5761 5762
all 5763
spec 86 127 1891
spec 5764 5 5765
spec 5760 142 5766
subst 4842 4023 4045 5767 4838
subst 5758 4023 4843 4848 5768
subst 5758 4843 4841 4847 5769
* 142 3733
= 5771 1098
refl 4061
law 5773
subst 5772 1096 4044 4244 5774
* 142 1065
= 3845 5776
spec 5764 142 5765
spec 5777 5 5778
subst 5756 4061 4045 5775 5779
subst 5756 4045 4841 5770 5780
= 5751 4031
refl 5750
law 5783
subst 5782 1192 2341 3579 5784
subst 5752 4020 4841 5781 5785
subst 5754 5750 4841 5786 5784
subst 4835 4841 5750 5787 4849
subst 4835 5750 1368 5753 5788
subst 5749 142 208 1891 5789
mp 5736 5748 5790
mp 5734 1891 5791
intro 5792
gen 5793
mp 5731 5733 5794
intro 5795
dne 5796
mp 924 5728 5797
intro 5798
mp 345 1891 5799
intro 5800
gen 5801
mp 1295 1891 5802
intro 5803
dne 5804
intro 5805
intro 5806
gen 5807
gen 5808
gen 5809
mp 1341 5727 5810
intro 5811
= 161 1
= 161 1098
imp 1245 206
= 1202 127
imp 5816 89
imp 1201 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 447 5822
imp 5823 89
imp 5815 5824
imp 5825 89
imp 1245 991
= 162 127
imp 5828 89
imp 1201 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 447 5834
imp 5835 89
imp 5827 5836
imp 5837 89
imp 4641 971
+ 3570 1
= 5840 142
imp 5841 89
imp 4650 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 4646 5847
imp 5848 89
imp 5839 5849
imp 5850 89
= 4651 142
imp 5852 89
imp 4650 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 4646 5858
imp 5859 89
imp 4642 5860
imp 5861 89
imp 5862 1208
imp 5851 5863
imp 4669 991
+ 3588 1
= 5866 282
imp 5867 89
imp 4678 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 4674 5873
imp 5874 89
imp 5865 5875
imp 5876 89
= 4679 282
imp 5878 89
imp 4678 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 4674 5884
imp 5885 89
imp 4670 5886
imp 5887 89
imp 5888 119
imp 5877 5889
all 5890
= 1161 599
imp 5892 89
imp 1160 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 580 5898
imp 5899 89
imp 1156 5900
imp 5901 89
= 1302 599
imp 5903 89
imp 1160 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 580 5909
imp 5910 89
imp 1301 5911
imp 5912 89
imp 5913 119
imp 5902 5914
all 5915
all 5916
spec 1318 17 1891
spec 5917 127 5918
spec 5891 5 5919
spec 5864 1 5920
mp 5838 5921 1891
+ 341 0
= 5923 17
imp 5924 89
imp 447 5925
imp 5926 89
imp 4641 991
+ 3733 1
= 5929 142
imp 5930 89
imp 4650 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 4646 5936
imp 5937 89
imp 5928 5938
imp 5939 89
imp 5819 5940
imp 5855 5877
all 5942
= 957 282
imp 5944 89
imp 510 5945
imp 5946 89
imp 5947 5902
all 5948
all 5949
spec 1176 17 1891
spec 5950 127 5951
spec 5943 1 5952
spec 5941 0 5953
= 0 127
imp 5955 89
= 2 142
imp 5957 89
all 5958
imp 5959 89
= 0 1
imp 5961 89
imp 5962 332
imp 112 5963
spec 225 0 1891
spec 5964 127 5965
spec 112 127 1891
mp 5960 5966 5967
subst 206 0 127 1891 5484
mp 1245 1891 5969
intro 5970
mp 5956 5968 5971
mp 447 1891 5972
+ 1096 0
= 5974 1
subst 5658 341 1749 4063 5660
+ 1749 0
add0 1749
law 5978
= 5974 4526
refl 5923
law 5981
subst 5980 341 1749 4063 5982
subst 5975 5977 1749 5979 5983
subst 5975 1749 341 5976 5984
subst 5975 341 17 1891 5985
mp 5924 5973 5986
intro 5987
mp 5927 5954 5988
mp 5826 5922 5989
refl 163
law 5991
subst 5814 5 1 5990 5992
subst 5813 341 17 1891 5993
mp 5734 1891 5994
intro 5995
* 0 17
= 5997 1
= 1396 1
= 1396 64
= 1 142
refl 127
law 6002
subst 6001 127 0 1891 6003
refl 48
law 6005
subst 6000 0 127 6004 6006
subst 5999 341 17 1891 6007
= 1 1396
spec 49 1 1891
subst 6009 48 0 6010 6006
spec 49 5 1891
subst 5998 0 48 6011 6012
subst 5998 48 17 6008 6013
= 161 4031
subst 6015 127 0 1891 5992
subst 5813 1396 17 6014 6016
mp 5734 1891 6017
intro 6018
mp 5647 5996 6019
intro 6020
dne 6021
mp 5734 1891 6022
intro 6023
gen 6024
mp 344 1891 6025
intro 6026
dne 6027
intro 6028
intro 6029
gen 6030
gen 6031
gen 6032
mp 1335 5812 6033
intro 6034
mp 1169 1891 1891
intro 6036
intro 6037
mp 1171 1891 6038
intro 6039
dne 6040
= 0 17
imp 6042 89
= 2 127
imp 6044 89
all 6045
imp 6046 89
spec 5964 17 5965
spec 112 17 1891
mp 6047 6048 6049
subst 206 0 17 1891 5484
mp 971 1891 6051
intro 6052
mp 6043 6050 6053
mp 580 6041 6054
= 162 282
imp 6056 89
imp 1201 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 447 6062
imp 6063 89
imp 5827 6064
mp 6063 1891 1891
intro 6066
intro 6067
mp 6065 1891 6068
intro 6069
dne 6070
mp 447 6071 5972
= 127 17
imp 6073 202
+ 1192 5
= 6075 282
imp 6076 89
imp 598 6077
imp 6078 89
= 752 599
imp 6080 89
all 6081
imp 6082 89
+ 1592 17
= 6084 599
imp 6085 89
imp 6083 6086
imp 6087 89
= 5840 599
imp 6089 89
imp 4650 6090
imp 6091 89
= 142 127
imp 6093 1209
imp 6094 89
imp 6092 6095
imp 6088 6096
= 649 606
imp 6098 89
all 6099
imp 6100 89
+ 1597 127
= 6102 606
imp 6103 89
imp 6101 6104
imp 6105 89
= 4679 606
imp 6107 89
imp 4678 6108
imp 6109 89
= 282 5
imp 3111 89
imp 6111 6112
imp 6113 89
imp 6110 6114
imp 6106 6115
all 6116
+ 3335 17
= 6118 777
imp 6119 89
imp 2792 6120
imp 6121 89
= 5216 777
imp 6123 89
imp 5215 6124
imp 6125 89
= 599 5
imp 6127 1209
imp 6128 89
imp 6126 6129
imp 6122 6130
all 6131
all 6132
= 752 810
imp 6134 89
all 6135
imp 6136 89
+ 5026 17
= 6138 810
imp 6139 89
imp 6137 6140
imp 6141 89
= 5244 810
imp 6143 89
imp 5243 6144
imp 6145 89
imp 6146 1211
imp 6142 6147
all 6148
all 6149
all 6150
= 1193 1802
imp 6152 89
imp 1191 6153
imp 6154 89
= 1202 1802
imp 6156 89
imp 1201 6157
imp 6158 89
imp 6159 1211
imp 6155 6160
all 6161
all 6162
all 6163
all 6164
spec 1218 282 1891
spec 6165 142 6166
spec 6151 127 6167
spec 6133 5 6168
spec 6117 17 6169
spec 6097 1 6170
mp 6079 6171 1891
mp 6059 6172 1891
mp 6073 1891 1891
intro 6174
intro 6175
mp 6074 6173 6176
intro 6177
dne 6178
intro 6179
mp 6056 1891 1891
intro 6181
intro 6182
mp 6058 1891 6183
intro 6184
dne 6185
mp 6056 6180 6186
intro 6187
mp 1201 1891 1891
intro 6189
intro 6190
mp 6058 1891 6191
intro 6192
dne 6193
mp 1201 6188 6194
intro 6195
mp 6059 6196 1891
mp 6073 1891 6197
intro 6198
gen 6199
mp 6061 6072 6200
intro 6201
dne 6202
intro 6203
mp 1162 1891 1891
intro 6205
intro 6206
mp 1164 1891 6207
intro 6208
dne 6209
mp 1162 6204 6210
intro 6211
mp 1160 1891 1891
intro 6213
intro 6214
mp 1164 1891 6215
intro 6216
dne 6217
mp 1160 6212 6218
intro 6219
mp 1165 6220 1891
mp 37 1891 6221
intro 6222
gen 6223
mp 1167 6055 6224
intro 6225
dne 6226
mp 119 1891 6227
intro 6228
mp 1301 1891 1891
intro 6230
intro 6231
mp 1312 1891 6232
intro 6233
dne 6234
mp 971 6235 1891
subst 2150 1 0 6236 2170
mp 1156 1891 1891
intro 6238
intro 6239
mp 1171 1891 6240
intro 6241
dne 6242
mp 971 6243 1891
subst 1208 0 1 6237 6244
mp 119 1891 6245
intro 6246
mp 1336 6229 6247
intro 6248
dne 6249
intro 6250
intro 6251
gen 6252
gen 6253
gen 6254
gen 6255
mp 1319 6035 6256
intro 6257
= 3480 161
imp 6259 89
all 6260
imp 6261 89
spec 6260 1 1891
= 5750 1
* 127 70
* 142 163
= 6266 1098
refl 6265
law 6268
subst 6267 70 5 1891 6269
= 1 6266
= 6266 1
* 127 4031
* 142 3492
= 6274 1
* 1 436
= 4854 59
refl 6276
law 6278
subst 6277 436 1373 2485 6279
* 1749 17
* 4044 1
* 5 1098
= 6282 6283
spec 85 127 4036
spec 6284 17 6285
* 341 17
= 4867 1749
refl 6287
law 6289
subst 6288 341 1749 4063 6290
= 1 4867
spec 5764 1 5765
spec 4052 17 6293
subst 6292 6287 6273 6294 6290
subst 6275 6287 6281 6291 6295
subst 6275 6281 6276 6286 6296
subst 6275 6276 4028 6280 6297
subst 6267 70 4031 4039 6269
subst 6272 6273 4028 6298 6299
subst 6271 6265 4028 6300 6269
= 5750 64
refl 1292
law 6303
subst 6302 436 1373 2485 6304
subst 6264 3981 4028 4072 6305
subst 6264 4028 6265 6301 6306
subst 6264 6265 163 6270 6307
mp 1293 6263 6308
intro 6309
mp 6262 1891 6310
intro 6311
gen 6312
mp 926 1891 6313
intro 6314
dne 6315
intro 6316
gen 6317
gen 6318
gen 6319
mp 1300 6258 6320
intro 6321
= 4051 17
spec 4140 59 1891
* 282 69
= 6325 1
* 3733 5
= 6327 1
= 6327 64
refl 4050
law 6330
subst 6329 1096 127 1891 6331
subst 6328 341 17 1891 6332
= 1 6327
spec 5312 1 5318
subst 6334 4050 4051 6335 6331
subst 6326 4050 17 6333 6336
mp 6323 6324 6337
intro 6338
mp 4142 1891 6339
intro 6340
gen 6341
mp 344 1891 6342
intro 6343
dne 6344
mp 3638 1891 6345
intro 6346
gen 6347
mp 344 1891 6348
intro 6349
dne 6350
intro 6351
intro 6352
gen 6353
gen 6354
gen 6355
mp 1291 6322 6356
intro 6357
= 25 17
imp 6359 89
all 6360
imp 6361 89
= 128 127
imp 6363 89
all 6364
imp 6365 89
imp 6366 3266
= 25 142
imp 6368 89
all 6369
imp 6370 89
imp 6371 1280
all 6372
spec 1283 5 1891
spec 6373 5 6374
spec 6367 1 6375
spec 107 5 1891
mp 6362 6376 6377
gen 6378
gen 6379
mp 1286 6358 6380
intro 6381
= 25 386
imp 6383 89
all 6384
imp 6385 89
imp 6386 1280
all 6387
all 6388
imp 1283 6389
all 6390
= 25 0
imp 6392 89
all 6393
imp 6394 89
imp 6395 1280
all 6396
all 6397
ind 1283
imp 503 947
all 6400
imp 6401 89
imp 92 6402
imp 6403 89
imp 6404 89
imp 371 6405
imp 6406 89
spec 1278 1 1891
= 70 17
imp 6409 89
all 6410
imp 6411 89
imp 503 503
imp 371 6413
all 6414
imp 6415 89
imp 6412 6416
imp 6417 89
imp 6418 89
imp 927 6419
imp 6420 89
spec 945 5 1891
mp 6395 6422 1891
subst 992 5 0 6423 2279
spec 955 1 1891
subst 6421 0 5 6424 6425
mp 6407 6408 6426
intro 6427
intro 6428
gen 6429
gen 6430
mp 6398 6399 6431
imp 971 2150
= 974 17
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 510 6438
imp 6439 89
imp 580 6440
imp 6441 89
imp 6433 6442
imp 6443 89
imp 6444 89
all 6445
spec 1009 1 1891
spec 1008 5 6447
imp 3909 89
imp 1149 89
all 6450
= 25 282
imp 6452 89
all 6453
imp 6454 89
imp 6455 1280
= 25 599
imp 6457 89
all 6458
imp 6459 89
imp 6460 1280
all 6461
spec 6462 1 1891
spec 6456 17 6463
= 7 648
imp 6465 89
all 6466
imp 6467 89
spec 355 1 1891
spec 354 127 6469
= 128 648
imp 6471 89
all 6472
imp 6473 89
imp 722 201
imp 1251 6475
= 752 17
imp 6477 89
all 6478
imp 6479 89
imp 123 2801
imp 6480 6481
all 6482
spec 140 208 1891
spec 6483 17 6484
spec 6476 386 6485
mp 6441 1891 1891
intro 6487
intro 6488
mp 6443 1891 6489
intro 6490
dne 6491
mp 580 6492 6054
mp 510 1891 1891
intro 6494
intro 6495
mp 6439 6493 6496
intro 6497
dne 6498
mp 510 6486 6499
mp 6474 6500 1891
mp 6468 6470 6501
mp 451 6464 6502
imp 1353 1133
all 6504
imp 6505 89
imp 584 6506
imp 6507 89
imp 6508 89
imp 455 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
spec 6512 1 1891
= 17 127
imp 4641 6516
+ 1065 127
= 6518 142
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 1191 6523
imp 6524 89
imp 4646 6525
imp 6526 89
imp 6517 6527
imp 6528 89
imp 584 3965
all 6530
imp 6531 89
imp 455 6532
imp 6533 89
imp 6534 89
imp 503 6535
imp 6536 89
imp 6537 6511
imp 6529 6538
= 5 142
imp 4669 6540
+ 3760 17
= 6542 282
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 770 6547
imp 6548 89
imp 4674 6549
imp 6550 89
imp 6541 6551
imp 6552 89
imp 1570 3965
all 6554
imp 6555 89
imp 455 6556
imp 6557 89
imp 6558 89
imp 1353 6559
imp 6560 89
imp 3237 6561
imp 6553 6562
all 6563
imp 5206 1246
+ 5123 17
= 6566 127
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 1702 6571
imp 6572 89
imp 5211 6573
imp 6574 89
imp 6565 6575
imp 6576 89
imp 503 3295
all 6578
imp 6579 89
imp 1570 6580
imp 6581 89
imp 6582 89
imp 371 6583
imp 6584 89
imp 6585 3404
imp 6577 6586
all 6587
all 6588
spec 1276 127 1891
spec 6589 17 6590
spec 6564 5 6591
spec 6539 1 6592
mp 1263 6593 1891
mp 1149 6594 1891
mp 1271 6515 6595
intro 6596
mp 6514 1891 6597
intro 6598
gen 6599
mp 6451 6503 6600
intro 6601
dne 6602
mp 6449 1891 6603
intro 6604
gen 6605
mp 6446 6448 6606
intro 6607
dne 6608
mp 1280 1891 6609
intro 6610
subst 6421 0 5 5705 6425
mp 6407 6408 6612
intro 6613
mp 1280 1891 6614
intro 6615
mp 4575 6611 6616
intro 6617
dne 6618
intro 6619
gen 6620
gen 6621
intro 6622
gen 6623
mp 6391 6432 6624
mp 1284 6382 6625
intro 6626
imp 455 3965
all 6628
imp 6629 89
imp 455 6630
imp 6631 89
imp 6632 89
imp 584 6633
imp 6634 89
imp 6635 6511
imp 503 3965
all 6637
imp 6638 89
imp 455 6639
imp 6640 89
imp 6641 89
imp 371 6642
imp 6643 89
imp 3917 6644
all 6645
spec 1031 17 1891
spec 6646 127 6647
spec 6636 1 6648
+ 142 1065
= 1074 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
+ 142 3590
+ 282 3760
= 6658 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6537 6635
imp 6666 6667
+ 282 4697
+ 127 5123
= 6669 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 455 3229
all 6678
imp 6679 89
imp 1353 6680
imp 6681 89
imp 6682 89
imp 584 6683
imp 6684 89
imp 6685 3237
imp 6677 6686
all 6687
+ 142 3378
+ 127 5045
= 6689 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 584 3295
all 6698
imp 6699 89
imp 1570 6700
imp 6701 89
imp 6702 89
imp 503 6703
imp 6704 89
imp 6705 6585
imp 6697 6706
all 6707
all 6708
spec 1154 127 1891
spec 6709 5 6710
spec 6688 17 6711
spec 6668 1 6712
imp 4641 972
+ 1065 5
= 6715 142
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 1201 6720
imp 6721 89
imp 4646 6722
imp 6723 89
imp 6714 6724
imp 6725 89
+ 17 3590
= 6727 6659
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6726 6734
imp 991 6001
= 994 282
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 466 6741
imp 6742 89
imp 328 6743
imp 6744 89
imp 6736 6745
imp 6746 89
+ 599 341
= 1051 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6747 6755
all 6756
spec 1243 17 1891
spec 6757 127 6758
spec 6735 5 6759
mp 1263 6760 1891
mp 6657 6713 6761
mp 1149 6762 1891
mp 1141 6649 6763
intro 6764
intro 6765
gen 6766
gen 6767
gen 6768
gen 6769
mp 1277 6627 6770
intro 6771
imp 1313 89
all 6773
imp 5947 89
all 6775
imp 6776 89
imp 328 6777
imp 6778 89
imp 1178 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
spec 1186 17 1891
spec 6784 5 6785
+ 282 1098
= 1097 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
spec 6792 1 1891
+ 5 70
* 17 0
+ 127 6797
= 6796 6798
spec 1235 0 1891
= 1051 1
+ 163 17
= 6802 1
* 127 0
+ 142 6804
= 1 6805
= 6805 1
+ 127 0
add0 127
law 6809
= 6805 143
mul0 17
law 6812
refl 6798
law 6814
subst 6811 6797 0 6813 6815
subst 6807 6808 127 6810 6816
subst 6806 6798 127 6817 6815
= 5 127
imp 971 6819
+ 341 17
= 6821 142
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 827 6826
imp 6827 89
imp 580 6828
imp 6829 89
imp 6820 6830
imp 6831 89
imp 6065 89
imp 1245 6001
+ 1098 5
= 6835 282
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 1160 6840
imp 6841 89
imp 447 6842
imp 6843 89
imp 6834 6844
imp 6845 89
imp 6846 1303
imp 6833 6847
= 5929 599
imp 6849 89
imp 4650 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 4646 6855
imp 6856 89
imp 5928 6857
imp 6858 89
= 1 282
imp 4641 6860
= 6715 599
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 1201 6866
imp 6867 89
imp 4646 6868
imp 6869 89
imp 6861 6870
imp 6871 89
imp 6872 1203
imp 6859 6873
all 6874
= 1161 606
imp 6876 89
imp 1160 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 580 6882
imp 6883 89
imp 1156 6884
imp 6885 89
= 1 599
imp 971 6887
= 974 606
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 510 6893
imp 6894 89
imp 580 6895
imp 6896 89
imp 6888 6897
imp 6898 89
= 957 599
imp 6899 6900
imp 6886 6901
all 6902
all 6903
spec 1231 127 1891
spec 6904 17 6905
spec 6875 1 6906
spec 6848 5 6907
mp 1313 6908 1891
mp 6832 6909 1891
subst 6803 127 6798 6818 6910
+ 4031 5
= 1 6802
= 6802 42
refl 994
law 6915
subst 6914 70 4031 4039 6916
subst 6913 994 6912 6917 6916
+ 5 4031
= 25 42
spec 15 5 1891
spec 6920 4031 6921
= 1051 25
refl 6796
law 6924
subst 6923 70 4031 4039 6925
subst 6801 6919 6912 6922 6926
subst 6801 6912 994 6918 6927
subst 6801 994 6798 6911 6928
mp 6799 6800 6929
intro 6930
mp 1237 6795 6931
intro 6932
mp 6794 1891 6933
intro 6934
gen 6935
mp 6774 6786 6936
intro 6937
dne 6938
intro 6939
gen 6940
gen 6941
gen 6942
mp 1244 6772 6943
intro 6944
= 4621 282
imp 6946 89
imp 1201 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 447 6952
imp 6953 89
imp 4620 6954
imp 6955 89
imp 6846 1165
imp 6956 6957
imp 447 6958
imp 6872 1206
imp 6859 6960
imp 4646 6961
all 6962
imp 6900 89
imp 510 6964
imp 6965 89
imp 6899 6966
imp 6886 6967
imp 580 6968
all 6969
all 6970
spec 1225 127 1891
spec 6971 17 6972
spec 6963 5 6973
spec 6959 1 6974
mp 580 6975 6054
mp 1172 6976 1891
mp 985 6977 1891
mp 958 1891 1891
intro 6979
intro 6980
mp 960 6978 6981
intro 6982
dne 6983
mp 958 1891 6984
intro 6985
= 532 1
mp 973 1891 1891
intro 6988
intro 6989
mp 984 1891 6990
intro 6991
dne 6992
mp 971 6993 1891
spec 3 1 1891
= 532 13
= 436 1
= 436 4031
subst 6998 17 0 1891 2494
subst 6997 1396 0 6012 6999
refl 957
law 7001
subst 6996 69 0 7000 7002
subst 6987 2 1 6995 7003
subst 6987 1 127 6994 7004
mp 958 1891 7005
intro 7006
mp 1336 6986 7007
intro 7008
dne 7009
intro 7010
intro 7011
gen 7012
gen 7013
gen 7014
gen 7015
mp 1232 6945 7016
intro 7017
mp 580 6041 1891
= 532 142
imp 7020 89
imp 1251 7021
imp 7022 89
= 1252 282
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 1251 7028
imp 7029 89
imp 1191 7025
imp 7031 89
+ 1592 1
= 7033 599
imp 7034 89
imp 4650 7035
imp 7036 89
imp 1246 89
imp 3111 7038
= 4651 599
imp 7040 89
imp 4650 7041
imp 7042 89
= 142 5
imp 7044 1209
imp 7045 89
imp 7043 7046
imp 6088 7047
spec 6117 1 6169
spec 7048 17 7049
mp 6079 7050 1891
mp 7032 7051 1891
mp 1246 1891 1891
intro 7053
intro 7054
mp 7039 7052 7055
intro 7056
dne 7057
subst 7037 5 17 7058 1891
intro 7059
mp 1191 1891 1891
mp 7024 7061 1891
intro 7062
mp 7032 7060 7063
mp 1197 1891 7064
intro 7065
gen 7066
mp 7026 1891 7067
intro 7068
dne 7069
intro 7070
mp 7027 1891 1891
intro 7072
intro 7073
mp 7029 1891 7074
intro 7075
dne 7076
mp 7027 7071 7077
intro 7078
mp 1251 1891 1891
intro 7080
intro 7081
mp 7029 1891 7082
intro 7083
dne 7084
mp 1251 7079 7085
intro 7086
imp 1245 6540
imp 447 7030
imp 7089 89
imp 7088 7090
mp 7089 1891 1891
intro 7092
intro 7093
mp 7091 1891 7094
intro 7095
dne 7096
mp 447 7097 1891
mp 7030 7087 7098
intro 7099
mp 1162 7100 6210
intro 7101
mp 1160 7102 6218
intro 7103
mp 1165 7104 1891
mp 7023 1891 7105
intro 7106
gen 7107
mp 1167 7019 7108
intro 7109
dne 7110
intro 7111
intro 7112
intro 7113
gen 7114
gen 7115
gen 7116
gen 7117
mp 1226 7018 7118
intro 7119
spec 425 142 1891
= 319 386
imp 7122 89
all 7123
imp 7124 89
= 319 648
imp 7126 89
all 7127
imp 7128 89
imp 2811 332
imp 7129 7130
imp 123 332
imp 328 7132
all 7133
spec 140 51 1891
spec 7134 183 7135
spec 7131 142 7136
imp 112 323
spec 190 0 1891
spec 7138 17 7139
mp 6047 7140 6049
mp 7125 7137 7141
intro 7061
intro 7143
mp 1196 1891 7144
intro 7145
dne 7146
mp 1191 7142 7147
mp 4646 7121 7148
= 142 17
imp 1207 89
imp 7150 7151
imp 7152 89
= 649 6
imp 7154 89
all 7155
imp 7156 89
* 208 142
+ 7158 127
= 7159 599
imp 7160 89
imp 7157 7161
imp 7162 89
* 208 17
+ 7164 5
= 7165 599
imp 7166 89
imp 188 7167
imp 7168 89
= 128 282
imp 7170 89
all 7171
imp 7172 89
+ 282 1
= 7174 127
imp 7175 89
all 7176
imp 7177 89
+ 599 1
= 7179 5
imp 7180 89
all 7181
imp 7182 89
= 8 599
imp 7184 89
all 7185
imp 7186 89
= 282 1
imp 7187 7188
imp 7183 7189
spec 229 142 1891
spec 7190 17 7191
= 752 183
imp 7193 89
all 7194
imp 7195 89
* 6 127
+ 7197 17
= 7198 606
+ 58 142
= 7200 606
imp 7201 451
imp 7199 7202
imp 7196 7203
= 649 386
imp 7205 89
all 7206
imp 7207 89
* 183 5
+ 7209 127
= 7210 777
* 183 1
+ 7212 282
= 7213 777
imp 7214 219
imp 7211 7215
imp 7208 7216
all 7217
= 2864 648
imp 7219 89
all 7220
imp 7221 89
* 386 5
+ 7223 142
= 7224 810
= 674 810
imp 7226 219
imp 7225 7227
imp 7222 7228
all 7229
all 7230
= 656 1802
= 659 1802
imp 7233 219
imp 7232 7234
imp 654 7235
all 7236
all 7237
all 7238
= 656 1926
= 659 1926
imp 7241 219
imp 7240 7242
imp 654 7243
all 7244
all 7245
all 7246
all 7247
spec 668 599 1891
spec 7248 1 7249
spec 7239 5 7250
spec 7231 127 7251
spec 7218 17 7252
spec 7204 142 7253
mp 188 7254 1891
mp 7166 7255 1891
mp 7160 7256 1891
mp 7178 7192 7257
= 2864 183
imp 7259 89
all 7260
imp 7261 89
* 6 282
+ 7263 142
= 7264 606
+ 58 17
= 7266 606
imp 7267 7187
imp 7265 7268
imp 7262 7269
= 2972 386
imp 7271 89
all 7272
imp 7273 89
+ 7209 282
= 7275 777
+ 7212 127
= 7277 777
imp 7278 219
imp 7276 7279
imp 7274 7280
all 7281
+ 2014 1
= 7283 648
imp 7284 89
all 7285
imp 7286 89
+ 7223 599
= 7288 810
imp 7289 7227
imp 7287 7290
all 7291
all 7292
spec 7239 127 7250
spec 7293 5 7294
spec 7282 142 7295
spec 7270 17 7296
mp 7157 7297 1891
mp 7160 7298 1891
mp 7166 7299 1891
mp 7173 7258 7300
mp 7150 1891 7301
+ 7158 5
= 7159 7303
+ 1 142
= 7305 42
imp 7306 7150
+ 1 282
= 7308 13
imp 7309 6111
all 7310
spec 46 127 1891
spec 7311 5 7312
spec 7307 7158 7313
= 7264 1
= 606 1
= 7198 7266
refl 142
law 7318
subst 6860 142 17 7301 7319
refl 7165
law 7321
subst 7317 17 142 7320 7322
= 1 7198
subst 7324 7165 599 1891 7322
subst 7316 7165 7303 7323 7325
subst 7315 599 7303 7326 1891
mp 7304 7314 7327
mp 1207 7302 7328
intro 7329
intro 7330
mp 7166 1891 1891
intro 7332
intro 7333
mp 7168 1891 7334
intro 7335
dne 7336
mp 7166 7331 7337
intro 7338
mp 188 1891 1891
intro 7340
intro 7341
mp 7168 1891 7342
intro 7343
dne 7344
mp 188 7339 7345
intro 7346
+ 1749 17
= 7348 606
imp 7349 89
imp 2801 7350
imp 7351 89
subst 7352 282 208 1891 1891
mp 7169 7347 7353
intro 7354
mp 7160 1891 1891
intro 7356
intro 7357
mp 7162 1891 7358
intro 7359
dne 7360
mp 7160 7355 7361
intro 7362
mp 7157 1891 1891
intro 7364
intro 7365
mp 7162 1891 7366
intro 7367
dne 7368
mp 7157 7363 7369
intro 7370
= 2864 5
imp 7372 89
all 7373
imp 7374 89
+ 2223 142
= 7376 606
imp 7377 89
imp 7375 7378
imp 7379 89
subst 7380 282 208 1891 1891
mp 7163 7371 7381
mp 7153 1891 7382
intro 7383
gen 7384
mp 4997 7149 7385
intro 7386
dne 7387
intro 7388
intro 7389
gen 7390
gen 7391
gen 7392
gen 7393
gen 7394
gen 7395
mp 1219 7120 7396
intro 7397
= 957 142
imp 7399 89
imp 510 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 332 7408
spec 969 5 1891
spec 7409 1 7410
spec 5964 1 5965
spec 112 1 1891
mp 112 7412 7413
subst 206 0 1 1891 5484
mp 206 1891 7415
intro 7416
mp 5962 7414 7417
mp 332 7411 7418
imp 6774 89
imp 1206 89
all 7421
imp 7422 89
imp 447 7423
imp 7424 89
imp 5815 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
spec 7428 5 1891
imp 1165 6956
imp 1206 6859
all 7433
imp 6966 6886
all 7435
all 7436
spec 1176 127 1891
spec 7437 17 7438
spec 7434 5 7439
spec 7432 1 7440
mp 961 7441 1891
mp 1172 7431 7442
intro 7443
mp 7430 1891 7444
intro 7445
gen 7446
mp 963 1891 7447
intro 7448
dne 7449
mp 7420 1891 7450
intro 7451
gen 7452
mp 966 7419 7453
intro 7454
dne 7455
mp 1185 1891 7456
intro 7457
imp 206 1386
* 5 0
+ 7460 1
= 7461 17
imp 7462 89
imp 466 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 332 7468
imp 7469 89
imp 7459 7470
imp 7471 89
spec 1183 0 1891
intro 5484
mp 7459 1891 7474
imp 332 5962
spec 204 0 1891
spec 7476 1 7477
mp 332 7478 1891
subst 2150 1 0 1891 2170
mp 5961 7479 7480
intro 7481
dne 7482
intro 7483
mp 7469 7475 7484
intro 7485
mp 7472 7473 7486
intro 7487
mp 1185 1891 7488
intro 7489
mp 207 7458 7490
intro 7491
dne 7492
gen 7493
gen 7494
mp 1187 7398 7495
intro 7496
spec 7476 17 7477
= 319 183
imp 7499 89
all 7500
imp 7501 89
imp 201 332
imp 7502 7503
spec 7134 208 7135
spec 7504 17 7505
spec 7138 1 7139
mp 112 7507 7413
mp 323 7506 7508
mp 960 1891 6496
intro 7510
dne 7511
mp 510 7509 7512
mp 580 7498 7513
refl 17
law 7515
subst 972 17 0 1891 7516
mp 6042 7514 7517
intro 7518
dne 7519
intro 7520
mp 1156 1891 7521
spec 1166 1 1891
mp 961 7523 1891
intro 7524
intro 7525
mp 1169 7522 7526
intro 7527
intro 7528
gen 7529
gen 7530
gen 7531
gen 7532
mp 1177 7497 7533
intro 7534
+ 127 69
+ 0 70
= 7536 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
spec 1061 1 1891
spec 1060 5 7545
+ 142 69
= 7547 7537
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
+ 142 70
= 7536 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
+ 142 163
+ 282 341
= 7563 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
+ 282 163
+ 17 341
= 7572 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
= 7563 7573
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7580 7587
imp 7571 7588
+ 282 1096
= 7590 1108
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
= 7590 1099
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 1106 7604
imp 7597 7605
all 7606
spec 1094 1 1891
spec 1093 5 7608
spec 7607 17 7609
spec 7589 0 7610
+ 127 70
= 7547 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 1051 7564
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7580 7626
spec 1118 1 1891
spec 1117 17 7628
spec 7627 5 7629
+ 282 3590
+ 17 3760
= 7631 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 7580
imp 1529 7640
+ 127 4697
+ 17 5123
= 7642 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 1106
imp 1566 7651
all 7652
spec 1128 1 1891
spec 1127 127 7654
spec 7653 17 7655
spec 7641 5 7656
mp 1138 1891 1891
intro 7658
intro 7659
mp 1140 1891 7660
intro 7661
dne 7662
mp 584 1891 1891
intro 7664
intro 7665
mp 1137 7663 7666
intro 7667
dne 7668
mp 584 7657 7669
mp 1073 7670 1891
mp 7619 7630 7671
mp 7562 7611 7672
spec 1131 1 1891
spec 1130 17 7674
mp 1140 1891 3541
intro 7676
dne 7677
mp 503 7675 7678
mp 7554 7673 7679
mp 7544 7546 7680
mp 371 1891 7681
mp 584 1891 7669
imp 1353 503
imp 455 7684
all 7685
imp 7686 89
imp 1529 7687
imp 7688 89
imp 7689 89
imp 1415 7690
mp 7689 1891 1891
intro 7692
intro 7693
mp 7691 1891 7694
intro 7695
dne 7696
mp 7686 1891 1891
intro 7698
intro 7699
mp 7688 7697 7700
intro 7701
dne 7702
spec 7685 1 7703
+ 282 69
= 7705 7537
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
spec 1060 127 7545
= 7705 7555
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
+ 599 163
= 7721 7564
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
= 7721 7573
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7580 7735
imp 7728 7736
+ 606 1096
= 7738 1108
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
= 7738 1099
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 1106 7752
imp 7745 7753
all 7754
spec 1093 127 7608
spec 7755 17 7756
spec 7737 0 7757
+ 282 70
= 7547 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
spec 7627 127 7629
= 6669 7643
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 7580
imp 1583 7775
+ 127 3378
+ 17 5045
= 7777 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 1106
imp 2418 7786
all 7787
spec 1127 142 7654
spec 7788 17 7789
spec 7776 127 7790
mp 455 7791 1891
+ 142 3760
= 7631 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
+ 599 4697
= 7801 7643
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
+ 17 4697
+ 599 5123
= 7809 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7808 7817
+ 17 3378
= 7819 6690
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7785 7826
all 7827
spec 1118 142 1891
spec 7828 127 7829
spec 7818 17 7830
mp 7800 7831 1891
mp 6666 7792 7832
mp 7766 7767 7833
mp 7720 7758 7834
mp 503 7675 1891
mp 7554 7835 7836
mp 7712 7713 7837
mp 584 7704 7838
mp 455 7839 1891
intro 7840
intro 7841
gen 7842
mp 1143 7683 7843
intro 7844
mp 1146 7682 7845
intro 7846
intro 7847
intro 7848
gen 7849
gen 7850
gen 7851
gen 7852
mp 1155 7535 7853
intro 7854
+ 0 1098
= 1097 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
+ 17 6804
= 7864 1052
imp 7865 89
all 7866
imp 7867 89
spec 7861 0 1891
+ 5 6797
= 7870 7537
spec 7866 1 1891
= 7864 1
= 163 1
+ 0 163
= 1 7875
= 7875 1
+ 0 4031
spec 3 4031 1891
= 7875 2
refl 7537
law 7881
subst 7880 70 4031 4039 7882
subst 7877 7878 4031 7879 7883
subst 7876 7537 4031 7884 7882
subst 7874 4031 7537 7885 4039
= 1 163
refl 70
law 7888
subst 7887 70 5 1891 7889
subst 1208 70 7537 7886 7890
+ 5 0
add0 5
law 7893
= 7864 25
refl 7870
law 7896
subst 7895 6797 0 6813 7897
subst 7873 7892 5 7894 7898
subst 7873 5 7537 7891 7899
mp 7871 7872 7900
intro 7901
mp 7868 7869 7902
intro 7903
mp 7863 1891 7904
intro 7905
gen 7906
mp 926 1891 7907
intro 7908
dne 7909
intro 7910
gen 7911
gen 7912
mp 1132 7855 7913
intro 7914
+ 127 3760
= 6658 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
+ 142 5123
= 6669 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
+ 599 3378
+ 282 5045
= 7932 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
* 606 436
+ 282 7941
= 7942 7924
imp 7943 89
all 7944
imp 7945 89
spec 7938 69 1891
* 599 69
+ 142 7948
+ 127 4772
= 7949 7950
spec 7944 70 1891
= 7942 1
* 3588 5
+ 142 7954
* 4603 17
+ 282 7956
= 7957 1
+ 282 3588
= 7959 1
= 6658 1
+ 127 3589
* 4603 5
+ 142 7963
= 7964 1
* 1 2402
+ 7966 127
* 606 163
+ 142 7968
= 1 7969
= 7969 1
+ 127 7966
= 143 7305
spec 15 127 1891
spec 7973 7966 7974
= 7969 143
= 7968 1
* 599 4031
* 606 3492
= 7979 1
* 1 3588
* 5 4603
= 7982 59
spec 5124 17 5125
refl 7981
law 7985
subst 7983 3588 2402 7984 7986
* 2260 17
* 845 1
* 5 5123
= 7989 7990
spec 85 599 4036
spec 7991 17 7992
* 3760 17
* 4697 127
= 7995 1749
spec 5124 1 5125
refl 7994
law 7998
subst 7996 3760 2260 7997 7999
= 1 7995
spec 5156 1 5157
spec 4776 17 8002
subst 8001 7994 7978 8003 7999
subst 7980 7994 7988 8000 8004
subst 7980 7988 7981 7993 8005
subst 7980 7981 7966 7987 8006
= 7968 5123
refl 4772
law 8009
subst 8008 70 4031 4039 8010
subst 7977 7978 7966 8007 8011
refl 7950
law 8013
subst 7976 4772 7966 8012 8014
subst 7971 7972 7967 7975 8015
subst 7970 7950 7967 8016 8014
= 7964 143
= 7963 1
* 2281 5
= 8020 1
* 17 2260
* 127 845
= 8023 1
* 4031 599
spec 4035 599 4037
* 70 599
* 163 606
= 8028 5107
refl 8027
law 8030
subst 8029 70 4031 4039 8031
= 1 8028
spec 4049 599 4055
subst 8033 8027 8022 8034 8031
subst 8024 8027 8025 8032 8035
subst 8024 8025 7966 8026 8036
* 127 4697
= 8038 341
refl 4759
law 8040
subst 8039 3760 2260 7997 8041
* 2281 1
* 127 5123
= 8043 8044
spec 4053 599 4054
spec 8045 1 8046
subst 8021 4759 8022 8042 8047
subst 8021 8022 7966 8037 8048
= 7963 64
refl 3589
law 8051
subst 8050 3588 2402 7984 8052
subst 8019 4758 7966 8049 8053
refl 7962
law 8055
subst 8018 3589 7966 8054 8056
subst 7965 7972 7967 7975 8057
subst 7965 7967 7950 8017 8058
+ 142 64
= 6658 8060
= 1 4603
refl 3588
law 8063
subst 8062 3588 282 1891 8064
refl 1066
law 8066
subst 8061 282 3588 8065 8067
subst 7961 7962 7950 8059 8068
subst 7960 1066 7950 8069 1891
+ 282 4031
= 7957 8071
refl 7955
law 8073
subst 8072 3588 282 1891 8074
subst 7958 1064 7950 8070 8075
* 5 2402
+ 8077 142
= 1 7957
+ 142 8077
= 7174 7308
spec 15 142 1891
spec 8081 8077 8082
= 7957 7174
= 7956 1
* 2402 5
* 2281 17
= 8087 1
* 17 1627
* 127 2427
= 8090 1
* 2488 599
= 3981 4060
spec 4761 17 4762
spec 8093 599 8094
* 69 599
* 436 606
= 8097 5107
refl 8096
law 8099
subst 8098 69 2488 2492 8100
= 1 8097
= 1292 6265
spec 4053 5 4054
spec 8103 599 8104
subst 8102 8096 8089 8105 8100
subst 8091 8096 8092 8101 8106
subst 8091 8092 8077 8095 8107
* 17 3590
* 127 5019
= 8110 341
refl 8109
law 8112
subst 8111 3590 1627 5126 8113
spec 8045 5 8046
subst 8088 8109 8089 8114 8115
subst 8088 8089 8077 8108 8116
= 7956 4031
refl 7954
law 8119
subst 8118 3588 2402 7984 8120
subst 8085 8086 8077 8117 8121
subst 8084 7954 8077 8122 8074
subst 7958 8080 8078 8083 8123
subst 8079 7955 8078 8124 8074
= 7942 7174
= 7941 1
* 599 2488
* 606 1373
= 8129 1
* 5 3588
* 17 4603
= 8132 70
refl 8131
law 8134
subst 8133 3588 2402 7984 8135
* 1627 17
spec 5140 17 5141
* 3590 17
* 5019 127
= 8140 1749
refl 8139
law 8142
subst 8141 3590 1627 5126 8143
= 1 8140
spec 5152 17 5158
subst 8145 8139 8128 8146 8143
subst 8130 8139 8137 8144 8147
subst 8130 8137 8131 8138 8148
subst 8130 8131 8077 8136 8149
= 7941 5123
refl 7948
law 8152
subst 8151 69 2488 2492 8153
subst 8127 8128 8077 8150 8154
refl 7949
law 8156
subst 8126 7948 8077 8155 8157
subst 7953 8080 8078 8083 8158
subst 7953 8078 7955 8125 8159
subst 7953 7955 7950 8076 8160
mp 7951 7952 8161
intro 8162
mp 7946 7947 8163
intro 8164
mp 7940 1891 8165
intro 8166
gen 8167
mp 1069 1891 8168
intro 8169
dne 8170
mp 7931 1891 8171
intro 8172
gen 8173
mp 1072 1891 8174
intro 8175
dne 8176
mp 7923 1891 8177
intro 8178
gen 8179
mp 1122 1891 8180
intro 8181
dne 8182
intro 8183
intro 8184
gen 8185
gen 8186
gen 8187
gen 8188
mp 1129 7915 8189
intro 8190
spec 6664 1 1891
= 1099 1097
spec 6652 5 1891
+ 142 3733
= 1 8195
refl 1097
law 8197
subst 8196 1097 1099 1891 8198
mp 8193 8194 8199
intro 8200
mp 6654 8192 8201
intro 8202
mp 6666 1891 8203
intro 8204
gen 8205
mp 1102 1891 8206
intro 8207
dne 8208
mp 6657 1891 8209
intro 8210
gen 8211
mp 1105 1891 8212
intro 8213
dne 8214
intro 8215
gen 8216
gen 8217
gen 8218
mp 1119 8191 8219
intro 8220
= 7631 7916
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
= 7801 7924
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
+ 606 3378
= 8236 7933
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
+ 777 5066
* 810 1
+ 599 8245
= 8244 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
* 777 148
+ 606 8254
= 8255 7933
imp 8256 89
all 8257
imp 8258 89
spec 8251 150 1891
* 606 150
+ 599 8261
* 606 25
+ 142 8263
= 8262 8264
spec 8257 25 1891
= 8255 1
+ 599 4603
+ 8268 4697
* 777 142
+ 606 8270
+ 8271 5105
= 8272 1
+ 282 5019
+ 8274 4697
+ 599 5026
+ 8276 5105
= 8277 1
+ 6669 5019
+ 599 5105
+ 8280 5026
= 8281 1
+ 7924 5019
+ 282 3378
+ 8284 5026
= 8285 1
+ 2427 142
+ 5107 8287
* 777 150
+ 282 8289
= 1 8290
= 8290 1
+ 5107 2427
+ 142 8293
+ 1703 5037
+ 282 8295
= 8296 1
+ 142 2427
+ 5107 8298
+ 282 5037
+ 1703 8300
+ 1703 1
= 8301 8302
spec 8081 2427 8082
refl 8299
law 8305
subst 8303 8298 8287 8304 8306
+ 282 8302
+ 1703 7174
= 8308 8309
+ 599 8
+ 5 7179
= 8311 8312
all 8313
spec 34 142 1891
spec 8314 5107 8315
spec 8310 2427 8316
subst 8297 8299 8288 8307 8317
= 8290 7174
= 8289 1
* 606 42
+ 5 127
* 777 8322
= 8323 1
+ 5123 5019
+ 3378 5026
= 8326 1
+ 5107 5019
+ 1703 5026
= 8329 8302
refl 8328
law 8331
subst 8330 5019 2427 5059 8332
+ 1 5026
= 8326 8334
spec 5047 1 5048
refl 8325
law 8337
subst 8335 5123 5107 8336 8338
subst 8327 8328 8293 8333 8339
* 777 8
+ 3378 5045
= 8341 8342
* 810 8
+ 5066 8245
= 8344 8345
all 8346
spec 74 606 1891
spec 8347 1 8348
spec 8343 17 8349
subst 8324 8325 8293 8340 8350
= 8289 5045
+ 1 127
= 128 8353
spec 15 17 1891
spec 8354 1 8355
refl 8263
law 8357
subst 8352 25 42 8356 8358
subst 8320 8321 8293 8351 8359
refl 8264
law 8361
subst 8319 8263 8293 8360 8362
subst 8292 8294 8288 8318 8363
subst 8291 8264 8288 8364 8362
+ 5107 142
+ 8366 2427
+ 1703 282
+ 8368 5037
= 8369 1
+ 8368 1
= 8371 8309
+ 4226 5
+ 8373 1
+ 4226 8
= 8374 8375
all 8376
spec 23 5107 1891
spec 8377 142 8378
spec 8372 2427 8379
subst 8370 8299 8288 8307 8380
+ 8366 5019
+ 8368 5026
= 8383 8371
refl 8382
law 8385
subst 8384 5019 2427 5059 8386
= 8285 8334
= 8284 1
+ 142 5107
spec 8081 5107 8082
= 8284 7174
refl 7924
law 8393
subst 8392 5123 5107 8336 8394
subst 8389 8390 8366 8391 8395
refl 8283
law 8397
subst 8388 7924 8366 8396 8398
subst 8286 8382 8367 8387 8399
subst 8286 8367 8288 8381 8400
subst 8286 8288 8264 8365 8401
= 8281 8334
refl 8279
law 8404
subst 8403 6669 7924 1891 8405
subst 8282 8283 8264 8402 8406
+ 2427 282
+ 845 8408
= 1 8281
+ 845 282
+ 8411 2427
+ 2453 599
+ 8413 5037
= 8414 1
+ 282 2427
+ 845 8416
+ 599 5037
+ 2453 8418
+ 2453 1
= 8419 8420
+ 1 599
= 7179 8422
spec 15 282 1891
spec 8423 2427 8424
refl 8417
law 8426
subst 8421 8416 8408 8425 8427
+ 8413 1
+ 2453 7179
= 8429 8430
* 127 810
+ 8432 5
+ 8433 1
+ 8432 8
= 8434 8435
all 8436
spec 23 845 1891
spec 8437 282 8438
spec 8431 2427 8439
subst 8415 8417 8409 8428 8440
+ 8411 5019
+ 8413 5026
= 8443 8429
refl 8442
law 8445
subst 8444 5019 2427 5059 8446
= 8280 1
+ 282 845
spec 8423 845 8424
= 8280 7179
refl 6669
law 8452
subst 8451 4697 845 5109 8453
subst 8448 8449 8411 8450 8454
subst 8403 6669 8411 8455 8405
subst 8282 8442 8412 8447 8456
subst 8282 8412 8409 8441 8457
subst 8410 8279 8409 8458 8405
+ 8408 845
+ 5037 599
+ 8461 2453
= 8462 1
+ 2427 8411
+ 5037 8420
+ 5037 1
+ 2453 8466
= 8465 8467
* 142 810
+ 8469 8
+ 8469 1
+ 5 8471
= 8470 8472
all 8473
spec 34 2427 1891
spec 8474 845 8475
spec 8468 282 8476
+ 2427 8449
+ 599 2453
+ 5037 8479
= 8480 8466
refl 8478
law 8482
subst 8481 8449 8411 8450 8483
+ 8461 1
+ 5037 7179
= 8485 8486
+ 8469 5
+ 8488 1
= 8489 8470
all 8490
spec 23 2427 1891
spec 8491 282 8492
spec 8487 845 8493
subst 8463 8478 8464 8484 8494
subst 8463 8464 8409 8477 8495
+ 8408 4697
+ 8461 5105
= 8498 8485
refl 8497
law 8500
subst 8499 4697 845 5109 8501
+ 1 5105
= 8277 8503
= 8276 1
= 8276 7179
refl 8274
law 8507
subst 8506 5019 2427 5059 8508
subst 8505 8416 8408 8425 8509
refl 8275
law 8511
subst 8504 8274 8408 8510 8512
subst 8278 8497 8460 8502 8513
subst 8278 8460 8409 8496 8514
subst 8278 8409 8279 8459 8515
subst 8278 8279 8264 8407 8516
= 8272 8503
refl 8269
law 8519
subst 8518 8268 8274 1891 8520
subst 8273 8275 8264 8517 8521
+ 2281 599
+ 845 8523
= 1 8272
+ 8523 845
* 142 777
+ 8527 606
+ 8528 2453
= 8529 1
+ 845 599
+ 2281 8531
+ 8527 8420
+ 8527 1
+ 2453 8534
= 8533 8535
* 282 810
+ 8537 8
+ 8537 1
+ 5 8539
= 8538 8540
all 8541
spec 34 2281 1891
spec 8542 845 8543
spec 8536 599 8544
+ 599 845
+ 2281 8546
+ 606 2453
+ 8527 8548
= 8549 8534
+ 1 606
= 2784 8551
spec 15 599 1891
spec 8552 845 8553
refl 8547
law 8555
subst 8550 8546 8531 8554 8556
+ 8528 1
+ 8527 2784
= 8558 8559
+ 8537 5
+ 8561 1
= 8562 8538
all 8563
spec 23 2281 1891
spec 8564 599 8565
spec 8560 845 8566
subst 8530 8547 8532 8557 8567
subst 8530 8532 8524 8545 8568
+ 8523 4697
+ 8528 5105
= 8571 8558
refl 8570
law 8573
subst 8572 4697 845 5109 8574
= 8271 1
+ 599 2281
spec 8552 2281 8553
= 8271 2784
spec 5047 127 5048
refl 8268
law 8581
subst 8579 4603 2281 8580 8582
subst 8576 8577 8523 8578 8583
subst 8518 8268 8523 8584 8520
subst 8273 8570 8526 8575 8585
subst 8273 8526 8524 8569 8586
subst 8525 8269 8524 8587 8520
+ 845 2281
+ 599 8589
+ 2453 8527
+ 606 8591
= 8592 1
+ 845 8577
+ 606 8527
+ 2453 8595
= 8596 8420
refl 8594
law 8598
subst 8597 8577 8523 8578 8599
+ 606 8420
+ 2453 2784
= 8601 8602
+ 777 8
+ 5 2793
= 8604 8605
all 8606
spec 34 599 1891
spec 8607 845 8608
spec 8603 2281 8609
subst 8593 8594 8524 8600 8610
= 8255 2784
= 8254 1
* 606 8322
+ 17 142
* 777 8615
= 8616 1
+ 4697 4603
+ 5105 8270
= 8619 1
+ 845 4603
+ 2453 8270
= 8622 8420
refl 8621
law 8624
subst 8623 4603 2281 8580 8625
+ 1 8270
= 8619 8627
refl 8618
law 8629
subst 8628 4697 845 5109 8630
subst 8620 8621 8589 8626 8631
* 777 25
+ 5105 5045
= 8633 8634
spec 8347 5 8348
spec 8635 127 8636
subst 8617 8618 8589 8632 8637
= 8254 5045
spec 7973 5 7974
refl 8261
law 8641
subst 8639 150 8322 8640 8642
subst 8613 8614 8589 8638 8643
refl 8262
law 8645
subst 8612 8261 8589 8644 8646
subst 8267 8590 8524 8611 8647
subst 8267 8524 8269 8588 8648
subst 8267 8269 8264 8522 8649
mp 8265 8266 8650
intro 8651
mp 8259 8260 8652
intro 8653
mp 8253 1891 8654
intro 8655
gen 8656
mp 7927 1891 8657
intro 8658
dne 8659
mp 8243 1891 8660
intro 8661
gen 8662
mp 7930 1891 8663
intro 8664
dne 8665
mp 8235 1891 8666
intro 8667
gen 8668
mp 1069 1891 8669
intro 8670
dne 8671
mp 8228 1891 8672
intro 8673
gen 8674
mp 1072 1891 8675
intro 8676
dne 8677
intro 8678
intro 8679
gen 8680
gen 8681
gen 8682
gen 8683
mp 1095 8221 8684
intro 8685
+ 127 161
= 1098 8687
imp 8688 89
all 8689
imp 8690 89
= 1098 161
imp 8692 89
all 8693
imp 8694 89
+ 142 5
= 1065 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 4331
imp 1447 8701
= 3760 18
imp 8703 89
all 8704
imp 8705 89
imp 8706 4668
imp 4251 8707
all 8708
spec 1049 127 1891
spec 8709 17 8710
spec 8702 163 8711
= 163 163
spec 8693 5 1891
mp 8713 8714 5992
intro 8715
mp 8695 8712 8716
= 341 1051
spec 8689 1 1891
= 1096 1
= 1 8687
refl 1051
law 8722
subst 8721 1051 1052 1891 8723
+ 0 1096
= 1 8725
= 8725 1
+ 0 1749
spec 3 1749 1891
= 8725 2
refl 1052
law 8731
subst 8730 341 1749 4063 8732
subst 8727 8728 1749 8729 8733
subst 8726 1052 1749 8734 8732
subst 8720 1749 1052 8735 4063
subst 8720 1052 1051 8724 8736
mp 8718 8719 8737
intro 8738
mp 8691 8717 8739
mp 1123 1891 8740
intro 8741
gen 8742
mp 1055 1891 8743
intro 8744
dne 8745
mp 345 1891 8746
intro 8747
gen 8748
mp 1058 1891 8749
intro 8750
dne 8751
intro 8752
gen 8753
gen 8754
mp 1062 8686 8755
intro 8756
+ 5 17
= 341 8758
imp 8759 89
all 8760
imp 8761 89
= 1098 18
imp 8763 89
all 8764
imp 8765 89
imp 8766 1443
imp 3638 8767
= 1065 18
imp 8769 89
all 8770
imp 8771 89
imp 8772 1447
imp 4588 8773
all 8774
spec 1044 17 1891
spec 8775 1 8776
spec 8768 5 8777
mp 1040 8778 1891
spec 6920 1 6921
subst 1443 8 13 8780 1891
mp 8762 8779 8781
intro 8782
intro 8783
gen 8784
gen 8785
gen 8786
mp 1050 8757 8787
intro 8788
+ 127 17
= 1098 8790
imp 8791 89
all 8792
+ 142 127
+ 8794 1
= 8795 142
imp 8796 89
all 8797
imp 8798 89
spec 102 142 1891
subst 4251 0 17 7517 8800
intro 8801
= 128 0
imp 8803 89
all 8804
imp 8805 89
spec 945 17 1891
+ 127 142
+ 8808 1
+ 0 142
= 8809 8810
imp 8811 89
all 8812
imp 8813 89
+ 8696 1
+ 0 5
= 8815 8816
imp 8817 89
all 8818
imp 8819 89
= 143 0
imp 8821 89
all 8822
imp 8823 89
imp 8820 8824
+ 562 1
= 8826 18
imp 8827 89
all 8828
imp 8829 89
= 7174 17
imp 8831 89
all 8832
imp 8833 89
imp 8830 8834
all 8835
spec 181 17 1891
spec 8836 0 8837
spec 8825 127 8838
= 8795 8810
imp 8840 89
all 8841
imp 8842 89
= 8809 8794
imp 8844 89
all 8845
imp 8846 89
+ 142 282
+ 8848 1
+ 282 142
= 8849 8850
imp 8851 89
all 8852
imp 8853 89
+ 8850 1
= 8855 5
imp 8856 89
all 8857
imp 8858 89
= 8849 5
imp 8860 89
all 8861
imp 8862 89
imp 8859 8863
imp 8854 8864
+ 0 127
+ 282 599
+ 8867 1
= 8868 17
imp 8869 89
all 8870
imp 8871 89
= 8868 5
imp 8873 89
all 8874
imp 8875 89
imp 123 8876
imp 8872 8877
all 8878
+ 17 127
spec 140 8880 1891
spec 8879 8790 8881
spec 8865 8866 8882
= 8880 8790
= 8808 1
imp 8885 8863
spec 125 8880 1891
spec 8886 8790 8887
= 1 8794
spec 7973 17 7974
refl 8790
law 8891
subst 8889 8790 8880 8890 8892
mp 8884 8888 8893
mp 8847 8883 8894
= 143 8810
imp 8896 89
all 8897
imp 8898 89
= 8855 282
imp 8900 89
all 8901
imp 8902 89
= 7174 5
imp 8904 89
all 8905
imp 8906 89
imp 8907 8859
imp 8903 8908
+ 599 282
+ 8910 1
= 8911 17
imp 8912 89
all 8913
imp 8914 89
= 8911 5
imp 8916 89
all 8917
imp 8918 89
imp 123 8919
imp 8915 8920
all 8921
spec 140 8790 1891
spec 8922 127 8923
spec 8909 8866 8924
mp 8799 8925 1891
= 127 8866
imp 2893 8907
spec 125 127 1891
spec 8928 8866 8929
= 1 8810
spec 3 127 1891
refl 8866
law 8933
subst 8931 8866 127 8932 8934
mp 8927 8930 8935
mp 8899 8926 8936
mp 8843 8895 8937
mp 8814 8839 8938
mp 8806 8807 8939
mp 971 8802 8940
intro 8941
all 5853
imp 8943 89
= 8795 1063
imp 8945 89
all 8946
imp 8947 89
= 8855 3588
imp 8949 89
all 8950
imp 8951 89
= 5866 5
imp 8953 89
all 8954
imp 8955 89
imp 8956 8859
imp 8952 8957
spec 8922 1098 8923
spec 8958 127 8959
= 8790 1098
= 8794 1
imp 8962 8859
spec 125 8790 1891
spec 8963 1098 8964
= 1 1063
refl 1098
law 8967
subst 8966 1098 8790 1891 8968
mp 8961 8965 8969
mp 8948 8960 8970
all 5931
imp 8972 89
= 4651 3733
imp 8974 89
all 8975
imp 8976 89
= 5866 4822
imp 8978 89
all 8979
imp 8980 89
+ 4822 1
= 8982 5
imp 8983 89
all 8984
imp 8985 89
imp 8986 8956
imp 8981 8987
+ 4603 1
= 8989 17
imp 8990 89
all 8991
imp 8992 89
= 8989 5
imp 8994 89
all 8995
imp 8996 89
imp 123 8997
imp 8993 8998
all 8999
spec 140 1098 1891
spec 9000 1096 9001
spec 8988 127 9002
= 7174 282
imp 9004 89
all 9005
imp 9006 89
= 7179 599
imp 9008 89
all 9009
imp 9010 89
= 5866 3590
imp 9012 89
all 9013
imp 9014 89
imp 123 9015
imp 9011 9016
= 2784 606
imp 9018 89
all 9019
imp 9020 89
+ 5019 1
= 9022 4697
imp 9023 89
all 9024
imp 9025 89
imp 123 9026
imp 9021 9027
all 9028
= 2793 127
imp 9030 89
all 9031
imp 9032 89
+ 5105 1
= 9034 163
imp 9035 89
all 9036
imp 9037 89
imp 123 9038
imp 9033 9039
all 9040
all 9041
spec 172 142 1891
spec 9042 142 9043
spec 9029 1 9044
spec 9017 5 9045
spec 107 142 1891
mp 9007 9046 9047
imp 375 367
spec 221 5 1891
spec 9049 1 9050
mp 215 9051 1891
mp 219 9048 9052
mp 8977 9003 9053
= 3733 1
imp 9055 8986
spec 125 1096 1891
spec 9056 127 9057
mp 5001 9058 1891
mp 8973 9054 9059
mp 8944 8971 9060
mp 8799 8942 9061
mp 4142 1891 9062
intro 9063
= 3760 142
imp 9065 89
all 9066
imp 9067 89
spec 9066 1 1891
= 6650 8794
+ 1 3590
= 9071 7305
= 3590 142
imp 9072 9073
+ 1 5019
= 9075 13
= 5019 5
imp 9076 9077
all 9078
spec 46 1065 1891
spec 9079 127 9080
spec 9074 142 9081
= 7631 1
+ 3733 1065
+ 4822 3590
= 9085 1
* 282 25
* 599 150
= 9088 1
= 9088 3760
refl 9087
law 9091
subst 9090 25 5 1891 9092
subst 9089 1063 8794 1891 9093
= 1 9088
* 599 128
+ 4822 3760
= 9096 9097
* 606 8
+ 4697 5123
= 9099 9100
all 9101
spec 74 282 1891
spec 9102 17 9103
spec 9098 1 9104
subst 9095 9087 9084 9105 9092
subst 9086 9087 8794 9094 9106
= 7631 9071
= 1 4822
refl 3733
law 9110
subst 9109 3733 142 1891 9111
refl 6650
law 9113
subst 9108 142 3733 9112 9114
subst 9083 9084 8794 9107 9115
mp 9070 9082 9116
mp 4139 9069 9117
intro 9118
mp 9068 1891 9119
intro 9120
gen 9121
mp 122 1891 9122
intro 9123
dne 9124
mp 4142 1891 9125
intro 9126
mp 215 9064 9127
intro 9128
dne 9129
mp 4142 1891 9130
intro 9131
gen 9132
mp 8793 1891 9133
intro 9134
dne 9135
mp 3638 1891 9136
intro 9137
gen 9138
mp 344 1891 9139
intro 9140
dne 9141
intro 9142
intro 9143
gen 9144
gen 9145
gen 9146
mp 1045 8789 9147
intro 9148
mp 1016 1891 1891
intro 9150
intro 9151
mp 1018 1891 9152
intro 9153
dne 9154
mp 371 1891 1891
intro 9156
intro 9157
mp 1015 9155 9158
intro 9159
dne 9160
mp 371 1891 9161
mp 1018 1891 3541
intro 9163
dne 9164
mp 503 1891 9165
mp 1422 1891 1891
intro 9167
intro 9168
mp 1424 4581 9169
intro 9170
dne 9171
spec 1421 1 9172
mp 584 9173 1891
mp 503 9174 1891
intro 9175
intro 9176
gen 9177
mp 1022 9166 9178
intro 9179
mp 1025 9162 9180
intro 9181
intro 9182
gen 9183
gen 9184
gen 9185
mp 1032 9149 9186
intro 9187
imp 985 89
all 9189
imp 9190 89
imp 6846 89
all 9192
imp 9193 89
spec 9192 1 1891
imp 1165 6846
imp 1206 6872
all 9197
imp 6966 6899
all 9199
all 9200
spec 989 127 1891
spec 9201 17 9202
spec 9198 5 9203
spec 9196 1 9204
mp 961 9205 1891
mp 985 9195 9206
intro 9207
mp 9194 1891 9208
intro 9209
gen 9210
mp 963 1891 9211
intro 9212
dne 9213
mp 9191 1891 9214
intro 9215
gen 9216
mp 966 7419 9217
intro 9218
dne 9219
mp 1008 1891 9220
intro 9221
= 5 5
imp 206 9223
+ 59 17
= 9225 17
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 201 9230
imp 9231 89
imp 332 9232
imp 9233 89
imp 9224 9234
imp 9235 89
spec 1006 5 1891
intro 2279
mp 9224 1891 9238
mp 9233 9239 7484
intro 9240
mp 9236 9237 9241
intro 9242
mp 1008 1891 9243
intro 9244
mp 207 9222 9245
intro 9246
dne 9247
gen 9248
gen 9249
mp 1010 9188 9250
intro 9251
mp 973 1891 7521
mp 510 1891 7512
spec 976 5 1891
mp 960 1891 6981
intro 9256
dne 9257
mp 958 9255 9258
intro 9259
mp 978 9254 9260
intro 9261
intro 9262
mp 982 9253 9263
intro 9264
intro 9265
gen 9266
gen 9267
gen 9268
gen 9269
mp 990 9252 9270
intro 9271
spec 425 1 1891
mp 332 9273 1891
imp 1309 89
all 9275
imp 9276 89
imp 6777 89
all 9278
imp 9279 89
subst 992 5 208 1891 2279
= 7 183
imp 9282 89
all 9283
imp 9284 89
+ 7212 5
= 9286 142
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9285 9291
imp 9292 89
imp 9293 89
all 9294
spec 403 1 1891
spec 402 17 9296
+ 7223 1
= 9298 282
imp 9299 89
imp 6468 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
= 7 650
imp 9309 89
all 9310
imp 9311 89
+ 655 1
= 9313 599
imp 9314 89
imp 9312 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
spec 9321 1 1891
imp 673 9288
imp 9325 89
spec 9303 5 1891
mp 673 1891 1891
mp 9287 9328 1891
intro 9329
mp 9326 9327 9330
intro 9331
mp 9305 9324 9332
intro 9333
mp 9323 1891 9334
intro 9335
gen 9336
mp 9289 1891 9337
intro 9338
dne 9339
intro 9340
mp 9290 1891 1891
intro 9342
intro 9343
mp 9292 1891 9344
intro 9345
dne 9346
mp 9290 9341 9347
intro 9348
mp 9285 1891 1891
intro 9350
intro 9351
mp 9292 1891 9352
intro 9353
dne 9354
mp 9285 9349 9355
intro 9356
mp 9293 9357 1891
mp 9308 1891 9358
intro 9359
gen 9360
mp 9295 9297 9361
intro 9362
dne 9363
subst 9280 208 5 9281 9364
mp 9277 1891 9365
intro 9366
gen 9367
mp 211 9274 9368
intro 9369
dne 9370
intro 9371
gen 9372
gen 9373
mp 970 9272 9374
intro 9375
mp 102 1891 5711
spec 92 1 1891
mp 92 1891 9378
intro 1891
intro 9380
gen 9381
mp 949 9379 9382
intro 9383
mp 952 9377 9384
intro 9385
gen 9386
mp 956 9376 9387
intro 9388
spec 229 1 1891
spec 228 0 9390
mp 944 9391 1891
mp 112 9392 7413
intro 9393
gen 9394
mp 946 9389 9395
intro 9396
imp 367 1208
imp 136 9398
spec 229 5 1891
spec 9399 1 9400
imp 207 136
imp 1040 9402
spec 930 5 1891
spec 9403 1 9404
mp 927 9405 1891
mp 207 9406 1891
mp 123 9401 9407
spec 930 1 1891
spec 929 5 9409
mp 371 9410 1891
mp 4575 9411 1891
mp 219 9408 9412
mp 119 1891 9413
intro 9414
subst 119 0 5 5705 1891
intro 9416
= 48 17
imp 9418 89
all 9419
imp 9420 89
spec 936 5 1891
subst 503 1 0 1891 1891
mp 9421 9422 9423
mp 991 9417 9424
subst 2150 1 5 9425 2170
mp 119 1891 9426
intro 9427
mp 207 9415 9428
intro 9429
dne 9430
mp 119 1891 9431
intro 9432
subst 1208 0 1 7480 1891
intro 9434
spec 936 1 1891
subst 371 5 0 1891 1891
mp 935 9436 9437
mp 206 9435 9438
mp 119 1891 9439
intro 9440
mp 4575 9433 9441
intro 9442
dne 9443
intro 9444
intro 9445
gen 9446
gen 9447
mp 941 9397 9448
intro 9449
subst 6009 48 5 1891 6006
subst 1208 48 0 6010 9451
mp 991 1891 9452
intro 9453
gen 9454
mp 934 1891 9455
intro 9456
dne 9457
intro 9458
gen 9459
mp 937 9450 9460
intro 9461
all 1321
imp 9463 89
= 128 163
imp 9465 89
all 9466
imp 9467 89
= 143 161
imp 9469 89
all 9470
imp 9471 89
= 162 5
imp 9473 89
all 9474
imp 9475 89
imp 9476 722
imp 9472 9477
imp 123 8907
imp 8834 9479
all 9480
spec 140 17 1891
spec 9481 70 9482
spec 9478 5 9483
= 143 1096
imp 9485 89
all 9486
imp 9487 89
imp 332 9488
spec 362 17 1891
spec 9489 1 9490
mp 332 9491 7418
mp 9468 9484 9492
imp 7874 9476
spec 125 70 1891
spec 9494 5 9495
mp 924 9496 1891
mp 9464 9493 9497
intro 9498
= 163 341
subst 9500 1 0 1891 7889
subst 7874 6797 0 6813 9501
subst 1208 70 0 9502 7890
mp 991 1891 9503
intro 9504
mp 207 9499 9505
mp 132 1891 9506
intro 9507
gen 9508
mp 926 1891 9509
intro 9510
dne 9511
intro 9512
intro 9513
gen 9514
gen 9515
mp 931 9462 9516
intro 9517
imp 1698 89
all 9519
imp 9520 89
imp 921 9521
all 9522
imp 1669 89
all 9524
imp 9525 89
ind 921
spec 9524 51 1891
spec 317 1 1891
mp 317 9528 9529
intro 9530
mp 9526 9527 9531
imp 2191 1718
all 9533
all 9534
imp 9535 2211
imp 9536 89
imp 9537 89
imp 262 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
spec 9547 4031 1891
s 4192
+ 9551 1
= 9552 2197
imp 9553 89
all 9554
imp 9555 89
+ 2202 4192
= 17 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9556 9562
imp 9563 89
imp 9564 89
imp 9535 9565
imp 9566 89
imp 9567 89
imp 262 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 1748 9576
imp 770 1864
all 9578
all 9579
imp 9580 864
imp 9581 89
imp 9582 89
imp 262 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 880 1864
all 9592
all 9593
s 2281
+ 9595 1
= 9596 889
imp 9597 89
all 9598
imp 9599 89
+ 894 2281
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 9608 89
imp 9594 9609
imp 9610 89
imp 9611 89
imp 262 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9591 9620
all 9621
spec 917 17 1891
spec 9622 5 9623
spec 9577 1 9624
mp 875 9625 1891
mp 914 9550 9626
intro 9627
mp 9549 1891 9628
intro 9629
gen 9630
mp 920 1891 9631
intro 9632
dne 9633
intro 9634
gen 9635
mp 9523 9532 9636
gen 9637
mp 923 9518 9638
intro 9639
s 4260
+ 9641 1
= 9642 2197
imp 9643 89
all 9644
imp 9645 89
+ 2202 4260
= 17 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9646 9652
imp 9653 89
imp 9654 89
imp 9535 9655
imp 9656 89
imp 9657 89
imp 262 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
= 184 2600
imp 9667 89
all 9668
imp 9669 89
imp 9670 1864
all 9671
all 9672
s 5032
+ 9674 1
* 2865 5
s 9676
= 9675 9677
imp 9678 89
all 9679
imp 9680 89
* 1 9677
+ 9682 5032
= 17 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9681 9688
imp 9689 89
imp 9690 89
imp 9673 9691
imp 9692 89
imp 9693 89
imp 262 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
= 7 468
imp 9703 89
all 9704
imp 9705 89
* 1 468
+ 9707 5
= 599 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
imp 9715 281
imp 9670 9716
all 9717
all 9718
imp 9719 89
imp 9690 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
* 2896 5
s 9728
= 752 9729
imp 9730 89
all 9731
imp 9732 89
* 1 9729
+ 9734 127
= 17 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 9733 9740
imp 9741 89
imp 615 281
imp 2763 9743
all 9744
all 9745
imp 9746 89
imp 9742 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
= 810 779
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 776 9760
imp 9761 89
imp 9762 281
imp 770 9763
all 9764
all 9765
imp 9766 89
imp 766 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
all 9775
all 9776
spec 802 5 1891
spec 9777 1 9778
spec 800 386 9779
spec 9755 1368 9780
imp 2763 1818
all 9782
all 9783
* 599 777
s 9785
+ 9786 1
= 9787 9729
imp 9788 89
all 9789
imp 9790 89
+ 9734 9785
= 17 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9791 9797
imp 9798 89
imp 9799 89
imp 9784 9800
imp 9801 89
imp 9802 89
imp 262 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
s 1802
= 184 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 1942
all 9817
all 9818
* 606 810
s 9820
+ 9821 1
s 2600
* 9823 5
s 9824
= 9822 9825
imp 9826 89
all 9827
imp 9828 89
* 1 9825
+ 9830 9820
= 17 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9829 9836
imp 9837 89
imp 9838 89
imp 9819 9839
imp 9840 89
imp 9841 89
imp 262 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
= 127 255
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 253 9855
imp 9856 89
= 282 1810
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 1809 9862
imp 9863 89
imp 2585 9864
imp 2763 9865
all 9866
all 9867
= 127 9792
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9791 9873
imp 9874 89
imp 9875 89
imp 9868 9876
imp 9877 89
imp 9878 89
imp 9857 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
spec 9848 5 1891
spec 9882 1 1891
= 247 3115
imp 9887 89
all 9888
imp 9889 89
+ 3120 51
= 142 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9890 9896
imp 9897 89
= 319 876
imp 9899 89
all 9900
imp 9901 89
= 319 2014
imp 9903 89
all 9904
imp 9905 89
* 51 142
s 9907
= 7 9908
imp 9909 89
all 9910
imp 9911 89
* 1 9908
+ 9913 5
= 282 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9912 9919
imp 9920 89
imp 9921 3110
imp 9906 9922
spec 9718 0 1891
spec 9923 51 9924
spec 323 282 1891
mp 9902 9925 9926
mp 9898 9927 1891
mp 262 1891 9928
= 5 606
imp 9930 89
* 286 282
s 9932
= 1851 9933
imp 9934 89
all 9935
imp 9936 89
* 1 9933
+ 9938 1849
= 599 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
+ 286 1
= 9947 2600
imp 9948 89
all 9949
imp 9950 89
+ 2741 1
= 9952 2759
imp 9953 89
all 9954
imp 9955 89
* 2741 599
s 9957
= 7 9958
imp 9959 89
all 9960
imp 9961 89
* 1 9958
+ 9963 5
= 606 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9962 9969
imp 9970 89
* 2741 142
s 9972
= 7 9973
imp 9974 89
all 9975
imp 9976 89
* 1 9973
+ 9978 5
= 282 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
imp 9971 9986
imp 9956 9987
imp 786 9715
imp 9816 9989
all 9990
spec 9991 6 1891
spec 9988 5046 9992
= 9952 6
imp 9994 89
all 9995
imp 9996 89
imp 2801 9997
spec 190 6 1891
spec 9998 606 9999
mp 1801 10000 1891
mp 9951 9993 10001
* 386 599
s 10003
= 7 10004
imp 10005 89
all 10006
imp 10007 89
* 1 10004
+ 10009 5
= 606 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10008 10015
imp 10016 89
= 1805 9958
imp 10018 89
all 10019
imp 10020 89
+ 9963 1803
= 606 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10021 10027
imp 10028 89
imp 10017 10029
imp 6137 10030
* 286 606
s 10032
= 1929 10033
imp 10034 89
all 10035
imp 10036 89
* 1 10033
+ 10038 1927
= 777 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10037 10044
imp 10045 89
imp 786 10046
imp 2596 10047
all 10048
spec 10049 5 1891
spec 10031 1 10050
mp 1801 10051 1891
all 9991
s 1926
= 184 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 820
all 10059
all 10060
= 752 2759
imp 10062 89
all 10063
imp 10064 89
imp 711 10017
imp 10065 10066
imp 10061 10067
s 1965
= 184 10069
imp 10070 89
all 10071
imp 10072 89
* 183 810
s 10074
= 7 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 5
= 1802 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
imp 10088 786
imp 10073 10089
all 10090
all 10091
imp 9715 786
imp 9816 10093
imp 10092 10094
all 10095
* 183 1802
s 10097
= 7 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 5
= 1926 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
imp 10111 819
imp 598 10112
all 10113
all 10114
imp 615 819
imp 827 10116
imp 10115 10117
all 10118
all 10119
* 183 1926
s 10121
= 7 10122
imp 10123 89
all 10124
imp 10125 89
* 1 10122
+ 10127 5
= 1965 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10126 10133
imp 10134 89
= 1802 608
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 605 10140
imp 10141 89
imp 10135 10142
imp 598 10143
all 10144
all 10145
= 777 730
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 728 10151
imp 10152 89
imp 10153 10088
imp 827 10154
imp 10146 10155
all 10156
all 10157
all 10158
* 183 1965
s 10160
= 7 10161
imp 10162 89
all 10163
imp 10164 89
* 1 10161
+ 10166 5
= 2057 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10165 10172
imp 10173 89
imp 10174 615
imp 598 10175
all 10176
all 10177
imp 834 10111
imp 827 10179
imp 10178 10180
all 10181
all 10182
all 10183
all 10184
v n14
= 10186 812
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 809 10191
imp 10192 89
imp 10193 615
imp 598 10194
all 10195
all 10196
= 1965 608
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 605 10202
imp 10203 89
imp 834 10204
imp 827 10205
imp 10197 10206
all 10207
all 10208
all 10209
all 10210
all 10211
spec 843 282 1891
spec 10212 142 10213
spec 10185 127 10214
spec 10159 17 10215
spec 10120 2014 10216
spec 10096 5 10217
spec 10068 1 10218
mp 10053 10219 1891
mp 9670 10220 1891
mp 281 10221 1891
mp 9715 10052 10222
mp 9946 10002 10223
intro 10224
= 25 777
imp 10226 89
all 10227
imp 10228 89
imp 1209 2801
imp 136 10230
spec 225 5 1891
spec 10231 606 10232
= 752 6
imp 10234 89
all 10235
imp 10236 89
imp 10237 136
spec 355 5 1891
spec 10238 606 10239
mp 9670 10240 1891
mp 10229 10233 10241
mp 9931 10242 1891
mp 1801 10225 10243
mp 1863 1891 10244
intro 10245
s 4965
+ 10247 1
s 6
* 10249 142
s 10250
= 10248 10251
imp 10252 89
all 10253
imp 10254 89
* 1 10251
+ 10256 4965
= 282 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10255 10262
imp 10263 89
subst 992 5 606 1891 2279
s 2759
* 10266 142
s 10267
= 1805 10268
imp 10269 89
all 10270
imp 10271 89
* 1 10268
+ 10273 1803
= 282 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10272 10279
imp 10280 89
* 2600 127
s 10282
= 7 10283
imp 10284 89
all 10285
imp 10286 89
* 1 10283
+ 10288 5
= 142 10289
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 10287 10294
imp 10295 89
= 7283 10283
imp 10297 89
all 10298
imp 10299 89
+ 10288 606
= 142 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10300 10306
imp 10307 89
+ 2600 1
* 2759 142
s 10310
= 10309 10311
imp 10312 89
all 10313
imp 10314 89
* 1 10311
+ 10316 777
= 282 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10315 10322
imp 10323 89
= 7 10311
imp 10325 89
all 10326
imp 10327 89
+ 10316 5
= 282 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10328 10334
imp 10335 89
imp 10336 7316
imp 10324 10337
* 9812 282
s 10339
= 184 10340
imp 10341 89
all 10342
imp 10343 89
* 1 10340
+ 10345 17
= 599 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10344 10351
imp 10352 89
= 7 10340
imp 10354 89
all 10355
imp 10356 89
+ 10345 5
= 599 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
imp 10365 119
imp 10353 10366
all 10367
= 184 10004
imp 10369 89
all 10370
imp 10371 89
+ 10009 17
= 606 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10017 119
imp 10380 10381
all 10382
all 10383
= 777 549
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 547 10389
imp 10390 89
= 777 704
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 703 10396
imp 10397 89
imp 10398 119
imp 10391 10399
all 10400
all 10401
all 10402
spec 717 127 1891
spec 10403 17 10404
spec 10384 606 10405
spec 10368 599 10406
spec 10338 1 10407
* 2600 282
s 10409
= 7283 10410
imp 10411 89
all 10412
imp 10413 89
* 1 10410
+ 10415 606
= 599 10416
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 10414 10421
imp 10422 89
= 10309 2600
imp 10424 89
all 10425
imp 10426 89
+ 2759 1
= 10428 2759
imp 10429 89
all 10430
imp 10431 89
* 2759 599
s 10433
= 7 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 5
= 606 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
imp 10447 10336
imp 10432 10448
spec 9991 606 1891
spec 10449 599 10450
spec 107 2014 1891
mp 10427 10451 10452
mp 10423 10453 1891
mp 10308 10408 10454
= 184 512
imp 10456 89
all 10457
imp 10458 89
* 1 512
+ 10460 17
= 282 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 10459 10466
imp 10467 89
subst 10468 5 606 1891 1891
mp 10296 10455 10469
subst 10281 599 1 10470 1891
subst 10264 606 5 10265 10471
mp 1863 1891 10472
intro 10473
mp 9931 10246 10474
intro 10475
dne 10476
intro 10477
intro 10478
gen 10479
gen 10480
mp 9673 1891 10481
mp 9690 10482 1891
intro 10483
mp 9693 9929 10484
intro 10485
mp 9696 9886 10486
intro 10487
mp 9884 9885 10488
intro 10489
intro 10490
mp 9719 1891 1891
intro 10492
intro 10493
mp 9721 1891 10494
intro 10495
dne 10496
mp 9719 10491 10497
intro 10498
mp 9690 1891 1891
intro 10500
intro 10501
mp 9721 1891 10502
intro 10503
dne 10504
mp 9690 10499 10505
intro 10506
mp 9722 10507 1891
mp 9850 1891 10508
intro 10509
gen 10510
mp 9724 1891 10511
intro 10512
dne 10513
mp 9811 1891 10514
intro 10515
gen 10516
mp 9727 9781 10517
intro 10518
dne 10519
intro 10520
mp 766 1891 1891
intro 10522
intro 10523
mp 865 1891 10524
intro 10525
dne 10526
mp 766 10521 10527
intro 10528
mp 863 1891 1891
intro 10530
intro 10531
mp 865 1891 10532
intro 10533
dne 10534
mp 863 10529 10535
intro 10536
mp 866 1891 1891
intro 10538
intro 10539
mp 868 1891 10540
intro 10541
dne 10542
mp 866 10537 10543
intro 10544
mp 868 1891 3051
intro 10546
dne 10547
mp 262 10545 10548
intro 10549
mp 869 10550 1891
mp 9702 1891 10551
intro 10552
gen 10553
mp 871 1891 10554
intro 10555
dne 10556
mp 9666 1891 10557
intro 10558
gen 10559
mp 874 1891 10560
intro 10561
dne 10562
intro 10563
gen 10564
gen 10565
gen 10566
mp 918 9640 10567
intro 10568
* 386 606
s 10570
= 7 10571
imp 10572 89
all 10573
imp 10574 89
* 1 10571
+ 10576 5
= 777 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10575 10582
imp 10583 89
imp 10584 89
all 10585
imp 819 89
all 10587
imp 10588 89
= 1802 274
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 272 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
all 10599
spec 423 599 1891
spec 10600 282 10601
spec 10589 5 10602
= 184 10571
imp 10604 89
all 10605
imp 10606 89
+ 10576 17
= 777 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
* 648 777
s 10616
= 7 10617
imp 10618 89
all 10619
imp 10620 89
* 1 10617
+ 10622 5
= 810 10623
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 10621 10628
imp 10629 89
* 648 599
s 10631
= 184 10632
imp 10633 89
all 10634
imp 10635 89
* 1 10632
+ 10637 17
= 606 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10636 10643
imp 10644 89
= 7 10632
imp 10646 89
all 10647
imp 10648 89
+ 10637 5
= 606 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10657 119
imp 10645 10658
* 650 606
s 10660
= 184 10661
imp 10662 89
all 10663
imp 10664 89
* 1 10661
+ 10666 17
= 777 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 10665 10672
imp 10673 89
= 7 10661
imp 10675 89
all 10676
imp 10677 89
+ 10666 5
= 777 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
imp 10686 119
imp 10674 10687
all 10688
* 386 777
s 10690
= 184 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 17
= 810 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
= 7 10691
imp 10705 89
all 10706
imp 10707 89
+ 10696 5
= 810 10709
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 10708 10714
imp 10715 89
imp 10716 119
imp 10704 10717
all 10718
all 10719
= 1802 549
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 547 10725
imp 10726 89
= 1802 704
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 703 10732
imp 10733 89
imp 10734 119
imp 10727 10735
all 10736
all 10737
all 10738
spec 717 282 1891
spec 10739 142 10740
spec 10720 17 10741
spec 10689 1 10742
spec 10659 5 10743
= 752 142
imp 10745 89
all 10746
imp 10747 89
= 649 282
imp 10749 89
all 10750
imp 10751 89
imp 10630 10657
imp 10752 10753
imp 770 10089
all 10755
spec 10756 17 1891
spec 10754 1 10757
mp 10748 10758 1891
mp 10584 10759 1891
mp 2740 10744 10760
mp 2938 10761 1891
subst 10630 1 5 10762 1891
mp 10615 1891 10763
intro 10764
gen 10765
mp 10586 10603 10766
intro 10767
dne 10768
intro 10769
intro 10770
intro 10771
gen 10772
gen 10773
gen 10774
gen 10775
gen 10776
gen 10777
gen 10778
mp 844 10569 10779
intro 10780
imp 451 371
imp 332 10782
all 10783
+ 282 17
+ 10785 1
= 10786 5
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10784 10791
imp 10792 89
imp 10793 89
imp 332 10794
imp 10795 89
imp 10796 89
all 10797
+ 599 127
+ 10799 1
= 10800 5
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 374 10805
imp 10806 89
imp 10807 89
imp 332 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
spec 384 128 1891
spec 10813 5 10814
= 649 1723
imp 10816 89
all 10817
imp 10818 89
+ 1728 142
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
imp 819 281
imp 1702 10828
all 10829
all 10830
imp 10831 89
imp 10827 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 786 737
imp 770 10841
all 10842
all 10843
imp 10844 89
all 10845
= 8 282
imp 10847 89
all 10848
imp 10849 89
imp 10850 371
imp 332 10851
all 10852
imp 819 737
imp 1702 10854
all 10855
all 10856
imp 10857 89
all 10858
imp 10859 89
imp 7183 10860
imp 10853 10861
imp 332 10862
= 2784 5
imp 10864 89
all 10865
imp 10866 89
imp 10088 737
imp 598 10868
all 10869
all 10870
imp 10871 89
all 10872
imp 10873 89
imp 10867 10874
imp 374 10875
imp 332 10876
all 10877
= 1926 608
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 605 10883
imp 10884 89
imp 10885 737
imp 598 10886
all 10887
all 10888
imp 10889 89
all 10890
imp 10891 89
imp 2797 10892
imp 374 10893
imp 332 10894
all 10895
all 10896
spec 750 142 1891
spec 10897 127 10898
spec 10878 17 10899
spec 10863 1 10900
mp 332 10901 1891
mp 10784 10902 1891
= 7174 10785
imp 10904 89
all 10905
imp 10906 89
= 7179 10799
imp 10908 89
all 10909
imp 10910 89
imp 10804 7183
imp 10911 10912
= 2784 17
imp 10914 89
all 10915
imp 10916 89
imp 123 10867
imp 10917 10918
all 10919
spec 140 142 1891
spec 10920 8696 10921
spec 10913 1 10922
= 8696 8696
spec 10905 5 1891
refl 8696
law 10926
mp 10924 10925 10927
intro 10928
mp 10907 10923 10929
mp 10790 10930 1891
mp 8907 10903 10931
= 2864 1823
imp 10933 89
all 10934
imp 10935 89
+ 1828 282
= 17 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10936 10942
imp 10943 89
imp 10088 281
imp 1801 10945
all 10946
all 10947
imp 10948 89
imp 10944 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
* 650 127
s 10958
= 649 10959
imp 10960 89
all 10961
imp 10962 89
* 1 10959
+ 10964 142
= 5 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10963 10970
imp 10971 89
= 142 9708
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 9706 10977
imp 10978 89
= 127 9708
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
imp 9706 10984
imp 10985 89
imp 10979 10986
imp 1702 10987
all 10988
all 10989
imp 10990 89
imp 10972 10991
imp 10992 89
imp 10993 89
all 10994
imp 10850 503
imp 332 10996
all 10997
imp 7187 584
imp 332 10999
all 11000
* 876 142
s 11002
= 184 11003
imp 11004 89
all 11005
imp 11006 89
* 1 11003
+ 11008 17
= 5 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11007 11014
imp 11015 89
= 282 608
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 605 11021
imp 11022 89
imp 11023 622
imp 1801 11024
all 11025
all 11026
imp 11027 89
imp 11016 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 367 11033
imp 11001 11034
imp 580 11035
imp 367 455
imp 332 11037
all 11038
= 5 2931
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
imp 2930 11044
imp 11045 89
= 599 779
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 776 11051
imp 11052 89
= 127 779
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 776 11058
imp 11059 89
imp 11053 11060
imp 598 11061
all 11062
all 11063
imp 11064 89
imp 11046 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 451 11070
imp 11039 11071
imp 447 11072
all 11073
spec 638 1 1891
spec 637 5 11075
spec 11074 127 11076
spec 11036 17 11077
mp 328 11078 1891
mp 10998 11079 1891
= 10800 17
imp 11081 89
all 11082
imp 11083 89
= 128 10799
imp 11085 89
all 11086
imp 11087 89
+ 606 142
= 143 11089
imp 11090 89
all 11091
imp 11092 89
+ 11089 1
= 11094 5
imp 11095 89
all 11096
imp 11097 89
imp 11098 722
imp 11093 11099
spec 9481 10785 9482
spec 11100 5 11101
+ 17 282
= 11103 10785
spec 11086 282 1891
spec 8354 282 8355
mp 11104 11105 11106
intro 11107
mp 11088 11102 11108
mp 11084 11109 1891
mp 132 11080 11110
= 2972 2016
imp 11112 89
all 11113
imp 11114 89
+ 2021 599
= 17 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 10111 281
imp 2010 11124
all 11125
all 11126
imp 11127 89
imp 11123 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
spec 11134 1 1891
imp 819 10986
imp 1702 11138
all 11139
all 11140
imp 11141 89
imp 10972 11142
imp 11143 89
spec 10952 17 1891
mp 10972 1891 1891
= 282 10010
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 10008 11151
imp 11152 89
= 142 10010
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 10008 11158
imp 11159 89
imp 11153 11160
imp 2792 11161
= 282 779
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 776 11167
imp 11168 89
imp 11053 11169
imp 2010 11170
all 11171
spec 11172 5 1891
spec 11162 1 11173
mp 1702 11174 1891
* 386 810
s 11176
= 7 11177
imp 11178 89
all 11179
imp 11180 89
* 1 11177
+ 11182 5
= 1802 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11181 11188
imp 11189 89
imp 11190 11153
imp 2792 11191
imp 10111 11053
imp 2010 11193
all 11194
spec 11195 5 1891
spec 11192 1 11196
mp 1702 11197 1891
mp 819 11198 1891
mp 10979 11175 11199
intro 11200
intro 11201
gen 11202
gen 11203
mp 11141 11146 11204
intro 11205
mp 11144 11145 11206
intro 11207
mp 10954 11137 11208
intro 11209
intro 11210
mp 10990 1891 1891
intro 11212
intro 11213
mp 10992 1891 11214
intro 11215
dne 11216
mp 10990 11211 11217
intro 11218
intro 11146
intro 11220
mp 10992 1891 11221
intro 11222
dne 11223
mp 10972 11219 11224
intro 11225
mp 10993 11226 1891
mp 11136 1891 11227
intro 11228
gen 11229
mp 10995 11111 11230
intro 11231
dne 11232
mp 10957 1891 11233
intro 11234
gen 11235
mp 10846 10932 11236
intro 11237
dne 11238
intro 11239
mp 10790 1891 1891
intro 11241
intro 11242
mp 10792 1891 11243
intro 11244
dne 11245
mp 10790 11240 11246
intro 11247
mp 10784 1891 1891
intro 11249
intro 11250
mp 10792 1891 11251
intro 11252
dne 11253
mp 10784 11248 11254
intro 11255
mp 10793 1891 1891
intro 11257
intro 11258
mp 10795 1891 11259
intro 11260
dne 11261
mp 10793 11256 11262
intro 11263
mp 332 1891 1891
intro 11265
intro 11266
mp 10795 1891 11267
intro 11268
dne 11269
mp 332 11264 11270
intro 11271
mp 10796 11272 1891
mp 10840 1891 11273
intro 11274
gen 11275
mp 10798 10815 11276
intro 11277
dne 11278
gen 11279
gen 11280
gen 11281
gen 11282
mp 803 10781 11283
intro 11284
imp 786 10986
imp 1251 11286
all 11287
all 11288
imp 11289 89
all 11290
imp 11291 89
imp 367 11292
all 11293
spec 11293 5 1891
mp 6362 11295 6377
intro 11296
= 184 648
imp 11298 89
all 11299
imp 11300 89
imp 11301 11286
all 11302
all 11303
imp 11304 89
all 11305
imp 11306 89
imp 510 11307
imp 11293 11308
all 11309
= 2 17
imp 11311 89
all 11312
imp 11313 89
imp 266 738
all 11315
all 11316
imp 11317 89
all 11318
imp 11319 89
imp 11314 11320
ind 11293
= 0 274
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 272 11327
imp 11328 89
imp 9715 11329
imp 266 11330
all 11331
all 11332
spec 11318 0 1891
= 184 17
imp 11335 89
all 11336
imp 11337 89
spec 196 5 1891
= 752 0
imp 11340 89
all 11341
imp 11342 89
imp 112 2801
imp 11343 11344
spec 2814 0 2815
spec 11345 5 11346
mp 266 11347 1891
spec 112 5 1891
mp 11314 11348 11349
mp 11338 11339 11350
intro 11351
dne 11352
intro 11353
intro 11354
gen 11355
gen 11356
mp 11333 11334 11357
intro 11358
intro 11359
mp 11321 11322 11360
mp 367 1891 1891
= 184 650
imp 11363 89
all 11364
imp 11365 89
imp 819 622
imp 11366 11367
all 11368
all 11369
imp 11370 89
all 11371
imp 11372 89
imp 10017 89
all 11374
imp 786 89
all 11376
imp 11377 89
= 810 274
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 272 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
all 11388
spec 423 282 1891
spec 11389 142 11390
spec 11378 5 11391
imp 10088 11060
imp 880 11393
all 11394
all 11395
imp 11396 89
all 11397
imp 11398 89
* 648 282
s 11400
= 184 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 17
= 5 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
imp 11169 11060
imp 770 11415
all 11416
all 11417
imp 11418 89
imp 11414 11419
imp 11420 89
imp 11421 89
all 11422
imp 10850 1353
imp 332 11424
all 11425
* 650 599
s 11427
= 184 11428
imp 11429 89
all 11430
imp 11431 89
* 1 11428
+ 11433 17
= 5 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11432 11439
imp 11440 89
= 599 812
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 809 11446
imp 11447 89
= 127 812
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 809 11453
imp 11454 89
imp 11448 11455
imp 1702 11456
all 11457
all 11458
imp 11459 89
imp 11441 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 10850 11465
imp 11426 11466
imp 4646 11467
imp 367 1570
imp 332 11469
all 11470
= 5 10608
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 10607 11476
imp 11477 89
= 606 10081
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 10079 11483
imp 11484 89
= 127 10081
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 10079 11490
imp 11491 89
imp 11485 11492
imp 598 11493
all 11494
all 11495
imp 11496 89
imp 11478 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 7187 11502
imp 11471 11503
imp 4674 11504
all 11505
= 777 608
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 605 11511
imp 11512 89
imp 11513 622
imp 598 11514
all 11515
all 11516
imp 11517 89
imp 594 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 367 11523
imp 587 11524
imp 580 11525
all 11526
all 11527
spec 638 5 1891
spec 11528 127 11529
spec 11506 17 11530
spec 11468 1 11531
mp 447 11532 1891
= 8 606
imp 11534 89
all 11535
imp 11536 89
imp 11537 1353
imp 332 11538
spec 11539 1 1891
mp 332 11540 1891
= 143 599
imp 11542 89
all 11543
imp 11544 89
imp 8907 123
imp 6455 11546
spec 140 1 1891
spec 139 127 11548
spec 11547 282 11549
mp 451 11550 1891
mp 11545 11551 1891
mp 7187 11541 11552
intro 11553
intro 11554
gen 11555
mp 458 11533 11556
= 2784 142
imp 11558 89
all 11559
imp 11560 89
imp 2797 123
imp 10229 11562
spec 139 599 11548
spec 11563 127 11564
* 648 606
s 11566
= 7 11567
imp 11568 89
all 11569
imp 11570 89
* 1 11567
+ 11572 5
= 777 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11571 11578
imp 11579 89
= 8 777
imp 11581 89
all 11582
imp 11583 89
imp 11580 11584
= 8 810
imp 11586 89
all 11587
imp 11588 89
imp 819 11589
all 11590
= 8 1802
imp 11592 89
all 11593
imp 11594 89
imp 10596 11595
all 11596
all 11597
spec 643 599 1891
spec 11598 282 11599
spec 11591 17 11600
spec 11585 1 11601
mp 10017 11602 1891
mp 11537 11565 11603
mp 11561 11604 1891
mp 451 11557 11605
imp 10111 11455
imp 2191 11607
all 11608
all 11609
imp 11610 89
all 11611
imp 11612 89
spec 11611 1 1891
= 5 282
imp 11615 89
= 752 606
imp 11617 89
all 11618
imp 11619 89
= 599 10709
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 10708 11625
imp 11626 89
= 142 10709
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 10708 11632
imp 11633 89
imp 11627 11634
imp 11620 11635
= 282 10081
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 10079 11641
imp 11642 89
imp 11485 11643
imp 1801 11644
all 11645
spec 11646 5 1891
spec 11636 1 11647
mp 770 11648 1891
* 386 1802
s 11650
= 7 11651
imp 11652 89
all 11653
imp 11654 89
* 1 11651
+ 11656 5
= 1926 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11655 11662
imp 11663 89
imp 11664 11627
imp 11620 11665
imp 10135 11485
imp 1801 11667
all 11668
spec 11669 5 1891
spec 11666 1 11670
mp 770 11671 1891
mp 10088 11672 1891
mp 11169 11649 11673
intro 11674
spec 10231 282 10232
spec 10238 282 10239
mp 880 11677 1891
mp 6460 11676 11678
mp 11616 11679 1891
mp 770 11675 11680
mp 11060 1891 11681
intro 11682
* 6 777
s 11684
= 184 11685
imp 11686 89
all 11687
imp 11688 89
* 1 11685
+ 11690 17
= 142 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11689 11696
imp 11697 89
subst 992 5 282 1891 2279
* 876 810
s 11700
= 7 11701
imp 11702 89
all 11703
imp 11704 89
* 1 11701
+ 11706 5
= 1802 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11705 11712
imp 11713 89
* 2014 777
s 11715
= 7 11716
imp 11717 89
all 11718
imp 11719 89
* 1 11716
+ 11721 5
= 142 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11720 11727
imp 11728 89
= 649 11701
imp 11730 89
all 11731
imp 11732 89
+ 11706 142
= 1802 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11733 11739
imp 11740 89
* 2014 1802
s 11742
= 2864 11743
imp 11744 89
all 11745
imp 11746 89
* 1 11743
+ 11748 282
= 1926 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11747 11754
imp 11755 89
= 7 11743
imp 11757 89
all 11758
imp 11759 89
+ 11748 5
= 1926 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11760 11766
imp 11767 89
imp 11768 2893
imp 11756 11769
* 2600 1926
s 11771
= 184 11772
imp 11773 89
all 11774
imp 11775 89
* 1 11772
+ 11777 17
= 1965 11778
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 11776 11783
imp 11784 89
= 7 11772
imp 11786 89
all 11787
imp 11788 89
+ 11777 5
= 1965 11790
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 11789 11795
imp 11796 89
imp 11797 119
imp 11785 11798
all 11799
* 386 1965
s 11801
= 184 11802
imp 11803 89
all 11804
imp 11805 89
* 1 11802
+ 11807 17
= 2057 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11806 11813
imp 11814 89
= 7 11802
imp 11816 89
all 11817
imp 11818 89
+ 11807 5
= 2057 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11819 11825
imp 11826 89
imp 11827 119
imp 11815 11828
all 11829
all 11830
= 10186 549
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
imp 547 11836
imp 11837 89
= 10186 704
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 703 11843
imp 11844 89
imp 11845 119
imp 11838 11846
all 11847
all 11848
all 11849
spec 717 810 1891
spec 11850 777 11851
spec 11831 282 11852
spec 11800 127 11853
spec 11770 1 11854
mp 11741 11855 1891
mp 11714 11856 1891
subst 11729 127 1 11857 1891
intro 11858
* 6 1802
s 11860
= 184 11861
imp 11862 89
all 11863
imp 11864 89
* 1 11861
+ 11866 17
= 1926 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11865 11872
imp 11873 89
refl 282
law 11875
subst 6887 282 5 11699 11876
subst 11874 5 282 11877 1891
mp 11714 11859 11878
subst 11698 282 5 11699 11879
mp 11060 1891 11880
intro 11881
mp 11616 11683 11882
intro 11883
dne 11884
intro 11885
intro 11886
gen 11887
gen 11888
mp 11396 11614 11889
intro 11890
intro 11891
mp 11418 1891 1891
intro 11893
intro 11894
mp 11420 1891 11895
intro 11896
dne 11897
mp 11418 11892 11898
intro 11899
mp 11414 1891 1891
intro 11901
intro 11902
mp 11420 1891 11903
intro 11904
dne 11905
mp 11414 11900 11906
intro 11907
mp 11421 11908 1891
mp 11613 1891 11909
intro 11910
gen 11911
mp 11423 11606 11912
intro 11913
dne 11914
mp 11399 1891 11915
intro 11916
gen 11917
mp 11375 11392 11918
intro 11919
dne 11920
mp 11373 1891 11921
intro 11922
gen 11923
mp 11291 11362 11924
intro 11925
dne 11926
intro 11927
= 25 183
imp 11929 89
all 11930
imp 11931 89
imp 201 123
imp 11932 11933
spec 139 208 11548
spec 11934 17 11935
spec 117 1 1891
mp 117 11936 11937
mp 510 11938 1891
mp 367 11928 11939
intro 11940
intro 11941
gen 11942
mp 11310 11361 11943
mp 11294 11297 11944
intro 11945
intro 11946
intro 11947
gen 11948
gen 11949
gen 11950
gen 11951
mp 751 11285 11952
intro 11953
+ 557 5
= 11955 282
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 703 11960
imp 11961 89
+ 557 17
= 11963 282
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 547 11968
imp 11969 89
= 752 11401
imp 11971 89
all 11972
imp 11973 89
* 11401 1
+ 11975 127
= 11976 599
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11974 11981
imp 11982 89
= 7 11401
imp 11984 89
all 11985
imp 11986 89
+ 11975 5
= 11988 599
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
imp 11995 1208
imp 11983 11996
* 11428 1
+ 11998 17
= 11999 606
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11432 12004
imp 12005 89
= 7 11428
imp 12007 89
all 12008
imp 12009 89
+ 11998 5
= 12011 606
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12010 12016
imp 12017 89
imp 12018 119
imp 12006 12019
all 12020
= 674 777
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 673 12026
imp 12027 89
= 392 777
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 390 12033
imp 12034 89
imp 12035 119
imp 12028 12036
all 12037
all 12038
spec 693 142 1891
spec 12039 267 12040
spec 12021 5 12041
spec 11997 1 12042
+ 11406 5
= 599 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 11987 12049
imp 12050 89
imp 12051 11995
* 601 1
+ 12053 5
= 12054 606
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 605 12059
imp 12060 89
imp 615 12061
all 12062
= 777 274
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 272 12068
imp 12069 89
= 406 777
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 272 12075
imp 12076 89
imp 12070 12077
all 12078
all 12079
spec 698 142 1891
spec 12080 127 12081
spec 12063 17 12082
spec 12052 5 12083
mp 556 12084 1891
mp 11970 12043 12085
spec 12052 1 12083
mp 711 12087 1891
mp 11962 12086 12088
intro 12089
intro 12090
gen 12091
gen 12092
gen 12093
gen 12094
gen 12095
mp 718 11954 12096
intro 12097
mp 272 1891 1891
intro 12099
intro 12100
mp 280 1891 12101
intro 12102
dne 12103
mp 272 1891 12104
mp 278 1891 1891
intro 12106
intro 12107
mp 280 1891 12108
intro 12109
dne 12110
spec 11965 1 1891
* 515 5
+ 12113 17
= 12114 1
subst 6860 142 274 1891 7319
= 12114 42
= 557 548
spec 66 268 1891
spec 12118 1 12119
refl 406
law 12121
subst 12117 405 273 12120 12122
subst 12115 274 142 12116 12123
mp 407 12112 12124
intro 12125
mp 11967 1891 12126
intro 12127
gen 12128
mp 277 12111 12129
intro 12130
dne 12131
mp 410 12105 12132
intro 12133
intro 12134
gen 12135
gen 12136
gen 12137
gen 12138
mp 699 12098 12139
intro 12140
imp 660 89
all 12142
+ 655 17
= 656 12144
= 7305 8353
imp 12146 6093
spec 7311 17 7312
spec 12147 655 12148
+ 2562 142
= 12150 1
= 599 1
* 650 1
+ 12153 127
+ 2562 127
= 12154 12155
= 752 650
imp 12157 89
all 12158
imp 12159 89
= 649 876
imp 12161 89
all 12162
imp 12163 89
+ 1722 127
= 12165 599
+ 12153 142
= 12167 599
imp 12168 219
imp 12166 12169
imp 12164 12170
= 2864 2014
imp 12172 89
all 12173
imp 12174 89
+ 1822 142
= 12176 606
* 876 1
+ 12178 282
= 12179 606
imp 12180 219
imp 12177 12181
imp 12175 12182
all 12183
= 2972 2600
imp 12185 89
all 12186
imp 12187 89
+ 2015 282
= 12189 777
* 2014 1
+ 12191 17
= 12192 777
imp 12193 219
imp 12190 12194
imp 12188 12195
all 12196
all 12197
= 649 2759
imp 12199 89
all 12200
imp 12201 89
+ 2601 127
= 12203 810
* 2600 1
+ 12205 17
= 12206 810
imp 12207 219
imp 12204 12208
imp 12202 12209
all 12210
all 12211
all 12212
all 7239
spec 668 282 1891
spec 12214 142 12215
spec 12213 17 12216
spec 12198 127 12217
spec 12184 1 12218
spec 12171 5 12219
mp 12160 12220 1891
mp 660 12221 1891
mp 657 12222 1891
mp 123 9401 12223
= 2864 876
imp 12225 89
all 12226
imp 12227 89
= 12150 599
= 12154 599
imp 12230 367
imp 12229 12231
imp 12228 12232
= 2972 2014
imp 12234 89
all 12235
imp 12236 89
+ 1822 282
= 12238 606
+ 12178 142
= 12240 606
imp 12241 219
imp 12239 12242
imp 12237 12243
all 12244
= 7283 2600
imp 12246 89
all 12247
imp 12248 89
+ 2015 599
= 12250 777
imp 12251 12194
imp 12249 12252
all 12253
all 12254
spec 12213 127 12216
spec 12255 17 12256
spec 12245 5 12257
spec 12233 1 12258
mp 654 12259 1891
mp 657 12260 1891
mp 660 12261 1891
mp 219 12224 12262
subst 992 5 1 12263 2279
subst 2150 1 5 12264 2170
refl 12144
law 12266
subst 12156 5 1 12265 12267
= 1 12165
refl 659
law 12270
subst 12269 659 282 1891 12271
subst 12152 659 12144 12268 12272
subst 12151 282 12144 12273 1891
mp 12145 12149 12274
mp 6073 1891 12275
intro 12276
gen 12277
mp 12143 1891 12278
intro 12279
dne 12280
mp 37 1891 12281
intro 12282
gen 12283
mp 677 1891 12284
intro 12285
dne 12286
intro 12287
mp 685 1891 1891
intro 12289
intro 12290
mp 687 1891 12291
intro 12292
dne 12293
mp 685 12288 12294
intro 12295
mp 390 1891 1891
intro 12297
intro 12298
mp 687 1891 12299
intro 12300
dne 12301
mp 390 12296 12302
intro 12303
mp 688 12304 1891
intro 12305
mp 678 1891 1891
intro 12307
intro 12308
mp 680 1891 12309
intro 12310
dne 12311
mp 678 12306 12312
intro 12313
intro 9328
intro 12315
mp 680 1891 12316
intro 12317
dne 12318
mp 673 12314 12319
intro 12320
mp 681 12321 1891
intro 12322
intro 12323
gen 12324
gen 12325
gen 12326
gen 12327
mp 694 12141 12328
intro 12329
s 12150
+ 12331 1
= 12332 12150
imp 12333 89
all 12334
imp 12335 89
spec 196 656 1891
+ 12165 1
= 12338 12150
imp 12339 89
all 12340
imp 12341 89
= 12332 12165
imp 12343 89
all 12344
imp 12345 89
+ 2977 282
s 12347
+ 12348 1
* 876 17
+ 12350 142
= 12349 12351
imp 12352 89
all 12353
imp 12354 89
+ 12351 1
= 12356 5
imp 12357 89
all 12358
imp 12359 89
= 12349 5
imp 12361 89
all 12362
imp 12363 89
imp 12360 12364
imp 12355 12365
* 2014 142
+ 12367 599
s 12368
+ 12369 1
= 12370 17
imp 12371 89
all 12372
imp 12373 89
= 12370 5
imp 12375 89
all 12376
imp 12377 89
imp 123 12378
imp 12374 12379
all 12380
s 656
spec 140 12382 1891
spec 12381 659 12383
spec 12366 656 12384
+ 2562 650
+ 12386 1
= 12387 12165
imp 12388 89
all 12389
imp 12390 89
= 12332 12386
imp 12392 89
all 12393
imp 12394 89
+ 2977 876
= 12349 12396
imp 12397 89
all 12398
imp 12399 89
+ 12396 1
= 12401 5
imp 12402 89
all 12403
imp 12404 89
imp 12405 12364
imp 12400 12406
+ 655 648
spec 12381 12408 12383
spec 12407 659 12409
+ 2562 648
+ 12411 1
= 12412 12386
imp 12413 89
all 12414
imp 12415 89
= 12332 12411
imp 12417 89
all 12418
imp 12419 89
+ 2977 650
= 12349 12421
imp 12422 89
all 12423
imp 12424 89
+ 12421 1
= 12426 5
imp 12427 89
all 12428
imp 12429 89
imp 12430 12364
imp 12425 12431
+ 655 386
spec 12381 12433 12383
spec 12432 12408 12434
= 12382 12433
= 12331 1
imp 12437 12364
spec 125 12382 1891
spec 12438 12433 12439
= 1 12411
addS 655 127
law 12442
refl 12433
law 12444
subst 12441 12433 12382 12443 12445
mp 12436 12440 12446
mp 12420 12435 12447
+ 2562 1
= 12449 2562
imp 12450 89
all 12451
imp 12452 89
+ 2977 1
= 12454 2977
imp 12455 89
all 12456
imp 12457 89
+ 2977 5
= 12426 12459
imp 12460 89
all 12461
imp 12462 89
imp 7375 12463
imp 12458 12464
+ 12367 1
= 12466 12367
imp 12467 89
all 12468
imp 12469 89
+ 12367 17
+ 12471 1
+ 12367 5
= 12472 12473
imp 12474 89
all 12475
imp 12476 89
imp 123 12477
imp 12470 12478
all 12479
+ 10409 1
= 12481 127
imp 12482 89
all 12483
imp 12484 89
+ 10409 17
+ 12486 1
= 12487 150
imp 12488 89
all 12489
imp 12490 89
imp 123 12491
imp 12485 12492
all 12493
all 12494
spec 159 655 1891
spec 12495 655 12496
spec 12480 386 12497
spec 12465 648 12498
spec 107 655 1891
mp 12453 12499 12500
mp 654 12501 1891
mp 12416 12448 12502
mp 12395 12410 12503
+ 1722 1
= 12505 12165
imp 12506 89
all 12507
imp 12508 89
= 12387 1722
imp 12510 89
all 12511
imp 12512 89
= 12401 12350
imp 12514 89
all 12515
imp 12516 89
+ 12350 1
= 12518 5
imp 12519 89
all 12520
imp 12521 89
imp 12522 12405
imp 12517 12523
+ 12367 2014
+ 12525 1
= 12526 17
imp 12527 89
all 12528
imp 12529 89
= 12526 5
imp 12531 89
all 12532
imp 12533 89
imp 123 12534
imp 12530 12535
all 12536
spec 140 12408 1891
spec 12537 658 12538
spec 12524 659 12539
* 650 183
+ 12541 1
= 12542 1722
imp 12543 89
all 12544
imp 12545 89
= 12387 12541
imp 12547 89
all 12548
imp 12549 89
* 876 386
= 12401 12551
imp 12552 89
all 12553
imp 12554 89
+ 12551 1
= 12556 5
imp 12557 89
all 12558
imp 12559 89
imp 12560 12405
imp 12555 12561
* 648 6
spec 12537 12563 12538
spec 12562 658 12564
= 12408 12563
= 12386 1
imp 12567 12405
spec 125 12408 1891
spec 12568 12563 12569
= 1 12541
mulS 648 5
law 12572
refl 12563
law 12574
subst 12571 12563 12408 12573 12575
mp 12566 12570 12576
mp 12550 12565 12577
= 12556 1822
imp 12579 89
all 12580
imp 12581 89
imp 2801 12582
imp 2976 12583
= 7283 2014
imp 12585 89
all 12586
imp 12587 89
* 2014 17
+ 12589 1
= 12590 2015
imp 12591 89
all 12592
imp 12593 89
imp 123 12594
imp 12588 12595
all 12596
= 10309 127
imp 12598 89
all 12599
imp 12600 89
* 2600 17
+ 12602 1
= 12603 163
imp 12604 89
all 12605
imp 12606 89
imp 123 12607
imp 12601 12608
all 12609
all 12610
spec 172 648 1891
spec 12611 648 12612
spec 12597 6 12613
spec 12584 1 12614
mp 2971 12615 3010
mp 201 12616 1891
mp 12546 12578 12617
mp 12513 12540 12618
= 659 659
spec 12507 17 1891
mp 12620 12621 12271
intro 12622
mp 12509 12619 12623
mp 12391 12504 12624
mp 12346 12385 12625
= 659 656
= 12165 1
imp 12628 12360
spec 125 659 1891
spec 12629 656 12630
= 1 12150
refl 656
law 12633
subst 12632 656 282 1891 12634
subst 12628 282 656 12635 1891
mp 12627 12631 12636
mp 12342 12626 12637
mp 12336 12337 12638
intro 12639
imp 219 89
spec 646 1 1891
spec 645 5 12642
mp 12641 12643 1891
mp 201 12640 12644
intro 12645
dne 12646
intro 12647
intro 12648
intro 12649
gen 12650
gen 12651
gen 12652
gen 12653
gen 12654
gen 12655
mp 669 12330 12656
intro 12657
imp 2150 89
spec 225 1 1891
spec 224 5 12660
mp 219 12661 9052
imp 1208 136
spec 125 5 1891
spec 12663 1 12664
subst 2150 1 5 1891 2170
mp 119 12665 12666
mp 123 1891 12667
intro 12668
mp 12659 12662 12669
intro 12670
gen 12671
gen 12672
mp 647 12658 12673
intro 12674
+ 5 273
= 12676 142
spec 6453 273 1891
* 5 515
+ 17 12679
= 12680 1
spec 6920 273 6921
subst 12681 274 142 12116 12682
mp 12677 12678 12683
intro 12684
mp 6455 1891 12685
intro 12686
gen 12687
mp 277 12111 12688
intro 12689
dne 12690
intro 12691
gen 12692
gen 12693
gen 12694
gen 12695
mp 644 12675 12696
intro 12697
s 7263
* 12699 1
* 11401 17
s 12701
= 12700 12702
imp 12703 89
all 12704
imp 12705 89
imp 1160 12706
all 12707
imp 12708 89
all 12709
imp 219 455
imp 332 12711
all 12712
* 6 599
s 12714
* 12715 1
* 10004 17
s 12717
= 12716 12718
imp 12719 89
all 12720
imp 12721 89
imp 510 12722
all 12723
imp 12724 89
all 12725
imp 12726 89
imp 12713 12727
imp 447 12728
spec 529 17 1891
spec 12729 5 12730
mp 580 12731 1891
mp 587 12732 1891
+ 11406 127
= 5 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 11974 12739
imp 12740 89
imp 786 11060
imp 770 12742
all 12743
all 12744
imp 12745 89
imp 12741 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
s 12113
* 514 282
+ 12753 17
* 12752 12754
+ 282 12755
= 12756 549
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 547 12761
imp 12762 89
* 11428 127
s 12764
* 11427 606
+ 12766 142
* 12765 12767
+ 606 12768
= 12769 608
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 605 12774
imp 12775 89
imp 615 12776
imp 598 12777
all 12778
all 12779
imp 12780 89
imp 12763 12781
imp 12782 89
s 405
* 267 142
+ 12785 5
* 12784 12786
+ 142 12787
spec 12749 12788 1891
= 25 514
imp 12790 89
all 12791
imp 12792 89
imp 136 10237
spec 190 5 1891
spec 12794 267 12795
= 143 514
imp 12797 89
all 12798
imp 12799 89
imp 8907 136
imp 7173 12801
= 143 17
imp 12803 89
all 12804
imp 12805 89
imp 123 722
imp 12806 12807
all 12808
spec 140 5 1891
spec 12809 127 12810
spec 12802 267 12811
mp 6371 12812 1891
+ 9907 1
= 12814 514
imp 12815 89
all 12816
imp 12817 89
= 143 9907
imp 12819 89
all 12820
imp 12821 89
* 51 282
= 7174 12823
imp 12824 89
all 12825
imp 12826 89
+ 12823 1
= 12828 5
imp 12829 89
all 12830
imp 12831 89
imp 12832 8907
imp 12827 12833
= 7179 17
imp 12835 89
all 12836
imp 12837 89
imp 123 7183
imp 12838 12839
all 12840
spec 140 127 1891
spec 12841 3114 12842
spec 12834 267 12843
= 127 3114
spec 8928 3114 8929
= 1 9907
spec 56 127 1891
refl 3114
law 12849
subst 12847 3114 127 12848 12850
mp 12845 12846 12851
mp 12822 12844 12852
= 143 142
imp 12854 89
all 12855
imp 12856 89
= 12828 655
imp 12858 89
all 12859
imp 12860 89
imp 8907 12861
imp 7129 12862
= 319 650
imp 12864 89
all 12865
imp 12866 89
= 4481 1722
imp 12868 89
all 12869
imp 12870 89
imp 123 12871
imp 12867 12872
all 12873
= 4481 163
imp 12875 89
all 12876
imp 12877 89
imp 123 12878
imp 580 12879
all 12880
all 12881
spec 172 51 1891
spec 12882 183 12883
spec 12874 127 12884
spec 12863 127 12885
spec 323 17 1891
mp 7125 12886 12887
spec 107 127 1891
mp 12857 12888 12889
mp 12818 12853 12890
mp 12800 12813 12891
mp 12793 12796 12892
mp 547 1891 12893
* 1 12786
+ 12895 142
* 12896 268
+ 12897 5
= 12788 12898
spec 12758 12896 1891
s 557
* 12901 12754
+ 282 12902
* 1 12754
+ 12904 282
* 12905 515
+ 12906 17
= 12903 12907
s 11975
* 11400 599
+ 12910 5
* 12909 12911
+ 599 12912
* 1 12911
+ 12914 599
* 12915 11401
+ 12916 5
= 12913 12917
all 12918
s 11998
* 11427 17
+ 12921 5
* 12920 12922
+ 17 12923
* 1 12922
+ 12925 17
* 12926 11428
+ 12927 5
= 12924 12928
all 12929
all 12930
spec 542 267 1891
spec 12931 142 12932
spec 12919 5 12933
spec 12908 1 12934
mp 12899 12900 12935
intro 12936
mp 12760 12894 12937
intro 12938
mp 12763 1891 12939
= 12053 12768
imp 12941 89
all 12942
imp 12943 89
* 10571 1
= 12945 5
imp 12946 89
all 12947
imp 12948 89
+ 777 5
= 12950 10608
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 10607 12955
imp 12956 89
imp 12949 12957
imp 10615 12958
+ 12910 127
* 12702 12960
= 184 10617
imp 12962 89
all 12963
imp 12964 89
+ 10622 17
= 810 12966
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12965 12971
imp 12972 89
* 10617 1
= 12974 5
imp 12975 89
all 12976
imp 12977 89
+ 810 5
= 12979 12966
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12965 12984
imp 12985 89
imp 12978 12986
imp 12973 12987
all 12988
= 184 11177
imp 12990 89
all 12991
imp 12992 89
+ 11182 17
= 1802 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
* 11177 1
= 13002 5
imp 13003 89
all 13004
imp 13005 89
+ 1802 5
= 13007 12994
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 12993 13012
imp 13013 89
imp 13006 13014
imp 13001 13015
all 13016
all 13017
= 1926 549
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 547 13023
imp 13024 89
+ 1926 5
= 13026 549
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 547 13031
imp 13032 89
imp 561 13033
imp 13025 13034
all 13035
all 13036
all 13037
spec 575 599 1891
spec 13038 282 13039
spec 13018 5 13040
spec 12989 1 13041
spec 12959 12961 13042
mp 615 13043 1891
= 12053 12765
imp 13045 89
all 13046
imp 13047 89
* 876 606
s 13049
* 13050 142
s 13051
= 12945 13052
imp 13053 89
all 13054
imp 13055 89
* 13052 5
= 12945 13057
imp 13058 89
all 13059
imp 13060 89
imp 13056 13061
= 12974 17
imp 13063 89
all 13064
imp 13065 89
= 12974 69
imp 13067 89
all 13068
imp 13069 89
imp 13066 13070
all 13071
spec 352 12699 1891
spec 13072 12702 13073
spec 13062 12960 13074
* 6 606
s 13076
* 13077 1
= 13078 13052
imp 13079 89
all 13080
imp 13081 89
imp 4650 13082
spec 13083 5 1891
mp 598 13084 1891
mp 13048 13075 13085
mp 12944 13044 13086
intro 13087
intro 13088
gen 13089
gen 13090
mp 12780 12940 13091
intro 13092
mp 12783 12789 13093
intro 13094
mp 12751 1891 13095
intro 13096
gen 13097
mp 12710 12733 13098
intro 13099
dne 13100
intro 13101
intro 13102
intro 13103
gen 13104
gen 13105
gen 13106
gen 13107
mp 639 12698 13108
intro 13109
mp 547 1891 1891
intro 13111
intro 13112
mp 555 1891 13113
intro 13114
dne 13115
mp 547 1891 13116
mp 553 1891 1891
intro 13118
intro 13119
mp 555 1891 13120
intro 13121
dne 13122
+ 599 17
= 13124 12734
imp 13125 89
all 13126
imp 13127 89
= 11975 17
imp 13129 89
all 13130
+ 606 127
+ 11433 142
= 13132 13133
imp 13134 89
all 13135
imp 13136 89
* 8 11401
+ 13138 127
= 13124 13139
spec 13135 8 1891
* 18 11428
+ 13142 142
= 8353 13143
* 5 11401
+ 13145 127
= 1 606
refl 599
law 13148
subst 13147 599 13146 1891 13149
* 17 11428
+ 13151 142
+ 13152 1
= 13153 13143
* 11428 5
= 1 13155
refl 11975
law 13157
subst 13156 11975 17 1891 13158
subst 972 17 11975 13159 7516
+ 13152 13155
= 13161 1
* 1 2376
+ 283 127
+ 5294 13164
+ 5 13165
+ 2223 13166
+ 13163 13167
+ 1 13168
= 1 13143
= 13143 1
+ 5294 283
+ 5 13172
+ 2223 13173
+ 13163 13174
+ 1 13175
+ 13176 127
* 5 5297
* 17 5297
+ 13179 2402
+ 17 13180
+ 1627 13181
+ 13178 13182
+ 5 13183
+ 13184 142
= 13185 1
+ 13175 127
+ 1 13187
+ 13183 142
+ 5 13189
= 13190 8
= 13189 1
+ 13174 127
+ 13163 13193
+ 13182 142
+ 13178 13195
+ 13178 1
= 13196 13197
= 13195 1
+ 13173 127
+ 2223 13200
+ 13181 142
+ 1627 13202
+ 1627 1
= 13203 13204
= 13202 1
+ 13172 127
+ 5 13207
+ 13180 142
+ 17 13209
= 13210 25
+ 13180 1
+ 2402 1
+ 13179 13213
= 13212 13214
* 127 5085
+ 13216 5
+ 13217 1
+ 13216 8
= 13218 13219
all 13220
spec 23 5294 1891
spec 13221 283 13222
spec 13215 127 13223
refl 13208
law 13225
subst 13211 13207 13165 13224 13226
+ 13181 1
+ 17 13212
= 13228 13229
+ 127 8
= 174 13231
all 13232
spec 23 5 1891
spec 13233 13172 13234
spec 13230 127 13235
subst 13206 13208 13166 13227 13236
refl 13201
law 13238
subst 13205 13200 13166 13237 13239
+ 13182 1
+ 1627 13228
= 13241 13242
+ 2427 5
+ 13244 1
+ 2427 8
= 13245 13246
all 13247
spec 23 2223 1891
spec 13248 13173 13249
spec 13243 127 13250
subst 13199 13201 13167 13240 13251
refl 13194
law 13253
subst 13198 13193 13167 13252 13254
+ 13183 1
+ 13178 13241
= 13256 13257
* 17 5085
+ 13259 5
+ 13260 1
+ 13259 8
= 13261 13262
all 13263
spec 23 13163 1891
spec 13264 13174 13265
spec 13258 127 13266
subst 13192 13194 13168 13255 13267
refl 13188
law 13269
subst 13191 13187 13168 13268 13270
+ 13184 1
+ 5 13256
= 13272 13273
spec 23 1 1891
spec 22 13175 13275
spec 13274 127 13276
subst 13186 13188 13169 13271 13277
= 13143 7305
= 13142 1
+ 2376 282
+ 51 13281
* 13 13282
+ 5297 599
+ 51 13284
* 8758 13285
= 13286 1
+ 13163 2223
+ 1 13288
+ 13289 13173
+ 13178 1627
+ 5 13291
+ 13292 13181
= 13293 1
+ 13288 13173
+ 1 13295
+ 13291 13181
+ 5 13297
= 13298 8
+ 13291 1
+ 13178 13204
= 13300 13301
spec 13264 2223 13265
spec 13302 13173 13303
refl 13296
law 13305
subst 13299 13295 13175 13304 13306
+ 13292 1
+ 5 13300
= 13308 13309
spec 22 13288 13275
spec 13310 13173 13311
subst 13294 13296 13176 13307 13312
* 1 13282
* 5 13282
+ 13314 13315
* 5 13285
* 17 13285
+ 13317 13318
= 13319 1
+ 13289 13315
+ 13292 13318
= 13322 13308
= 13318 1
* 5 51
* 5 13281
+ 13325 13326
* 17 13284
+ 2335 13328
= 13329 1
+ 5 13326
+ 17 13328
= 13332 25
+ 5297 1
* 17 13334
+ 13179 70
= 13335 13336
* 127 8
+ 163 341
= 13338 13339
all 13340
spec 74 5 1891
spec 13341 2376 13342
spec 13337 282 13343
refl 13331
law 13345
subst 13333 13326 13172 13344 13346
+ 1 13328
= 13329 13348
spec 53 5 1891
refl 13327
law 13351
subst 13349 13325 5 13350 13352
subst 13330 13331 13173 13347 13353
* 17 319
+ 2335 70
= 13355 13356
spec 13341 51 13342
spec 13357 13281 13358
subst 13324 13327 13173 13354 13359
refl 13321
law 13361
subst 13323 13315 13173 13360 13362
+ 1 13318
= 13319 13364
= 13317 1
* 1 13281
+ 52 13367
* 5 13284
+ 13325 13369
= 13370 1
+ 1 13367
+ 5 13369
= 13373 8
* 5 13334
+ 13178 59
= 13375 13376
spec 74 1 1891
spec 73 2376 13378
spec 13377 282 13379
refl 13372
law 13381
subst 13374 13367 13288 13380 13382
+ 1 13369
= 13370 13384
spec 53 1 1891
refl 13368
law 13387
subst 13385 52 1 13386 13388
subst 13371 13372 13289 13383 13389
* 5 319
+ 13325 59
= 13391 13392
spec 73 51 13378
spec 13393 13281 13394
subst 13366 13368 13289 13390 13395
refl 13316
law 13397
subst 13365 13314 13289 13396 13398
subst 13320 13321 13290 13363 13399
* 8758 1
+ 59 70
= 13401 13402
spec 80 1 1891
spec 79 5 13404
spec 13403 13282 13405
subst 13287 13316 13290 13400 13406
subst 13287 13290 13176 13313 13407
* 13 11401
* 8758 11428
= 13410 13401
= 11428 1
+ 13281 51
+ 13284 51
= 13414 1
+ 51 282
+ 2376 13416
+ 5297 319
+ 51 13334
= 13418 13419
+ 5085 8
+ 5085 1
+ 5 13422
= 13421 13423
all 13424
spec 34 2376 1891
spec 13425 51 13426
spec 13420 282 13427
+ 282 51
+ 2376 13429
+ 599 51
+ 5297 13431
= 13432 13334
spec 8423 51 8424
refl 13430
law 13435
subst 13433 13429 13416 13434 13436
+ 13284 1
+ 5297 7179
= 13438 13439
+ 5085 5
+ 13441 1
= 13442 13421
all 13443
spec 23 2376 1891
spec 13444 282 13445
spec 13440 51 13446
subst 13415 13430 13417 13437 13447
subst 13415 13417 13282 13428 13448
s 13281
= 1 13414
+ 13281 0
s 13452
+ 13284 0
s 13454
= 13455 208
add0 13281
law 13457
refl 13453
law 13459
subst 13456 13452 13281 13458 13460
addS 13281 0
law 13462
subst 13415 13453 13450 13461 13463
refl 13413
law 13465
subst 13451 13413 13450 13464 13466
= 11428 208
= 11427 1
+ 51 142
* 13470 282
* 13416 599
= 13472 1
+ 282 2376
spec 8423 2376 8424
+ 12823 2376
* 51 599
+ 13477 5297
+ 1 5297
= 13478 13479
spec 56 282 1891
refl 13476
law 13482
subst 13480 12823 282 13481 13483
* 13416 1
+ 55 1065
= 13485 13486
+ 51 5
* 13488 1
+ 55 59
= 13489 13490
all 13491
spec 80 51 1891
spec 13492 142 13493
spec 13487 282 13494
subst 13473 13476 13474 13484 13495
subst 13473 13474 13281 13475 13496
= 11427 2260
= 650 1
+ 142 51
spec 8081 51 8082
= 1 13429
= 13429 1
+ 142 0
s 13504
+ 282 0
s 13506
= 13507 208
add0 142
law 13509
refl 13505
law 13511
subst 13508 13504 142 13510 13512
addS 142 0
law 13514
subst 13503 13505 648 13513 13515
refl 13500
law 13517
subst 13502 13500 648 13516 13518
subst 13499 13500 13470 13501 13519
refl 11400
law 13521
subst 13498 648 13470 13520 13522
subst 13469 13471 13281 13497 13523
refl 11401
law 13525
subst 13468 11400 13281 13524 13526
subst 13412 13450 13413 13467 13527
subst 13412 13413 13282 13449 13528
refl 13409
law 13530
subst 13411 11401 13282 13529 13531
= 13142 11433
refl 13138
law 13534
subst 13533 8 13 8780 13535
subst 13280 13409 13283 13532 13536
subst 13280 13283 13176 13408 13537
refl 13139
law 13539
subst 13279 13138 13176 13538 13540
subst 13171 13177 13169 13278 13541
subst 13170 13139 13169 13542 13540
+ 13166 13289
+ 2402 142
+ 13179 13545
+ 17 13546
+ 13547 13292
= 13548 1
+ 2223 13165
+ 13163 13550
+ 1 13551
+ 5 13552
+ 1627 13546
+ 13178 13554
+ 5 13555
+ 17 13556
= 13557 1
+ 5 13551
+ 1 13559
+ 17 13555
+ 5 13561
= 13562 8
= 13561 1
+ 5 13550
+ 13163 13565
+ 17 13554
+ 13178 13567
= 13568 13197
+ 17 13204
+ 1627 25
= 13570 13571
+ 5 128
= 13231 13573
all 13574
spec 34 5 1891
spec 13575 2223 13576
spec 13572 13165 13577
refl 13566
law 13579
subst 13569 13565 13167 13578 13580
+ 17 13197
+ 13178 25
= 13582 13583
spec 13575 13163 13576
spec 13584 13550 13585
subst 13564 13566 13168 13581 13586
refl 13560
law 13588
subst 13563 13559 13168 13587 13589
spec 13575 1 13576
spec 32 13551 13591
subst 13558 13560 13169 13590 13592
+ 13165 13289
+ 5 13594
+ 13546 13292
+ 17 13596
= 13597 25
= 13596 1
+ 2223 13164
+ 13163 13600
+ 1 13601
+ 5294 13602
+ 1627 13545
+ 13178 13604
+ 5 13605
+ 13179 13606
= 13607 1
+ 5294 13601
+ 1 13609
+ 13179 13605
+ 5 13611
= 13612 8
= 13611 1
+ 5294 13600
+ 13163 13615
+ 13179 13604
+ 13178 13617
= 13618 13197
+ 13179 13204
+ 13179 1
+ 1627 13621
= 13620 13622
+ 13216 1
+ 5 13624
= 13219 13625
all 13626
spec 34 5294 1891
spec 13627 2223 13628
spec 13623 13164 13629
refl 13616
law 13631
subst 13619 13615 13550 13630 13632
+ 13179 13197
+ 13178 13621
= 13634 13635
spec 13627 13163 13628
spec 13636 13600 13637
subst 13614 13616 13551 13633 13638
refl 13610
law 13640
subst 13613 13609 13551 13639 13641
+ 13179 8
+ 5 13621
= 13643 13644
spec 13627 1 13628
spec 13645 13601 13646
subst 13608 13610 13552 13642 13647
+ 13164 13289
+ 5294 13649
+ 13545 13292
+ 13179 13651
= 13652 13621
= 13651 1
+ 2223 127
+ 13163 13655
+ 1 13656
+ 283 13657
+ 1627 142
+ 13178 13659
+ 5 13660
+ 2402 13661
= 13662 1
+ 283 13656
+ 1 13664
+ 2402 13660
+ 5 13666
= 13667 8
= 13666 1
+ 283 13655
+ 13163 13670
+ 2402 13659
+ 13178 13672
= 13673 13197
+ 2402 13204
+ 1627 13213
= 13675 13676
+ 2281 8
+ 2281 1
+ 5 13679
= 13678 13680
all 13681
spec 34 283 1891
spec 13682 2223 13683
spec 13677 127 13684
refl 13671
law 13686
subst 13674 13670 13600 13685 13687
+ 2402 13197
+ 13178 13213
= 13689 13690
spec 13682 13163 13683
spec 13691 13655 13692
subst 13669 13671 13601 13688 13693
refl 13665
law 13695
subst 13668 13664 13601 13694 13696
+ 2402 8
+ 5 13213
= 13698 13699
spec 13682 1 13683
spec 13700 13656 13701
subst 13663 13665 13602 13697 13702
+ 127 13289
+ 283 13704
+ 142 13292
+ 2402 13706
= 13707 13213
= 13706 1
+ 127 13288
+ 1 13710
+ 142 13291
+ 5 13712
= 13713 8
= 13712 1
+ 127 2223
+ 13163 13716
+ 142 1627
+ 13178 13718
= 13719 13197
spec 7973 2223 7974
refl 13717
law 13722
subst 13720 13716 13655 13721 13723
+ 142 13197
+ 13178 143
= 13725 13726
+ 282 8
+ 5 7174
= 13728 13729
all 13730
spec 34 127 1891
spec 13731 13163 13732
spec 13727 2223 13733
subst 13715 13717 13656 13724 13734
refl 13711
law 13736
subst 13714 13710 13656 13735 13737
+ 142 8
+ 5 143
= 13739 13740
spec 13731 1 13732
spec 13741 13288 13742
subst 13709 13711 13657 13738 13743
refl 13705
law 13745
subst 13708 13704 13657 13744 13746
+ 13545 1
+ 2402 143
= 13748 13749
+ 2281 5
+ 13751 1
= 13752 13678
all 13753
spec 23 283 1891
spec 13754 127 13755
spec 13750 13289 13756
subst 13654 13705 13658 13747 13757
subst 13654 13658 13602 13703 13758
refl 13650
law 13760
subst 13653 13649 13602 13759 13761
+ 13546 1
+ 13179 13748
= 13763 13764
spec 13221 13164 13222
spec 13765 13289 13766
subst 13599 13650 13603 13762 13767
subst 13599 13603 13552 13648 13768
refl 13595
law 13770
subst 13598 13594 13552 13769 13771
+ 13547 1
+ 17 13763
= 13773 13774
spec 13233 13165 13234
spec 13775 13289 13776
subst 13549 13595 13553 13772 13777
subst 13549 13553 13169 13593 13778
+ 13166 11975
+ 13547 13155
= 13781 13773
= 13155 1
* 13282 1
* 13285 5
= 13785 1
* 13281 1
+ 55 13787
* 13284 5
+ 248 13789
= 13790 1
+ 1 13787
+ 5 13789
= 13793 8
= 13789 1
+ 3845 1065
* 5297 5
+ 13797 3590
= 13798 1
+ 13163 1065
+ 13178 3590
= 13801 13197
refl 13800
law 13803
subst 13802 1065 2223 4981 13804
= 13798 9071
= 13797 1
* 142 2223
* 282 1627
= 13809 1
* 2181 282
* 283 1
* 5 1065
= 13812 13813
spec 85 142 4036
spec 13814 282 13815
* 1098 282
* 1063 599
= 13818 2260
refl 13817
law 13820
subst 13819 1098 2181 4990 13821
= 1 13818
spec 5316 1 5317
spec 5763 282 13824
subst 13823 13817 13808 13825 13821
subst 13810 13817 13811 13822 13826
subst 13810 13811 13163 13816 13827
* 282 3590
= 13829 1065
refl 5776
law 13831
subst 13830 1065 2223 4981 13832
spec 5331 1 5332
subst 13807 5776 13808 13833 13834
subst 13807 13808 13163 13828 13835
refl 13796
law 13837
subst 13806 3845 13163 13836 13838
subst 13799 13800 13288 13805 13839
* 13284 1
+ 5329 3760
= 13841 13842
* 13441 1
* 5085 1
+ 13845 59
= 13844 13846
all 13847
spec 80 2376 1891
spec 13848 282 13849
spec 13843 1 13850
subst 13795 13796 13288 13840 13851
refl 13792
law 13853
subst 13794 13787 13288 13852 13854
+ 1 13789
= 13790 13856
spec 56 1 1891
refl 13788
law 13859
subst 13857 55 1 13858 13860
subst 13791 13792 13289 13855 13861
* 13285 1
+ 55 13841
= 13863 13864
spec 13492 13281 13493
spec 13865 1 13866
subst 13786 13788 13289 13862 13867
= 13155 64
subst 13869 11401 13282 13529 13158
subst 13783 13784 13289 13868 13870
refl 13780
law 13872
subst 13782 11975 13289 13871 13873
+ 1 13155
= 13161 13875
= 13152 1
= 13152 7305
= 13151 1
= 13151 70
refl 13145
law 13881
subst 13880 11401 13282 13529 13882
subst 13879 13315 13173 13360 13883
refl 13146
law 13885
subst 13878 13145 13173 13884 13886
subst 13877 13200 13166 13237 13887
+ 13146 11975
refl 13889
law 13890
subst 13876 13146 13166 13888 13891
subst 13162 13780 13544 13874 13892
subst 13162 13544 13169 13779 13893
subst 13162 13169 13139 13543 13894
subst 13154 11975 17 13160 13895
subst 13144 13146 599 13150 13896
mp 13140 13141 13897
intro 13898
mp 13137 1891 13899
intro 13900
gen 13901
mp 13131 1891 13902
intro 13903
dne 13904
mp 13128 1891 13905
intro 13906
gen 13907
mp 552 13123 13908
intro 13909
dne 13910
mp 566 13117 13911
intro 13912
intro 13913
intro 13914
gen 13915
gen 13916
gen 13917
gen 13918
gen 13919
mp 576 13110 13920
intro 13921
* 753 1193
+ 127 13923
= 13924 1
* 1 3492
* 127 127
* 17 13927
* 1 13928
+ 17 1373
+ 5 13930
+ 13929 13931
+ 4028 13932
+ 13926 13933
+ 64 13934
* 5 1193
+ 13936 127
* 13937 648
+ 13938 17
= 1 13939
= 13939 1
+ 13929 13930
+ 4028 13942
+ 13926 13943
+ 64 13944
+ 13945 5
* 5 1368
* 142 142
* 127 13948
* 5 13949
+ 127 2341
+ 13950 13951
+ 4841 13952
+ 13947 13953
+ 2488 13954
+ 13955 17
= 13956 1
+ 13944 5
+ 64 13958
+ 13954 17
+ 2488 13960
= 13961 5409
= 13960 1
+ 13943 5
+ 13926 13964
+ 13953 17
+ 13947 13966
+ 13947 1
= 13967 13968
= 13966 1
+ 13942 5
+ 4028 13971
+ 13952 17
+ 4841 13973
+ 4841 1
= 13974 13975
= 13973 1
+ 13930 5
+ 13929 13978
+ 13951 17
+ 13950 13980
+ 13950 1
= 13981 13982
= 13980 1
+ 5 1373
+ 17 13985
+ 127 25
+ 17 128
= 13987 13988
all 13741
spec 34 17 1891
spec 13990 5 13991
spec 13989 1373 13992
+ 1373 5
+ 17 13994
+ 2341 17
+ 127 13996
= 13997 128
+ 2341 1
+ 1 2341
= 13999 14000
spec 15 1373 1891
spec 14001 5 14002
refl 13995
law 14004
subst 13998 13994 13985 14003 14005
+ 13951 1
+ 127 13999
= 14007 14008
= 8815 13739
all 14010
spec 23 17 1891
spec 14011 1373 14012
spec 14009 5 14013
subst 13984 13995 13986 14006 14014
subst 13984 13986 13931 13993 14015
refl 13979
law 14017
subst 13983 13978 13931 14016 14018
+ 13952 1
+ 13950 14007
= 14020 14021
* 282 282
* 142 14023
* 17 14024
+ 14025 5
+ 14026 1
+ 14025 8
= 14027 14028
all 14029
spec 23 13929 1891
spec 14030 13930 14031
spec 14022 5 14032
subst 13977 13979 13932 14019 14033
refl 13972
law 14035
subst 13976 13971 13932 14034 14036
+ 13953 1
+ 4841 14020
= 14038 14039
* 17 2376
+ 14041 5
+ 14042 1
+ 14041 8
= 14043 14044
all 14045
spec 23 4028 1891
spec 14046 13942 14047
spec 14040 5 14048
subst 13970 13972 13933 14037 14049
refl 13965
law 14051
subst 13969 13964 13933 14050 14052
+ 13954 1
+ 13947 14038
= 14054 14055
* 17 884
+ 14057 5
+ 14058 1
+ 14057 8
= 14059 14060
all 14061
spec 23 13926 1891
spec 14062 13943 14063
spec 14056 5 14064
subst 13963 13965 13934 14053 14065
refl 13959
law 14067
subst 13962 13958 13934 14066 14068
+ 13955 1
+ 2488 14054
= 14070 14071
+ 13994 1
+ 1373 8
= 14073 14074
all 14075
spec 23 64 1891
spec 14076 13944 14077
spec 14072 5 14078
subst 13957 13959 13935 14069 14079
= 13939 42
= 13938 1
+ 4028 17
+ 64 14083
+ 51 127
* 14084 14085
+ 4841 127
+ 2488 14087
* 14088 13470
= 14089 1
+ 64 13926
+ 14091 13943
+ 2488 13947
+ 14093 1
+ 2488 13968
= 14094 14095
spec 14076 13926 14077
spec 14096 13943 14097
* 64 14085
* 14083 14085
+ 14099 14100
* 2488 13470
* 14087 13470
+ 14102 14103
= 14104 1
+ 14091 14100
+ 14093 14103
= 14107 14094
= 14103 1
+ 4028 13929
+ 14110 13930
+ 4841 13950
+ 14112 1
+ 4841 13982
= 14113 14114
spec 14046 13929 14047
spec 14115 13930 14116
* 4028 14085
* 17 14085
+ 14118 14119
* 4841 13470
* 127 13470
+ 14121 14122
= 14123 1
+ 14110 14119
+ 14112 14122
= 14126 14113
= 14122 1
+ 2335 1373
* 127 51
+ 14130 2341
= 14131 14000
refl 14129
law 14133
subst 14132 2335 17 2336 14134
* 127 319
+ 14130 341
= 14136 14137
* 142 8
+ 1096 1098
= 14139 14140
all 14141
spec 74 17 1891
spec 14142 51 14143
spec 14138 127 14144
subst 14128 14129 13930 14135 14145
refl 14125
law 14147
subst 14127 14119 13930 14146 14148
+ 1 14122
= 14123 14150
= 14121 1
* 4028 51
* 4028 127
+ 14153 14154
* 4841 51
* 4841 142
+ 14156 14157
= 14158 1
+ 4028 14154
+ 4841 14157
= 14161 13975
= 14157 1
* 1373 127
* 1 14164
* 2341 142
* 5 14166
= 14167 59
spec 4068 127 4069
refl 14165
law 14170
subst 14168 14164 13928 14169 14171
* 4841 1
* 5 3832
= 14173 14174
spec 85 1373 4036
spec 14175 127 14176
subst 14163 14165 13929 14172 14177
refl 14160
law 14179
subst 14162 14154 13929 14178 14180
+ 1 14157
= 14158 14182
spec 53 4028 1891
refl 14155
law 14185
subst 14183 14153 4028 14184 14186
subst 14159 14160 14110 14181 14187
* 4841 319
+ 14156 14173
= 14189 14190
* 14041 8
* 14041 5
* 14041 1
+ 14193 14194
= 14192 14195
all 14196
spec 74 4028 1891
spec 14197 51 14198
spec 14191 127 14199
subst 14152 14155 14110 14188 14200
refl 14120
law 14202
subst 14151 14118 14110 14201 14203
subst 14124 14125 14111 14149 14204
* 14087 1
+ 14173 341
= 14206 14207
* 14042 1
+ 14194 59
= 14209 14210
all 14211
spec 80 4028 1891
spec 14212 17 14213
spec 14208 14085 14214
subst 14109 14120 14111 14205 14215
subst 14109 14111 13943 14117 14216
refl 14106
law 14218
subst 14108 14100 13943 14217 14219
+ 1 14103
= 14104 14221
= 14102 1
* 64 51
* 64 127
+ 14224 14225
* 2488 51
* 2488 142
+ 14227 14228
= 14229 1
+ 64 14225
+ 2488 14228
= 14232 5409
* 2488 1
* 5 70
= 14234 14235
spec 85 5 4036
spec 14236 127 14237
refl 14231
law 14239
subst 14233 14225 13926 14238 14240
+ 1 14228
= 14229 14242
spec 53 64 1891
refl 14226
law 14245
subst 14243 14224 64 14244 14246
subst 14230 14231 14091 14241 14247
* 2488 319
+ 14227 14234
= 14249 14250
* 1373 8
* 1373 5
+ 14253 3981
= 14252 14254
all 14255
spec 74 64 1891
spec 14256 51 14257
spec 14251 127 14258
subst 14223 14226 14091 14248 14259
refl 14101
law 14261
subst 14222 14099 14091 14260 14262
subst 14105 14106 14092 14220 14263
* 14088 1
+ 14234 14206
= 14265 14266
* 13994 1
+ 3981 59
= 14268 14269
all 14270
spec 80 64 1891
spec 14271 14083 14272
spec 14267 14085 14273
subst 14090 14101 14092 14264 14274
subst 14090 14092 13945 14098 14275
* 14084 386
* 14088 648
= 14278 14265
= 648 1
+ 127 51
spec 7973 51 7974
= 1 13500
= 13500 1
s 6808
= 13505 208
refl 14285
law 14287
subst 14286 6808 127 6810 14288
addS 127 0
law 14290
subst 14284 14285 386 14289 14291
refl 14281
law 14293
subst 14283 14281 386 14292 14294
subst 14280 14281 14085 14282 14295
refl 14277
law 14297
subst 14279 386 14085 14296 14298
* 1 648
= 13938 14300
= 13937 1
+ 64 4028
+ 14303 17
+ 2488 4841
+ 14305 1
+ 2488 13975
= 14306 14307
spec 14076 4028 14077
spec 14308 17 14309
= 13937 8353
= 13936 1
* 1 13985
* 5 25
+ 2488 59
= 14314 14315
spec 73 5 13378
spec 14316 1373 14317
= 13936 59
= 1193 1
= 1193 42
refl 532
law 14322
subst 14321 436 1373 2485 14323
subst 14320 13994 13985 14003 14324
refl 535
law 14326
subst 14319 532 13985 14325 14327
subst 14312 14313 14303 14318 14328
refl 536
law 14330
subst 14311 535 14303 14329 14331
subst 14302 14304 14084 14310 14332
refl 537
law 14334
subst 14301 536 14084 14333 14335
subst 14082 14277 14086 14299 14336
subst 14082 14086 13945 14276 14337
refl 538
law 14339
subst 14081 537 13945 14338 14340
subst 13941 13946 13935 14080 14341
subst 13940 538 13935 14342 14340
+ 13929 13985
+ 4028 14344
+ 13926 14345
+ 64 14346
+ 17 14347
+ 17 2341
+ 13950 14349
+ 4841 14350
+ 13947 14351
+ 2488 14352
+ 127 14353
= 14354 1
+ 17 14346
+ 64 14356
+ 127 14352
+ 2488 14358
= 14359 5409
= 14358 1
+ 17 14345
+ 13926 14362
+ 127 14351
+ 13947 14364
= 14365 13968
= 14364 1
+ 17 14344
+ 4028 14368
+ 127 14350
+ 4841 14370
= 14371 13975
= 14370 1
+ 13929 13986
+ 127 14349
+ 13950 14375
= 14376 13982
refl 14374
law 14378
subst 14377 13986 13931 13993 14379
+ 127 13982
+ 13950 128
= 14381 14382
spec 13990 13929 13991
spec 14383 13985 14384
subst 14373 14374 13932 14380 14385
refl 14369
law 14387
subst 14372 14368 13932 14386 14388
+ 127 13975
+ 4841 128
= 14390 14391
spec 13990 4028 13991
spec 14392 14344 14393
subst 14367 14369 13933 14389 14394
refl 14363
law 14396
subst 14366 14362 13933 14395 14397
+ 127 13968
+ 13947 128
= 14399 14400
spec 13990 13926 13991
spec 14401 14345 14402
subst 14361 14363 13934 14398 14403
refl 14357
law 14405
subst 14360 14356 13934 14404 14406
+ 127 5409
+ 2488 128
= 14408 14409
spec 13990 64 13991
spec 14410 14346 14411
subst 14355 14357 13935 14407 14412
= 13924 128
= 13923 1
+ 1 1749
+ 51 14416
* 14417 13985
+ 5 4044
+ 51 14419
* 14420 14349
= 14421 1
+ 13926 14110
+ 64 14423
+ 13985 14424
+ 13947 14112
+ 2488 14426
+ 14349 14427
= 14428 1
+ 13929 1373
+ 4028 14430
+ 13926 14431
+ 64 14432
+ 5 14433
+ 13950 2341
+ 4841 14435
+ 13947 14436
+ 2488 14437
+ 17 14438
= 14439 1
+ 5 14432
+ 64 14441
+ 17 14437
+ 2488 14443
= 14444 5409
= 14443 1
+ 5 14431
+ 13926 14447
+ 17 14436
+ 13947 14449
= 14450 13968
= 14449 1
+ 5 14430
+ 4028 14453
+ 17 14435
+ 4841 14455
= 14456 13975
+ 17 13982
+ 13950 25
= 14458 14459
spec 13575 13929 13576
spec 14460 1373 14461
refl 14454
law 14463
subst 14457 14453 14344 14462 14464
+ 17 13975
+ 4841 25
= 14466 14467
spec 13575 4028 13576
spec 14468 14430 14469
subst 14452 14454 14345 14465 14470
refl 14448
law 14472
subst 14451 14447 14345 14471 14473
+ 17 13968
+ 13947 25
= 14475 14476
spec 13575 13926 13576
spec 14477 14431 14478
subst 14446 14448 14346 14474 14479
refl 14442
law 14481
subst 14445 14441 14346 14480 14482
+ 17 5409
+ 2488 25
= 14484 14485
spec 13575 64 13576
spec 14486 14432 14487
subst 14440 14442 14347 14483 14488
+ 1373 14424
+ 5 14490
+ 2341 14427
+ 17 14492
= 14493 25
= 14492 1
+ 1373 14423
+ 64 14496
+ 2341 14426
+ 2488 14498
= 14499 5409
= 14498 1
+ 1373 14110
+ 13926 14502
+ 2341 14112
+ 13947 14504
= 14505 13968
= 14504 1
+ 1373 13929
+ 4028 14508
+ 2341 13950
+ 4841 14510
= 14511 13975
spec 14001 13929 14002
refl 14509
law 14514
subst 14512 14508 14430 14513 14515
+ 2341 13975
+ 4841 13999
= 14517 14518
+ 2376 8
+ 2376 1
+ 5 14521
= 14520 14522
all 14523
spec 34 1373 1891
spec 14524 4028 14525
spec 14519 13929 14526
subst 14507 14509 14431 14516 14527
refl 14503
law 14529
subst 14506 14502 14431 14528 14530
+ 2341 13968
+ 13947 13999
= 14532 14533
spec 14524 13926 14525
spec 14534 14110 14535
subst 14501 14503 14432 14531 14536
refl 14497
law 14538
subst 14500 14496 14432 14537 14539
+ 2341 5409
+ 2488 13999
= 14541 14542
spec 14524 64 14525
spec 14543 14423 14544
subst 14495 14497 14433 14540 14545
refl 14491
law 14547
subst 14494 14490 14433 14546 14548
+ 14349 1
+ 17 13999
= 14550 14551
spec 13233 1373 13234
spec 14552 14424 14553
subst 14429 14491 14434 14549 14554
subst 14429 14434 14347 14489 14555
* 51 13985
* 14416 13985
+ 14557 14558
* 51 14349
* 14419 14349
+ 14560 14561
= 14562 1
+ 13985 14558
+ 14349 14561
= 14565 14550
= 14561 1
+ 13926 13929
+ 14303 14568
+ 13947 13950
+ 14305 14570
= 14571 1
+ 4028 14568
+ 64 14573
+ 4841 14570
+ 2488 14575
= 14576 5409
+ 4841 13968
+ 13947 13975
= 14578 14579
+ 14041 1
+ 5 14581
= 14044 14582
all 14583
spec 34 4028 1891
spec 14584 13926 14585
spec 14580 13929 14586
refl 14574
law 14588
subst 14577 14573 14423 14587 14589
spec 14308 14568 14309
subst 14572 14574 14424 14590 14591
* 1749 13985
+ 14313 14593
* 5 14349
* 4044 14349
+ 14595 14596
= 14597 1
+ 14303 14593
+ 14305 14596
= 14600 14306
= 14596 1
* 1749 5
* 1749 1373
+ 14603 14604
* 4044 17
* 4044 2341
+ 14606 14607
= 14608 1
+ 13926 14604
+ 13947 14607
= 14611 13968
= 14607 1
* 127 1373
* 1 14614
* 142 2341
* 5 14616
= 14617 59
= 14616 1
* 436 127
* 1192 142
= 14621 2181
refl 14620
law 14623
subst 14622 436 1373 2485 14624
= 1 14621
* 142 341
= 3480 14627
spec 5764 17 5765
spec 14628 127 14629
subst 14626 14620 14614 14630 14624
subst 14619 14620 14164 14625 14631
subst 14619 14164 13928 14169 14632
refl 14615
law 14634
subst 14618 14614 13928 14633 14635
spec 6284 1373 6285
subst 14613 14615 13929 14636 14637
refl 14610
law 14639
subst 14612 14604 13929 14638 14640
+ 1 14607
= 14608 14642
= 14606 1
* 1 163
* 5 161
= 14646 59
refl 14645
law 14648
subst 14647 163 3492 3569 14649
spec 6284 5 6285
subst 14644 14645 13926 14650 14651
refl 14605
law 14653
subst 14643 14603 13926 14652 14654
subst 14609 14610 14568 14641 14655
* 4044 25
+ 14606 6282
= 14657 14658
* 1363 8
* 1363 5
+ 14661 4860
= 14660 14662
all 14663
spec 74 1749 1891
spec 14664 5 14665
spec 14659 1373 14666
subst 14602 14605 14568 14656 14667
refl 14599
law 14669
subst 14601 14593 14568 14668 14670
+ 1 14596
= 14597 14672
refl 14594
law 14674
subst 14673 14313 14303 14318 14675
subst 14598 14599 14569 14671 14676
* 14419 1
+ 59 6282
= 14678 14679
spec 79 1749 13404
spec 14680 13985 14681
subst 14567 14594 14569 14677 14682
subst 14567 14569 14424 14592 14683
refl 14564
law 14685
subst 14566 14558 14424 14684 14686
+ 1 14561
= 14562 14688
= 14560 1
* 51 1373
+ 248 14691
* 51 2341
+ 2683 14693
= 14694 1
+ 5 14691
+ 17 14693
= 14697 25
spec 56 1373 1891
refl 14696
law 14700
subst 14698 14691 1373 14699 14701
+ 1 14693
= 14694 14703
spec 56 5 1891
refl 14692
law 14706
subst 14704 248 5 14705 14707
subst 14695 14696 13985 14702 14708
* 51 25
+ 2683 55
= 14710 14711
* 51 8
+ 248 55
= 14713 14714
all 14715
spec 74 51 1891
spec 14716 5 14717
spec 14712 1373 14718
subst 14690 14692 13985 14709 14719
refl 14559
law 14721
subst 14689 14557 13985 14720 14722
subst 14563 14564 14425 14687 14723
* 14420 1
+ 55 14678
= 14725 14726
spec 13492 14416 13493
spec 14727 13985 14728
subst 14422 14559 14425 14724 14729
subst 14422 14425 14347 14556 14730
* 14417 532
* 14420 1193
= 14733 14725
refl 14732
law 14735
subst 14734 532 13985 14325 14736
* 1 1193
= 13923 14738
= 753 1
+ 14416 51
+ 14419 51
= 14742 1
+ 51 1749
+ 1 14744
+ 5 319
+ 51 8
= 14746 14747
spec 34 1 1891
spec 33 51 14749
spec 14748 1749 14750
+ 1749 51
+ 1 14752
+ 4044 51
+ 5 14754
= 14755 8
+ 4044 1
+ 1 4044
= 14757 14758
spec 15 1749 1891
spec 14759 51 14760
refl 14753
law 14762
subst 14756 14752 14744 14761 14763
+ 14419 1
+ 5 14757
= 14765 14766
spec 22 1749 13275
spec 14767 51 14768
subst 14743 14753 14745 14764 14769
subst 14743 14745 14417 14751 14770
s 14416
= 1 14742
+ 14416 0
s 14774
+ 14419 0
s 14776
= 14777 208
add0 14416
law 14779
refl 14775
law 14781
subst 14778 14774 14416 14780 14782
addS 14416 0
law 14784
subst 14743 14775 14772 14783 14785
refl 14741
law 14787
subst 14773 14741 14772 14786 14788
= 753 208
= 655 1
* 14085 1
* 13470 5
= 14793 1
+ 55 341
+ 248 1096
= 14796 1
+ 1 341
+ 5 1096
= 14799 8
refl 14798
law 14801
subst 14800 341 1749 4063 14802
+ 1 1096
= 14796 14804
refl 14795
law 14806
subst 14805 55 1 13858 14807
subst 14797 14798 14416 14803 14808
* 13470 1
+ 55 1098
= 14810 14811
spec 13492 127 13493
spec 14812 1 14813
subst 14794 14795 14416 14809 14814
= 655 64
refl 391
law 14817
subst 14816 386 14085 14296 14818
subst 14791 14792 14416 14815 14819
refl 531
law 14821
subst 14790 391 14416 14820 14822
subst 14740 14772 14741 14789 14823
subst 14740 14741 14417 14771 14824
refl 533
law 14826
subst 14739 531 14417 14825 14827
subst 14415 14732 14418 14737 14828
subst 14415 14418 14347 14731 14829
refl 534
law 14831
subst 14414 533 14347 14830 14832
subst 13925 14348 13935 14413 14833
subst 13925 13935 538 14343 14834
gen 14835
gen 14836
gen 14837
gen 14838
mp 543 13922 14839
intro 14840
imp 510 12706
all 14842
imp 14843 89
all 14844
imp 14845 89
imp 219 14846
all 14847
spec 14847 1 1891
spec 107 1 1891
mp 107 14849 14850
intro 14851
imp 390 12706
all 14853
imp 14854 89
all 14855
imp 14856 89
imp 466 14857
imp 14847 14858
all 14859
imp 1395 521
all 14861
imp 14862 89
all 14863
imp 14864 89
imp 112 14865
ind 14847
s 7197
* 14868 1
* 268 0
s 14870
= 14869 14871
imp 14872 89
all 14873
imp 14874 89
imp 1395 14875
all 14876
spec 14863 0 1891
spec 196 1 1891
imp 112 201
imp 266 14880
spec 6483 0 6484
spec 14881 1 14882
mp 1395 14883 1891
mp 112 14884 7413
mp 195 14879 14885
intro 14886
dne 14887
intro 14888
gen 14889
mp 14877 14878 14890
intro 14891
intro 14892
mp 14866 14867 14893
spec 11934 5 11935
mp 117 14895 11937
mp 466 14896 1891
mp 219 1891 14897
* 11428 17
s 14899
= 12716 14900
imp 14901 89
all 14902
imp 14903 89
imp 6468 14904
all 14905
imp 14906 89
all 14907
imp 14908 89
* 471 5
= 14910 12909
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
* 601 5
= 14917 12920
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 1160 14924
imp 12857 14925
imp 11426 14926
imp 4646 14927
imp 7187 1570
imp 332 14929
all 14930
* 772 5
s 12945
= 14932 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 466 14940
imp 6455 14941
imp 14931 14942
imp 4674 14943
all 14944
imp 451 2049
imp 332 14946
all 14947
* 805 5
* 10691 1
s 14950
= 14949 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 466 14958
imp 462 14959
imp 14948 14960
imp 5211 14961
all 14962
all 14963
spec 487 127 1891
spec 14964 17 14965
spec 14945 17 14966
spec 14928 5 14967
mp 447 14968 1891
mp 458 14969 1891
spec 107 17 1891
mp 6366 14970 14971
mp 827 14972 1891
* 13050 17
s 14974
= 13078 14975
imp 14976 89
all 14977
imp 14978 89
imp 9312 14979
all 14980
imp 14981 89
all 14982
imp 14983 89
= 7 876
imp 14985 89
all 14986
imp 14987 89
* 11685 1
* 11716 17
s 14990
= 14989 14991
imp 14992 89
all 14993
imp 14994 89
imp 14988 14995
all 14996
imp 14997 89
all 14998
imp 14999 89
* 142 14975
+ 15001 17
* 13050 15002
s 15003
= 13078 15004
imp 15005 89
all 15006
imp 15007 89
imp 9312 15008
all 15009
* 17 12909
+ 15011 1
spec 14998 15012 1891
* 805 1
= 15014 5
imp 15015 89
all 15016
imp 15017 89
s 13155
* 12765 15019
* 127 15019
+ 15021 5
* 11428 15022
s 15023
= 1 15004
* 13050 1
s 15026
* 142 15027
+ 15028 1
* 13050 15029
s 15030
* 13052 15027
= 15031 15032
* 11716 1
s 15034
* 5 15035
+ 15036 1
* 11716 15037
s 15038
* 11716 5
s 15040
* 15041 15035
= 15039 15042
all 15043
spec 498 11428 1891
spec 15044 127 15045
spec 15033 5 15046
refl 15024
law 15048
subst 15025 15024 15020 15047 15049
imp 6001 89
* 13052 14975
= 13078 15052
imp 15053 89
all 15054
imp 15055 89
* 11716 282
s 15057
= 15014 15058
imp 15059 89
all 15060
imp 15061 89
* 15058 5
= 15014 15063
imp 15064 89
all 15065
imp 15066 89
imp 15062 15067
= 13002 17
imp 15069 89
all 15070
imp 15071 89
= 13002 69
imp 15073 89
all 15074
imp 15075 89
imp 15072 15076
all 15077
* 208 599
s 15079
spec 352 15080 1891
spec 15078 12765 15081
spec 15068 15019 15082
= 14989 15058
imp 15084 89
all 15085
imp 15086 89
imp 4650 15087
spec 15088 1 1891
spec 224 142 12660
spec 354 142 6469
mp 9312 15091 1891
mp 10850 15090 15092
mp 15051 15093 1891
mp 1201 15089 15094
mp 13082 15083 15095
mp 15056 1891 15096
intro 15097
* 11716 127
s 15099
* 15058 15100
= 14989 15101
imp 15102 89
all 15103
imp 15104 89
subst 2150 1 142 1891 2170
* 876 777
s 15107
* 15108 1
= 15109 5
imp 15110 89
all 15111
imp 15112 89
* 15019 12765
= 1 15052
* 13052 1
* 1 13052
= 15116 15117
spec 66 12765 1891
spec 15118 15019 15119
refl 15020
law 15121
subst 15115 15020 15114 15120 15122
* 10661 1
= 15124 14975
imp 15125 89
all 15126
imp 15127 89
= 15109 15100
imp 15129 89
all 15130
imp 15131 89
* 15100 5
= 15109 15133
imp 15134 89
all 15135
imp 15136 89
imp 15132 15137
* 2014 810
s 15139
* 15140 1
= 15141 17
imp 15142 89
all 15143
imp 15144 89
= 15141 69
imp 15146 89
all 15147
imp 15148 89
imp 15145 15149
all 15150
spec 352 10632 1891
spec 15151 15019 15152
spec 15138 12765 15153
* 10632 17
= 15155 15019
spec 15126 17 1891
mp 15156 15157 1891
intro 15158
mp 15128 15154 15159
subst 15113 15114 15020 15123 15160
subst 15105 142 1 15106 15161
mp 15056 1891 15162
intro 15163
mp 15051 15098 15164
intro 15165
dne 15166
subst 15018 15020 15024 15050 15167
intro 15168
gen 15169
mp 15010 15013 15170
intro 15171
mp 15000 1891 15172
intro 15173
gen 15174
mp 14913 1891 15175
intro 15176
dne 15177
mp 14984 1891 15178
intro 15179
gen 15180
mp 14916 14973 15181
intro 15182
dne 15183
mp 14909 1891 15184
intro 15185
gen 15186
mp 14845 14898 15187
intro 15188
dne 15189
intro 15190
intro 15191
gen 15192
mp 14860 14894 15193
mp 14848 14852 15194
intro 15195
intro 15196
gen 15197
gen 15198
mp 530 14841 15199
intro 15200
s 163
* 17 15202
+ 15203 5
* 127 15204
s 15205
= 15206 1
* 17 17
* 5 15208
* 1 15209
+ 4031 2488
+ 15210 15211
+ 51 15212
s 436
* 15214 15202
= 1 15215
= 15215 1
+ 51 2488
+ 51 4031
* 15218 15219
+ 51 1373
+ 51 3492
* 15221 15222
= 15223 1
+ 15210 2488
+ 15219 15225
* 5 13928
+ 15227 1373
+ 15222 15228
= 15229 1
+ 4031 15225
+ 51 15231
+ 3492 15228
+ 51 15233
= 15234 319
+ 15227 1
+ 3492 15236
+ 3492 1
+ 15227 15238
= 15237 15239
+ 1368 8
+ 1368 1
+ 5 15242
= 15241 15243
all 15244
spec 34 4031 1891
spec 15245 15210 15246
spec 15240 2488 15247
refl 15232
law 15249
subst 15235 15231 15212 15248 15250
+ 15222 1
+ 51 15238
= 15252 15253
+ 13488 1
= 15255 14747
all 15256
spec 23 51 1891
spec 15257 4031 15258
spec 15254 15225 15259
subst 15230 15232 15213 15251 15260
* 51 15219
* 2488 15219
+ 15262 15263
* 51 15222
* 1373 15222
+ 15265 15266
= 15267 1
+ 15219 15263
+ 15222 15266
= 15270 15252
= 15266 1
+ 2488 15210
+ 1373 1
+ 1 1373
= 15274 15275
spec 15 2488 1891
spec 15276 15210 15277
* 2488 4031
+ 14227 15279
* 1373 51
* 1373 3492
+ 15281 15282
= 15283 1
+ 2488 15279
+ 1373 15282
= 15286 15274
= 15282 1
* 1 15208
* 5 15289
* 5 13927
* 17 15291
= 15292 1
* 64 15208
spec 14236 15208 14237
* 59 15208
* 69 13927
* 1 13927
= 15297 15298
refl 15296
law 15300
subst 15299 59 64 4519 15301
= 1 15297
spec 4761 1 4762
spec 84 15208 15304
subst 15303 15296 15290 15305 15301
subst 15293 15296 15294 15302 15306
subst 15293 15294 15210 15295 15307
* 17 4031
* 5 15309
* 127 3492
* 17 15311
= 15312 70
= 15311 1
* 4031 17
spec 4035 17 4037
* 70 17
* 163 127
= 15318 1749
refl 15317
law 15320
subst 15319 70 4031 4039 15321
= 1 15318
spec 4049 17 4055
subst 15323 15317 15309 15324 15321
subst 15314 15317 15315 15322 15325
subst 15314 15315 15289 15316 15326
refl 15310
law 15328
subst 15313 15309 15289 15327 15329
spec 8093 4031 8094
subst 15288 15310 15290 15330 15331
subst 15288 15290 15210 15308 15332
refl 15285
law 15334
subst 15287 15279 15210 15333 15335
+ 1 15282
= 15283 15337
spec 53 2488 1891
refl 15280
law 15340
subst 15338 14227 2488 15339 15341
subst 15284 15285 15273 15336 15342
* 1373 319
+ 15281 3981
= 15344 15345
* 2341 8
+ 4020 3832
= 15347 15348
all 15349
spec 74 2488 1891
spec 15350 51 15351
spec 15346 4031 15352
subst 15272 15280 15273 15343 15353
subst 15272 15273 15225 15278 15354
refl 15269
law 15356
subst 15271 15263 15225 15355 15357
+ 1 15266
= 15267 15359
= 15265 1
* 51 51
* 51 4031
+ 15362 15363
* 51 3492
+ 15362 15365
= 15366 1
+ 51 15363
+ 51 15365
= 15369 319
spec 56 4031 1891
refl 15368
law 15372
subst 15370 15363 4031 15371 15373
+ 1 15365
= 15366 15375
spec 56 51 1891
refl 15364
law 15378
subst 15376 15362 51 15377 15379
subst 15367 15368 15219 15374 15380
* 51 319
+ 15362 55
= 15382 15383
spec 14716 51 14717
spec 15384 4031 15385
subst 15361 15364 15219 15381 15386
refl 15264
law 15388
subst 15360 15262 15219 15387 15389
subst 15268 15269 15226 15358 15390
* 15221 1
+ 55 3981
= 15392 15393
spec 13492 2488 13493
spec 15394 15219 15395
subst 15224 15264 15226 15391 15396
subst 15224 15226 15213 15261 15397
* 15218 489
* 15221 15202
= 15400 15392
= 15202 1
+ 4031 51
+ 1 3492
= 15238 15404
spec 15 4031 1891
spec 15405 51 15406
s 4031
+ 3492 51
= 1 15409
= 15409 1
+ 4031 0
s 15412
+ 3492 0
s 15414
= 15415 208
add0 4031
law 15417
refl 15413
law 15419
subst 15416 15412 4031 15418 15420
addS 4031 0
law 15422
subst 15411 15413 15408 15421 15423
refl 15403
law 15425
subst 15410 15403 15408 15424 15426
= 15202 208
refl 489
law 15429
subst 15428 70 4031 4039 15430
subst 15402 15408 15403 15427 15431
subst 15402 15403 15219 15407 15432
refl 15399
law 15434
subst 15401 489 15219 15433 15435
* 1 15202
= 15215 15437
= 15214 1
+ 2488 51
spec 15276 51 15277
s 2488
+ 1373 51
= 1 15443
= 15443 1
+ 2488 0
s 15446
+ 1373 0
s 15448
= 15449 208
add0 2488
law 15451
refl 15447
law 15453
subst 15450 15446 2488 15452 15454
addS 2488 0
law 15456
subst 15445 15447 15442 15455 15457
refl 15440
law 15459
subst 15444 15440 15442 15458 15460
= 15214 208
refl 494
law 15463
subst 15462 69 2488 2492 15464
subst 15439 15442 15440 15461 15465
subst 15439 15440 15218 15441 15466
refl 495
law 15468
subst 15438 494 15218 15467 15469
subst 15217 15399 15220 15436 15470
subst 15217 15220 15213 15398 15471
subst 15216 495 15213 15472 15469
+ 15212 51
+ 3492 1373
+ 15227 15475
+ 15476 51
= 15477 1
+ 51 15211
+ 15210 15479
+ 15227 319
+ 51 15236
= 15481 15482
* 17 13949
+ 15484 8
+ 15484 1
+ 5 15486
= 15485 15487
all 15488
spec 34 15210 1891
spec 15489 51 15490
spec 15483 15211 15491
+ 15211 51
+ 15210 15493
+ 15475 51
+ 15227 15495
= 15496 15236
= 15495 1
+ 4031 15218
+ 3492 319
= 15500 15253
spec 15245 51 15246
spec 15501 2488 15502
+ 4031 15440
+ 3492 15443
= 15505 15238
refl 15504
law 15507
subst 15506 15440 15218 15441 15508
+ 15475 1
+ 3492 15274
= 15510 15511
+ 1368 5
+ 15513 1
= 15514 15241
all 15515
spec 23 4031 1891
spec 15516 2488 15517
spec 15512 51 15518
subst 15498 15504 15499 15509 15519
subst 15498 15499 15479 15503 15520
refl 15494
law 15522
subst 15497 15493 15479 15521 15523
+ 15476 1
+ 15227 15510
= 15525 15526
+ 15484 5
+ 15528 1
= 15529 15485
all 15530
spec 23 15210 1891
spec 15531 15211 15532
spec 15527 51 15533
subst 15478 15494 15480 15524 15534
subst 15478 15480 15213 15492 15535
s 15212
= 1 15477
+ 15212 0
s 15539
+ 15476 0
s 15541
= 15542 208
add0 15212
law 15544
refl 15540
law 15546
subst 15543 15539 15212 15545 15547
addS 15212 0
law 15549
subst 15478 15540 15537 15548 15550
refl 15474
law 15552
subst 15538 15474 15537 15551 15553
= 15206 208
= 15205 1
* 1 2488
+ 15557 5
+ 1 15558
* 17 15559
* 5 1373
+ 15561 17
+ 5 15562
* 127 15563
= 15564 1
* 17 15558
+ 70 15566
* 127 15562
+ 163 15568
= 15569 1
+ 4031 15566
+ 3492 15568
= 15572 15238
= 15568 1
* 17 15557
+ 15575 69
* 127 15561
+ 15577 436
= 15578 1
+ 15210 69
+ 15227 436
= 15581 15236
refl 15580
law 15583
subst 15582 69 2488 2492 15584
+ 1 436
= 15578 15586
= 15577 1
* 17 2488
* 1 15589
* 5 14614
= 15591 59
= 14614 1
* 2488 17
spec 8093 17 8094
* 69 17
= 14620 1749
refl 15596
law 15598
subst 15597 69 2488 2492 15599
= 1 14620
spec 8103 17 8104
subst 15601 15596 15589 15602 15599
subst 15593 15596 15594 15600 15603
subst 15593 15594 15209 15595 15604
refl 15590
law 15606
subst 15592 15589 15209 15605 15607
* 4031 2488
spec 4035 2488 4037
* 70 2488
* 163 1373
= 15612 4028
refl 15611
law 15614
subst 15613 70 4031 4039 15615
= 1 15612
spec 4049 2488 4055
subst 15617 15611 15575 15618 15615
subst 15588 15611 15609 15616 15619
subst 15588 15609 15590 15610 15620
subst 15588 15590 15210 15608 15621
refl 15576
law 15623
subst 15587 15575 15210 15622 15624
subst 15579 15580 15225 15585 15625
+ 15561 1
* 127 15627
+ 15577 341
= 15628 15629
spec 14142 15557 14143
spec 15630 5 15631
subst 15574 15576 15225 15626 15632
refl 15571
law 15634
subst 15573 15566 15225 15633 15635
+ 1 15568
= 15569 15637
refl 15567
law 15639
subst 15638 70 4031 4039 15640
subst 15570 15571 15231 15636 15641
spec 14142 1 14143
spec 13340 15558 15643
subst 15565 15567 15231 15642 15644
subst 15565 15231 15212 15248 15645
= 15205 341
= 15204 1
+ 15558 1
+ 15562 5
= 15650 1
+ 15557 13
+ 15561 8
+ 5 15627
= 15653 15654
* 17 2341
+ 15656 8
+ 15656 1
+ 5 15658
= 15657 15659
all 15660
spec 34 15557 1891
spec 15661 1 15662
spec 15655 5 15663
+ 15557 8
+ 15561 18
= 15666 15627
refl 15665
law 15668
subst 15667 8 13 8780 15669
+ 15562 1
+ 15561 25
= 15671 15672
+ 15656 5
+ 15674 1
= 15675 15657
all 15676
spec 23 15557 1891
spec 15677 5 15678
spec 15673 1 15679
subst 15651 15665 15652 15670 15680
subst 15651 15652 15559 15664 15681
= 15204 13
= 15203 1
* 5 15219
* 17 15222
= 15686 1
+ 5 15557
spec 6920 15557 6921
* 5 4031
+ 13325 15690
* 17 3492
+ 2335 15692
= 15693 1
+ 5 15690
+ 17 15692
= 15696 25
= 15692 1
* 64 17
spec 14236 17 14237
* 59 17
* 69 127
= 15702 1749
refl 15701
law 15704
subst 15703 59 64 4519 15705
= 1 15702
spec 84 17 15304
subst 15707 15701 15690 15708 15705
subst 15698 15701 15699 15706 15709
subst 15698 15699 15557 15700 15710
refl 15695
law 15712
subst 15697 15690 15557 15711 15713
+ 1 15692
= 15693 15715
refl 15691
law 15717
subst 15716 13325 5 13350 15718
subst 15694 15695 15688 15714 15719
spec 13357 4031 13358
subst 15687 15691 15688 15720 15721
subst 15687 15688 15558 15689 15722
= 15203 70
refl 490
law 15725
subst 15724 489 15219 15433 15726
subst 15684 15685 15558 15723 15727
refl 491
law 15729
subst 15683 490 15558 15728 15730
subst 15648 15649 15559 15682 15731
refl 492
law 15733
subst 15647 491 15559 15732 15734
subst 15556 15560 15212 15646 15735
refl 493
law 15737
subst 15555 492 15212 15736 15738
subst 15207 15537 15474 15554 15739
subst 15207 15474 15213 15536 15740
subst 15207 15213 495 15473 15741
gen 15742
gen 15743
gen 15744
mp 499 15201 15745
intro 15746
* 10004 5
* 10632 1
s 15749
= 15748 15750
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
= 58 282
imp 15758 89
all 15759
spec 11425 208 1891
spec 323 1 1891
mp 323 15761 15762
= 128 142
imp 15764 89
all 15765
imp 15766 89
spec 6476 127 6485
+ 208 5
= 15769 17
spec 508 5 1891
+ 6 17
= 15772 1
+ 51 13
+ 183 5
= 1 15775
= 15775 1
+ 51 17
+ 15778 5
= 15779 1
+ 51 18
= 15781 319
refl 14747
law 15783
subst 15782 8 13 8780 15784
+ 15778 1
+ 51 25
= 15786 15787
spec 15257 5 15258
spec 15788 1 15789
subst 15780 14747 15774 15785 15790
= 15775 13
= 183 1
+ 5 51
spec 6920 51 6921
+ 17 51
= 1 15796
= 15796 1
s 7892
+ 17 0
s 15800
= 15801 208
refl 15799
law 15803
subst 15802 7892 5 7894 15804
addS 5 0
law 15806
subst 15798 15799 6 15805 15807
refl 15794
law 15809
subst 15797 15794 6 15808 15810
subst 15793 15794 13488 15795 15811
refl 7
law 15813
subst 15792 6 13488 15812 15814
subst 15777 15255 15774 15791 15815
subst 15776 7 15774 15816 15814
+ 319 5
spec 15257 1 15258
spec 15256 5 15819
= 15772 42
= 6 1
+ 1 51
spec 15 1 1891
spec 14 51 15824
= 1 15794
= 15794 1
s 4526
= 15799 208
add0 1
law 15830
refl 15828
law 15832
subst 15829 4526 1 15831 15833
addS 1 0
law 15835
subst 15827 15828 208 15834 15836
refl 15823
law 15838
subst 15826 15823 208 15837 15839
subst 15822 15823 319 15825 15840
refl 15769
law 15842
subst 15821 208 319 15841 15843
subst 15773 15818 15774 15820 15844
subst 15773 15774 7 15817 15845
subst 15773 7 17 1891 15846
mp 15770 15771 15847
intro 15848
mp 510 15768 15849
mp 15767 15850 1891
mp 1160 15763 15851
* 11567 5
s 15124
= 15853 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
* 10004 1
* 10003 10003
* 10003 15863
s 15864
= 15862 15865
imp 15866 89
all 15867
= 319 10003
imp 15869 89
all 15870
imp 15871 89
spec 434 467 1891
= 319 655
imp 15874 89
all 15875
imp 15876 89
imp 332 15877
imp 7129 15878
spec 339 183 1891
spec 15879 282 15880
mp 7125 15881 12887
mp 4674 15882 1891
mp 15872 15873 15883
* 650 777
s 15885
* 15886 5
s 15109
= 15887 15888
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
* 648 17
* 648 11566
* 15896 15897
+ 15898 5
* 11567 15899
= 15900 15854
imp 15901 89
all 15902
imp 15903 89
* 386 10003
* 7223 15905
+ 15906 1
spec 15893 15907 1891
* 10004 15907
* 10632 15906
s 15910
= 15909 15911
spec 15902 15906 1891
= 15900 1
* 10004 15906
+ 15915 15862
* 11567 15898
+ 15917 15853
= 15918 1
+ 15915 15865
* 11566 11566
* 11566 15921
s 15922
+ 15917 15923
= 15924 1
* 600 15906
s 15926
+ 15915 15927
* 10570 15898
s 15929
+ 15917 15930
= 15931 1
+ 10004 600
* 15933 15906
s 15934
+ 11567 10570
* 15936 15898
s 15937
* 1 15898
s 15939
= 15938 15940
= 1 10661
= 10661 1
+ 386 183
* 15944 599
s 15945
+ 648 386
* 15947 606
s 15948
= 15949 1
+ 10003 600
s 15951
= 1 15936
+ 11567 1
+ 11566 1
s 15955
= 15954 15956
spec 11 10003 1891
spec 15957 600 15958
refl 15933
law 15960
subst 15953 15933 15952 15959 15961
= 15949 208
* 15947 1
+ 658 391
= 15964 15965
+ 650 5
* 15967 1
+ 12153 59
= 15968 15969
all 15970
spec 80 386 1891
spec 15971 183 15972
spec 15966 599 15973
refl 15946
law 15975
subst 15963 15945 15951 15974 15976
subst 15950 15952 15933 15962 15977
s 5107
= 10661 15979
+ 386 17
s 15981
= 1 15947
addS 386 17
law 15984
refl 15944
law 15986
subst 15983 15944 15982 15985 15987
= 650 208
+ 648 127
= 1 15990
refl 15981
law 15992
subst 15991 15981 142 1891 15993
refl 648
law 15995
subst 15989 142 15981 15994 15996
subst 13499 15982 15944 15988 15997
refl 10632
law 15999
subst 15980 648 15944 15998 16000
subst 15943 15946 15933 15978 16001
subst 15942 10632 15933 16002 16000
refl 15935
law 16004
subst 15941 15933 10632 16003 16005
+ 15915 15926
s 16007
+ 15917 15929
s 16009
= 16010 208
= 1 15937
* 15936 1
* 11567 1
* 10570 1
+ 16014 16015
= 16013 16016
+ 15886 5
* 16018 1
* 15886 1
+ 16020 59
= 16019 16021
all 16022
spec 80 10004 1891
spec 16023 600 16024
spec 16017 15906 16025
refl 15934
law 16027
subst 16012 15934 16007 16026 16028
refl 16008
law 16030
subst 16011 16007 15934 16029 16031
addS 15915 15926
law 16033
subst 15932 16008 15935 16032 16034
subst 15932 15935 15911 16006 16035
+ 15917 208
= 15924 16037
= 1 15929
= 15929 1
* 183 7223
* 599 15905
* 16041 16042
* 606 15897
* 1 16044
= 16045 15922
* 386 15896
= 1 16047
= 16047 1
* 386 7209
* 386 17
* 648 16051
= 16052 658
refl 16050
law 16054
subst 16053 7209 599 1891 16055
+ 15561 3492
+ 2488 16057
+ 5 16058
= 1 16052
= 16052 1
+ 5 2488
* 14085 16062
* 13470 13930
= 16064 1
+ 16062 16057
+ 13930 1
+ 17 15274
= 16067 16068
spec 13233 2488 13234
spec 16069 16057 16070
* 51 16062
* 127 16062
+ 16072 16073
* 51 13930
* 142 13930
+ 16075 16076
= 16077 1
+ 16062 16073
+ 13930 16076
= 16080 16067
= 16076 1
+ 3492 15561
+ 1 1368
= 15242 16084
spec 15 3492 1891
spec 16085 15561 16086
* 127 2488
+ 163 16088
* 142 1373
+ 161 16090
= 16091 1
+ 3492 16088
+ 1368 16090
= 16094 15242
= 16090 1
* 5 436
* 17 1192
= 16098 70
refl 16097
law 16100
subst 16099 436 1373 2485 16101
* 3492 17
spec 4845 17 4846
* 163 17
* 161 127
= 16106 1749
refl 16105
law 16108
subst 16107 163 3492 3569 16109
= 1 16106
spec 5760 17 5766
subst 16111 16105 16088 16112 16109
subst 16096 16105 16103 16110 16113
subst 16096 16103 16097 16104 16114
subst 16096 16097 15561 16102 16115
refl 16093
law 16117
subst 16095 16088 15561 16116 16118
+ 1 16090
= 16091 16120
refl 16089
law 16122
subst 16121 163 3492 3569 16123
subst 16092 16093 16083 16119 16124
* 142 25
+ 161 1098
= 16126 16127
* 282 8
+ 1063 1065
= 16129 16130
all 16131
spec 74 127 1891
spec 16132 5 16133
spec 16128 2488 16134
subst 16082 16089 16083 16125 16135
subst 16082 16083 16057 16087 16136
refl 16079
law 16138
subst 16081 16073 16057 16137 16139
+ 1 16076
= 16077 16141
= 16075 1
* 51 2488
+ 248 16144
+ 2683 14691
= 16146 1
+ 5 16144
+ 17 14691
= 16149 25
spec 56 2488 1891
refl 16148
law 16152
subst 16150 16144 2488 16151 16153
+ 1 14691
= 16146 16155
refl 16145
law 16157
subst 16156 248 5 14705 16158
subst 16147 16148 16062 16154 16159
spec 14712 2488 14718
subst 16143 16145 16062 16160 16161
refl 16074
law 16163
subst 16142 16072 16062 16162 16164
subst 16078 16079 16066 16140 16165
spec 14812 16062 14813
subst 16065 16074 16066 16166 16167
subst 16065 16066 16059 16071 16168
* 14085 7209
* 13470 16051
= 16171 14810
= 16051 1
* 15778 5
* 14085 17
= 16175 1
+ 248 69
+ 2683 436
= 16178 1
+ 5 69
+ 17 436
= 16181 25
refl 16180
law 16183
subst 16182 69 2488 2492 16184
= 16178 15586
refl 16177
law 16187
subst 16186 248 5 14705 16188
subst 16179 16180 16062 16185 16189
= 14792 14795
spec 13492 17 13493
spec 16191 5 16192
subst 16176 16177 16062 16190 16193
= 16051 4031
= 386 1
spec 8354 51 8355
= 1 14281
= 14281 1
= 14285 208
add0 17
law 16201
refl 15801
law 16203
subst 16200 15800 17 16202 16204
addS 17 0
law 16206
subst 16199 15801 183 16205 16207
refl 15796
law 16209
subst 16198 15796 183 16208 16210
subst 16196 15796 15778 16197 16211
refl 7209
law 16213
subst 16195 183 15778 16212 16214
subst 16173 16174 16062 16194 16215
refl 16170
law 16217
subst 16172 7209 16062 16216 16218
* 1 16051
= 16052 16220
subst 16221 386 14085 14296 16055
subst 16061 16170 16063 16219 16222
subst 16061 16063 16059 16169 16223
subst 16060 16050 16059 16224 16055
+ 5 3492
* 15778 16226
+ 17 1368
* 14085 16228
= 16229 1
+ 2488 15561
+ 16226 16231
+ 1373 15656
+ 16228 16233
= 16234 1
+ 3492 16231
+ 5 16236
+ 1368 16233
+ 17 16238
= 16239 25
= 16238 1
+ 2488 16083
+ 1368 15656
+ 1373 16243
= 16244 15274
refl 16242
law 16246
subst 16245 16083 16057 16087 16247
+ 1368 15274
+ 1373 15242
= 16249 16250
+ 884 8
+ 884 1
+ 5 16253
= 16252 16254
all 16255
spec 34 3492 1891
spec 16256 2488 16257
spec 16251 15561 16258
subst 16241 16242 16058 16248 16259
refl 16237
law 16261
subst 16240 16236 16058 16260 16262
+ 16228 1
+ 17 15242
= 16264 16265
spec 13233 3492 13234
spec 16266 16231 16267
subst 16235 16237 16059 16263 16268
* 51 16226
* 17 16226
+ 16270 16271
* 51 16228
* 127 16228
+ 16273 16274
= 16275 1
+ 16226 16271
+ 16228 16274
= 16278 16264
= 16274 1
+ 69 15692
* 127 1368
+ 436 16282
= 16283 1
+ 2488 15692
+ 1373 16282
= 16286 15274
= 16282 1
* 2488 127
spec 8093 127 8094
* 436 142
= 16291 2181
refl 15702
law 16293
subst 16292 69 2488 2492 16294
= 1 16291
spec 8103 127 8104
subst 16296 15702 15692 16297 16294
subst 16288 15702 16289 16295 16298
subst 16288 16289 15561 16290 16299
refl 16285
law 16301
subst 16287 15692 15561 16300 16302
+ 1 16282
= 16283 16304
refl 16281
law 16306
subst 16305 69 2488 2492 16307
subst 16284 16285 16231 16303 16308
* 127 25
+ 436 341
= 16310 16311
spec 14142 5 14143
spec 16312 3492 16313
subst 16280 16281 16231 16309 16314
refl 16277
law 16316
subst 16279 16271 16231 16315 16317
+ 1 16274
= 16275 16319
= 16273 1
+ 248 15365
* 51 1368
+ 2683 16323
= 16324 1
+ 5 15365
+ 17 16323
= 16327 25
spec 56 3492 1891
refl 16326
law 16330
subst 16328 15365 3492 16329 16331
+ 1 16323
= 16324 16333
refl 16322
law 16335
subst 16334 248 5 14705 16336
subst 16325 16326 16226 16332 16337
spec 14712 3492 14718
subst 16321 16322 16226 16338 16339
refl 16272
law 16341
subst 16320 16270 16226 16340 16342
subst 16276 16277 16232 16318 16343
spec 16191 16226 16192
subst 16230 16272 16232 16344 16345
subst 16230 16232 16059 16269 16346
* 15778 7223
* 14085 15896
= 16349 14792
= 15896 1
* 14085 5
* 13470 17
= 16353 1
+ 248 163
+ 2683 161
= 16356 1
+ 5 163
+ 17 161
= 16359 25
refl 16358
law 16361
subst 16360 163 3492 3569 16362
+ 1 161
= 16356 16364
refl 16355
law 16366
subst 16365 248 5 14705 16367
subst 16357 16358 16226 16363 16368
spec 14812 5 14813
subst 16354 16355 16226 16369 16370
= 15896 4031
refl 7223
law 16373
subst 16372 386 14085 14296 16374
subst 16351 16352 16226 16371 16375
refl 16348
law 16377
subst 16350 7223 16226 16376 16378
* 1 15896
= 16047 16380
refl 16041
law 16382
subst 16381 183 15778 16212 16383
subst 16049 16348 16227 16379 16384
subst 16049 16227 16059 16347 16385
subst 16049 16059 16050 16225 16386
subst 16049 16050 10003 16056 16387
subst 16048 16041 10003 16388 16383
* 11566 1
= 16390 15922
= 1 16044
= 16044 1
* 599 386
* 16394 10003
* 606 648
* 16396 11566
* 1 11566
= 16397 16398
spec 5124 386 5125
refl 16395
law 16401
subst 16399 16394 10003 16400 16402
= 1 16397
* 16396 1
* 606 658
= 16405 16406
spec 5156 386 5157
spec 16407 10003 16408
subst 16404 16395 16042 16409 16402
subst 16393 16395 15863 16403 16410
refl 16042
law 16412
subst 16392 16042 15863 16411 16413
refl 15864
law 16415
subst 16391 15863 16042 16414 16416
subst 16046 10003 16041 16389 16417
* 15896 1
* 10570 16419
* 16047 5123
= 16420 16421
* 10616 59
* 655 5045
= 16423 16424
all 16425
* 2562 59
* 1722 70
= 16427 16428
all 16429
all 16430
spec 442 183 1891
spec 16431 599 16432
spec 16426 7223 16433
spec 16422 15905 16434
subst 16040 16043 15864 16418 16435
refl 15926
law 16437
subst 16039 15926 15864 16436 16438
refl 15920
law 16440
subst 16038 15864 15926 16439 16441
subst 15925 15928 15911 16036 16442
+ 15917 1
= 15918 16444
refl 15916
law 16446
subst 16445 15862 15865 1891 16447
subst 15919 15920 15911 16443 16448
+ 15898 1
* 11567 16450
+ 15917 16014
= 16451 16452
* 15886 8
+ 15887 16020
= 16454 16455
all 16456
spec 74 10004 1891
spec 16457 15906 16458
spec 16453 1 16459
subst 15914 15916 15911 16449 16460
mp 15912 15913 16461
intro 16462
mp 15904 15908 16463
intro 16464
mp 15895 1891 16465
intro 16466
gen 16467
mp 15868 15884 16468
intro 16469
dne 16470
mp 15861 1891 16471
intro 16472
gen 16473
mp 15760 15852 16474
intro 16475
dne 16476
mp 15757 1891 16477
intro 16478
gen 16479
mp 465 1891 16480
intro 16481
dne 16482
intro 16483
intro 16484
intro 16485
intro 16486
gen 16487
gen 16488
gen 16489
gen 16490
mp 488 15747 16491
intro 16492
* 1192 69
= 16494 1
* 127 83
* 127 69
* 142 16497
= 16498 1
* 127 14235
* 161 163
= 1 16501
spec 5760 70 5766
refl 438
law 16504
subst 16502 438 16500 16503 16505
= 16498 1098
= 16497 1
* 17 163
= 1 16509
= 16509 1
= 16509 70
refl 14235
law 16513
subst 16512 70 4031 4039 16514
subst 16511 15690 15557 15711 16515
subst 16510 14235 15557 16516 16514
* 17 64
= 16088 1
* 1 69
= 16097 59
refl 16520
law 16522
subst 16521 69 2488 2492 16523
* 4031 5
spec 4035 5 4037
* 70 5
= 16105 4031
refl 16527
law 16529
subst 16528 70 4031 4039 16530
= 1 16105
spec 4049 5 4055
subst 16532 16527 16518 16533 16530
subst 16519 16527 16525 16531 16534
subst 16519 16525 16520 16526 16535
subst 16519 16520 15557 16524 16536
= 16497 341
refl 83
law 16539
subst 16538 59 64 4519 16540
subst 16508 16518 15557 16537 16541
subst 16508 15557 14235 16517 16542
refl 16496
law 16544
subst 16507 83 14235 16543 16545
subst 16499 16500 438 16506 16546
spec 14628 59 14629
subst 16495 16496 438 16547 16548
gen 16549
gen 16550
gen 16551
gen 16552
mp 443 16493 16553
intro 16554
* 17 15208
s 16556
= 7212 16557
imp 16558 89
all 16559
imp 16560 89
s 59
* 6 16562
= 16563 429
spec 16559 16562 1891
s 64
* 208 16566
* 1 1
* 1 16568
s 16569
= 16567 16570
* 6 5
s 16572
* 10249 16573
= 16574 1
+ 16568 16569
+ 16568 16576
+ 16568 16577
+ 1 16578
+ 1 16579
+ 1 16580
+ 51 16581
+ 51 16582
* 208 208
* 208 16584
s 16585
* 6 6
* 6 16587
s 16588
= 1 16589
= 16589 1
+ 16582 51
+ 427 428
+ 427 16593
+ 427 16594
+ 5 16595
+ 5 16596
+ 5 16597
+ 51 16598
+ 16599 51
= 16600 1
+ 16581 51
+ 51 16602
+ 16598 51
+ 51 16604
= 16605 319
= 16604 1
+ 51 16580
+ 1 16608
spec 14748 16580 14750
+ 16580 51
+ 1 16611
+ 16597 51
+ 5 16613
= 16614 8
= 16613 1
+ 51 16579
+ 1 16617
spec 14748 16579 14750
+ 16579 51
+ 1 16620
+ 16596 51
+ 5 16622
= 16623 8
= 16622 1
+ 51 16578
+ 1 16626
spec 14748 16578 14750
+ 16578 51
+ 1 16629
+ 16595 51
+ 5 16631
= 16632 8
= 16631 1
+ 51 16577
+ 16568 16635
+ 427 319
+ 427 1
+ 51 16638
= 16637 16639
+ 15208 8
+ 15208 1
+ 5 16642
= 16641 16643
all 16644
spec 34 16568 1891
spec 16645 51 16646
spec 16640 16577 16647
+ 16577 51
+ 16568 16649
+ 16594 51
+ 427 16651
= 16652 16638
= 16651 1
+ 51 16576
+ 16568 16655
spec 16640 16576 16647
+ 16576 51
+ 16568 16658
+ 16593 51
+ 427 16660
= 16661 16638
= 16660 1
+ 51 16569
+ 16568 16664
spec 16640 16569 16647
+ 16569 51
+ 16568 16667
+ 428 51
+ 427 16669
= 16670 16638
+ 428 1
+ 1 428
= 16672 16673
spec 15 16569 1891
spec 16674 51 16675
refl 16668
law 16677
subst 16671 16667 16664 16676 16678
+ 16593 1
+ 427 16672
= 16680 16681
+ 15208 5
+ 16683 1
= 16684 16641
all 16685
spec 23 16568 1891
spec 16686 16569 16687
spec 16682 51 16688
subst 16663 16668 16665 16679 16689
subst 16663 16665 16655 16666 16690
refl 16659
law 16692
subst 16662 16658 16655 16691 16693
+ 16594 1
+ 427 16680
= 16695 16696
spec 16686 16576 16687
spec 16697 51 16698
subst 16654 16659 16656 16694 16699
subst 16654 16656 16635 16657 16700
refl 16650
law 16702
subst 16653 16649 16635 16701 16703
+ 16595 1
+ 427 16695
= 16705 16706
spec 16686 16577 16687
spec 16707 51 16708
subst 16634 16650 16636 16704 16709
subst 16634 16636 16626 16648 16710
refl 16630
law 16712
subst 16633 16629 16626 16711 16713
+ 16596 1
+ 5 16705
= 16715 16716
spec 22 16578 13275
spec 16717 51 16718
subst 16625 16630 16627 16714 16719
subst 16625 16627 16617 16628 16720
refl 16621
law 16722
subst 16624 16620 16617 16721 16723
+ 16597 1
+ 5 16715
= 16725 16726
spec 22 16579 13275
spec 16727 51 16728
subst 16616 16621 16618 16724 16729
subst 16616 16618 16608 16619 16730
refl 16612
law 16732
subst 16615 16611 16608 16731 16733
+ 16598 1
+ 5 16725
= 16735 16736
spec 22 16580 13275
spec 16737 51 16738
subst 16607 16612 16609 16734 16739
subst 16607 16609 16582 16610 16740
refl 16603
law 16742
subst 16606 16602 16582 16741 16743
+ 16599 1
+ 51 16735
= 16745 16746
spec 15257 16581 15258
spec 16747 51 16748
subst 16601 16603 16583 16744 16749
s 16582
= 1 16600
+ 16582 0
s 16753
+ 16599 0
s 16755
= 16756 208
add0 16582
law 16758
refl 16754
law 16760
subst 16757 16753 16582 16759 16761
addS 16582 0
law 16763
subst 16601 16754 16751 16762 16764
refl 16592
law 16766
subst 16752 16592 16751 16765 16767
= 16589 208
= 16588 1
+ 1 16568
+ 1 16771
+ 51 16772
* 319 16773
+ 5 427
+ 5 16775
+ 51 16776
* 13488 16777
= 16778 1
+ 1 16577
+ 16773 16780
+ 5 16594
+ 16777 16782
= 16783 1
+ 16772 16780
+ 51 16785
+ 16776 16782
+ 51 16787
= 16788 319
= 16787 1
+ 16771 16780
+ 1 16791
+ 16775 16782
+ 5 16793
= 16794 8
= 16793 1
+ 16568 16780
+ 1 16797
+ 427 16782
+ 5 16799
= 16800 8
+ 427 8
+ 5 16638
= 16802 16803
spec 16645 1 16646
spec 16804 16577 16805
refl 16798
law 16807
subst 16801 16797 16579 16806 16808
+ 16775 1
= 16810 16803
spec 22 16568 13275
spec 16811 16780 16812
subst 16796 16798 16580 16809 16813
refl 16792
law 16815
subst 16795 16791 16580 16814 16816
+ 16776 1
+ 5 16810
= 16818 16819
spec 22 16771 13275
spec 16820 16780 16821
subst 16790 16792 16581 16817 16822
refl 16786
law 16824
subst 16789 16785 16581 16823 16825
+ 16777 1
+ 51 16818
= 16827 16828
spec 15257 16772 15258
spec 16829 16780 16830
subst 16784 16786 16582 16826 16831
* 51 16773
* 1 16773
+ 16833 16834
* 51 16777
* 5 16777
+ 16836 16837
= 16838 1
+ 16773 16834
+ 16777 16837
= 16841 16827
= 16837 1
* 1 16772
+ 52 16844
* 5 16776
+ 13325 16846
= 16847 1
+ 1 16844
+ 5 16846
= 16850 8
= 16846 1
* 1 16771
+ 16568 16853
* 5 16775
+ 427 16855
= 16856 16638
* 5 8
+ 427 59
= 16858 16859
spec 73 1 13378
spec 16860 16568 16861
refl 16854
law 16863
subst 16857 16853 16576 16862 16864
spec 16860 16771 16861
subst 16852 16854 16577 16865 16866
refl 16849
law 16868
subst 16851 16844 16577 16867 16869
+ 1 16846
= 16847 16871
refl 16845
law 16873
subst 16872 52 1 13386 16874
subst 16848 16849 16780 16870 16875
spec 13393 16772 13394
subst 16843 16845 16780 16876 16877
refl 16840
law 16879
subst 16842 16834 16780 16878 16880
+ 1 16837
= 16838 16882
= 16836 1
* 51 16772
+ 15362 16885
* 51 16776
+ 15362 16887
= 16888 1
+ 51 16885
+ 51 16887
= 16891 319
= 16887 1
* 51 16771
+ 55 16894
* 51 16775
+ 248 16896
= 16897 1
+ 1 16894
+ 5 16896
= 16900 8
= 16896 1
* 51 16568
+ 55 16903
* 51 427
+ 248 16905
= 16906 1
+ 1 16903
+ 5 16905
= 16909 8
spec 56 16568 1891
refl 16908
law 16912
subst 16910 16903 16568 16911 16913
+ 1 16905
= 16906 16915
refl 16904
law 16917
subst 16916 55 1 13858 16918
subst 16907 16908 16771 16914 16919
spec 14716 1 14717
spec 14715 16568 16921
subst 16902 16904 16771 16920 16922
refl 16899
law 16924
subst 16901 16894 16771 16923 16925
+ 1 16896
= 16897 16927
refl 16895
law 16929
subst 16928 55 1 13858 16930
subst 16898 16899 16772 16926 16931
spec 14715 16771 16921
subst 16893 16895 16772 16932 16933
refl 16890
law 16935
subst 16892 16885 16772 16934 16936
+ 1 16887
= 16888 16938
refl 16886
law 16940
subst 16939 15362 51 15377 16941
subst 16889 16890 16773 16937 16942
spec 15384 16772 15385
subst 16884 16886 16773 16943 16944
refl 16835
law 16946
subst 16883 16833 16773 16945 16947
subst 16839 16840 16781 16881 16948
spec 13492 1 13493
spec 13491 16773 16950
subst 16779 16835 16781 16949 16951
subst 16779 16781 16582 16832 16952
* 319 16584
* 13488 16587
= 16955 13489
= 16587 1
* 319 319
* 13488 13488
= 16959 1
+ 319 16771
spec 15256 16771 15819
* 1 319
+ 15382 16963
* 51 13488
* 5 13488
+ 16965 16966
= 16967 1
+ 319 16963
+ 13488 16966
= 16970 15255
= 16966 1
+ 52 16568
+ 13325 427
+ 1 427
= 16974 16975
refl 16973
law 16977
subst 16976 52 1 13386 16978
spec 13393 1 13394
subst 16972 16973 16771 16979 16980
refl 16969
law 16982
subst 16971 16963 16771 16981 16983
+ 1 16966
= 16967 16985
= 16965 1
+ 15362 248
= 16988 1
+ 51 55
+ 51 248
= 16991 319
refl 16990
law 16993
subst 16992 55 1 13858 16994
+ 1 248
= 16988 16996
refl 15383
law 16998
subst 16997 15362 51 15377 16999
subst 16989 16990 319 16995 17000
spec 15384 1 15385
subst 16987 15383 319 17001 17002
refl 16964
law 17004
subst 16986 15382 319 17003 17005
subst 16968 16969 16961 16984 17006
spec 13491 319 16950
subst 16960 16964 16961 17007 17008
subst 16960 16961 16773 16962 17009
* 319 208
* 13488 6
= 17012 13489
refl 17011
law 17014
subst 17013 208 319 15841 17015
* 1 6
= 16587 17017
refl 16584
law 17019
subst 17018 208 319 15841 17020
subst 16957 17011 16958 17016 17021
subst 16957 16958 16773 17010 17022
refl 16954
law 17024
subst 16956 16584 16773 17023 17025
* 1 16587
= 16588 17027
refl 16585
law 17029
subst 17028 208 319 15841 17030
subst 16770 16954 16774 17026 17031
subst 16770 16774 16582 16953 17032
refl 16586
law 17034
subst 16769 16585 16582 17033 17035
subst 16591 16751 16592 16768 17036
subst 16591 16592 16583 16750 17037
subst 16590 16586 16583 17038 17035
+ 51 319
+ 51 16771
* 17040 17041
+ 51 13488
+ 51 16775
* 17043 17044
= 17045 1
+ 1 16780
+ 51 17047
+ 17041 17048
+ 5 16782
+ 51 17050
+ 17044 17051
= 17052 1
+ 16771 17048
+ 51 17054
+ 16775 17051
+ 51 17056
= 17057 319
= 17056 1
+ 16568 17048
+ 1 17060
+ 427 17051
+ 5 17062
= 17063 8
= 17062 1
+ 16568 17047
+ 51 17066
+ 427 17050
+ 51 17068
= 17069 319
= 17068 1
spec 16804 16780 16805
subst 17071 16798 16580 16809 17072
refl 17067
law 17074
subst 17070 17066 16580 17073 17075
spec 16640 17047 16647
subst 17065 17067 16608 17076 17077
refl 17061
law 17079
subst 17064 17060 16608 17078 17080
spec 16811 17048 16812
subst 17059 17061 16609 17081 17082
subst 17059 16609 16582 16610 17083
refl 17055
law 17085
subst 17058 17054 16582 17084 17086
+ 17044 1
+ 51 16810
= 17088 17089
spec 15257 16771 15258
spec 17090 17048 17091
subst 17053 17055 16583 17087 17092
* 51 17041
* 319 17041
+ 17094 17095
* 51 17044
* 13488 17044
+ 17097 17098
= 17099 1
+ 17041 17095
+ 17044 17098
= 17102 17088
= 17098 1
+ 1 16576
+ 17041 17105
+ 5 16593
+ 17044 17107
= 17108 1
+ 16771 17105
+ 51 17110
+ 16775 17107
+ 51 17112
= 17113 319
= 17112 1
+ 16568 17105
+ 1 17116
+ 427 17107
+ 5 17118
= 17119 8
spec 16804 16576 16805
refl 17117
law 17122
subst 17120 17116 16780 17121 17123
spec 16811 17105 16812
subst 17115 17117 17047 17124 17125
refl 17111
law 17127
subst 17114 17110 17047 17126 17128
spec 17090 17105 17091
subst 17109 17111 17048 17129 17130
* 1 17041
+ 17094 17132
* 5 17044
+ 17097 17134
= 17135 1
+ 17041 17132
+ 17044 17134
= 17138 17088
= 17134 1
+ 52 16853
+ 13325 16855
= 17142 1
+ 1 16853
+ 5 16855
= 17145 8
refl 17144
law 17147
subst 17146 16853 16576 16862 17148
+ 1 16855
= 17142 17150
refl 17141
law 17152
subst 17151 52 1 13386 17153
subst 17143 17144 17105 17149 17154
spec 13393 16771 13394
subst 17140 17141 17105 17155 17156
refl 17137
law 17158
subst 17139 17132 17105 17157 17159
+ 1 17134
= 17135 17161
= 17097 1
+ 15362 16894
+ 15362 16896
= 17165 1
+ 51 16894
+ 51 16896
= 17168 319
refl 17167
law 17170
subst 17169 16894 16771 16923 17171
= 17165 16927
refl 17164
law 17174
subst 17173 15362 51 15377 17175
subst 17166 17167 17041 17172 17176
spec 15384 16771 15385
subst 17163 17164 17041 17177 17178
refl 17133
law 17180
subst 17162 17094 17041 17179 17181
subst 17136 17137 17106 17160 17182
spec 13491 17041 16950
subst 17104 17133 17106 17183 17184
subst 17104 17106 17048 17131 17185
refl 17101
law 17187
subst 17103 17095 17048 17186 17188
+ 1 17098
= 17099 17190
refl 17096
law 17192
subst 17191 17094 17041 17179 17193
subst 17100 17101 17049 17189 17194
* 17043 1
+ 55 13489
= 17196 17197
spec 13492 319 13493
spec 17198 17041 17199
subst 17046 17096 17049 17195 17200
subst 17046 17049 16583 17093 17201
* 208 1
s 17203
* 17040 17204
* 17043 16573
= 17206 17196
= 16573 1
+ 16771 51
+ 16775 51
= 17210 1
+ 51 16568
+ 1 17212
spec 14748 16568 14750
+ 16568 51
+ 1 17215
+ 427 51
+ 5 17217
= 17218 8
= 16638 16975
spec 15 16568 1891
spec 17220 51 17221
refl 17216
law 17223
subst 17219 17215 17212 17222 17224
spec 16811 51 16812
subst 17211 17216 17213 17225 17226
subst 17211 17213 17041 17214 17227
s 16771
= 1 17210
+ 16771 0
s 17231
+ 16775 0
s 17233
= 17234 208
add0 16771
law 17236
refl 17232
law 17238
subst 17235 17231 16771 17237 17239
addS 16771 0
law 17241
subst 17211 17232 17229 17240 17242
refl 17209
law 17244
subst 17230 17209 17229 17243 17245
= 16573 208
= 16572 1
* 319 1
* 13488 5
= 17250 1
+ 55 16568
+ 248 427
= 17253 16975
refl 17252
law 17255
subst 17254 55 1 13858 17256
spec 13491 1 16950
subst 17251 17252 16771 17257 17258
= 16572 64
refl 17203
law 17261
subst 17260 208 319 15841 17262
subst 17248 17249 16771 17259 17263
refl 17204
law 17265
subst 17247 17203 16771 17264 17266
subst 17208 17229 17209 17246 17267
subst 17208 17209 17041 17228 17268
refl 17205
law 17270
subst 17207 17204 17041 17269 17271
* 1 16573
= 16574 17273
s 208
= 10249 1
+ 319 51
+ 13488 51
= 17278 1
+ 51 15823
+ 51 15794
= 17281 319
refl 17280
law 17283
subst 17282 15823 319 15825 17284
spec 15256 51 15819
subst 17279 17280 17040 17285 17286
s 319
= 1 17278
+ 319 0
s 17290
+ 13488 0
s 17292
= 17293 208
add0 319
law 17295
refl 17291
law 17297
subst 17294 17290 319 17296 17298
addS 319 0
law 17300
subst 17279 17291 17288 17299 17301
refl 17277
law 17303
subst 17289 17277 17288 17302 17304
= 10249 208
refl 17275
law 17307
subst 17306 208 319 15841 17308
subst 17276 17288 17277 17305 17309
subst 17276 17277 17040 17287 17310
* 17275 17204
refl 17312
law 17313
subst 17274 17275 17040 17311 17314
subst 16575 17205 17042 17272 17315
subst 16575 17042 16583 17202 17316
subst 16575 16583 16586 17039 17317
subst 16571 208 5 9281 17318
mp 16564 16565 17319
intro 17320
mp 16561 1891 17321
intro 17322
gen 17323
mp 211 9274 17324
intro 17325
dne 17326
intro 17327
gen 17328
mp 435 16555 17329
intro 17330
spec 213 1 1891
mp 207 17332 7482
intro 17333
gen 17334
mp 426 17331 17335
intro 17336
imp 413 89
all 17338
= 11955 17
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 703 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
* 208 5
spec 403 17350 1891
spec 17349 17 17351
imp 711 89
all 17353
imp 17354 89
spec 17353 1 1891
imp 11962 711
* 468 1
+ 17358 5
= 17359 599
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 9706 17364
imp 17365 89
imp 17366 9715
all 17367
= 406 606
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
imp 272 17373
imp 17374 89
= 606 274
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 272 17380
imp 17381 89
imp 17375 17382
all 17383
all 17384
spec 417 127 1891
spec 17385 17 17386
spec 17368 5 17387
spec 17357 1 17388
mp 413 17389 1891
mp 281 17356 17390
intro 17391
mp 17355 1891 17392
intro 17393
gen 17394
mp 17339 17352 17395
intro 17396
dne 17397
gen 17398
gen 17399
gen 17400
mp 424 17337 17401
intro 17402
mp 412 1891 12101
intro 17404
dne 17405
mp 272 1891 17406
mp 410 1891 1891
intro 17408
intro 17409
mp 412 1891 17410
intro 17411
dne 17412
spec 551 1 1891
= 1 12114
subst 17415 406 142 1891 12122
subst 7188 406 274 12123 17416
mp 275 17414 17417
intro 17418
mp 553 1891 17419
intro 17420
gen 17421
mp 409 17413 17422
intro 17423
dne 17424
mp 278 17407 17425
intro 17426
intro 17427
gen 17428
gen 17429
gen 17430
gen 17431
mp 418 17403 17432
intro 17433
= 392 183
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
imp 390 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 402 17444
all 17445
= 9286 0
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 9285 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
ind 402
+ 58 0
= 17458 0
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
imp 323 17463
imp 17464 89
spec 17454 0 1891
mp 323 1891 15762
* 208 0
+ 17468 0
= 17469 0
spec 17460 0 1891
* 6 0
+ 17472 0
= 17473 1
mul0 208
law 17475
add0 17468
law 17477
subst 17474 17468 0 17476 17478
mp 17470 17471 17479
intro 17480
mp 17462 17467 17481
intro 17482
mp 17465 17466 17483
intro 17484
mp 17456 17457 17485
+ 658 5
= 17487 386
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
imp 6468 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
mp 396 1891 1891
intro 17498
intro 17499
mp 398 1891 17500
intro 17501
dne 17502
+ 12153 5
= 17504 648
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
imp 9312 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
= 6 386
imp 17515 89
= 9947 648
imp 17517 89
all 17518
imp 17519 89
+ 658 183
= 17521 386
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 17520 17526
imp 17527 89
spec 17512 6 1891
imp 15793 89
= 9952 5
imp 17531 89
all 17532
imp 17533 89
imp 17530 17534
imp 2801 17535
spec 225 6 1891
spec 17536 386 17537
mp 11301 17538 1891
mp 17516 17539 1891
mp 17520 1891 17540
+ 391 6
= 17542 183
spec 17523 1 1891
+ 655 183
= 17545 1
s 392
s 12144
= 17548 208
refl 17547
law 17550
subst 17549 392 17 1891 17551
addS 391 5
law 17553
subst 17546 17547 183 17552 17554
mp 17543 17544 17555
intro 17556
mp 17525 17541 17557
intro 17558
mp 17528 17529 17559
intro 17560
mp 17514 1891 17561
intro 17562
+ 658 0
= 17564 386
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 7129 17569
imp 17570 89
spec 17512 0 1891
spec 323 127 1891
mp 7129 1891 17573
* 386 208
+ 17575 0
= 17576 183
spec 17566 208 1891
+ 12563 0
= 17579 1
+ 391 386
= 12408 1
+ 64 1
+ 64 183
= 17583 17584
= 1 648
= 1 183
refl 6
law 17588
subst 17587 6 386 1891 17589
refl 386
law 17591
subst 17586 386 6 17590 17592
+ 58 6
refl 17594
law 17595
subst 17585 6 386 17593 17596
subst 17582 17542 183 17555 17597
mulS 386 1
law 17599
add0 17575
law 17601
subst 17580 17575 17581 17600 17602
subst 17580 17581 183 17598 17603
mp 17577 17578 17604
intro 17605
mp 17568 17574 17606
intro 17607
mp 17571 17572 17608
intro 17609
mp 17514 1891 17610
intro 17611
mp 17516 17563 17612
intro 17613
dne 17614
mp 17514 1891 17615
intro 17616
gen 17617
mp 395 17503 17618
intro 17619
dne 17620
intro 17621
mp 398 1891 12299
intro 17623
dne 17624
mp 390 17622 17625
mp 17497 1891 17626
intro 17627
gen 17628
mp 401 1891 17629
intro 17630
dne 17631
intro 17632
gen 17633
mp 17446 17486 17634
gen 17635
mp 404 17434 17636
intro 17637
= 8 386
imp 17639 89
all 17640
imp 17641 89
imp 17642 371
imp 332 17643
all 17644
imp 17645 375
imp 17646 89
imp 17647 89
imp 332 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 383 17653
all 17654
imp 944 371
imp 332 17656
all 17657
imp 17658 215
imp 17659 89
imp 17660 89
imp 332 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
ind 383
= 59 183
imp 17668 89
all 17669
imp 17670 89
imp 944 17671
imp 332 17672
all 17673
imp 117 89
imp 17674 17675
imp 17676 89
imp 17677 89
imp 323 17678
imp 17679 89
spec 17664 208 1891
spec 196 0 1891
spec 7134 1 7135
spec 7133 0 17683
mp 332 17684 1891
mp 944 17685 1891
mp 1391 17682 17686
intro 17687
dne 17688
intro 17689
intro 17690
gen 17691
mp 17674 1891 17692
mp 117 17693 11937
intro 17694
mp 17677 17467 17695
intro 17696
mp 17680 17681 17697
intro 17698
mp 17666 17667 17699
= 8 648
imp 17701 89
all 17702
imp 17703 89
imp 17704 371
imp 332 17705
all 17706
imp 722 89
imp 17707 17708
imp 17709 89
imp 17710 89
imp 332 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
* 5 183
= 319 17717
imp 17718 89
all 17719
imp 17720 89
* 17 386
= 59 17722
imp 17723 89
all 17724
imp 17725 89
imp 17642 17726
imp 332 17727
all 17728
= 128 17717
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 17729 17734
imp 17735 89
imp 17736 89
imp 17721 17737
imp 17738 89
spec 17714 17017 1891
spec 339 1 1891
spec 338 6 17741
mp 332 17742 1891
spec 323 5 1891
mp 7502 17743 17744
mp 17721 1891 17745
imp 17587 89
spec 2500 183 2502
imp 451 503
imp 332 17749
spec 17750 1 1891
mp 332 17751 1891
spec 354 17 6469
spec 224 183 12660
mp 17642 17754 1891
mp 17747 17755 1891
mp 390 17753 17756
mp 367 17752 17757
mp 371 17748 17758
mp 17726 1891 17759
intro 17760
= 64 17717
spec 17724 5 1891
= 4031 17722
subst 2150 1 183 1891 2170
* 1 386
= 391 17766
spec 66 183 1891
spec 17767 5 17768
subst 17764 183 1 17765 17769
mp 17762 17763 17770
intro 17771
mp 17726 1891 17772
intro 17773
mp 17747 17761 17774
intro 17775
dne 17776
intro 17777
intro 17778
gen 17779
mp 17729 1891 17780
= 8 17717
imp 17782 89
all 17783
imp 17784 89
spec 9481 1 9482
spec 12808 17017 17786
mp 136 17787 1891
spec 362 1 1891
spec 361 6 17789
mp 7502 17790 17744
mp 17785 17788 17791
mp 17733 17781 17792
intro 17793
mp 17736 17746 17794
intro 17795
mp 17739 17740 17796
intro 17797
intro 17798
mp 136 1891 1891
intro 17800
intro 17801
mp 376 1891 17802
intro 17803
dne 17804
mp 136 17799 17805
intro 17806
mp 374 1891 1891
intro 17808
intro 17809
mp 376 1891 17810
intro 17811
dne 17812
mp 374 17807 17813
intro 17814
mp 377 1891 1891
intro 17816
intro 17817
mp 379 1891 17818
intro 17819
dne 17820
mp 377 17815 17821
intro 17822
mp 379 1891 11267
intro 17824
dne 17825
mp 332 17823 17826
intro 17827
mp 380 17828 1891
mp 17716 1891 17829
intro 17830
gen 17831
mp 382 1891 17832
intro 17833
dne 17834
intro 17835
gen 17836
mp 17655 17700 17837
gen 17838
mp 385 17638 17839
intro 17840
+ 2335 1
= 17842 69
imp 17843 89
all 17844
imp 17845 89
= 25 2335
imp 17847 89
all 17848
imp 17849 89
= 128 14130
imp 17851 89
all 17852
imp 17853 89
+ 14130 1
= 17855 5
imp 17856 89
all 17857
imp 17858 89
imp 17859 136
imp 17854 17860
spec 12809 13325 12810
spec 17861 59 17862
= 5 13325
spec 12663 13325 12664
= 1 2335
refl 13325
law 17867
subst 17866 13325 5 13350 17868
mp 17864 17865 17869
mp 17850 17863 17870
= 17855 163
imp 17872 89
all 17873
imp 17874 89
imp 332 17875
imp 6366 17876
= 162 1096
imp 17878 89
all 17879
imp 17880 89
imp 123 17881
imp 12857 17882
all 17883
= 5929 163
imp 17885 89
all 17886
imp 17887 89
imp 123 17888
imp 7178 17889
all 17890
all 17891
spec 172 5 1891
spec 17892 5 17893
spec 17884 51 17894
spec 17877 1 17895
mp 6362 17896 6377
mp 332 17897 1891
mp 17846 17871 17898
intro 17899
gen 17900
gen 17901
mp 363 17841 17902
intro 17903
+ 15796 1
= 17905 15794
imp 17906 89
all 17907
imp 17908 89
= 8815 18
imp 17910 89
all 17911
imp 17912 89
imp 17913 12806
all 17914
spec 181 5 1891
spec 17915 1 17916
spec 179 51 17917
= 184 15794
imp 17919 89
all 17920
imp 17921 89
= 17905 183
imp 17923 89
all 17924
imp 17925 89
+ 14281 1
= 17927 386
imp 17928 89
all 17929
imp 17930 89
= 17927 5
imp 17932 89
all 17933
imp 17934 89
imp 2801 17935
imp 17931 17936
+ 13500 1
= 17938 17
imp 17939 89
all 17940
imp 17941 89
= 17938 5
imp 17943 89
all 17944
imp 17945 89
imp 123 17946
imp 17942 17947
all 17948
spec 140 15794 1891
spec 17949 6 17950
spec 17937 15823 17951
= 15794 6
imp 15798 17935
spec 125 15794 1891
spec 17954 6 17955
subst 17587 6 13488 15812 17589
subst 15798 13488 6 17957 15795
mp 17953 17956 17958
mp 17926 17952 17959
= 7 15794
imp 17961 89
all 17962
imp 17963 89
imp 201 2801
imp 7196 17965
spec 2814 208 2815
spec 17966 15823 17967
mp 188 17968 1891
= 208 15823
imp 15822 201
spec 125 208 1891
spec 17971 15823 17972
subst 15826 15823 319 15825 15839
subst 15822 319 15823 17974 15841
mp 17970 17973 17975
mp 17964 17969 17976
mp 17922 17960 17977
mp 17909 17918 17978
intro 17979
gen 17980
gen 17981
mp 356 17904 17982
intro 17983
* 127 64
= 17985 69
spec 3924 64 1891
* 142 2488
= 17988 1
* 341 5
* 1096 17
= 17991 4031
refl 17990
law 17993
subst 17992 341 17 1891 17994
= 1 17991
spec 4052 5 6293
subst 17996 17990 17985 17997 17994
subst 17989 17990 69 17995 17998
mp 17986 17987 17999
intro 18000
mp 3926 1891 18001
intro 18002
gen 18003
mp 344 1891 18004
intro 18005
dne 18006
intro 18007
gen 18008
gen 18009
gen 18010
mp 353 17984 18011
intro 18012
+ 15362 1
= 18014 69
imp 18015 89
all 18016
imp 18017 89
= 319 15362
imp 18019 89
all 18020
imp 18021 89
= 18014 5
imp 18023 89
all 18024
imp 18025 89
imp 18026 332
imp 18022 18027
spec 7134 15362 7135
spec 18028 59 18029
= 51 15362
= 51 1
imp 18032 332
spec 125 51 1891
spec 18033 15362 18034
= 1 15362
refl 15362
law 18037
subst 18036 15362 51 15377 18038
mp 18031 18035 18039
mp 18022 18030 18040
= 18014 163
imp 18042 89
all 18043
imp 18044 89
imp 332 18045
imp 580 18046
= 4481 1096
imp 18048 89
all 18049
imp 18050 89
imp 123 18051
imp 447 18052
all 18053
spec 12882 5 12883
spec 18054 51 18055
spec 18047 1 18056
mp 328 18057 1891
mp 332 18058 1891
mp 18018 18041 18059
intro 18060
intro 18061
gen 18062
gen 18063
mp 340 18013 18064
intro 18065
gen 7508
mp 324 18066 18067
intro 18068
= 51 255
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 253 18074
imp 18075 89
= 51 274
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 272 18081
imp 18082 89
s 4044
+ 18084 1
= 18085 288
imp 18086 89
all 18087
imp 18088 89
+ 293 4044
= 51 18090
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 18089 18095
imp 18096 89
imp 18083 18097
imp 266 18098
all 18099
all 18100
imp 18076 89
imp 18101 18102
imp 18103 89
imp 18104 89
imp 18076 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
spec 315 51 1891
s 15362
= 247 18112
imp 18113 89
all 18114
imp 18115 89
* 1 18112
+ 18117 51
= 51 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18116 18123
imp 18124 89
* 183 51
s 18126
= 7 18127
imp 18128 89
all 18129
imp 18130 89
* 1 18127
+ 18132 5
= 51 18133
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 18131 18138
imp 18139 89
s 3492
+ 18141 1
* 286 51
s 18143
= 18142 18144
imp 18145 89
all 18146
imp 18147 89
* 1 18144
+ 18149 3492
= 51 18150
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
imp 18148 18155
imp 18156 89
imp 18140 18157
imp 266 18158
all 18159
all 18160
imp 18125 89
imp 18161 18162
imp 18163 89
imp 18164 89
imp 18125 18165
imp 18166 89
spec 18108 51 1891
+ 246 0
= 18169 18112
spec 18114 0 1891
= 18169 1
+ 51 51
= 1 18112
= 18112 1
= 1 18173
= 18173 1
+ 51 0
s 18178
= 18179 208
add0 51
law 18181
refl 18179
law 18183
subst 18180 18178 51 18182 18184
addS 51 0
law 18186
subst 18177 18179 246 18185 18187
refl 18173
law 18189
subst 18176 18173 246 18188 18190
= 18112 208
refl 18112
law 18193
subst 18192 15362 51 15377 18194
subst 18175 246 18173 18191 18195
subst 18174 18112 18173 18196 18194
+ 18173 0
add0 18173
law 18199
= 18169 4526
refl 18169
law 18202
subst 18201 246 18173 18191 18203
subst 18172 18198 18173 18200 18204
subst 18172 18173 18112 18197 18205
mp 18170 18171 18206
intro 18207
mp 18116 1891 18208
* 0 18112
+ 18210 51
= 51 18211
spec 18120 0 1891
= 1 18211
= 18211 1
+ 0 51
spec 3 51 1891
= 18211 15823
= 18210 1
* 0 18173
spec 49 18173 1891
= 18210 48
refl 18210
law 18223
subst 18222 18112 18173 18196 18224
subst 18219 18220 0 18221 18225
refl 18211
law 18227
subst 18218 18210 0 18226 18228
subst 18215 18216 51 18217 18229
subst 18214 18211 51 18230 18228
mp 18212 18213 18231
intro 18232
mp 18122 18209 18233
intro 18234
mp 18125 1891 18235
mp 18161 1891 11357
mp 18125 18237 18235
intro 18238
mp 18164 18236 18239
intro 18240
mp 18167 18168 18241
intro 18242
mp 18110 18111 18243
intro 18244
gen 18245
mp 318 18069 18246
intro 18247
imp 132 89
= 236 235
= 235 4599
imp 18251 6516
imp 15767 18252
= 4599 236
imp 18254 1207
imp 12806 18255
all 18256
spec 241 5 1891
spec 18257 17 18258
spec 18253 1 18259
imp 17708 451
spec 221 17 1891
spec 18261 5 18262
mp 18249 18263 1891
mp 462 18260 18264
* 127 6
= 1 18266
refl 235
law 18268
subst 18267 235 236 1891 18269
mp 18250 18265 18270
subst 992 5 17 18271 2279
mp 37 1891 18272
intro 18273
= 4599 235
imp 18275 6073
imp 147 18276
= 5003 236
imp 18278 7044
imp 8834 18279
all 18280
spec 241 17 1891
spec 18281 5 18282
spec 18277 1 18283
mp 132 18284 1891
mp 237 18285 1891
mp 37 1891 18286
intro 18287
mp 18249 18274 18288
intro 18289
dne 18290
intro 18291
gen 18292
gen 18293
gen 18294
mp 245 18248 18295
intro 18296
= 17017 0
= 142 143
= 1 13504
refl 6808
law 18301
subst 18300 6808 127 6810 18302
subst 18299 0 1 7480 18303
subst 2893 128 17 1891 18304
intro 18305
= 17583 0
= 5409 0
imp 18308 206
spec 233 64 1891
spec 18309 1 18310
+ 2488 5
= 18312 1
= 1 17717
mulS 1 5
law 18315
refl 17017
law 18317
subst 18314 17017 17583 18316 18318
subst 18313 17017 0 1891 18319
mp 18307 18311 18320
mp 206 18306 18321
intro 18322
+ 18266 17017
+ 18266 0
= 18324 18325
+ 1 17717
= 18327 4526
= 17717 0
imp 18328 18329
+ 1 17722
= 18331 13
= 17722 5
imp 18332 18333
all 18334
spec 46 17017 1891
spec 18335 0 18336
spec 18330 18266 18337
* 142 183
+ 18339 17717
= 18340 1
* 128 6
* 8696 183
= 18343 1
* 17 6
* 127 183
= 18346 1
+ 18339 0
= 1 18348
add0 18266
law 18350
refl 18325
law 18352
subst 18349 18325 18266 18351 18353
= 1 18339
refl 18266
law 18356
subst 18355 18266 18345 1891 18357
subst 18347 18266 18325 18354 18358
* 1 183
= 18343 18360
refl 18342
law 18362
subst 18361 128 17 1891 18363
subst 18344 18345 18325 18359 18364
+ 3492 127
+ 64 18366
+ 1 18367
= 1 18343
* 8353 13488
+ 5 142
* 18371 15778
= 18372 1
+ 1 64
+ 18374 18366
+ 16062 1
+ 5 5409
= 18376 18377
spec 22 64 13275
spec 18378 18366 18379
* 1 13488
* 127 13488
+ 18381 18382
* 5 15778
* 142 15778
+ 18384 18385
= 18386 1
+ 18374 18382
+ 16062 18385
= 18389 18376
= 18385 1
+ 127 3492
spec 7973 3492 7974
+ 14130 163
+ 2381 161
= 18395 1
+ 127 163
+ 142 161
= 18398 143
refl 18397
law 18400
subst 18399 163 3492 3569 18401
= 18395 16364
spec 53 127 1891
refl 18394
law 18405
subst 18403 14130 127 18404 18406
subst 18396 18397 18392 18402 18407
* 142 319
+ 2381 1098
= 18409 18410
spec 16132 51 16133
spec 18411 5 18412
subst 18391 18394 18392 18408 18413
subst 18391 18392 18366 18393 18414
refl 18388
law 18416
subst 18390 18382 18366 18415 18417
+ 1 18385
= 18386 18419
= 18384 1
+ 52 64
+ 13325 2488
+ 1 2488
= 18423 18424
refl 18422
law 18426
subst 18425 52 1 13386 18427
spec 13393 5 13394
subst 18421 18422 18374 18428 18429
refl 18383
law 18431
subst 18420 18381 18374 18430 18432
subst 18387 18388 18375 18418 18433
* 18371 1
+ 59 1098
= 18435 18436
spec 79 127 13404
spec 18437 13488 18438
subst 18373 18383 18375 18434 18439
subst 18373 18375 18368 18380 18440
* 8353 6
* 18371 183
= 18443 18435
refl 18442
law 18445
subst 18444 6 13488 15812 18446
spec 7973 1 7974
subst 18361 128 8353 18448 18363
subst 18344 18442 18370 18447 18449
subst 18344 18370 18368 18441 18450
subst 18369 18342 18368 18451 18363
+ 18366 18374
+ 1368 142
+ 18454 16062
= 18455 1
+ 64 127
+ 1 18457
+ 3492 18458
+ 2488 142
+ 5 18460
+ 1368 18461
= 18462 1
+ 3492 18457
+ 1 18464
+ 1368 18460
+ 5 18466
= 18467 8
+ 1368 5409
+ 2488 15242
= 18469 18470
spec 16256 64 16257
spec 18471 127 18472
refl 18465
law 18474
subst 18468 18464 18367 18473 18475
spec 16256 1 16257
spec 15244 18457 18477
subst 18463 18465 18368 18476 18478
+ 127 18374
+ 3492 18480
+ 142 16062
+ 1368 18482
= 18483 15242
= 18482 1
+ 127 64
+ 1 18486
+ 142 2488
+ 5 18488
= 18489 8
spec 7973 64 7974
refl 18487
law 18492
subst 18490 18486 18457 18491 18493
spec 13741 64 13742
subst 18485 18487 18458 18494 18495
refl 18481
law 18497
subst 18484 18480 18458 18496 18498
+ 18454 1
+ 1368 143
= 18500 18501
+ 884 5
+ 18503 1
= 18504 16252
all 18505
spec 23 3492 1891
spec 18506 127 18507
spec 18502 18374 18508
subst 18456 18481 18459 18499 18509
subst 18456 18459 18368 18479 18510
+ 18366 17017
+ 18454 17717
= 18513 18500
= 17717 1
= 17717 59
subst 18516 6 13488 15812 18318
subst 18515 18381 18374 18430 18517
refl 18512
law 18519
subst 18514 17017 18374 18518 18520
= 18340 18327
= 18339 1
= 18339 1098
subst 18524 6 13488 15812 18357
subst 18523 18382 18366 18415 18525
refl 18324
law 18527
subst 18522 18266 18366 18526 18528
subst 18341 18512 18453 18521 18529
subst 18341 18453 18368 18511 18530
subst 18341 18368 18342 18452 18531
subst 18341 18342 18325 18365 18532
mp 18326 18338 18533
mp 18298 18323 18534
mp 6073 1891 18535
intro 18536
gen 18537
mp 131 1891 18538
intro 18539
dne 18540
intro 18541
intro 18542
gen 18543
gen 18544
gen 18545
mp 242 18297 18546
intro 18547
+ 5 208
= 18549 0
= 208 0
imp 18550 18551
imp 232 18552
all 18553
= 4526 0
imp 18555 1386
ind 232
mp 18556 18557 7474
= 9 0
nz 8
law 18560
s 18
= 18562 1
+ 17 6
= 1 18564
addS 5 1
law 18566
refl 18549
law 18568
subst 18565 18549 9 18567 18569
subst 18563 18549 0 1891 18570
mp 18559 18561 18571
intro 18572
dne 18573
intro 18574
intro 18575
gen 18576
mp 18554 18558 18577
gen 18578
mp 234 18548 18579
intro 18580
spec 2814 1 2815
spec 6482 5 18582
spec 10231 1 10232
mp 123 18584 1891
mp 202 18585 1891
mp 201 18583 18586
mp 219 18587 1891
mp 11338 11339 18588
intro 18589
dne 18590
intro 18591
intro 18592
gen 18593
gen 18594
mp 230 18581 18595
intro 18596
mp 207 17332 1891
= 649 127
imp 18599 89
all 18600
imp 18601 89
spec 18600 1 1891
+ 648 5
= 18604 1
= 1 148
refl 150
law 18607
subst 18606 150 17 1891 18608
subst 972 17 150 18609 7516
= 18604 143
+ 51 8353
+ 127 208
+ 142 6
= 1 18614
= 18614 1
+ 127 319
+ 142 13488
= 18618 1
+ 51 128
+ 51 8696
= 18621 319
refl 18620
law 18623
subst 18622 128 8353 18448 18624
+ 142 319
+ 51 143
= 18626 18627
spec 13731 51 13732
spec 18628 1 18629
subst 18619 18620 18612 18625 18630
= 18614 143
refl 18613
law 18633
subst 18632 208 319 15841 18634
subst 18616 18617 18612 18631 18635
subst 18615 18613 18612 18636 18634
+ 14085 1
+ 13470 5
= 18639 1
+ 13470 1
= 18641 18627
spec 15257 127 15258
spec 18642 1 18643
subst 18640 18620 18612 18625 18644
= 18604 13
refl 752
law 18647
subst 18646 386 14085 14296 18648
subst 18605 18638 18612 18645 18649
subst 18605 18612 18613 18637 18650
subst 18611 208 5 9281 18651
subst 18605 150 17 18610 18652
mp 6477 18603 18653
intro 18654
mp 18602 1891 18655
intro 18656
gen 18657
mp 211 18598 18658
intro 18659
dne 18660
mp 6480 1891 18661
intro 18662
= 127 128
= 1 6808
refl 15800
law 18666
subst 18665 15800 17 16202 18667
subst 18664 0 1 7480 18668
subst 3111 25 5 1891 18669
mp 37 1891 18670
intro 18671
dne 18672
mp 6480 1891 18673
intro 18674
mp 207 18663 18675
intro 18676
dne 18677
mp 6480 1891 18678
intro 18679
gen 18680
mp 122 1891 18681
intro 18682
dne 18683
intro 18684
intro 18685
gen 18686
gen 18687
mp 226 18597 18688
intro 18689
imp 201 89
= 8 183
imp 18692 89
all 18693
imp 18694 89
imp 18691 18695
all 18696
imp 221 18697
all 18698
imp 112 89
imp 18700 944
all 18701
ind 221
mp 112 1891 7413
intro 18704
dne 18705
intro 18706
gen 18707
mp 18702 18703 18708
spec 190 1 1891
spec 189 17 18710
spec 18261 1 1891
imp 722 7157
spec 190 17 1891
spec 18713 1 18714
mp 136 18715 1891
subst 2811 208 5 9281 18716
mp 6480 1891 18717
intro 18718
mp 375 18712 18719
mp 367 18711 18720
subst 17704 208 5 9281 18721
mp 6386 1891 18722
intro 18723
gen 18724
mp 211 18598 18725
intro 18726
dne 18727
mp 18695 1891 18728
intro 18729
spec 112 6 1891
subst 17642 0 1 7480 18731
mp 18695 1891 18732
intro 18733
mp 207 18730 18734
intro 18735
dne 18736
intro 18737
gen 18738
intro 18739
gen 18740
mp 18699 18709 18741
mp 222 18690 18742
intro 18743
imp 18551 89
= 6 208
imp 18746 89
all 18747
imp 18748 89
imp 18745 18749
imp 213 18750
all 18751
imp 1386 89
= 0 208
imp 18754 89
all 18755
imp 18756 89
imp 18753 18757
ind 213
mp 1386 1891 5484
intro 18760
dne 18761
intro 18762
mp 18758 18759 18763
= 208 208
spec 18747 1 1891
refl 208
law 18767
mp 18765 18766 18768
intro 18769
intro 18770
intro 18771
gen 18772
mp 18752 18764 18773
mp 214 18744 18774
intro 18775
mp 201 18583 1891
spec 125 1 1891
spec 124 5 18778
subst 992 5 1 1891 2279
mp 2150 18779 18780
mp 219 18777 18781
mp 11338 11339 18782
intro 18783
intro 18784
gen 18785
gen 18786
mp 205 18776 18787
intro 18788
nz 1
law 18790
= 18549 7892
+ 1 6
= 18793 4526
= 6 0
imp 18794 18795
+ 1 183
= 18797 13
= 183 5
imp 18798 18799
all 18800
spec 46 208 1891
spec 18801 0 18802
spec 18796 5 18803
= 18564 1
= 1 15800
refl 7892
law 18807
subst 18806 7892 5 7894 18808
subst 15777 5 7892 18809 1891
+ 17 13488
= 18811 1
+ 17 319
= 18813 15787
spec 13575 51 13576
spec 18814 1 18815
subst 18812 14747 15774 15785 18816
= 18564 25
subst 18818 208 319 15841 18569
subst 18805 14746 15774 18817 18819
subst 18805 15774 7 15817 18820
subst 18805 7 7892 18810 18821
mp 18792 18804 18822
mp 18551 18791 18823
mp 89 1891 18824
intro 18825
gen 18826
mp 194 1891 18827
intro 18828
dne 18829
intro 18830
gen 18831
mp 197 18789 18832
intro 18833
spec 7194 1 1891
+ 386 5
= 18836 208
= 1 150
refl 25
law 18839
subst 18838 25 5 1891 18840
subst 992 5 25 18841 2279
= 18836 1
+ 51 42
s 25
s 150
= 1 18846
= 18846 1
+ 42 51
+ 8322 51
= 18850 1
+ 1 15778
spec 14748 17 14750
+ 1 15796
+ 5 14281
= 18855 8
refl 18854
law 18857
subst 18856 15796 15778 16197 18858
+ 8322 1
= 18860 13573
spec 22 17 13275
spec 18861 51 18862
subst 18851 18854 18852 18859 18863
subst 18851 18852 18844 18853 18864
s 42
= 1 18850
+ 42 0
s 18868
+ 8322 0
s 18870
= 18871 208
add0 42
law 18873
refl 18869
law 18875
subst 18872 18868 42 18874 18876
addS 42 0
law 18878
subst 18851 18869 18866 18877 18879
refl 18849
law 18881
subst 18867 18849 18866 18880 18882
= 18846 208
refl 18845
law 18885
subst 18884 25 42 8356 18886
subst 18848 18866 18849 18883 18887
subst 18848 18849 18844 18865 18888
subst 18847 18845 18844 18889 18886
+ 14085 5
= 18891 1
+ 51 150
= 18893 319
refl 15787
law 18895
subst 18894 25 42 8356 18896
= 18638 18620
spec 15257 17 15258
spec 18898 1 18899
subst 18892 15787 18844 18897 18900
= 18836 13
refl 184
law 18903
subst 18902 183 15778 16212 18904
subst 18843 15786 18844 18901 18905
subst 18843 18844 18845 18890 18906
subst 18837 25 5 18842 18907
mp 185 18835 18908
intro 18909
mp 7196 1891 18910
intro 18911
gen 18912
mp 122 1891 18913
intro 18914
dne 18915
intro 18916
gen 18917
gen 18918
mp 191 18834 18919
intro 18920
spec 145 1 1891
+ 128 5
= 18923 18
= 8815 128
= 8696 127
imp 18925 18926
= 10786 8
= 10785 5
imp 18928 18929
all 18930
spec 40 128 1891
spec 18931 17 18932
spec 18927 5 18933
+ 8696 17
= 18935 1
+ 1 8322
+ 148 5
= 1 18938
= 18938 1
+ 8615 5
= 18941 1
+ 5 8353
spec 32 127 13591
+ 17 8696
= 18945 25
refl 13573
law 18947
subst 18946 128 8353 18448 18948
+ 8615 1
+ 17 143
= 18950 18951
spec 13233 127 13234
spec 18952 1 18953
subst 18942 13573 18943 18949 18954
subst 18942 18943 18937 18944 18955
= 18938 13
refl 174
law 18958
subst 18957 150 8322 8640 18959
subst 18940 18860 18937 18956 18960
subst 18939 174 18937 18961 18959
+ 8353 5
+ 18371 17
= 18964 1
+ 1 150
+ 5 148
= 18967 8
refl 18966
law 18969
subst 18968 150 8322 8640 18970
+ 18371 1
= 18972 13740
spec 22 127 13275
spec 18973 5 18974
subst 18965 18966 18937 18971 18975
= 18935 42
refl 18923
law 18978
subst 18977 128 8353 18448 18979
subst 18936 18963 18937 18976 18980
subst 18936 18937 174 18962 18981
subst 18936 174 18 1891 18982
mp 18924 18934 18983
mp 129 18922 18984
intro 18985
mp 147 1891 18986
intro 18987
gen 18988
mp 177 1891 18989
intro 18990
dne 18991
intro 18992
gen 18993
gen 18994
gen 18995
mp 182 18921 18996
intro 18997
= 5840 161
imp 18999 89
all 19000
imp 19001 89
+ 4748 1
= 19003 3570
imp 19004 89
all 19005
imp 19006 89
+ 3492 1098
+ 3570 19008
= 19009 161
spec 19005 19008 1891
+ 1368 64
+ 4748 19012
= 19013 1749
= 1 13124
refl 562
law 19016
subst 19015 562 142 1891 19017
subst 6860 142 562 19018 7319
* 13124 5
+ 1368 19020
+ 4748 19021
* 13124 1
= 19022 19023
= 1 8696
refl 128
law 19026
subst 19025 128 17 1891 19027
subst 972 17 128 19028 7516
= 19022 1
+ 3492 884
+ 2223 19031
+ 64 19032
* 562 128
* 13124 8696
= 1 19035
= 19035 1
+ 5 282
* 19038 8353
+ 17 599
* 19040 18371
= 19041 1
+ 64 3492
+ 2223 884
+ 19043 19044
+ 2488 1368
+ 1627 4260
+ 19046 19047
= 19048 1
+ 3492 19044
+ 64 19050
+ 1368 19047
+ 2488 19052
= 19053 5409
+ 1368 13204
+ 1627 15242
= 19055 19056
spec 16256 2223 16257
spec 19057 884 19058
refl 19051
law 19060
subst 19054 19050 19032 19059 19061
+ 19046 1
= 19063 18470
spec 14076 3492 14077
spec 19064 19044 19065
subst 19049 19051 19033 19062 19066
* 5 8353
* 282 8353
+ 19068 19069
* 17 18371
* 599 18371
+ 19071 19072
= 19073 1
+ 19043 19069
+ 19046 19072
= 19076 19063
= 19072 1
+ 1065 3570
+ 3590 4748
= 19080 1
+ 2223 3570
+ 1627 4748
= 19083 13204
refl 19082
law 19085
subst 19084 3570 884 4753 19086
+ 1 4748
= 19080 19088
refl 19079
law 19090
subst 19089 1065 2223 4981 19091
subst 19081 19082 19044 19087 19092
* 599 8
+ 3590 3760
= 19094 19095
spec 9102 1 9103
spec 19096 127 19097
subst 19078 19079 19044 19093 19098
refl 19075
law 19100
subst 19077 19069 19044 19099 19101
+ 1 19072
= 19073 19103
= 19071 1
+ 59 3492
+ 69 1368
= 19107 16084
refl 19106
law 19109
subst 19108 59 64 4519 19110
spec 13341 1 13342
spec 72 127 19112
subst 19105 19106 19043 19111 19113
refl 19070
law 19115
subst 19104 19068 19043 19114 19116
subst 19074 19075 19045 19102 19117
* 19040 1
+ 70 3760
= 19119 19120
* 150 1
+ 341 59
= 19122 19123
all 19124
spec 80 5 1891
spec 19125 282 19126
spec 19121 8353 19127
subst 19042 19070 19045 19118 19128
subst 19042 19045 19033 19067 19129
* 19038 128
* 19040 8696
= 19132 19119
refl 19131
law 19134
subst 19133 128 8353 18448 19135
* 1 8696
= 19035 19137
spec 8423 5 8424
refl 19034
law 19140
subst 19138 562 19038 19139 19141
subst 19037 19131 19039 19136 19142
subst 19037 19039 19033 19130 19143
subst 19036 19034 19033 19144 19141
+ 2223 3492
+ 64 19146
+ 884 19147
+ 1627 1368
+ 2488 19149
+ 4260 19150
= 19151 1
+ 884 19146
+ 64 19153
+ 4260 19149
+ 2488 19155
= 19156 5409
= 19155 1
+ 884 3492
+ 2223 19159
+ 4260 1368
+ 1627 19161
= 19162 13204
+ 4260 1
+ 1 4260
= 19164 19165
spec 15 884 1891
spec 19166 3492 19167
refl 19160
law 19169
subst 19163 19159 19031 19168 19170
+ 4260 13204
+ 1627 19164
= 19172 19173
+ 5032 8
+ 5032 1
+ 5 19176
= 19175 19177
all 19178
spec 34 884 1891
spec 19179 2223 19180
spec 19174 3492 19181
subst 19158 19160 19032 19171 19182
refl 19154
law 19184
subst 19157 19153 19032 19183 19185
+ 4260 5409
+ 2488 19164
= 19187 19188
spec 19179 64 19180
spec 19189 19146 19190
subst 19152 19154 19033 19186 19191
* 562 1
+ 3492 19193
+ 884 19194
+ 4260 19021
= 19196 19164
= 19021 1
+ 64 2223
+ 3492 19199
+ 2488 1627
+ 1368 19201
= 19202 1
+ 3492 2223
+ 64 19204
+ 1368 1627
+ 2488 19206
= 19207 5409
spec 16085 2223 16086
refl 19205
law 19210
subst 19208 19204 19146 19209 19211
spec 18471 2223 18472
subst 19203 19205 19147 19212 19213
= 19021 15242
= 19020 1
* 19038 1
* 19040 5
= 19218 1
+ 59 1065
+ 69 3590
= 19221 1
+ 64 1065
+ 2488 3590
= 19224 5409
refl 19223
law 19226
subst 19225 1065 2223 4981 19227
= 19221 9071
refl 19220
law 19230
subst 19229 59 64 4519 19231
subst 19222 19223 19199 19228 19232
spec 19121 1 19127
subst 19219 19220 19199 19233 19234
= 19020 64
refl 19193
law 19237
subst 19236 562 19038 19139 19238
subst 19216 19217 19199 19235 19239
refl 19194
law 19241
subst 19215 19193 19199 19240 19242
subst 19198 19200 19147 19214 19243
refl 19195
law 19245
subst 19197 19194 19147 19244 19246
+ 1 19021
= 19022 19248
+ 3570 19194
refl 19250
law 19251
subst 19249 3570 884 4753 19252
subst 19030 19195 19148 19247 19253
subst 19030 19148 19033 19192 19254
subst 19030 19033 19034 19145 19255
subst 19024 128 17 19029 19256
subst 19014 562 142 19019 19257
mp 19010 19011 19258
intro 19259
mp 19007 1891 19260
intro 19261
gen 19262
mp 131 1891 19263
intro 19264
dne 19265
mp 19002 1891 19266
intro 19267
gen 19268
mp 146 1891 19269
intro 19270
dne 19271
intro 19272
intro 19273
gen 19274
gen 19275
gen 19276
gen 19277
mp 173 18998 19278
intro 19279
+ 282 127
+ 19281 1
= 19282 148
imp 19283 89
all 19284
imp 19285 89
+ 599 142
+ 19287 1
= 19288 19281
imp 19289 89
all 19290
imp 19291 89
+ 19281 8
= 19293 148
spec 19290 8 1891
+ 19287 18
= 19296 8353
+ 13124 1
= 19296 19298
= 19296 1
+ 127 282
+ 5 19301
+ 1 19302
+ 562 128
+ 13124 8696
= 1 19305
= 19305 1
+ 19038 8353
+ 19040 18371
= 19309 1
+ 1 19301
+ 5 19311
spec 32 19301 13591
+ 282 8353
+ 5 19314
+ 599 18371
+ 17 19316
= 19317 25
= 19316 1
+ 1 19281
+ 5 19287
= 19321 8
spec 8423 127 8424
refl 19320
law 19324
subst 19322 19281 19301 19323 19325
+ 606 8
+ 5 2784
= 19327 19328
all 19329
spec 34 282 1891
spec 19330 1 19331
spec 8313 127 19332
subst 19319 19320 19311 19326 19333
refl 19315
law 19335
subst 19318 19314 19311 19334 19336
+ 19040 1
+ 17 7179
= 19338 19339
spec 13233 282 13234
spec 19340 8353 19341
subst 19310 19315 19312 19337 19342
subst 19310 19312 19303 19313 19343
+ 19038 128
+ 19040 8696
= 19346 19338
refl 19345
law 19348
subst 19347 128 8353 18448 19349
+ 1 8696
= 19305 19351
refl 19304
law 19353
subst 19352 562 19038 19139 19354
subst 19307 19345 19308 19350 19355
subst 19307 19308 19303 19344 19356
subst 19306 19304 19303 19357 19354
+ 19301 13
+ 142 599
+ 19360 8758
= 19361 1
+ 1 19038
+ 127 19363
+ 5 19040
+ 142 19365
= 19366 1
+ 127 19038
+ 1 19368
+ 142 19040
+ 5 19370
= 19371 8
+ 142 25
= 19373 18951
spec 13731 5 13732
spec 19374 282 19375
refl 19369
law 19377
subst 19372 19368 19302 19376 19378
spec 13741 19038 13742
subst 19367 19369 19303 19379 19380
+ 282 13
+ 127 19382
+ 599 8758
+ 142 19384
= 19385 143
= 19384 1
+ 1 562
+ 5 13124
= 19389 8
refl 19388
law 19391
subst 19390 562 19038 19139 19392
spec 8313 5 19332
subst 19387 19388 19363 19393 19394
refl 19383
law 19396
subst 19386 19382 19363 19395 19397
+ 19360 1
+ 142 7179
= 19399 19400
= 8826 13728
all 19402
spec 23 127 1891
spec 19403 282 19404
spec 19401 13 19405
subst 19362 19383 19364 19398 19406
subst 19362 19364 19303 19381 19407
+ 19301 8
+ 19360 18
= 19410 19399
refl 19409
law 19412
subst 19411 8 13 8780 19413
+ 1 18
= 19296 19415
refl 19293
law 19417
subst 19416 19281 19301 19323 19418
subst 19300 19409 19359 19414 19419
subst 19300 19359 19303 19408 19420
subst 19300 19303 19304 19358 19421
subst 19299 128 17 19029 19422
subst 19297 562 142 19019 19423
mp 19294 19295 19424
intro 19425
mp 19292 1891 19426
intro 19427
gen 19428
mp 131 1891 19429
intro 19430
dne 19431
mp 19286 1891 19432
intro 19433
gen 19434
mp 146 1891 19435
intro 19436
dne 19437
intro 19438
intro 19439
gen 19440
gen 19441
gen 19442
gen 19443
mp 160 19280 19444
intro 19445
= 13739 17
spec 7176 8 1891
+ 282 18
= 19449 1
= 19449 13
= 1 10785
subst 19452 8696 127 1891 10927
subst 6001 127 8696 19453 6003
+ 1 18371
+ 10785 5
= 1 19456
= 19456 1
+ 11103 5
= 19459 1
+ 5 7305
spec 32 142 13591
+ 17 562
= 19463 25
spec 8081 1 8082
refl 13740
law 19466
subst 19464 143 7305 19465 19467
+ 11103 1
+ 17 7174
= 19469 19470
spec 13233 142 13234
spec 19471 1 19472
subst 19460 13740 19461 19468 19473
subst 19460 19461 19455 19462 19474
= 19456 13
spec 8081 5 8082
refl 8815
law 19478
subst 19476 8696 18371 19477 19479
subst 19458 18972 19455 19475 19480
subst 19457 8815 19455 19481 19479
+ 142 13
+ 282 8758
= 19484 1
+ 5 10785
= 19486 8
refl 19351
law 19488
subst 19487 8696 18371 19477 19489
spec 8314 1 8315
spec 13730 5 19491
subst 19485 19351 19455 19490 19492
= 19449 7174
refl 13739
law 19495
subst 19494 8 13 8780 19496
subst 19450 19483 19455 19493 19497
subst 19450 19455 8815 19482 19498
subst 19451 8696 127 19454 19499
subst 19450 128 17 19029 19500
mp 19447 19448 19501
intro 19502
mp 7178 1891 19503
intro 19504
gen 19505
mp 131 1891 19506
intro 19507
dne 19508
mp 12806 1891 19509
intro 19510
gen 19511
mp 131 1891 19512
intro 19513
dne 19514
intro 19515
intro 19516
gen 19517
gen 19518
gen 19519
mp 141 19446 19520
intro 19521
= 7892 1
spec 121 0 1891
= 15800 1
subst 19525 5 1 1891 7894
mp 19523 19524 19526
intro 19527
intro 19528
gen 19529
gen 19530
mp 126 19522 19531
intro 19532
= 15823 208
spec 115 51 1891
= 1 6
subst 19536 208 319 15841 18768
subst 15827 319 208 19537 15825
mp 19534 19535 19538
intro 19539
gen 19540
mp 118 19533 19541
intro 19542
spec 110 1 1891
mp 3 19544 6995
intro 19545
gen 19546
mp 113 19543 19547
intro 19548
= 4526 1
spec 105 0 1891
mp 19550 19551 15831
intro 19552
gen 19553
mp 108 19549 19554
intro 19555
* 1 0
= 19557 0
spec 100 0 1891
mul0 1
law 19560
mp 19558 19559 19561
intro 19562
gen 19563
mp 103 19556 19564
intro 19565
spec 95 1 1891
mp 56 19567 13858
intro 19568
gen 19569
mp 98 19566 19570
intro 19571
spec 90 51 1891
mp 53 19573 13386
intro 19574
gen 19575
mp 93 19572 19576
intro 19577
* 69 208
* 17 236
= 19579 19580
imp 84 19581
all 19582
* 59 0
* 5 19557
= 19584 19585
ind 84
* 69 0
= 19588 1
= 6797 70
= 1 7460
refl 19557
law 19592
subst 19591 19557 0 19561 19593
refl 7460
law 19595
subst 19590 0 19557 19594 19596
= 1 6797
mul0 5
law 19599
subst 19598 7460 0 19600 19596
subst 5961 7460 19585 19597 19601
mul0 59
law 19603
subst 19589 0 19585 19602 19604
mp 19586 19587 19605
* 436 6
= 19607 1
+ 82 69
* 436 5
+ 19610 436
= 19611 1
+ 83 69
+ 16497 436
= 19614 1
+ 59 5
* 17 19616
+ 69 17
* 127 19618
= 19619 341
= 1 18345
mulS 5 1
law 19622
refl 236
law 19624
subst 19621 236 19616 19623 19625
refl 19617
law 19627
subst 19620 19616 236 19626 19628
= 1 19619
* 127 957
+ 16497 341
= 19631 19632
spec 14142 59 14143
spec 19633 5 19634
subst 19630 19617 19613 19635 19628
subst 19615 19617 19580 19629 19636
= 19611 15586
refl 19609
law 19639
subst 19638 82 83 1891 19640
subst 19612 19613 19580 19637 19641
mulS 69 1
law 19643
subst 19608 19609 19580 19642 19644
intro 19645
gen 19646
mp 19583 19606 19647
gen 19648
gen 19649
mp 87 19578 19650
intro 19651
* 8790 5
= 19653 1
* 1 18
* 5 8790
= 19656 1
+ 4031 64
+ 3492 2488
= 19659 1
+ 70 64
+ 163 2488
= 19662 1302
spec 66 1 1891
spec 65 5 19664
refl 19661
law 19666
subst 19663 64 59 19665 19667
= 19659 18424
spec 65 17 19664
refl 19658
law 19671
subst 19669 4031 70 19670 19672
subst 19660 19661 77 19668 19673
* 5 128
+ 3492 59
= 19675 19676
spec 73 17 13378
spec 19677 5 19678
subst 19657 19658 77 19674 19679
* 8790 1
* 1 8790
= 19681 19682
spec 66 18 1891
spec 19683 1 19684
subst 19654 19655 77 19680 19685
gen 19686
gen 19687
gen 19688
mp 81 19652 19689
intro 19690
* 17 18549
+ 69 235
= 19692 19693
imp 72 19694
all 19695
* 5 4526
+ 59 7460
= 19697 19698
ind 72
* 17 7892
= 19701 1
+ 59 0
+ 69 0
= 19704 957
refl 19703
law 19706
subst 19705 0 7460 19601 19707
= 1 19704
add0 59
law 19710
subst 19709 19703 59 19711 19707
subst 4103 19703 19698 19708 19712
= 19701 70
refl 19697
law 19715
subst 19714 4526 1 15831 19716
subst 19702 59 19698 19713 19717
mp 19699 19700 19718
* 127 18564
= 19720 1
* 17 9
* 127 18562
= 19723 1
+ 68 17
* 127 18
+ 19726 127
= 19727 1
+ 71 17
+ 436 163
+ 19730 127
= 19731 1
+ 70 17
+ 69 19733
+ 163 127
+ 436 19735
= 19736 1161
mulS 17 1
law 19738
subst 18267 235 19733 19739 18269
refl 19734
law 19741
subst 19737 19733 235 19740 19742
+ 19730 1
+ 436 1302
= 19744 19745
+ 6075 1
+ 1192 8
= 19747 19748
all 19749
spec 23 69 1891
spec 19750 70 19751
spec 19746 17 19752
subst 19732 19734 19693 19743 19753
= 19727 8353
refl 19725
law 19756
subst 19755 68 71 1891 19757
subst 19728 19729 19693 19754 19758
mulS 17 8
law 19760
subst 19724 19725 19693 19759 19761
= 19720 341
refl 19692
law 19764
subst 19763 18549 9 18567 19765
subst 19721 19722 19693 19762 19766
intro 19767
gen 19768
mp 19696 19719 19769
gen 19770
gen 19771
mp 75 19691 19772
intro 19773
= 236 17350
imp 65 19775
all 19776
= 19557 48
ind 65
= 7460 1
subst 19780 0 48 6011 19561
mp 19778 19779 19781
= 18345 1
= 19618 1
+ 64 5
* 6 17
= 1 19786
spec 62 1 1891
spec 61 5 19788
refl 17350
law 19790
subst 19787 17350 19785 19789 19791
= 19618 42
refl 19616
law 19794
subst 19793 59 64 1891 19795
subst 19784 19785 17350 19792 19796
subst 19783 19616 17350 19797 19623
intro 19798
gen 19799
mp 19777 19782 19800
gen 19801
mp 67 19774 19802
intro 19803
* 6 208
+ 236 208
= 19805 19806
imp 61 19807
all 19808
+ 19557 0
= 17468 19810
ind 61
= 17472 1
+ 7460 0
= 1 19814
add0 19557
law 19816
refl 19810
law 19818
subst 19815 19810 19557 19817 19819
subst 5961 19557 19810 19820 19594
subst 19813 0 19810 19821 17476
mp 19811 19812 19822
* 183 6
= 19824 1
+ 7209 183
= 19826 1
+ 60 6
+ 69 5
+ 19829 183
= 19830 1
+ 60 5
s 19832
+ 19829 17
s 19834
= 19835 1
+ 19616 1
s 19837
+ 19618 5
s 19839
= 19840 1
+ 19616 208
+ 19618 6
= 19843 18793
refl 19842
law 19845
subst 19844 19616 236 19626 19846
= 1 19843
addS 19616 1
law 19849
subst 19848 19842 19838 19850 19846
subst 19841 19842 19806 19847 19851
= 19835 208
+ 19829 1
+ 957 5
= 19854 19855
+ 532 1
+ 1161 5
= 19857 19858
all 19859
spec 29 59 1891
spec 19860 1 19861
spec 19856 5 19862
refl 19833
law 19864
subst 19853 19832 19837 19863 19865
subst 19836 19838 19806 19852 19866
addS 60 5
law 19868
subst 19831 19833 19806 19867 19869
= 19826 18797
subst 19871 58 60 1891 17596
subst 19827 19828 19806 19870 19872
mulS 6 1
law 19874
subst 19825 17594 19806 19873 19875
intro 19876
gen 19877
mp 19809 19823 19878
gen 19879
mp 63 19804 19880
intro 19881
* 51 208
= 19883 208
imp 56 19884
all 19885
* 51 0
= 19887 0
ind 56
mul0 51
law 19890
mp 19888 19889 19891
* 51 6
= 19893 1
+ 55 51
+ 248 51
= 19896 1
+ 55 0
s 19898
+ 248 0
s 19900
= 19901 1
s 55
= 249 208
refl 19903
law 19905
subst 19904 55 1 1891 19906
= 19901 208
add0 55
law 19909
refl 19899
law 19911
subst 19908 19898 55 19910 19912
subst 19902 19903 208 19907 19913
addS 55 0
law 19915
subst 19897 19899 208 19914 19916
mulS 51 1
law 19918
subst 19894 19895 208 19917 19919
intro 19920
gen 19921
mp 19886 19892 19922
mp 57 19882 19923
intro 19924
= 13325 1
+ 19557 1
+ 7460 5
= 19928 1
= 19928 13
refl 19927
law 19931
subst 19930 19557 0 19561 19932
subst 19929 2 1 6995 19933
mulS 1 0
law 19935
subst 19926 19927 1 19934 19936
gen 19937
mp 54 19925 19938
intro 19939
* 0 208
= 19941 0
imp 49 19942
all 19943
* 0 0
= 19945 0
ind 49
mul0 0
law 19948
mp 19946 19947 19949
* 0 6
= 19951 1
+ 48 0
+ 1396 0
= 19954 1
add0 48
law 19956
subst 19955 48 0 1891 19957
mulS 0 1
law 19959
subst 19952 19953 0 19958 19960
intro 19961
gen 19962
mp 19944 19950 19963
mp 50 19940 19964
intro 19965
= 128 25
imp 19967 6073
= 143 8
imp 19969 7044
all 19970
spec 40 17 1891
spec 19971 5 19972
spec 19968 1 19973
= 150 1
= 8322 1
spec 14 5 15824
subst 19976 13 8 19977 1891
subst 19975 42 8 19978 8356
mp 36 19974 19979
intro 19980
gen 19981
gen 19982
gen 19983
mp 47 19966 19984
intro 19985
+ 17 208
= 19987 18549
imp 19988 37
imp 38 19989
all 19990
= 7892 4526
imp 19992 119
ind 38
subst 19525 4526 1 15831 1891
subst 1208 7892 1 19995 18809
intro 19996
mp 19993 19994 19997
= 18845 9
inj 25 8
law 20000
+ 127 6
= 20002 1
subst 20003 18549 9 18567 1891
= 1 20002
addS 17 1
law 20006
refl 19987
law 20008
subst 20005 19987 18845 20007 20009
subst 18848 19987 9 20004 20010
mp 19999 20001 20011
mp 36 1891 20012
intro 20013
intro 20014
gen 20015
mp 19991 19998 20016
gen 20017
gen 20018
mp 41 19986 20019
intro 20020
+ 127 18
= 20022 1
+ 8790 5
= 20024 1
+ 8758 1
+ 8880 1
= 20027 13988
spec 13233 17 13234
spec 20028 1 20029
= 20024 13
spec 8354 5 8355
refl 19
law 20033
subst 20031 18 8758 20032 20034
subst 20025 20026 31 20030 20035
= 1 20024
+ 8790 1
= 20038 13987
spec 14011 5 14012
spec 20039 1 20040
subst 20037 19 20 20041 20034
subst 20023 19 31 20036 20042
gen 20043
gen 20044
gen 20045
mp 35 20021 20046
intro 20047
+ 17 13
+ 150 17
= 1 20050
spec 14011 1 14012
spec 13232 5 20052
refl 26
law 20054
subst 20051 26 20049 20053 20055
= 20022 128
refl 20
law 20058
subst 20057 8 13 8780 20059
subst 20023 20049 26 20056 20060
subst 20025 20 26 20061 20041
gen 20062
gen 20063
gen 20064
mp 30 20048 20065
intro 20066
+ 18 208
+ 17 18549
= 20068 20069
imp 21 20070
all 20071
+ 8 0
+ 5 4526
= 20073 20074
ind 21
+ 18 0
= 20077 1
= 18 25
= 1 7892
refl 4526
law 20081
subst 20080 4526 1 15831 20082
refl 8
law 20084
subst 20079 1 4526 20083 20085
add0 8
law 20087
subst 20078 8 20074 20086 20088
mp 20075 20076 20089
+ 8790 6
= 20091 1
s 19
s 20024
= 20094 1
s 20
s 20022
= 20097 1
+ 17 9
+ 127 18562
= 20100 128
refl 20099
law 20102
subst 20101 9 18549 18570 20103
= 1 20100
addS 17 8
law 20106
subst 20105 20099 20096 20107 20103
subst 20098 20099 20069 20104 20108
= 20094 208
refl 20093
law 20111
subst 20110 19 20 1891 20112
subst 20095 20096 20069 20109 20113
addS 18 1
law 20115
subst 20092 20093 20069 20114 20116
intro 20117
gen 20118
mp 20072 20090 20119
gen 20120
gen 20121
mp 24 20067 20122
intro 20123
= 18549 15769
imp 14 20125
all 20126
= 4526 2
ind 14
= 1 8816
refl 2
law 20131
subst 20130 2 1 6995 20132
subst 19523 1 2 20133 15831
mp 20128 20129 20134
s 13
= 1 15772
spec 11 1 1891
spec 10 5 20138
subst 20137 15769 20136 20139 15843
= 18562 208
refl 9
law 20142
subst 20141 8 13 1891 20143
subst 18563 20136 15769 20140 20144
subst 18805 9 15769 20145 18567
intro 20146
gen 20147
mp 20127 20135 20148
gen 20149
mp 16 20124 20150
intro 20151
+ 6 208
s 18549
= 20153 20154
imp 10 20155
all 20156
+ 208 0
= 20158 15828
ind 10
+ 6 0
= 20161 1
subst 18746 1 4526 20083 18768
add0 208
law 20164
subst 20162 208 15828 20163 20165
mp 20159 20160 20166
+ 183 6
= 20168 1
s 7
s 15775
= 20171 1
s 9
s 18562
= 20174 208
refl 20173
law 20176
subst 20175 9 18549 18570 20177
= 20171 208
refl 20170
law 20180
subst 20179 7 9 1891 20181
subst 20172 20173 20154 20178 20182
addS 6 1
law 20184
subst 20169 20170 20154 20183 20185
intro 20186
gen 20187
mp 20157 20167 20188
gen 20189
mp 12 20152 20190
intro 20191
+ 0 208
= 20193 208
imp 3 20194
all 20195
+ 0 0
= 20197 0
ind 3
add0 0
law 20200
mp 20198 20199 20201
+ 0 6
= 20203 1
s 2
s 8816
= 20206 208
refl 20205
law 20208
subst 20207 2 1 1891 20209
addS 0 1
law 20211
subst 20204 20205 208 20210 20212
intro 20213
gen 20214
mp 20196 20202 20215
mp 4 20192 20216"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (n6 = (Nat.succ 0))))) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n4 * n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n4 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = (n1 * n2)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n1 * n2)) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (n5 = (n3 * n4)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False) → (n6 = (Nat.succ 0)))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → ((∃ n7 : Nat, ((n6 * n7) = n2)) → (n6 = (Nat.succ 0))))) → (((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n1)) → (∃ n7 : Nat, ((n6 * n7) = n3))))))) → (((∃ n6 : Nat, ((n4 * n6) = n0)) ∧ ((∃ n6 : Nat, ((n4 * n6) = n2)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n2)) → (∃ n7 : Nat, ((n6 * n7) = n4))))))) → (((∃ n6 : Nat, ((n5 * n6) = n0)) ∧ ((∃ n6 : Nat, ((n5 * n6) = (n1 * n2))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = (n1 * n2))) → (∃ n7 : Nat, ((n6 * n7) = n5))))))) → (n5 = (n3 * n4)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n1)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → ((∃ n7 : Nat, ((n6 * n7) = n5)) → (n6 = (Nat.succ 0)))))))))))))))) :=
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
