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
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
= 6 2
imp 119 120
imp 102 121
imp 85 122
all 123
all 124
all 125
z
s 127
s 128
+ 129 2
* 128 26
s 131
= 130 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 128
= 33 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
* 128 4
s 146
= 130 147
imp 148 10
all 149
imp 150 10
v n5
* 2 147
+ 153 128
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
v n9
* 1 162
s 163
= 25 164
imp 165 10
all 166
imp 167 10
v n10
* 2 164
+ 170 14
= 169 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 168 176
imp 177 10
= 32 88
imp 179 10
all 180
imp 181 10
+ 94 6
= 93 183
imp 184 10
all 185
imp 186 10
imp 187 10
imp 182 188
imp 189 10
* 14 6
s 191
+ 192 2
s 1
* 194 162
s 195
= 193 196
imp 197 10
all 198
imp 199 10
* 2 196
+ 201 191
= 169 202
imp 203 10
all 204
imp 205 10
imp 206 10
imp 200 207
imp 208 10
imp 190 209
imp 178 210
imp 85 211
all 212
all 213
all 214
* 1 33
s 216
= 25 217
imp 218 10
all 219
imp 220 10
* 2 217
+ 222 14
= 40 223
imp 224 10
all 225
imp 226 10
imp 227 10
imp 221 228
imp 229 10
* 194 33
s 231
= 193 232
imp 233 10
all 234
imp 235 10
* 2 232
+ 237 191
= 40 238
imp 239 10
all 240
imp 241 10
imp 242 10
imp 236 243
imp 244 10
imp 119 245
imp 230 246
imp 85 247
all 248
all 249
all 250
* 1 26
s 252
= 25 253
imp 254 10
all 255
imp 256 10
* 2 253
+ 258 14
= 33 259
imp 260 10
all 261
imp 262 10
imp 263 10
imp 257 264
imp 265 10
* 1 4
s 267
= 32 268
imp 269 10
all 270
imp 271 10
* 2 268
+ 273 6
= 152 274
imp 275 10
all 276
imp 277 10
imp 278 10
imp 272 279
imp 280 10
imp 281 120
imp 266 282
imp 251 283
imp 215 284
imp 161 285
imp 145 286
imp 126 287
all 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
all 297
all 298
= 3 152
imp 300 10
all 301
imp 302 10
* 1 40
s 304
= 25 305
imp 306 10
all 307
imp 308 10
* 2 305
+ 310 14
= 162 311
imp 312 10
all 313
imp 314 10
imp 315 10
imp 309 316
imp 317 10
= 32 253
imp 319 10
all 320
imp 321 10
+ 258 6
= 33 323
imp 324 10
all 325
imp 326 10
imp 327 10
imp 322 328
imp 329 10
imp 330 120
imp 318 331
imp 303 332
all 333
all 334
all 335
= 32 0
imp 337 10
all 338
imp 339 10
* 31 26
s 341
= 25 342
imp 343 10
all 344
imp 345 10
* 2 342
+ 347 14
= 33 348
imp 349 10
all 350
imp 351 10
imp 352 10
imp 346 353
imp 354 10
imp 355 10
imp 340 356
imp 357 10
imp 358 10
all 359
imp 360 10
* 31 4
s 362
= 25 363
imp 364 10
all 365
imp 366 10
* 2 363
+ 368 14
= 152 369
imp 370 10
all 371
imp 372 10
imp 373 10
imp 367 374
imp 375 10
imp 376 10
imp 340 377
imp 378 10
imp 379 10
all 380
imp 381 10
imp 361 382
imp 382 361
imp 384 10
imp 383 385
imp 386 10
imp 336 387
all 388
all 389
all 390
all 391
all 392
all 393
imp 394 10
imp 299 395
imp 396 10
imp 397 10
imp 81 398
imp 399 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 512
imp 717 89
all 718
imp 719 89
v n13
* 283 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n14
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n11
* 283 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n12
* 1 740
+ 746 5
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
imp 754 104
imp 737 755
imp 720 756
all 757
all 758
all 759
s 51
+ 761 1
* 51 512
s 763
= 762 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 51
= 519 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
* 51 127
s 778
= 762 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 51
= 364 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
v n9
* 283 793
s 794
= 169 795
imp 796 89
all 797
imp 798 89
v n10
* 1 795
+ 801 17
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
= 7 723
imp 810 89
all 811
imp 812 89
+ 729 5
= 728 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 813 819
imp 820 89
+ 407 1
s 283
* 823 793
s 824
= 822 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 69
= 800 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
imp 821 838
imp 809 839
imp 720 840
all 841
all 842
all 843
* 283 519
s 845
= 169 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 17
= 690 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
* 823 519
s 860
= 822 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 69
= 690 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 754 874
imp 859 875
imp 720 876
all 877
all 878
all 879
* 283 512
s 881
= 169 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 17
= 519 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
imp 895 625
imp 880 896
imp 844 897
imp 792 898
imp 777 899
imp 760 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
= 665 364
imp 913 89
all 914
imp 915 89
* 283 690
s 917
= 169 918
imp 919 89
all 920
imp 921 89
* 1 918
+ 923 17
= 793 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 922 929
imp 930 89
= 7 882
imp 932 89
all 933
imp 934 89
+ 887 5
= 519 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 943 104
imp 931 944
imp 916 945
all 946
all 947
all 948
* 6 512
s 950
= 169 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 17
= 519 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
imp 964 89
imp 423 965
imp 966 89
imp 967 89
all 968
imp 969 89
= 169 425
imp 971 89
all 972
imp 973 89
* 1 425
+ 975 17
= 364 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 983 89
imp 423 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 970 989
imp 989 970
imp 991 89
imp 990 992
imp 993 89
imp 949 994
all 995
all 996
all 997
all 998
all 999
all 1000
imp 1001 89
imp 912 1002
imp 1003 89
hyp
mp 716 1005 1005
mp 912 1005 1005
mp 1001 1007 1005
intro 1008
mp 1004 1006 1009
intro 1010
intro 1011
= 7 127
imp 1013 89
all 1014
imp 1015 89
* 6 364
s 1017
= 665 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 112
= 512 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
imp 1031 89
imp 1016 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
= 7 381
imp 1038 89
all 1039
imp 1040 89
* 1 381
+ 1042 5
= 512 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
imp 1050 89
all 1051
imp 528 89
all 1053
imp 1054 89
= 690 318
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 307 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
all 1065
spec 335 127 1005
spec 1066 112 1067
spec 1055 1 1068
= 7 364
imp 1070 89
all 1071
imp 1072 89
= 562 951
imp 1074 89
all 1075
imp 1076 89
+ 956 127
= 519 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1077 1083
imp 1084 89
imp 1085 89
imp 1073 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 169 127
imp 1092 89
all 1093
imp 1094 89
= 665 381
imp 1096 89
all 1097
imp 1098 89
+ 1042 112
= 512 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 1095 1108
imp 1109 89
spec 1089 5 1005
mp 1095 1005 1005
= 1 112
= 665 685
imp 1114 89
all 1115
imp 1116 89
+ 691 112
= 690 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
= 562 918
imp 1126 89
all 1127
imp 1128 89
+ 923 127
= 793 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
= 112 1
imp 943 1138
imp 1137 1139
imp 916 1140
= 562 512
imp 1142 89
all 1143
imp 1144 89
* 561 793
s 1146
= 169 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 17
= 800 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
* 561 519
s 1161
= 7 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 5
= 690 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 104
imp 1160 1176
imp 1145 1177
all 1178
= 665 519
imp 1180 89
all 1181
imp 1182 89
* 283 800
s 1184
= 169 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 17
= 738 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
= 7 918
imp 1199 89
all 1200
imp 1201 89
+ 923 5
= 793 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1202 1208
imp 1209 89
imp 1210 104
imp 1198 1211
imp 1183 1212
all 1213
all 1214
spec 1215 5 1005
spec 1179 17 1216
spec 1141 1 1217
mp 1095 1218 1005
mp 1125 1219 1005
mp 1050 1220 1005
refl 17
law 1222
subst 1113 17 1 1221 1223
subst 943 1 17 1224 1005
mp 1107 1112 1225
intro 1226
mp 1110 1111 1227
intro 1228
mp 1091 1005 1229
intro 1230
gen 1231
mp 1052 1069 1232
intro 1233
dne 1234
intro 1235
mp 964 1005 1005
intro 1237
intro 1238
mp 966 1005 1239
intro 1240
dne 1241
mp 964 1236 1242
intro 1243
mp 423 1005 1005
intro 1245
intro 1246
mp 966 1005 1247
intro 1248
dne 1249
mp 423 1244 1250
intro 1251
mp 967 1252 1005
mp 1037 1005 1253
intro 1254
gen 1255
mp 969 1005 1256
intro 1257
dne 1258
intro 1259
mp 990 1005 1260
* 6 519
s 1262
= 665 1263
imp 1264 89
all 1265
imp 1266 89
* 1 1263
+ 1268 112
= 690 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1267 1274
imp 1275 89
imp 1276 89
imp 1016 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 699 89
all 1283
* 168 690
s 1285
= 7 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 5
= 793 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 800 318
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 307 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
all 1312
spec 335 512 1005
spec 1313 364 1314
spec 1302 1 1315
* 6 690
s 1317
= 562 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 127
= 793 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
imp 1073 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1125 89
imp 1095 1338
imp 1339 89
spec 1335 5 1005
spec 1179 1 1216
spec 946 17 1342
mp 1095 1343 1005
mp 699 1344 1005
mp 1107 1345 1005
subst 1210 1 17 1346 1005
mp 1125 1112 1347
intro 1348
mp 1340 1341 1349
intro 1350
mp 1337 1005 1351
intro 1352
gen 1353
mp 1284 1316 1354
intro 1355
dne 1356
intro 1357
mp 983 1005 1005
intro 1359
intro 1360
mp 985 1005 1361
intro 1362
dne 1363
mp 983 1358 1364
intro 1365
mp 985 1005 1247
intro 1367
dne 1368
mp 423 1366 1369
intro 1370
mp 986 1371 1005
mp 1282 1005 1372
intro 1373
gen 1374
mp 988 1005 1375
intro 1376
dne 1377
intro 1378
mp 991 1261 1379
intro 1380
intro 1381
gen 1382
gen 1383
gen 1384
gen 1385
gen 1386
gen 1387
mp 1001 1012 1388
intro 1389
= 7 846
imp 1391 89
all 1392
imp 1393 89
+ 851 5
= 690 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 1402 104
imp 809 1403
all 1404
all 1405
imp 363 1406
all 1407
= 665 1162
imp 1409 89
all 1410
imp 1411 89
+ 1167 112
= 690 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
* 561 364
s 1421
= 7 1422
imp 1423 89
all 1424
imp 1425 89
* 1 1422
+ 1427 5
= 512 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1426 1433
imp 1434 89
= 17 1
imp 1435 1436
imp 1420 1437
* 563 690
s 1439
= 169 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 17
= 793 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
* 563 512
s 1454
= 7 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 5
= 519 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1468 104
imp 1453 1469
all 1470
= 113 112
imp 1472 89
all 1473
imp 1474 89
spec 1407 17 1005
spec 92 17 1005
mp 1475 1476 1477
spec 1471 5 1478
spec 1438 1 1479
mp 895 1480 1005
mp 624 1481 1005
intro 1482
= 169 825
imp 1484 89
all 1485
imp 1486 89
+ 830 17
= 800 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
= 7 861
imp 1496 89
all 1497
imp 1498 89
+ 866 5
= 690 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 104
imp 1495 1508
all 1509
all 1510
imp 1016 1511
imp 1407 1512
all 1513
= 2 112
imp 1515 89
all 1516
imp 1517 89
* 51 690
s 1519
= 169 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 17
= 793 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
= 7 764
imp 1534 89
all 1535
imp 1536 89
+ 769 5
= 519 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1537 1543
imp 1544 89
imp 1545 104
imp 1533 1546
all 1547
all 1548
imp 1518 1549
ind 1407
= 1 5
* 51 519
s 1553
= 169 1554
imp 1555 89
all 1556
imp 1557 89
* 1 1554
+ 1559 17
= 690 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1558 1565
imp 1566 89
= 7 1554
imp 1568 89
all 1569
imp 1570 89
+ 1559 5
= 690 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1579 104
imp 1567 1580
= 7 1520
imp 1582 89
all 1583
imp 1584 89
+ 1525 5
= 793 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1593 104
imp 1533 1594
all 1595
= 7 795
imp 1597 89
all 1598
imp 1599 89
+ 801 5
= 800 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 1608 104
imp 809 1609
all 1610
all 1611
= 738 462
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 460 1617
imp 1618 89
= 738 617
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 616 1624
imp 1625 89
imp 1626 104
imp 1619 1627
all 1628
all 1629
all 1630
spec 630 512 1005
spec 1631 364 1632
spec 1612 0 1633
spec 1596 1 1634
spec 1581 51 1635
mp 1545 1636 1005
mp 777 1637 1005
refl 1
law 1639
subst 1552 1 51 1638 1640
= 762 1520
imp 1642 89
all 1643
imp 1644 89
+ 1525 51
= 793 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
* 51 793
s 1654
= 665 1655
imp 1656 89
all 1657
imp 1658 89
* 1 1655
+ 1660 112
= 800 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1659 1666
imp 1667 89
= 7 1655
imp 1669 89
all 1670
imp 1671 89
+ 1660 5
= 800 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
imp 1680 1436
imp 1668 1681
* 51 800
s 1683
= 169 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 17
= 738 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
= 7 1684
imp 1698 89
all 1699
imp 1700 89
+ 1689 5
= 738 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 1709 104
imp 1697 1710
all 1711
= 169 740
imp 1713 89
all 1714
imp 1715 89
+ 746 17
= 745 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 755
all 1725
all 1726
= 721 462
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 460 1732
imp 1733 89
= 721 617
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 616 1739
imp 1740 89
imp 1741 104
imp 1734 1742
all 1743
all 1744
all 1745
spec 630 690 1005
spec 1746 519 1747
spec 1727 0 1748
spec 1712 5 1749
spec 1682 51 1750
mp 1533 1751 1005
mp 1653 1752 1005
subst 1436 51 1 1641 1753
intro 1754
intro 1755
gen 1756
gen 1757
intro 1758
mp 1550 1551 1759
* 561 800
s 1761
= 7 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 5
= 738 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
all 1776
* 168 738
s 1778
= 7 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 5
= 745 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
= 721 318
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 307 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
all 1805
spec 335 793 1005
spec 1806 690 1807
spec 1795 17 1808
* 563 793
s 1810
= 7 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 5
= 800 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
all 1825
* 168 800
s 1827
= 7 1828
imp 1829 89
all 1830
imp 1831 89
* 1 1828
+ 1833 5
= 738 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1832 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
= 745 318
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 307 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
all 1854
spec 335 690 1005
spec 1855 519 1856
spec 1844 112 1857
= 112 17
s 512
v n16
* 1860 1861
s 1862
= 7 1863
imp 1864 89
all 1865
imp 1866 89
v n17
* 1 1863
+ 1869 5
= 1868 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1867 1875
imp 1876 89
imp 1877 89
all 1878
* 168 1868
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
v n18
* 1 1881
+ 1887 5
= 1886 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1885 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
v n19
= 1899 318
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 307 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
all 1909
v n15
spec 335 1911 1005
spec 1910 728 1912
spec 1898 127 1913
= 127 112
s 519
* 1916 1911
s 1917
= 7 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 5
= 1861 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
all 1932
* 168 1861
s 1934
= 7 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 5
= 1868 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 1886 318
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 307 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
all 1961
spec 335 728 1005
spec 1962 721 1963
spec 1951 364 1964
= 364 127
= 512 1
= 146 1
= 348 1
= 1 364
s 148
+ 1971 1
s 1916
* 1973 738
s 1974
= 1972 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 148
= 745 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
+ 563 1
= 1989 1975
imp 1990 89
all 1991
imp 1992 89
+ 1980 364
= 745 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
+ 1860 1
s 690
s 2003
* 2004 745
s 2005
= 2002 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 512
= 721 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
= 7 2006
imp 2020 89
all 2021
imp 2022 89
+ 2011 5
= 721 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2023 2029
imp 2030 89
= 364 1
imp 2031 2032
imp 2019 2033
s 793
s 2035
* 2036 721
s 2037
= 169 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 17
= 728 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
= 7 2038
imp 2052 89
all 2053
imp 2054 89
+ 2043 5
= 728 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 104
imp 2051 2064
all 2065
* 283 728
s 2067
= 169 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 17
= 1911 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
= 7 2068
imp 2082 89
all 2083
imp 2084 89
+ 2073 5
= 1911 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2085 2091
imp 2092 89
imp 2093 104
imp 2081 2094
all 2095
all 2096
= 1861 462
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 460 2102
imp 2103 89
= 1861 617
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 616 2109
imp 2110 89
imp 2111 104
imp 2104 2112
all 2113
all 2114
all 2115
spec 630 738 1005
spec 2116 800 2117
spec 2097 1860 2118
spec 2066 127 2119
spec 2034 70 2120
mp 2001 2121 1005
* 1916 738
s 2123
= 665 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 112
= 745 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
+ 1916 1
= 2138 800
imp 2139 89
all 2140
imp 2141 89
+ 2003 1
= 2143 738
imp 2144 89
all 2145
imp 2146 89
* 2003 745
s 2148
= 562 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 127
= 721 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
* 2003 1861
s 2163
= 7 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 5
= 1868 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
* 127 5
s 2178
+ 2179 1
= 2180 2006
imp 2181 89
all 2182
imp 2183 89
+ 2011 2178
= 721 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2177 2192
imp 2162 2193
imp 2147 2194
+ 2035 1
= 2196 745
imp 2197 89
all 2198
imp 2199 89
* 2035 721
s 2201
= 169 2202
imp 2203 89
all 2204
imp 2205 89
* 1 2202
+ 2207 17
= 728 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2206 2213
imp 2214 89
* 2035 1868
s 2216
= 7 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 5
= 1886 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
= 822 2038
imp 2231 89
all 2232
imp 2233 89
+ 2043 69
= 728 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 2230 2242
imp 2215 2243
imp 2200 2244
all 2245
= 665 721
imp 2247 89
all 2248
imp 2249 89
* 283 1886
s 2251
= 7 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 5
= 1899 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
* 823 728
s 2266
= 822 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 69
= 1911 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2265 2280
imp 2081 2281
imp 2250 2282
all 2283
all 2284
spec 2285 512 1005
spec 2246 17 2286
spec 2195 1 2287
mp 2142 2288 1005
mp 2137 2289 1005
mp 1931 2290 1005
mp 1988 2122 2291
refl 127
law 2293
subst 1970 127 70 2292 2294
= 348 238
* 1916 1868
s 2297
= 169 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 17
= 1886 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
* 2003 1886
s 2312
= 665 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 112
= 1899 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
imp 2177 1436
imp 2326 2327
imp 2147 2328
* 2035 1899
s 2330
= 169 2331
imp 2332 89
all 2333
imp 2334 89
v n20
* 1 2331
+ 2337 17
= 2336 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2335 2343
imp 2344 89
imp 2230 104
imp 2345 2346
imp 2200 2347
all 2348
* 283 2336
s 2350
= 169 2351
imp 2352 89
all 2353
imp 2354 89
v n21
* 1 2351
+ 2357 17
= 2356 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2355 2363
imp 2364 89
imp 2265 104
imp 2365 2366
imp 2250 2367
all 2368
all 2369
spec 2370 512 1005
spec 2349 5 2371
spec 2329 1 2372
mp 2142 2373 1005
mp 2311 2374 1005
mp 1931 2375 1005
refl 69
law 2377
subst 2296 5 1 2376 2378
subst 1969 70 127 2295 2379
* 1 17
= 146 2381
* 1916 721
s 2383
= 562 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 127
= 728 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
* 2003 728
s 2398
= 1989 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 364
= 1911 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
= 7 2149
imp 2413 89
all 2414
imp 2415 89
+ 2154 5
= 721 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
= 127 1
imp 2424 2425
imp 2412 2426
* 2035 1911
s 2428
= 169 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 17
= 1861 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
= 7 2202
imp 2443 89
all 2444
imp 2445 89
+ 2207 5
= 728 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 104
imp 2442 2455
all 2456
+ 519 1
= 2458 800
imp 2459 89
all 2460
imp 2461 89
= 2458 1916
imp 2463 89
all 2464
imp 2465 89
+ 690 1
= 2467 2003
imp 2468 89
all 2469
imp 2470 89
= 2143 5
imp 2472 89
all 2473
imp 2474 89
= 2467 5
imp 2476 89
all 2477
imp 2478 89
imp 2475 2479
imp 2471 2480
+ 793 1
= 2482 17
imp 2483 89
all 2484
imp 2485 89
= 2482 5
imp 2487 89
all 2488
imp 2489 89
imp 108 2490
imp 2486 2491
all 2492
spec 125 512 1005
spec 2493 1860 2494
spec 2481 793 2495
spec 102 512 1005
mp 2466 2496 2497
mp 2142 2498 1005
mp 2462 1005 2499
spec 2457 112 2500
spec 2427 17 2501
mp 2397 2502 1005
mp 2137 2503 1005
refl 148
law 2505
subst 2382 112 17 2504 2506
subst 1968 69 127 2380 2507
s 146
+ 2509 1
* 1973 721
s 2511
= 2510 2512
imp 2513 89
all 2514
imp 2515 89
* 1 2512
+ 2517 146
= 728 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
= 2002 2512
imp 2526 89
all 2527
imp 2528 89
+ 2517 512
= 728 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
* 2004 728
s 2538
= 2138 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 519
= 1911 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
= 7 2539
imp 2553 89
all 2554
imp 2555 89
+ 2544 5
= 1911 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2556 2562
imp 2563 89
imp 2564 1967
imp 2552 2565
* 2036 1911
s 2567
= 169 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 17
= 1861 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
= 7 2568
imp 2582 89
all 2583
imp 2584 89
+ 2573 5
= 1861 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 104
imp 2581 2594
all 2595
* 283 1861
s 2597
= 169 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 17
= 1868 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
= 7 2598
imp 2612 89
all 2613
imp 2614 89
+ 2603 5
= 1868 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 104
imp 2611 2624
all 2625
all 2626
= 1886 462
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 460 2632
imp 2633 89
= 1886 617
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 616 2639
imp 2640 89
imp 2641 104
imp 2634 2642
all 2643
all 2644
all 2645
spec 630 721 1005
spec 2646 745 2647
spec 2627 1860 2648
spec 2596 364 2649
spec 2566 148 2650
mp 2537 2651 1005
= 7 2313
imp 2653 89
all 2654
imp 2655 89
+ 2318 5
= 1899 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2656 2662
imp 2663 89
* 364 5
s 2665
+ 2666 1
= 2667 2539
imp 2668 89
all 2669
imp 2670 89
+ 2544 2665
= 1911 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2664 2679
imp 2412 2680
imp 2147 2681
= 7 2331
imp 2683 89
all 2684
imp 2685 89
+ 2337 5
= 2336 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2686 2692
imp 2693 89
= 822 2568
imp 2695 89
all 2696
imp 2697 89
+ 2573 69
= 1861 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
imp 2694 2706
imp 2442 2707
imp 2200 2708
all 2709
= 7 2351
imp 2711 89
all 2712
imp 2713 89
+ 2357 5
= 2356 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
* 823 1861
s 2723
= 822 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 69
= 1868 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2722 2737
imp 2611 2738
imp 2250 2739
all 2740
all 2741
spec 2742 512 1005
spec 2710 112 2743
spec 2682 5 2744
mp 2142 2745 1005
mp 2397 2746 1005
mp 2311 2747 1005
mp 2525 2652 2748
subst 1967 148 127 2508 2749
mp 1966 1005 2750
intro 2751
gen 2752
mp 1933 1965 2753
intro 2754
dne 2755
mp 1915 1005 2756
intro 2757
gen 2758
mp 1879 1914 2759
intro 2760
dne 2761
mp 1859 1005 2762
intro 2763
gen 2764
mp 1826 1858 2765
intro 2766
dne 2767
mp 37 1005 2768
intro 2769
gen 2770
mp 1777 1809 2771
intro 2772
dne 2773
intro 2774
intro 2775
gen 2776
gen 2777
intro 2778
intro 2779
gen 2780
mp 1514 1760 2781
mp 1408 1483 2782
intro 2783
intro 2784
intro 2785
intro 2786
intro 2787
intro 2788
intro 2789
gen 2790
gen 2791
gen 2792
gen 2793
gen 2794
gen 2795
gen 2796
gen 2797
gen 2798
gen 2799
gen 2800
mp 912 1390 2801
intro 2802
imp 363 268
imp 229 2804
all 2805
+ 364 17
+ 2807 1
= 2808 5
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
imp 2815 89
imp 229 2816
imp 2817 89
imp 2818 89
all 2819
+ 512 112
+ 2821 1
= 2822 5
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 271 2827
imp 2828 89
imp 2829 89
imp 229 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
spec 281 113 1005
spec 2835 5 2836
* 563 5
s 2838
= 562 2839
imp 2840 89
all 2841
imp 2842 89
* 1 2839
+ 2844 127
= 17 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2843 2850
imp 2851 89
= 169 519
imp 2853 89
all 2854
imp 2855 89
imp 1299 325
imp 2856 2857
all 2858
all 2859
imp 2860 89
imp 2852 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 699 650
imp 683 2870
all 2871
all 2872
imp 2873 89
all 2874
+ 364 1
= 2876 5
imp 2877 89
all 2878
imp 2879 89
= 8 364
imp 2881 89
all 2882
imp 2883 89
imp 2884 268
imp 229 2885
all 2886
+ 512 1
= 2888 5
imp 2889 89
all 2890
imp 2891 89
imp 1299 650
imp 2856 2893
all 2894
all 2895
imp 2896 89
all 2897
imp 2898 89
imp 2892 2899
imp 2887 2900
imp 229 2901
= 2458 5
imp 2903 89
all 2904
imp 2905 89
* 168 793
s 2907
= 7 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 5
= 800 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 650
imp 511 2922
all 2923
all 2924
imp 2925 89
all 2926
imp 2927 89
imp 2906 2928
imp 271 2929
imp 229 2930
all 2931
= 738 521
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 518 2937
imp 2938 89
imp 2939 650
imp 511 2940
all 2941
all 2942
imp 2943 89
all 2944
imp 2945 89
imp 2479 2946
imp 271 2947
imp 229 2948
all 2949
all 2950
spec 663 127 1005
spec 2951 112 2952
spec 2932 17 2953
spec 2902 1 2954
mp 229 2955 1005
mp 2806 2956 1005
= 2876 2807
imp 2958 89
all 2959
imp 2960 89
= 2888 2821
imp 2962 89
all 2963
imp 2964 89
imp 2826 2892
imp 2965 2966
= 2458 17
imp 2968 89
all 2969
imp 2970 89
imp 108 2906
imp 2971 2972
all 2973
+ 127 5
spec 125 127 1005
spec 2974 2975 2976
spec 2967 1 2977
= 2975 2975
spec 2959 5 1005
refl 2975
law 2981
mp 2979 2980 2982
intro 2983
mp 2961 2978 2984
mp 2812 2985 1005
mp 2880 2957 2986
* 1860 5
s 2988
= 1989 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 364
= 17 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
= 169 690
imp 3003 89
all 3004
imp 3005 89
imp 2921 325
imp 3006 3007
all 3008
all 3009
imp 3010 89
imp 3002 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
* 563 112
s 3020
= 562 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 127
= 5 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
= 127 1043
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 1041 3039
imp 3040 89
= 112 1043
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 1041 3046
imp 3047 89
imp 3041 3048
imp 2856 3049
all 3050
all 3051
imp 3052 89
imp 3034 3053
imp 3054 89
imp 3055 89
all 3056
imp 2884 416
imp 229 3058
all 3059
= 8 512
imp 3061 89
all 3062
imp 3063 89
imp 3064 497
imp 229 3065
all 3066
* 1860 127
s 3068
= 169 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 17
= 5 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 364 521
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 518 3087
imp 3088 89
imp 3089 535
imp 3006 3090
all 3091
all 3092
imp 3093 89
imp 3082 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 264 3099
imp 3067 3100
imp 493 3101
imp 264 368
imp 229 3103
all 3104
= 169 384
imp 3106 89
all 3107
imp 3108 89
* 1 384
+ 3110 17
= 5 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
= 512 692
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 689 3123
imp 3124 89
= 112 692
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 689 3130
imp 3131 89
imp 3125 3132
imp 511 3133
all 3134
all 3135
imp 3136 89
imp 3118 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 363 3142
imp 3105 3143
imp 359 3144
all 3145
spec 551 1 1005
spec 550 5 3147
spec 3146 112 3148
spec 3102 17 3149
mp 225 3150 1005
mp 3060 3151 1005
= 2822 17
imp 3153 89
all 3154
imp 3155 89
= 113 2821
imp 3157 89
all 3158
imp 3159 89
+ 519 127
= 128 3161
imp 3162 89
all 3163
imp 3164 89
+ 3161 1
= 3166 5
imp 3167 89
all 3168
imp 3169 89
imp 3170 635
imp 3165 3171
= 2876 17
imp 3173 89
all 3174
imp 3175 89
imp 108 2880
imp 3176 3177
all 3178
spec 125 17 1005
spec 3179 2807 3180
spec 3172 5 3181
+ 17 364
= 3183 2807
spec 3158 364 1005
+ 1 112
= 113 3186
spec 15 17 1005
spec 3187 364 3188
mp 3184 3185 3189
intro 3190
mp 3160 3182 3191
mp 3156 3192 1005
mp 117 3152 3193
* 1916 5
s 3195
= 2002 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 512
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
= 169 793
imp 3210 89
all 3211
imp 3212 89
imp 1841 325
imp 3213 3214
all 3215
all 3216
imp 3217 89
imp 3209 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
spec 3224 1 1005
imp 1299 3048
imp 2856 3228
all 3229
all 3230
imp 3231 89
imp 3034 3232
imp 3233 89
spec 3014 17 1005
mp 3034 1005 1005
= 665 690
imp 3237 89
all 3238
imp 3239 89
= 364 936
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 935 3245
imp 3246 89
= 127 936
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 935 3252
imp 3253 89
imp 3247 3254
imp 3240 3255
= 364 692
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 689 3261
imp 3262 89
imp 3125 3263
imp 3213 3264
all 3265
spec 3266 5 1005
spec 3256 1 3267
mp 2856 3268 1005
imp 1608 3247
imp 3240 3270
imp 1841 3125
imp 3213 3272
all 3273
spec 3274 5 1005
spec 3271 1 3275
mp 2856 3276 1005
mp 1299 3277 1005
mp 3041 3269 3278
intro 3279
intro 3280
gen 3281
gen 3282
mp 3231 3236 3283
intro 3284
mp 3234 3235 3285
intro 3286
mp 3016 3227 3287
intro 3288
intro 3289
mp 3052 1005 1005
intro 3291
intro 3292
mp 3054 1005 3293
intro 3294
dne 3295
mp 3052 3290 3296
intro 3297
intro 3236
intro 3299
mp 3054 1005 3300
intro 3301
dne 3302
mp 3034 3298 3303
intro 3304
mp 3055 3305 1005
mp 3226 1005 3306
intro 3307
gen 3308
mp 3057 3194 3309
intro 3310
dne 3311
mp 3019 1005 3312
intro 3313
gen 3314
mp 2875 2987 3315
intro 3316
dne 3317
intro 3318
mp 2812 1005 1005
intro 3320
intro 3321
mp 2814 1005 3322
intro 3323
dne 3324
mp 2812 3319 3325
intro 3326
mp 2806 1005 1005
intro 3328
intro 3329
mp 2814 1005 3330
intro 3331
dne 3332
mp 2806 3327 3333
intro 3334
mp 2815 1005 1005
intro 3336
intro 3337
mp 2817 1005 3338
intro 3339
dne 3340
mp 2815 3335 3341
intro 3342
mp 229 1005 1005
intro 3344
intro 3345
mp 2817 1005 3346
intro 3347
dne 3348
mp 229 3343 3349
intro 3350
mp 2818 3351 1005
mp 2869 1005 3352
intro 3353
gen 3354
mp 2820 2837 3355
intro 3356
dne 3357
gen 3358
gen 3359
gen 3360
gen 3361
mp 716 2803 3362
intro 3363
imp 699 3048
imp 1095 3365
all 3366
all 3367
imp 3368 89
all 3369
imp 3370 89
imp 264 3371
all 3372
= 25 17
imp 3374 89
all 3375
imp 3376 89
spec 3372 5 1005
spec 92 5 1005
mp 3377 3378 3379
intro 3380
= 169 561
imp 3382 89
all 3383
imp 3384 89
imp 3385 3365
all 3386
all 3387
imp 3388 89
all 3389
imp 3390 89
imp 423 3391
imp 3372 3392
all 3393
= 2 17
imp 3395 89
all 3396
imp 3397 89
= 169 0
imp 3399 89
all 3400
imp 3401 89
imp 3402 651
all 3403
all 3404
imp 3405 89
all 3406
imp 3407 89
imp 3398 3408
ind 3372
= 0 318
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 307 3415
imp 3416 89
imp 1050 3417
imp 3402 3418
all 3419
all 3420
spec 3406 0 1005
= 169 17
imp 3423 89
all 3424
imp 3425 89
spec 181 5 1005
= 665 0
imp 3428 89
all 3429
imp 3430 89
= 665 5
imp 3432 89
all 3433
imp 3434 89
imp 97 3435
imp 3431 3436
= 562 17
imp 3438 89
all 3439
imp 3440 89
= 562 5
imp 3442 89
all 3443
imp 3444 89
imp 108 3445
imp 3441 3446
all 3447
spec 125 6 1005
spec 3448 0 3449
spec 3437 5 3450
mp 3402 3451 1005
spec 97 5 1005
mp 3398 3452 3453
mp 3426 3427 3454
intro 3455
dne 3456
intro 3457
intro 3458
gen 3459
gen 3460
mp 3421 3422 3461
intro 3462
intro 3463
mp 3409 3410 3464
mp 264 1005 1005
= 169 563
imp 3467 89
all 3468
imp 3469 89
imp 1299 535
imp 3470 3471
all 3472
all 3473
imp 3474 89
all 3475
imp 3476 89
imp 943 89
all 3478
imp 1284 89
= 793 318
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 307 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
all 3490
spec 335 364 1005
spec 3491 127 3492
spec 3480 5 3493
= 169 1860
imp 3495 89
all 3496
imp 3497 89
imp 2921 3132
imp 3498 3499
all 3500
all 3501
imp 3502 89
all 3503
imp 3504 89
= 169 1422
imp 3506 89
all 3507
imp 3508 89
+ 1427 17
= 5 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3509 3515
imp 3516 89
imp 3263 3132
imp 683 3518
all 3519
all 3520
imp 3521 89
imp 3517 3522
imp 3523 89
imp 3524 89
all 3525
= 216 364
imp 3527 89
all 3528
imp 3529 89
= 59 512
imp 3531 89
all 3532
imp 3533 89
imp 2884 3534
imp 229 3535
all 3536
= 169 1455
imp 3538 89
all 3539
imp 3540 89
+ 1460 17
= 5 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
= 512 1292
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 1290 3554
imp 3555 89
= 112 1292
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 1290 3561
imp 3562 89
imp 3556 3563
imp 2856 3564
all 3565
all 3566
imp 3567 89
imp 3549 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 2884 3573
imp 3537 3574
imp 3530 3575
= 216 512
imp 3577 89
all 3578
imp 3579 89
= 59 519
imp 3581 89
all 3582
imp 3583 89
imp 264 3584
imp 229 3585
all 3586
= 5 852
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 850 3592
imp 3593 89
= 519 2914
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 2912 3599
imp 3600 89
= 112 2914
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 2912 3606
imp 3607 89
imp 3601 3608
imp 511 3609
all 3610
all 3611
imp 3612 89
imp 3594 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3064 3618
imp 3587 3619
imp 3580 3620
all 3621
= 690 521
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 518 3627
imp 3628 89
imp 3629 535
imp 511 3630
all 3631
all 3632
imp 3633 89
imp 507 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 264 3639
imp 500 3640
imp 493 3641
all 3642
all 3643
spec 551 5 1005
spec 3644 112 3645
spec 3622 17 3646
spec 3576 1 3647
mp 359 3648 1005
= 8 519
imp 3650 89
all 3651
imp 3652 89
imp 3653 3534
imp 229 3654
spec 3655 1 1005
mp 229 3656 1005
= 128 512
imp 3658 89
all 3659
imp 3660 89
= 25 364
imp 3662 89
all 3663
imp 3664 89
imp 2880 108
imp 3665 3666
spec 125 1 1005
spec 124 112 3668
spec 3667 364 3669
mp 363 3670 1005
mp 3661 3671 1005
mp 3064 3657 3672
intro 3673
intro 3674
gen 3675
mp 371 3649 3676
= 2458 127
imp 3678 89
all 3679
imp 3680 89
= 25 690
imp 3682 89
all 3683
imp 3684 89
imp 2479 108
imp 3685 3686
spec 124 512 3668
spec 3687 112 3688
= 8 690
imp 3690 89
all 3691
imp 3692 89
imp 1175 3693
= 8 793
imp 3695 89
all 3696
imp 3697 89
imp 1299 3698
all 3699
= 8 800
imp 3701 89
all 3702
imp 3703 89
imp 1309 3704
all 3705
all 3706
spec 556 512 1005
spec 3707 364 3708
spec 3700 17 3709
spec 3694 1 3710
mp 943 3711 1005
mp 3653 3689 3712
mp 3681 3713 1005
mp 363 3677 3714
= 169 1916
imp 3716 89
all 3717
imp 3718 89
imp 1841 3563
imp 3719 3720
all 3721
all 3722
imp 3723 89
all 3724
imp 3725 89
spec 3724 1 1005
= 5 364
imp 3728 89
= 512 1203
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 1202 3734
imp 3735 89
= 127 1203
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 1202 3741
imp 3742 89
imp 3736 3743
imp 1183 3744
= 364 2914
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 2912 3750
imp 3751 89
imp 3601 3752
imp 3006 3753
all 3754
spec 3755 5 1005
spec 3745 1 3756
mp 683 3757 1005
= 7 1185
imp 3759 89
all 3760
imp 3761 89
+ 1190 5
= 738 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 3736
imp 1183 3771
imp 1792 3601
imp 3006 3773
all 3774
spec 3775 5 1005
spec 3772 1 3776
mp 683 3777 1005
mp 2921 3778 1005
mp 3263 3758 3779
intro 3780
= 25 512
imp 3782 89
all 3783
imp 3784 89
imp 1436 89
imp 3786 3435
imp 121 3787
spec 210 5 1005
spec 3788 364 3789
= 665 6
imp 3791 89
all 3792
imp 3793 89
imp 3794 121
spec 252 5 1005
spec 3795 364 3796
mp 3498 3797 1005
mp 3785 3790 3798
mp 3729 3799 1005
mp 683 3781 3800
mp 3132 1005 3801
intro 3802
= 169 1318
imp 3804 89
all 3805
imp 3806 89
+ 1323 17
= 127 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
= 1 17
refl 5
law 3817
subst 3816 5 364 1005 3818
* 1860 793
s 3820
= 7 3821
imp 3822 89
all 3823
imp 3824 89
* 1 3821
+ 3826 5
= 800 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3825 3832
imp 3833 89
* 1916 690
s 3835
= 7 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 5
= 127 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
= 562 3821
imp 3850 89
all 3851
imp 3852 89
+ 3826 127
= 800 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
* 1916 800
s 3862
= 1989 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 364
= 738 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
= 7 3863
imp 3877 89
all 3878
imp 3879 89
+ 3868 5
= 738 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3880 3886
imp 3887 89
imp 3888 2425
imp 3876 3889
* 2003 738
s 3891
= 169 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 17
= 745 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
= 7 3892
imp 3906 89
all 3907
imp 3908 89
+ 3897 5
= 745 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 3917 104
imp 3905 3918
all 3919
* 283 745
s 3921
= 169 3922
imp 3923 89
all 3924
imp 3925 89
* 1 3922
+ 3927 17
= 721 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3926 3933
imp 3934 89
= 7 3922
imp 3936 89
all 3937
imp 3938 89
+ 3927 5
= 721 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3939 3945
imp 3946 89
imp 3947 104
imp 3935 3948
all 3949
all 3950
= 728 462
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 460 3956
imp 3957 89
= 728 617
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 616 3963
imp 3964 89
imp 3965 104
imp 3958 3966
all 3967
all 3968
all 3969
spec 630 793 1005
spec 3970 690 3971
spec 3951 364 3972
spec 3920 112 3973
spec 3890 1 3974
mp 3861 3975 1005
mp 3834 3976 1005
subst 3849 112 1 3977 1005
intro 3978
* 6 800
s 3980
= 169 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 17
= 738 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
= 1 512
refl 364
law 3996
subst 3995 364 5 3819 3997
subst 3994 5 364 3998 1005
mp 3834 3979 3999
subst 3815 364 5 3819 4000
mp 3132 1005 4001
intro 4002
mp 3729 3803 4003
intro 4004
dne 4005
intro 4006
intro 4007
gen 4008
gen 4009
mp 3502 3727 4010
intro 4011
intro 4012
mp 3521 1005 1005
intro 4014
intro 4015
mp 3523 1005 4016
intro 4017
dne 4018
mp 3521 4013 4019
intro 4020
mp 3517 1005 1005
intro 4022
intro 4023
mp 3523 1005 4024
intro 4025
dne 4026
mp 3517 4021 4027
intro 4028
mp 3524 4029 1005
mp 3726 1005 4030
intro 4031
gen 4032
mp 3526 3715 4033
intro 4034
dne 4035
mp 3505 1005 4036
intro 4037
gen 4038
mp 3479 3494 4039
intro 4040
dne 4041
mp 3477 1005 4042
intro 4043
gen 4044
mp 3370 3466 4045
intro 4046
dne 4047
intro 4048
= 25 168
imp 4050 89
all 4051
imp 4052 89
imp 186 108
imp 4053 4054
spec 124 193 3668
spec 4055 17 4056
spec 102 1 1005
mp 102 4057 4058
mp 423 4059 1005
mp 264 4049 4060
intro 4061
intro 4062
gen 4063
mp 3394 3465 4064
mp 3373 3381 4065
intro 4066
intro 4067
intro 4068
gen 4069
gen 4070
gen 4071
gen 4072
mp 664 3364 4073
intro 4074
+ 470 5
= 4076 364
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 616 4081
imp 4082 89
+ 470 17
= 4084 364
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 460 4089
imp 4090 89
= 665 1422
imp 4092 89
all 4093
imp 4094 89
* 1422 1
+ 4096 112
= 4097 512
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
+ 4096 5
= 4105 512
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 1426 4110
imp 4111 89
imp 4112 1436
imp 4104 4113
* 1455 1
+ 4115 17
= 4116 519
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 3541 4121
imp 4122 89
+ 4115 5
= 4124 519
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 1459 4129
imp 4130 89
imp 4131 104
imp 4123 4132
all 4133
= 587 690
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 586 4139
imp 4140 89
= 289 690
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 287 4146
imp 4147 89
imp 4148 104
imp 4141 4149
all 4150
all 4151
spec 606 127 1005
spec 4152 302 4153
spec 4134 5 4154
spec 4114 1 4155
imp 1435 4112
* 514 1
+ 4158 5
= 4159 519
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 518 4164
imp 4165 89
imp 528 4166
all 4167
= 309 690
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 307 4173
imp 4174 89
imp 1062 4175
all 4176
all 4177
spec 611 127 1005
spec 4178 112 4179
spec 4168 17 4180
spec 4157 5 4181
mp 469 4182 1005
mp 4091 4156 4183
spec 4157 1 4181
mp 624 4185 1005
mp 4083 4184 4186
intro 4187
intro 4188
gen 4189
gen 4190
gen 4191
gen 4192
gen 4193
mp 631 4075 4194
intro 4195
mp 307 1005 1005
intro 4197
intro 4198
mp 324 1005 4199
intro 4200
dne 4201
mp 307 1005 4202
mp 322 1005 1005
intro 4204
intro 4205
mp 324 1005 4206
intro 4207
dne 4208
spec 4086 1 1005
* 428 5
+ 4211 17
= 4212 1
subst 1970 127 318 1005 2294
= 4212 42
= 470 461
spec 66 303 1005
spec 4216 1 4217
refl 309
law 4219
subst 4215 308 317 4218 4220
subst 4213 318 127 4214 4221
mp 310 4210 4222
intro 4223
mp 4088 1005 4224
intro 4225
gen 4226
mp 321 4209 4227
intro 4228
dne 4229
mp 313 4203 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
mp 612 4196 4237
intro 4238
imp 573 89
all 4240
+ 568 17
= 569 4242
+ 1 127
= 4244 3186
imp 4245 1915
+ 1 364
= 4247 13
= 364 5
imp 4248 4249
all 4250
spec 46 112 1005
spec 4251 17 4252
spec 4246 568 4253
* 563 17
+ 4255 127
= 4256 1
* 563 1
+ 4258 112
+ 4255 112
= 4259 4260
imp 264 1436
imp 121 4262
spec 214 5 1005
spec 4263 1 4264
= 665 563
imp 4266 89
all 4267
imp 4268 89
= 562 1860
imp 4270 89
all 4271
imp 4272 89
+ 2838 112
= 4274 512
+ 4258 127
= 4276 512
imp 4277 204
imp 4275 4278
imp 4273 4279
= 1989 1916
imp 4281 89
all 4282
imp 4283 89
+ 2988 127
= 4285 519
* 1860 1
+ 4287 364
= 4288 519
imp 4289 204
imp 4286 4290
imp 4284 4291
all 4292
= 2002 2003
imp 4294 89
all 4295
imp 4296 89
+ 3195 364
= 4298 690
* 1916 1
+ 4300 17
= 4301 690
imp 4302 204
imp 4299 4303
imp 4297 4304
all 4305
all 4306
= 562 2035
imp 4308 89
all 4309
imp 4310 89
* 2003 5
+ 4312 112
= 4313 793
* 2003 1
+ 4315 17
= 4316 793
imp 4317 204
imp 4314 4318
imp 4311 4319
all 4320
all 4321
all 4322
= 569 800
= 572 800
imp 4325 204
imp 4324 4326
imp 567 4327
all 4328
all 4329
all 4330
all 4331
spec 581 364 1005
spec 4332 127 4333
spec 4323 17 4334
spec 4307 112 4335
spec 4293 1 4336
spec 4280 5 4337
mp 4269 4338 1005
mp 573 4339 1005
mp 570 4340 1005
mp 108 4265 4341
= 1989 1860
imp 4343 89
all 4344
imp 4345 89
= 4256 512
= 4259 512
imp 4348 264
imp 4347 4349
imp 4346 4350
= 2002 1916
imp 4352 89
all 4353
imp 4354 89
+ 2988 364
= 4356 519
+ 4287 127
= 4358 519
imp 4359 204
imp 4357 4360
imp 4355 4361
all 4362
= 2138 2003
imp 4364 89
all 4365
imp 4366 89
+ 3195 512
= 4368 690
imp 4369 4303
imp 4367 4370
all 4371
all 4372
spec 4323 112 4334
spec 4373 17 4374
spec 4363 5 4375
spec 4351 1 4376
mp 567 4377 1005
mp 570 4378 1005
mp 573 4379 1005
mp 204 4342 4380
subst 3816 5 1 4381 3818
subst 1552 1 5 4382 1640
refl 4242
law 4384
subst 4261 5 1 4383 4385
= 1 4274
refl 572
law 4388
subst 4387 572 364 1005 4389
subst 1967 572 4242 4386 4390
subst 4257 364 4242 4391 1005
mp 4243 4254 4392
mp 1859 1005 4393
intro 4394
gen 4395
mp 4241 1005 4396
intro 4397
dne 4398
mp 37 1005 4399
intro 4400
gen 4401
mp 590 1005 4402
intro 4403
dne 4404
intro 4405
mp 598 1005 1005
intro 4407
intro 4408
mp 600 1005 4409
intro 4410
dne 4411
mp 598 4406 4412
intro 4413
mp 287 1005 1005
intro 4415
intro 4416
mp 600 1005 4417
intro 4418
dne 4419
mp 287 4414 4420
intro 4421
mp 601 4422 1005
intro 4423
mp 591 1005 1005
intro 4425
intro 4426
mp 593 1005 4427
intro 4428
dne 4429
mp 591 4424 4430
intro 4431
mp 586 1005 1005
intro 4433
intro 4434
mp 593 1005 4435
intro 4436
dne 4437
mp 586 4432 4438
intro 4439
mp 594 4440 1005
intro 4441
intro 4442
gen 4443
gen 4444
gen 4445
gen 4446
mp 607 4239 4447
intro 4448
s 4256
+ 4450 1
= 4451 4256
imp 4452 89
all 4453
imp 4454 89
spec 181 569 1005
+ 4274 1
= 4457 4256
imp 4458 89
all 4459
imp 4460 89
= 4451 4274
imp 4462 89
all 4463
imp 4464 89
* 1860 112
+ 4466 364
s 4467
+ 4468 1
* 1860 17
+ 4470 127
= 4469 4471
imp 4472 89
all 4473
imp 4474 89
+ 4471 1
= 4476 5
imp 4477 89
all 4478
imp 4479 89
= 4469 5
imp 4481 89
all 4482
imp 4483 89
imp 4480 4484
imp 4475 4485
* 1916 127
+ 4487 512
s 4488
+ 4489 1
= 4490 17
imp 4491 89
all 4492
imp 4493 89
= 4490 5
imp 4495 89
all 4496
imp 4497 89
imp 108 4498
imp 4494 4499
all 4500
s 569
spec 125 4502 1005
spec 4501 572 4503
spec 4486 569 4504
+ 4255 563
+ 4506 1
= 4507 4274
imp 4508 89
all 4509
imp 4510 89
= 4451 4506
imp 4512 89
all 4513
imp 4514 89
+ 4466 1860
= 4469 4516
imp 4517 89
all 4518
imp 4519 89
+ 4516 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
imp 4525 4484
imp 4520 4526
+ 568 561
spec 4501 4528 4503
spec 4527 572 4529
+ 4255 561
+ 4531 1
= 4532 4506
imp 4533 89
all 4534
imp 4535 89
= 4451 4531
imp 4537 89
all 4538
imp 4539 89
+ 4466 563
= 4469 4541
imp 4542 89
all 4543
imp 4544 89
+ 4541 1
= 4546 5
imp 4547 89
all 4548
imp 4549 89
imp 4550 4484
imp 4545 4551
+ 568 283
spec 4501 4553 4503
spec 4552 4528 4554
= 4502 4553
= 4450 1
imp 4557 4484
spec 110 4502 1005
spec 4558 4553 4559
= 1 4531
addS 568 112
law 4562
refl 4553
law 4564
subst 4561 4553 4502 4563 4565
mp 4556 4560 4566
mp 4540 4555 4567
+ 4255 1
= 4569 4255
imp 4570 89
all 4571
imp 4572 89
+ 4466 1
= 4574 4466
imp 4575 89
all 4576
imp 4577 89
= 1989 5
imp 4579 89
all 4580
imp 4581 89
+ 4466 5
= 4546 4583
imp 4584 89
all 4585
imp 4586 89
imp 4582 4587
imp 4578 4588
+ 4487 1
= 4590 4487
imp 4591 89
all 4592
imp 4593 89
+ 4487 17
+ 4595 1
+ 4487 5
= 4596 4597
imp 4598 89
all 4599
imp 4600 89
imp 108 4601
imp 4594 4602
all 4603
* 2003 364
+ 4605 1
= 4606 112
imp 4607 89
all 4608
imp 4609 89
+ 4605 17
+ 4611 1
= 4612 135
imp 4613 89
all 4614
imp 4615 89
imp 108 4616
imp 4610 4617
all 4618
all 4619
spec 144 568 1005
spec 4620 568 4621
spec 4604 283 4622
spec 4589 561 4623
spec 92 568 1005
mp 4573 4624 4625
mp 567 4626 1005
mp 4536 4568 4627
mp 4515 4530 4628
+ 2838 1
= 4630 4274
imp 4631 89
all 4632
imp 4633 89
= 4507 2838
imp 4635 89
all 4636
imp 4637 89
= 4521 4470
imp 4639 89
all 4640
imp 4641 89
+ 4470 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
imp 4647 4525
imp 4642 4648
+ 4487 1916
+ 4650 1
= 4651 17
imp 4652 89
all 4653
imp 4654 89
= 4651 5
imp 4656 89
all 4657
imp 4658 89
imp 108 4659
imp 4655 4660
all 4661
spec 125 4528 1005
spec 4662 571 4663
spec 4649 572 4664
* 563 168
+ 4666 1
= 4667 2838
imp 4668 89
all 4669
imp 4670 89
= 4507 4666
imp 4672 89
all 4673
imp 4674 89
* 1860 283
= 4521 4676
imp 4677 89
all 4678
imp 4679 89
+ 4676 1
= 4681 5
imp 4682 89
all 4683
imp 4684 89
imp 4685 4525
imp 4680 4686
* 561 6
spec 4662 4688 4663
spec 4687 571 4689
= 4528 4688
= 4506 1
imp 4692 4525
spec 110 4528 1005
spec 4693 4688 4694
= 1 4666
mulS 561 5
law 4697
refl 4688
law 4699
subst 4696 4688 4528 4698 4700
mp 4691 4695 4701
mp 4675 4690 4702
= 1989 563
imp 4704 89
all 4705
imp 4706 89
= 2002 1860
imp 4708 89
all 4709
imp 4710 89
= 4681 2988
imp 4712 89
all 4713
imp 4714 89
imp 3435 4715
imp 4711 4716
= 2138 1916
imp 4718 89
all 4719
imp 4720 89
* 1916 17
+ 4722 1
= 4723 3195
imp 4724 89
all 4725
imp 4726 89
imp 108 4727
imp 4721 4728
all 4729
= 2143 112
imp 4731 89
all 4732
imp 4733 89
* 2003 17
+ 4735 1
= 4736 148
imp 4737 89
all 4738
imp 4739 89
imp 108 4740
imp 4734 4741
all 4742
all 4743
spec 157 561 1005
spec 4744 561 4745
spec 4730 6 4746
spec 4717 1 4747
spec 92 561 1005
mp 4707 4748 4749
mp 186 4750 1005
mp 4671 4703 4751
mp 4638 4665 4752
= 572 572
spec 4632 17 1005
mp 4754 4755 4389
intro 4756
mp 4634 4753 4757
mp 4511 4629 4758
mp 4465 4505 4759
= 572 569
= 4274 1
imp 4762 4480
spec 110 572 1005
spec 4763 569 4764
= 1 4256
refl 569
law 4767
subst 4766 569 364 1005 4768
subst 4762 364 569 4769 1005
mp 4761 4765 4770
mp 4461 4760 4771
mp 4455 4456 4772
intro 4773
imp 204 89
spec 559 1 1005
spec 558 5 4776
mp 4775 4777 1005
mp 186 4774 4778
intro 4779
dne 4780
intro 4781
intro 4782
intro 4783
gen 4784
gen 4785
gen 4786
gen 4787
gen 4788
gen 4789
mp 582 4449 4790
intro 4791
imp 1552 89
spec 210 1 1005
spec 209 5 4794
imp 272 264
spec 206 5 1005
spec 4796 1 4797
mp 200 4798 1005
mp 204 4795 4799
imp 1436 121
spec 110 5 1005
spec 4801 1 4802
subst 1552 1 5 1005 1640
mp 104 4803 4804
mp 108 1005 4805
intro 4806
mp 4793 4800 4807
intro 4808
gen 4809
gen 4810
mp 560 4792 4811
intro 4812
+ 5 317
= 4814 127
spec 3663 317 1005
* 5 428
+ 17 4817
= 4818 1
= 25 42
spec 15 5 1005
spec 4820 317 4821
subst 4819 318 127 4214 4822
mp 4815 4816 4823
intro 4824
mp 3665 1005 4825
intro 4826
gen 4827
mp 321 4209 4828
intro 4829
dne 4830
intro 4831
gen 4832
gen 4833
gen 4834
gen 4835
mp 557 4813 4836
intro 4837
* 1018 1
* 1422 17
s 4840
= 4839 4841
imp 4842 89
all 4843
imp 4844 89
imp 1016 4845
all 4846
imp 4847 89
all 4848
imp 204 368
imp 229 4850
all 4851
* 951 1
* 882 17
s 4854
= 4853 4855
imp 4856 89
all 4857
imp 4858 89
imp 423 4859
all 4860
imp 4861 89
all 4862
imp 4863 89
imp 4852 4864
imp 359 4865
spec 442 17 1005
spec 4866 5 4867
mp 493 4868 1005
mp 500 4869 1005
+ 1427 112
= 5 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4095 4876
imp 4877 89
imp 699 3132
imp 683 4879
all 4880
all 4881
imp 4882 89
imp 4878 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
s 4211
* 427 364
+ 4890 17
* 4889 4891
+ 364 4892
= 4893 462
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 460 4898
imp 4899 89
* 1455 112
s 4901
* 1454 519
+ 4903 127
* 4902 4904
+ 519 4905
= 4906 521
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 518 4911
imp 4912 89
imp 528 4913
imp 511 4914
all 4915
all 4916
imp 4917 89
imp 4900 4918
imp 4919 89
s 308
* 302 127
+ 4922 5
* 4921 4923
+ 127 4924
spec 4886 4925 1005
= 25 427
imp 4927 89
all 4928
imp 4929 89
imp 121 3794
spec 175 5 1005
spec 4931 302 4932
= 128 427
imp 4934 89
all 4935
imp 4936 89
= 25 127
imp 4938 89
all 4939
imp 4940 89
= 113 364
imp 4942 89
all 4943
imp 4944 89
imp 2880 121
imp 4945 4946
= 128 17
imp 4948 89
all 4949
imp 4950 89
imp 108 635
imp 4951 4952
all 4953
spec 125 5 1005
spec 4954 112 4955
spec 4947 302 4956
mp 4941 4957 1005
+ 778 1
= 4959 427
imp 4960 89
all 4961
imp 4962 89
= 128 778
imp 4964 89
all 4965
imp 4966 89
* 51 364
= 2876 4968
imp 4969 89
all 4970
imp 4971 89
+ 4968 1
= 4973 5
imp 4974 89
all 4975
imp 4976 89
imp 4977 2880
imp 4972 4978
= 2888 17
imp 4980 89
all 4981
imp 4982 89
imp 108 2892
imp 4983 4984
all 4985
* 51 112
spec 125 112 1005
spec 4986 4987 4988
spec 4979 302 4989
= 112 4987
imp 2425 2880
spec 110 112 1005
spec 4992 4987 4993
= 1 778
spec 56 112 1005
refl 4987
law 4997
subst 4995 4987 112 4996 4998
mp 4991 4994 4999
mp 4967 4990 5000
= 128 127
imp 5002 89
all 5003
imp 5004 89
= 216 283
imp 5006 89
all 5007
imp 5008 89
= 216 561
imp 5010 89
all 5011
imp 5012 89
= 4973 568
imp 5014 89
all 5015
imp 5016 89
imp 2880 5017
imp 5013 5018
= 216 563
imp 5020 89
all 5021
imp 5022 89
* 51 17
+ 5024 1
= 5025 2838
imp 5026 89
all 5027
imp 5028 89
imp 108 5029
imp 5023 5030
all 5031
= 5025 148
imp 5033 89
all 5034
imp 5035 89
imp 108 5036
imp 493 5037
all 5038
all 5039
spec 157 51 1005
spec 5040 168 5041
spec 5032 112 5042
spec 5019 112 5043
spec 220 17 1005
mp 5009 5044 5045
spec 92 112 1005
mp 5005 5046 5047
mp 4963 5001 5048
mp 4937 4958 5049
mp 4930 4933 5050
mp 460 1005 5051
* 1 4923
+ 5053 127
* 5054 303
+ 5055 5
= 4925 5056
spec 4895 5054 1005
s 470
* 5059 4891
+ 364 5060
* 1 4891
+ 5062 364
* 5063 428
+ 5064 17
= 5061 5065
s 4096
* 1421 512
+ 5068 5
* 5067 5069
+ 512 5070
* 1 5069
+ 5072 512
* 5073 1422
+ 5074 5
= 5071 5075
all 5076
s 4115
* 1454 17
+ 5079 5
* 5078 5080
+ 17 5081
* 1 5080
+ 5083 17
* 5084 1455
+ 5085 5
= 5082 5086
all 5087
all 5088
spec 455 302 1005
spec 5089 127 5090
spec 5077 5 5091
spec 5066 1 5092
mp 5057 5058 5093
intro 5094
mp 4897 5052 5095
intro 5096
mp 4900 1005 5097
= 4158 4905
imp 5099 89
all 5100
imp 5101 89
* 846 1
= 5103 5
imp 5104 89
all 5105
imp 5106 89
+ 690 5
= 5108 852
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 850 5113
imp 5114 89
imp 5107 5115
imp 859 5116
+ 5068 112
* 4841 5118
* 561 690
s 5120
= 169 5121
imp 5122 89
all 5123
imp 5124 89
* 1 5121
+ 5126 17
= 793 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5125 5132
imp 5133 89
* 5121 1
= 5135 5
imp 5136 89
all 5137
imp 5138 89
+ 793 5
= 5140 5127
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5125 5145
imp 5146 89
imp 5139 5147
imp 5134 5148
all 5149
* 795 1
= 5151 5
imp 5152 89
all 5153
imp 5154 89
+ 800 5
= 5156 802
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 799 5161
imp 5162 89
imp 5155 5163
imp 809 5164
all 5165
all 5166
+ 738 5
= 5168 462
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 460 5173
imp 5174 89
imp 474 5175
imp 1619 5176
all 5177
all 5178
all 5179
spec 488 512 1005
spec 5180 364 5181
spec 5167 5 5182
spec 5150 1 5183
spec 5117 5119 5184
mp 528 5185 1005
= 4158 4902
imp 5187 89
all 5188
imp 5189 89
* 1860 519
s 5191
* 5192 127
s 5193
= 5103 5194
imp 5195 89
all 5196
imp 5197 89
* 5194 5
= 5103 5199
imp 5200 89
all 5201
imp 5202 89
imp 5198 5203
= 5135 17
imp 5205 89
all 5206
imp 5207 89
= 5135 69
imp 5209 89
all 5210
imp 5211 89
imp 5208 5212
all 5213
spec 249 1018 1005
spec 5214 4841 5215
spec 5204 5118 5216
= 7 512
imp 5218 89
all 5219
imp 5220 89
* 1263 1
= 5222 5194
imp 5223 89
all 5224
imp 5225 89
imp 5221 5226
spec 5227 5 1005
mp 511 5228 1005
mp 5190 5217 5229
mp 5102 5186 5230
intro 5231
intro 5232
gen 5233
gen 5234
mp 4917 5098 5235
intro 5236
mp 4920 4926 5237
intro 5238
mp 4888 1005 5239
intro 5240
gen 5241
mp 4849 4870 5242
intro 5243
dne 5244
intro 5245
intro 5246
intro 5247
gen 5248
gen 5249
gen 5250
gen 5251
mp 552 4838 5252
intro 5253
mp 460 1005 1005
intro 5255
intro 5256
mp 468 1005 5257
intro 5258
dne 5259
mp 460 1005 5260
mp 466 1005 1005
intro 5262
intro 5263
mp 468 1005 5264
intro 5265
dne 5266
+ 512 17
= 5268 4871
imp 5269 89
all 5270
imp 5271 89
= 4096 17
imp 5273 89
all 5274
+ 519 112
+ 1460 127
= 5276 5277
imp 5278 89
all 5279
imp 5280 89
* 8 1422
+ 5282 112
= 5268 5283
spec 5279 8 1005
* 18 1455
+ 5286 127
= 3186 5287
* 5 1422
+ 5289 112
= 1 519
refl 512
law 5292
subst 5291 512 5290 1005 5293
* 17 1455
+ 5295 127
+ 5296 1
= 5297 5287
* 1455 5
= 1 5299
refl 4096
law 5301
subst 5300 4096 17 1005 5302
subst 1113 17 4096 5303 1223
+ 5296 5299
= 5305 1
* 127 364
* 1 5307
* 1 364
* 5 5307
* 5 364
+ 5311 112
+ 5310 5312
+ 5 5313
+ 5309 5314
+ 5308 5315
+ 1 5316
= 1 5287
= 5287 1
+ 5310 5311
+ 5 5320
+ 5309 5321
+ 5308 5322
+ 1 5323
+ 5324 112
* 364 512
* 5 5326
* 5 512
* 17 5326
* 17 512
+ 5329 5330
+ 17 5331
+ 5328 5332
+ 5327 5333
+ 5 5334
+ 5335 127
= 5336 1
+ 5323 112
+ 1 5338
+ 5334 127
+ 5 5340
= 5341 8
= 5340 1
+ 5322 112
+ 5308 5344
+ 5333 127
+ 5327 5346
+ 5327 1
= 5347 5348
= 5346 1
+ 5321 112
+ 5309 5351
+ 5332 127
+ 5328 5353
+ 5328 1
= 5354 5355
= 5353 1
+ 5320 112
+ 5 5358
+ 5331 127
+ 17 5360
= 5361 25
+ 5331 1
+ 5330 1
+ 5329 5364
= 5363 5365
* 512 519
* 112 5367
+ 5368 5
+ 5369 1
+ 5368 8
= 5370 5371
all 5372
spec 23 5310 1005
spec 5373 5311 5374
spec 5366 112 5375
refl 5359
law 5377
subst 5362 5358 5313 5376 5378
+ 5332 1
+ 17 5363
= 5380 5381
+ 112 8
= 159 5383
all 5384
spec 23 5 1005
spec 5385 5320 5386
spec 5382 112 5387
subst 5357 5359 5314 5379 5388
refl 5352
law 5390
subst 5356 5351 5314 5389 5391
+ 5333 1
+ 5328 5380
= 5393 5394
* 17 519
+ 5396 5
+ 5397 1
+ 5396 8
= 5398 5399
all 5400
spec 23 5309 1005
spec 5401 5321 5402
spec 5395 112 5403
subst 5350 5352 5315 5392 5404
refl 5345
law 5406
subst 5349 5344 5315 5405 5407
+ 5334 1
+ 5327 5393
= 5409 5410
* 17 5367
+ 5412 5
+ 5413 1
+ 5412 8
= 5414 5415
all 5416
spec 23 5308 1005
spec 5417 5322 5418
spec 5411 112 5419
subst 5343 5345 5316 5408 5420
refl 5339
law 5422
subst 5342 5338 5316 5421 5423
+ 5335 1
+ 5 5409
= 5425 5426
spec 23 1 1005
spec 22 5323 5428
spec 5427 112 5429
subst 5337 5339 5317 5424 5430
= 5287 4244
= 5286 1
+ 5307 364
+ 51 5434
* 13 5435
+ 5 17
+ 5326 512
+ 51 5438
* 5437 5439
= 5440 1
+ 5308 5309
+ 1 5442
+ 5443 5321
+ 5327 5328
+ 5 5445
+ 5446 5332
= 5447 1
+ 5442 5321
+ 1 5449
+ 5445 5332
+ 5 5451
= 5452 8
+ 5445 1
+ 5327 5355
= 5454 5455
spec 5417 5309 5418
spec 5456 5321 5457
refl 5450
law 5459
subst 5453 5449 5323 5458 5460
+ 5446 1
+ 5 5454
= 5462 5463
spec 22 5442 5428
spec 5464 5321 5465
subst 5448 5450 5324 5461 5466
* 1 5435
* 5 5435
+ 5468 5469
* 5 5439
* 17 5439
+ 5471 5472
= 5473 1
+ 5443 5469
+ 5446 5472
= 5476 5462
= 5472 1
* 5 51
* 5 5434
+ 5479 5480
* 17 51
* 17 5438
+ 5482 5483
= 5484 1
+ 5 5480
+ 17 5483
= 5487 25
+ 5326 1
* 17 5489
+ 5329 70
= 5490 5491
* 112 8
+ 148 238
= 5493 5494
all 5495
spec 74 5 1005
spec 5496 5307 5497
spec 5492 364 5498
refl 5486
law 5500
subst 5488 5480 5320 5499 5501
+ 1 5483
= 5484 5503
spec 53 5 1005
refl 5481
law 5506
subst 5504 5479 5 5505 5507
subst 5485 5486 5321 5502 5508
* 17 216
+ 5482 70
= 5510 5511
spec 5496 51 5497
spec 5512 5434 5513
subst 5478 5481 5321 5509 5514
refl 5475
law 5516
subst 5477 5469 5321 5515 5517
+ 1 5472
= 5473 5519
= 5471 1
* 1 5434
+ 52 5522
* 5 5438
+ 5479 5524
= 5525 1
+ 1 5522
+ 5 5524
= 5528 8
* 5 5489
+ 5327 59
= 5530 5531
spec 74 1 1005
spec 73 5307 5533
spec 5532 364 5534
refl 5527
law 5536
subst 5529 5522 5442 5535 5537
+ 1 5524
= 5525 5539
spec 53 1 1005
refl 5523
law 5542
subst 5540 52 1 5541 5543
subst 5526 5527 5443 5538 5544
* 5 216
+ 5479 59
= 5546 5547
spec 73 51 5533
spec 5548 5434 5549
subst 5521 5523 5443 5545 5550
refl 5470
law 5552
subst 5520 5468 5443 5551 5553
subst 5474 5475 5444 5518 5554
* 5437 1
+ 59 70
= 5556 5557
spec 80 1 1005
spec 79 5 5559
spec 5558 5435 5560
subst 5441 5470 5444 5555 5561
subst 5441 5444 5324 5467 5562
* 13 1422
* 5437 1455
= 5565 5556
= 1455 1
+ 5434 51
+ 5438 51
= 5569 1
+ 51 364
+ 5307 5571
+ 5326 216
+ 51 5489
= 5573 5574
+ 5367 8
+ 5367 1
+ 5 5577
= 5576 5578
all 5579
spec 34 5307 1005
spec 5580 51 5581
spec 5575 364 5582
+ 364 51
+ 5307 5584
+ 512 51
+ 5326 5586
= 5587 5489
+ 1 512
= 2888 5589
spec 15 364 1005
spec 5590 51 5591
refl 5585
law 5593
subst 5588 5584 5571 5592 5594
+ 5438 1
+ 5326 2888
= 5596 5597
+ 5367 5
+ 5599 1
= 5600 5576
all 5601
spec 23 5307 1005
spec 5602 364 5603
spec 5598 51 5604
subst 5570 5585 5572 5595 5605
subst 5570 5572 5435 5583 5606
s 5434
= 1 5569
+ 5434 0
s 5610
+ 5438 0
s 5612
= 5613 193
add0 5434
law 5615
refl 5611
law 5617
subst 5614 5610 5434 5616 5618
addS 5434 0
law 5620
subst 5570 5611 5608 5619 5621
refl 5568
law 5623
subst 5609 5568 5608 5622 5624
= 1455 193
= 1454 1
+ 51 127
* 5628 364
* 5571 512
= 5630 1
+ 364 5307
spec 5590 5307 5591
+ 4968 5307
+ 763 5326
+ 1 5326
= 5635 5636
spec 56 364 1005
refl 5634
law 5639
subst 5637 4968 364 5638 5640
* 5571 1
* 364 1
+ 55 5643
= 5642 5644
+ 51 5
* 5646 1
+ 55 59
= 5647 5648
all 5649
spec 80 51 1005
spec 5650 127 5651
spec 5645 364 5652
subst 5631 5634 5632 5641 5653
subst 5631 5632 5434 5633 5654
* 1 512
= 1454 5656
= 563 1
+ 127 51
= 2876 4247
spec 15 127 1005
spec 5660 51 5661
= 1 5584
= 5584 1
+ 127 0
s 5665
+ 364 0
s 5667
= 5668 193
add0 127
law 5670
refl 5666
law 5672
subst 5669 5665 127 5671 5673
addS 127 0
law 5675
subst 5664 5666 561 5674 5676
refl 5659
law 5678
subst 5663 5659 561 5677 5679
subst 5658 5659 5628 5662 5680
refl 1421
law 5682
subst 5657 561 5628 5681 5683
subst 5627 5629 5434 5655 5684
refl 1422
law 5686
subst 5626 1421 5434 5685 5687
subst 5567 5608 5568 5625 5688
subst 5567 5568 5435 5607 5689
refl 5564
law 5691
subst 5566 1422 5435 5690 5692
= 5286 1460
spec 4820 1 4821
refl 5282
law 5696
subst 5694 8 13 5695 5697
subst 5433 5564 5436 5693 5698
subst 5433 5436 5324 5563 5699
refl 5283
law 5701
subst 5432 5282 5324 5700 5702
subst 5319 5325 5317 5431 5703
subst 5318 5283 5317 5704 5702
+ 5314 5443
+ 5330 127
+ 5329 5707
+ 17 5708
+ 5709 5446
= 5710 1
+ 5309 5313
+ 5308 5712
+ 1 5713
+ 5 5714
+ 5328 5708
+ 5327 5716
+ 5 5717
+ 17 5718
= 5719 1
+ 5 5713
+ 1 5721
+ 17 5717
+ 5 5723
= 5724 8
= 5723 1
+ 5 5712
+ 5308 5727
+ 17 5716
+ 5327 5729
= 5730 5348
+ 17 5355
+ 5328 25
= 5732 5733
+ 5 113
= 5383 5735
all 5736
spec 34 5 1005
spec 5737 5309 5738
spec 5734 5313 5739
refl 5728
law 5741
subst 5731 5727 5315 5740 5742
+ 17 5348
+ 5327 25
= 5744 5745
spec 5737 5308 5738
spec 5746 5712 5747
subst 5726 5728 5316 5743 5748
refl 5722
law 5750
subst 5725 5721 5316 5749 5751
spec 5737 1 5738
spec 32 5713 5753
subst 5720 5722 5317 5752 5754
+ 5313 5443
+ 5 5756
+ 5708 5446
+ 17 5758
= 5759 25
= 5758 1
+ 5309 5312
+ 5308 5762
+ 1 5763
+ 5310 5764
+ 5328 5707
+ 5327 5766
+ 5 5767
+ 5329 5768
= 5769 1
+ 5310 5763
+ 1 5771
+ 5329 5767
+ 5 5773
= 5774 8
= 5773 1
+ 5310 5762
+ 5308 5777
+ 5329 5766
+ 5327 5779
= 5780 5348
+ 5329 5355
+ 5329 1
+ 5328 5783
= 5782 5784
+ 5368 1
+ 5 5786
= 5371 5787
all 5788
spec 34 5310 1005
spec 5789 5309 5790
spec 5785 5312 5791
refl 5778
law 5793
subst 5781 5777 5712 5792 5794
+ 5329 5348
+ 5327 5783
= 5796 5797
spec 5789 5308 5790
spec 5798 5762 5799
subst 5776 5778 5713 5795 5800
refl 5772
law 5802
subst 5775 5771 5713 5801 5803
+ 5329 8
+ 5 5783
= 5805 5806
spec 5789 1 5790
spec 5807 5763 5808
subst 5770 5772 5714 5804 5809
+ 5312 5443
+ 5310 5811
+ 5707 5446
+ 5329 5813
= 5814 5783
= 5813 1
+ 5309 112
+ 5308 5817
+ 1 5818
+ 5311 5819
+ 5328 127
+ 5327 5821
+ 5 5822
+ 5330 5823
= 5824 1
+ 5311 5818
+ 1 5826
+ 5330 5822
+ 5 5828
= 5829 8
= 5828 1
+ 5311 5817
+ 5308 5832
+ 5330 5821
+ 5327 5834
= 5835 5348
+ 5330 5355
+ 5328 5364
= 5837 5838
* 112 519
+ 5840 8
+ 5840 1
+ 5 5842
= 5841 5843
all 5844
spec 34 5311 1005
spec 5845 5309 5846
spec 5839 112 5847
refl 5833
law 5849
subst 5836 5832 5762 5848 5850
+ 5330 5348
+ 5327 5364
= 5852 5853
spec 5845 5308 5846
spec 5854 5817 5855
subst 5831 5833 5763 5851 5856
refl 5827
law 5858
subst 5830 5826 5763 5857 5859
+ 5330 8
+ 5 5364
= 5861 5862
spec 5845 1 5846
spec 5863 5818 5864
subst 5825 5827 5764 5860 5865
+ 112 5443
+ 5311 5867
+ 127 5446
+ 5330 5869
= 5870 5364
= 5869 1
+ 112 5442
+ 1 5873
+ 127 5445
+ 5 5875
= 5876 8
= 5875 1
+ 112 5309
+ 5308 5879
+ 127 5328
+ 5327 5881
= 5882 5348
= 128 4244
spec 15 112 1005
spec 5884 5309 5885
refl 5880
law 5887
subst 5883 5879 5817 5886 5888
+ 127 5348
+ 5327 128
= 5890 5891
+ 364 8
+ 5 2876
= 5893 5894
all 5895
spec 34 112 1005
spec 5896 5308 5897
spec 5892 5309 5898
subst 5878 5880 5818 5889 5899
refl 5874
law 5901
subst 5877 5873 5818 5900 5902
+ 127 8
+ 5 128
= 5904 5905
spec 5896 1 5897
spec 5906 5442 5907
subst 5872 5874 5819 5903 5908
refl 5868
law 5910
subst 5871 5867 5819 5909 5911
+ 5707 1
+ 5330 128
= 5913 5914
+ 5840 5
+ 5916 1
= 5917 5841
all 5918
spec 23 5311 1005
spec 5919 112 5920
spec 5915 5443 5921
subst 5816 5868 5820 5912 5922
subst 5816 5820 5764 5866 5923
refl 5812
law 5925
subst 5815 5811 5764 5924 5926
+ 5708 1
+ 5329 5913
= 5928 5929
spec 5373 5312 5374
spec 5930 5443 5931
subst 5761 5812 5765 5927 5932
subst 5761 5765 5714 5810 5933
refl 5757
law 5935
subst 5760 5756 5714 5934 5936
+ 5709 1
+ 17 5928
= 5938 5939
spec 5385 5313 5386
spec 5940 5443 5941
subst 5711 5757 5715 5937 5942
subst 5711 5715 5317 5755 5943
+ 5314 4096
+ 5709 5299
= 5946 5938
= 5299 1
* 5435 1
* 5439 5
= 5950 1
* 5434 1
+ 55 5952
* 51 5
* 5438 5
+ 5954 5955
= 5956 1
+ 1 5952
+ 5 5955
= 5959 8
= 5955 1
* 5307 1
+ 5962 5643
* 5326 5
* 512 5
+ 5964 5965
= 5966 1
+ 5308 5643
+ 5327 5965
= 5969 5348
* 512 1
= 5971 5656
spec 66 364 1005
spec 5972 1 5973
refl 5968
law 5975
subst 5970 5643 5309 5974 5976
+ 1 5965
= 5966 5978
= 5964 1
* 127 5309
* 364 5328
= 5982 1
* 1 127
* 5984 364
* 5311 1
* 5 5643
= 5986 5987
spec 86 1 1005
spec 85 127 5989
spec 5988 364 5990
* 127 1
* 5992 364
* 2665 512
= 5994 5656
= 5643 5309
spec 66 127 1005
spec 5996 1 5997
refl 5993
law 5999
subst 5995 5992 5984 5998 6000
= 1 5994
* 2665 1
* 364 59
= 6003 6004
* 5965 1
* 512 59
= 6006 6007
all 6008
spec 86 127 1005
spec 6009 1 6010
spec 6005 364 6011
subst 6002 5993 5981 6012 6000
subst 5983 5993 5985 6001 6013
subst 5983 5985 5308 5991 6014
* 127 5643
* 364 5965
= 6017 5643
refl 6016
law 6019
subst 6018 5643 5309 5974 6020
* 5326 1
* 364 5971
= 6022 6023
spec 6009 364 6010
spec 6024 1 6025
subst 5980 6016 5981 6021 6026
subst 5980 5981 5308 6015 6027
refl 5963
law 6029
subst 5979 5962 5308 6028 6030
subst 5967 5968 5442 5977 6031
* 5438 1
+ 6022 5971
= 6033 6034
* 5599 1
* 5367 1
+ 6037 59
= 6036 6038
all 6039
spec 80 5307 1005
spec 6040 364 6041
spec 6035 1 6042
subst 5961 5963 5442 6032 6043
refl 5958
law 6045
subst 5960 5952 5442 6044 6046
+ 1 5955
= 5956 6048
spec 56 1 1005
refl 5953
law 6051
subst 6049 55 1 6050 6052
subst 5957 5958 5443 6047 6053
* 5439 1
+ 55 6033
= 6055 6056
spec 5650 5434 5651
spec 6057 1 6058
subst 5951 5953 5443 6054 6059
= 5299 64
subst 6061 1422 5435 5690 5302
subst 5948 5949 5443 6060 6062
refl 5945
law 6064
subst 5947 4096 5443 6063 6065
+ 1 5299
= 5305 6067
= 5296 1
= 5296 4244
= 5295 1
= 5295 70
refl 5289
law 6073
subst 6072 1422 5435 5690 6074
subst 6071 5469 5321 5515 6075
refl 5290
law 6077
subst 6070 5289 5321 6076 6078
subst 6069 5351 5314 5389 6079
+ 5290 4096
refl 6081
law 6082
subst 6068 5290 5314 6080 6083
subst 5306 5945 5706 6066 6084
subst 5306 5706 5317 5944 6085
subst 5306 5317 5283 5705 6086
subst 5298 4096 17 5304 6087
subst 5288 5290 512 5294 6088
mp 5284 5285 6089
intro 6090
mp 5281 1005 6091
intro 6092
gen 6093
mp 5275 1005 6094
intro 6095
dne 6096
mp 5272 1005 6097
intro 6098
gen 6099
mp 465 5267 6100
intro 6101
dne 6102
mp 479 5261 6103
intro 6104
intro 6105
intro 6106
gen 6107
gen 6108
gen 6109
gen 6110
gen 6111
mp 489 5254 6112
intro 6113
* 127 112
+ 6115 17
* 666 6116
+ 112 6117
= 6118 1
* 5 112
* 1 6120
* 17 112
* 1 6122
* 112 112
* 17 6124
* 1 6125
+ 17 6122
+ 5 6127
+ 6126 6128
+ 6123 6129
+ 6121 6130
+ 64 6131
* 5 6116
+ 6133 112
* 6134 561
+ 6135 17
= 1 6136
= 6136 1
+ 6126 6127
+ 6123 6139
+ 6121 6140
+ 64 6141
+ 6142 5
* 5 17
* 17 127
* 5 6145
* 112 127
* 5 6147
* 127 127
* 112 6149
* 5 6150
+ 112 6147
+ 6151 6152
+ 6148 6153
+ 6146 6154
+ 6144 6155
+ 6156 17
= 6157 1
+ 6141 5
+ 64 6159
+ 6155 17
+ 6144 6161
+ 6144 1
= 6162 6163
= 6161 1
+ 6140 5
+ 6121 6166
+ 6154 17
+ 6146 6168
+ 6146 1
= 6169 6170
= 6168 1
+ 6139 5
+ 6123 6173
+ 6153 17
+ 6148 6175
+ 6148 1
= 6176 6177
= 6175 1
+ 6127 5
+ 6126 6180
+ 6152 17
+ 6151 6182
+ 6151 1
= 6183 6184
= 6182 1
+ 5 6122
+ 17 6187
+ 112 25
+ 17 113
= 6189 6190
all 5906
spec 34 17 1005
spec 6192 5 6193
spec 6191 6122 6194
+ 6122 5
+ 17 6196
+ 6147 17
+ 112 6198
= 6199 113
+ 6147 1
+ 1 6147
= 6201 6202
spec 15 6122 1005
spec 6203 5 6204
refl 6197
law 6206
subst 6200 6196 6187 6205 6207
+ 6152 1
+ 112 6201
= 6209 6210
+ 2975 1
= 6212 5904
all 6213
spec 23 17 1005
spec 6214 6122 6215
spec 6211 5 6216
subst 6186 6197 6188 6208 6217
subst 6186 6188 6128 6195 6218
refl 6181
law 6220
subst 6185 6180 6128 6219 6221
+ 6153 1
+ 6151 6209
= 6223 6224
* 364 364
* 127 6226
* 17 6227
+ 6228 5
+ 6229 1
+ 6228 8
= 6230 6231
all 6232
spec 23 6126 1005
spec 6233 6127 6234
spec 6225 5 6235
subst 6179 6181 6129 6222 6236
refl 6174
law 6238
subst 6178 6173 6129 6237 6239
+ 6154 1
+ 6148 6223
= 6241 6242
* 17 5307
+ 6244 5
+ 6245 1
+ 6244 8
= 6246 6247
all 6248
spec 23 6123 1005
spec 6249 6139 6250
spec 6243 5 6251
subst 6172 6174 6130 6240 6252
refl 6167
law 6254
subst 6171 6166 6130 6253 6255
+ 6155 1
+ 6146 6241
= 6257 6258
* 112 364
* 17 6260
+ 6261 5
+ 6262 1
+ 6261 8
= 6263 6264
all 6265
spec 23 6121 1005
spec 6266 6140 6267
spec 6259 5 6268
subst 6165 6167 6131 6256 6269
refl 6160
law 6271
subst 6164 6159 6131 6270 6272
+ 6156 1
+ 6144 6257
= 6274 6275
+ 6196 1
+ 6122 8
= 6277 6278
all 6279
spec 23 64 1005
spec 6280 6141 6281
spec 6276 5 6282
subst 6158 6160 6132 6273 6283
= 6136 42
= 6135 1
+ 6123 17
+ 64 6287
+ 51 112
* 6288 6289
+ 6148 112
+ 6144 6291
* 6292 5628
= 6293 1
+ 64 6121
+ 6295 6140
+ 6144 6146
+ 6297 1
+ 6144 6170
= 6298 6299
spec 6280 6121 6281
spec 6300 6140 6301
* 64 6289
* 6287 6289
+ 6303 6304
* 6144 5628
* 6291 5628
+ 6306 6307
= 6308 1
+ 6295 6304
+ 6297 6307
= 6311 6298
= 6307 1
+ 6123 6126
+ 6314 6127
+ 6148 6151
+ 6316 1
+ 6148 6184
= 6317 6318
spec 6249 6126 6250
spec 6319 6127 6320
* 6123 6289
* 17 6289
+ 6322 6323
* 6148 5628
* 112 5628
+ 6325 6326
= 6327 1
+ 6314 6323
+ 6316 6326
= 6330 6317
= 6326 1
+ 5482 6122
* 112 51
+ 6334 6147
= 6335 6202
spec 53 17 1005
refl 6333
law 6338
subst 6336 5482 17 6337 6339
* 112 216
+ 6334 238
= 6341 6342
* 127 8
+ 2178 5992
= 6344 6345
all 6346
spec 74 17 1005
spec 6347 51 6348
spec 6343 112 6349
subst 6332 6333 6127 6340 6350
refl 6329
law 6352
subst 6331 6323 6127 6351 6353
+ 1 6326
= 6327 6355
= 6325 1
* 6123 51
* 6123 112
+ 6358 6359
* 6148 51
* 6148 127
+ 6361 6362
= 6363 1
+ 6123 6359
+ 6148 6362
= 6366 6177
= 6362 1
* 6122 112
* 1 6369
* 6147 127
* 5 6371
= 6372 59
* 6147 1
* 112 5992
= 6374 6375
* 2178 1
* 127 59
= 6377 6378
all 6379
spec 86 17 1005
spec 6380 112 6381
spec 6376 112 6382
refl 6370
law 6384
subst 6373 6369 6125 6383 6385
* 6148 1
* 5 6374
= 6387 6388
spec 85 6122 5989
spec 6389 112 6390
subst 6368 6370 6126 6386 6391
refl 6365
law 6393
subst 6367 6359 6126 6392 6394
+ 1 6362
= 6363 6396
spec 53 6123 1005
refl 6360
law 6399
subst 6397 6358 6123 6398 6400
subst 6364 6365 6314 6395 6401
* 6148 216
+ 6361 6387
= 6403 6404
* 6244 8
* 6244 5
* 6244 1
+ 6407 6408
= 6406 6409
all 6410
spec 74 6123 1005
spec 6411 51 6412
spec 6405 112 6413
subst 6357 6360 6314 6402 6414
refl 6324
law 6416
subst 6356 6322 6314 6415 6417
subst 6328 6329 6315 6354 6418
* 6291 1
+ 6387 238
= 6420 6421
* 6245 1
+ 6408 59
= 6423 6424
all 6425
spec 80 6123 1005
spec 6426 17 6427
spec 6422 6289 6428
subst 6313 6324 6315 6419 6429
subst 6313 6315 6140 6321 6430
refl 6310
law 6432
subst 6312 6304 6140 6431 6433
+ 1 6307
= 6308 6435
= 6306 1
* 64 51
* 64 112
+ 6438 6439
* 6144 51
* 6144 127
+ 6441 6442
= 6443 1
+ 64 6439
+ 6144 6442
= 6446 6163
* 6144 1
* 5 70
= 6448 6449
spec 85 5 5989
spec 6450 112 6451
refl 6445
law 6453
subst 6447 6439 6121 6452 6454
+ 1 6442
= 6443 6456
spec 53 64 1005
refl 6440
law 6459
subst 6457 6438 64 6458 6460
subst 6444 6445 6295 6455 6461
* 6144 216
+ 6441 6448
= 6463 6464
* 6122 8
* 6122 5
* 6122 1
+ 6467 6468
= 6466 6469
all 6470
spec 74 64 1005
spec 6471 51 6472
spec 6465 112 6473
subst 6437 6440 6295 6462 6474
refl 6305
law 6476
subst 6436 6303 6295 6475 6477
subst 6309 6310 6296 6434 6478
* 6292 1
+ 6448 6420
= 6480 6481
* 6196 1
+ 6468 59
= 6483 6484
all 6485
spec 80 64 1005
spec 6486 6287 6487
spec 6482 6289 6488
subst 6294 6305 6296 6479 6489
subst 6294 6296 6142 6302 6490
* 6288 283
* 6292 561
= 6493 6480
= 561 1
+ 112 51
spec 5884 51 5885
= 1 5659
= 5659 1
+ 112 0
s 6500
= 5666 193
add0 112
law 6503
refl 6501
law 6505
subst 6502 6500 112 6504 6506
addS 112 0
law 6508
subst 6499 6501 283 6507 6509
refl 6496
law 6511
subst 6498 6496 283 6510 6512
subst 6495 6496 6289 6497 6513
refl 6492
law 6515
subst 6494 283 6289 6514 6516
* 1 561
= 6135 6518
= 6134 1
+ 64 6123
+ 6521 17
+ 6144 6148
+ 6523 1
+ 6144 6177
= 6524 6525
spec 6280 6123 6281
spec 6526 17 6527
= 6134 3186
= 6133 1
* 1 6187
* 5 25
+ 6144 59
= 6532 6533
spec 73 5 5533
spec 6534 6122 6535
= 6133 59
= 6116 1
= 6116 42
= 5992 5984
spec 66 112 1005
spec 6540 17 6541
refl 445
law 6543
subst 6539 348 6122 6542 6544
subst 6538 6196 6187 6205 6545
refl 448
law 6547
subst 6537 445 6187 6546 6548
subst 6530 6531 6521 6536 6549
refl 449
law 6551
subst 6529 448 6521 6550 6552
subst 6520 6522 6288 6528 6553
refl 450
law 6555
subst 6519 449 6288 6554 6556
subst 6286 6492 6290 6517 6557
subst 6286 6290 6142 6491 6558
refl 451
law 6560
subst 6285 450 6142 6559 6561
subst 6138 6143 6132 6284 6562
subst 6137 451 6132 6563 6561
+ 6126 6187
+ 6123 6565
+ 6121 6566
+ 64 6567
+ 17 6568
+ 17 6147
+ 6151 6570
+ 6148 6571
+ 6146 6572
+ 6144 6573
+ 112 6574
= 6575 1
+ 17 6567
+ 64 6577
+ 112 6573
+ 6144 6579
= 6580 6163
= 6579 1
+ 17 6566
+ 6121 6583
+ 112 6572
+ 6146 6585
= 6586 6170
= 6585 1
+ 17 6565
+ 6123 6589
+ 112 6571
+ 6148 6591
= 6592 6177
= 6591 1
+ 6126 6188
+ 112 6570
+ 6151 6596
= 6597 6184
refl 6595
law 6599
subst 6598 6188 6128 6195 6600
+ 112 6184
+ 6151 113
= 6602 6603
spec 6192 6126 6193
spec 6604 6187 6605
subst 6594 6595 6129 6601 6606
refl 6590
law 6608
subst 6593 6589 6129 6607 6609
+ 112 6177
+ 6148 113
= 6611 6612
spec 6192 6123 6193
spec 6613 6565 6614
subst 6588 6590 6130 6610 6615
refl 6584
law 6617
subst 6587 6583 6130 6616 6618
+ 112 6170
+ 6146 113
= 6620 6621
spec 6192 6121 6193
spec 6622 6566 6623
subst 6582 6584 6131 6619 6624
refl 6578
law 6626
subst 6581 6577 6131 6625 6627
+ 112 6163
+ 6144 113
= 6629 6630
spec 6192 64 6193
spec 6631 6567 6632
subst 6576 6578 6132 6628 6633
= 6118 113
= 6117 1
* 1 112
+ 1 6637
+ 51 6638
* 6639 6187
* 5 127
+ 5 6641
+ 51 6642
* 6643 6570
= 6644 1
+ 6121 6314
+ 64 6646
+ 6187 6647
+ 6146 6316
+ 6144 6649
+ 6570 6650
= 6651 1
+ 6126 6122
+ 6123 6653
+ 6121 6654
+ 64 6655
+ 5 6656
+ 6151 6147
+ 6148 6658
+ 6146 6659
+ 6144 6660
+ 17 6661
= 6662 1
+ 5 6655
+ 64 6664
+ 17 6660
+ 6144 6666
= 6667 6163
= 6666 1
+ 5 6654
+ 6121 6670
+ 17 6659
+ 6146 6672
= 6673 6170
= 6672 1
+ 5 6653
+ 6123 6676
+ 17 6658
+ 6148 6678
= 6679 6177
+ 17 6184
+ 6151 25
= 6681 6682
spec 5737 6126 5738
spec 6683 6122 6684
refl 6677
law 6686
subst 6680 6676 6565 6685 6687
+ 17 6177
+ 6148 25
= 6689 6690
spec 5737 6123 5738
spec 6691 6653 6692
subst 6675 6677 6566 6688 6693
refl 6671
law 6695
subst 6674 6670 6566 6694 6696
+ 17 6170
+ 6146 25
= 6698 6699
spec 5737 6121 5738
spec 6700 6654 6701
subst 6669 6671 6567 6697 6702
refl 6665
law 6704
subst 6668 6664 6567 6703 6705
+ 17 6163
+ 6144 25
= 6707 6708
spec 5737 64 5738
spec 6709 6655 6710
subst 6663 6665 6568 6706 6711
+ 6122 6647
+ 5 6713
+ 6147 6650
+ 17 6715
= 6716 25
= 6715 1
+ 6122 6646
+ 64 6719
+ 6147 6649
+ 6144 6721
= 6722 6163
= 6721 1
+ 6122 6314
+ 6121 6725
+ 6147 6316
+ 6146 6727
= 6728 6170
= 6727 1
+ 6122 6126
+ 6123 6731
+ 6147 6151
+ 6148 6733
= 6734 6177
spec 6203 6126 6204
refl 6732
law 6737
subst 6735 6731 6653 6736 6738
+ 6147 6177
+ 6148 6201
= 6740 6741
+ 5307 8
+ 5307 1
+ 5 6744
= 6743 6745
all 6746
spec 34 6122 1005
spec 6747 6123 6748
spec 6742 6126 6749
subst 6730 6732 6654 6739 6750
refl 6726
law 6752
subst 6729 6725 6654 6751 6753
+ 6147 6170
+ 6146 6201
= 6755 6756
spec 6747 6121 6748
spec 6757 6314 6758
subst 6724 6726 6655 6754 6759
refl 6720
law 6761
subst 6723 6719 6655 6760 6762
+ 6147 6163
+ 6144 6201
= 6764 6765
spec 6747 64 6748
spec 6766 6646 6767
subst 6718 6720 6656 6763 6768
refl 6714
law 6770
subst 6717 6713 6656 6769 6771
+ 6570 1
+ 17 6201
= 6773 6774
spec 5385 6122 5386
spec 6775 6647 6776
subst 6652 6714 6657 6772 6777
subst 6652 6657 6568 6712 6778
* 51 6187
* 6638 6187
+ 6780 6781
* 51 6570
* 6642 6570
+ 6783 6784
= 6785 1
+ 6187 6781
+ 6570 6784
= 6788 6773
= 6784 1
+ 6121 6126
+ 6521 6791
+ 6146 6151
+ 6523 6793
= 6794 1
+ 6123 6791
+ 64 6796
+ 6148 6793
+ 6144 6798
= 6799 6163
+ 6148 6170
+ 6146 6177
= 6801 6802
+ 6244 1
+ 5 6804
= 6247 6805
all 6806
spec 34 6123 1005
spec 6807 6121 6808
spec 6803 6126 6809
refl 6797
law 6811
subst 6800 6796 6646 6810 6812
spec 6526 6791 6527
subst 6795 6797 6647 6813 6814
* 6637 6187
+ 6531 6816
* 5 6570
* 6641 6570
+ 6818 6819
= 6820 1
+ 6521 6816
+ 6523 6819
= 6823 6524
= 6819 1
* 6637 5
* 6637 6122
+ 6826 6827
* 6641 17
* 6641 6147
+ 6829 6830
= 6831 1
+ 6121 6827
+ 6146 6830
= 6834 6170
= 6830 1
* 112 6122
* 1 6837
* 127 6147
* 5 6839
= 6840 59
= 6839 1
* 348 112
* 6115 127
= 6844 5984
refl 6843
law 6846
subst 6845 348 6122 6542 6847
= 1 6844
* 6115 1
* 127 238
= 6850 6851
all 6005
spec 86 112 1005
spec 6853 17 6854
spec 6852 112 6855
subst 6849 6843 6837 6856 6847
subst 6842 6843 6369 6848 6857
subst 6842 6369 6125 6383 6858
refl 6838
law 6860
subst 6841 6837 6125 6859 6861
* 6641 1
* 5 5992
= 6863 6864
spec 85 112 5989
spec 6865 6122 6866
subst 6836 6838 6126 6862 6867
refl 6833
law 6869
subst 6835 6827 6126 6868 6870
+ 1 6830
= 6831 6872
= 6829 1
* 1 148
* 5 146
= 6876 59
spec 6540 5 6541
refl 6875
law 6879
subst 6877 148 6120 6878 6880
spec 6865 5 6866
subst 6874 6875 6121 6881 6882
refl 6828
law 6884
subst 6873 6826 6121 6883 6885
subst 6832 6833 6791 6871 6886
* 6641 25
+ 6829 6863
= 6888 6889
* 17 364
* 6891 8
* 6891 5
* 6891 1
+ 6893 6894
= 6892 6895
all 6896
spec 74 6637 1005
spec 6897 5 6898
spec 6890 6122 6899
subst 6825 6828 6791 6887 6900
refl 6822
law 6902
subst 6824 6816 6791 6901 6903
+ 1 6819
= 6820 6905
refl 6817
law 6907
subst 6906 6531 6521 6536 6908
subst 6821 6822 6792 6904 6909
* 6642 1
+ 59 6863
= 6911 6912
spec 79 6637 5559
spec 6913 6187 6914
subst 6790 6817 6792 6910 6915
subst 6790 6792 6647 6815 6916
refl 6787
law 6918
subst 6789 6781 6647 6917 6919
+ 1 6784
= 6785 6921
= 6783 1
* 51 6122
+ 5954 6924
* 51 6147
+ 5024 6926
= 6927 1
+ 5 6924
+ 17 6926
= 6930 25
spec 56 6122 1005
refl 6929
law 6933
subst 6931 6924 6122 6932 6934
+ 1 6926
= 6927 6936
spec 56 5 1005
refl 6925
law 6939
subst 6937 5954 5 6938 6940
subst 6928 6929 6187 6935 6941
* 51 25
+ 5024 55
= 6943 6944
* 51 8
+ 5954 55
= 6946 6947
all 6948
spec 74 51 1005
spec 6949 5 6950
spec 6945 6122 6951
subst 6923 6925 6187 6942 6952
refl 6782
law 6954
subst 6922 6780 6187 6953 6955
subst 6786 6787 6648 6920 6956
* 6643 1
+ 55 6911
= 6958 6959
spec 5650 6638 5651
spec 6960 6187 6961
subst 6645 6782 6648 6957 6962
subst 6645 6648 6568 6779 6963
* 6639 445
* 6643 6116
= 6966 6958
refl 6965
law 6968
subst 6967 445 6187 6546 6969
* 1 6116
= 6117 6971
= 666 1
+ 6638 51
+ 6642 51
= 6975 1
+ 51 6637
+ 1 6977
+ 5 216
+ 51 8
= 6979 6980
spec 34 1 1005
spec 33 51 6982
spec 6981 6637 6983
+ 6637 51
+ 1 6985
+ 6641 51
+ 5 6987
= 6988 8
+ 6641 1
+ 1 6641
= 6990 6991
spec 15 6637 1005
spec 6992 51 6993
refl 6986
law 6995
subst 6989 6985 6977 6994 6996
+ 6642 1
+ 5 6990
= 6998 6999
spec 22 6637 5428
spec 7000 51 7001
subst 6976 6986 6978 6997 7002
subst 6976 6978 6639 6984 7003
s 6638
= 1 6975
+ 6638 0
s 7007
+ 6642 0
s 7009
= 7010 193
add0 6638
law 7012
refl 7008
law 7014
subst 7011 7007 6638 7013 7015
addS 6638 0
law 7017
subst 6976 7008 7005 7016 7018
refl 6974
law 7020
subst 7006 6974 7005 7019 7021
= 666 193
= 568 1
* 6289 1
* 5628 5
= 7026 1
+ 55 238
+ 5954 2178
= 7029 1
+ 1 238
+ 5 2178
= 7032 8
spec 6540 1 6541
refl 7031
law 7035
subst 7033 238 6637 7034 7036
+ 1 2178
= 7029 7038
refl 7028
law 7040
subst 7039 55 1 6050 7041
subst 7030 7031 6638 7037 7042
* 5628 1
+ 55 5992
= 7044 7045
spec 5650 112 5651
spec 7046 1 7047
subst 7027 7028 6638 7043 7048
= 568 64
refl 288
law 7051
subst 7050 283 6289 6514 7052
subst 7024 7025 6638 7049 7053
refl 444
law 7055
subst 7023 288 6638 7054 7056
subst 6973 7005 6974 7022 7057
subst 6973 6974 6639 7004 7058
refl 446
law 7060
subst 6972 444 6639 7059 7061
subst 6636 6965 6640 6970 7062
subst 6636 6640 6568 6964 7063
refl 447
law 7065
subst 6635 446 6568 7064 7066
subst 6119 6569 6132 6634 7067
subst 6119 6132 451 6564 7068
gen 7069
gen 7070
gen 7071
gen 7072
mp 456 6114 7073
intro 7074
imp 423 4845
all 7076
imp 7077 89
all 7078
imp 7079 89
imp 204 7080
all 7081
spec 7081 1 1005
spec 92 1 1005
mp 92 7083 7084
intro 7085
imp 287 4845
all 7087
imp 7088 89
all 7089
imp 7090 89
imp 379 7091
imp 7081 7092
all 7093
= 7 0
imp 7095 89
all 7096
imp 7097 89
imp 7098 434
all 7099
imp 7100 89
all 7101
imp 7102 89
imp 97 7103
ind 7081
* 6 112
s 7106
* 7107 1
* 303 0
s 7109
= 7108 7110
imp 7111 89
all 7112
imp 7113 89
imp 7098 7114
all 7115
spec 7101 0 1005
spec 181 1 1005
imp 97 186
imp 3402 7119
= 665 17
imp 7121 89
all 7122
imp 7123 89
imp 108 3435
imp 7124 7125
all 7126
spec 125 193 1005
spec 7127 0 7128
spec 7120 1 7129
mp 7098 7130 1005
spec 97 1 1005
mp 97 7131 7132
mp 180 7118 7133
intro 7134
dne 7135
intro 7136
gen 7137
mp 7116 7117 7138
intro 7139
intro 7140
mp 7104 7105 7141
spec 4055 5 4056
mp 102 7143 4058
mp 379 7144 1005
mp 204 1005 7145
= 7 561
imp 7147 89
all 7148
imp 7149 89
* 1455 17
s 7151
= 4853 7152
imp 7153 89
all 7154
imp 7155 89
imp 7150 7156
all 7157
imp 7158 89
all 7159
imp 7160 89
* 384 5
= 7162 5067
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
= 169 112
imp 7169 89
all 7170
imp 7171 89
* 514 5
= 7173 5078
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 1016 7180
imp 5005 7181
imp 3537 7182
imp 3530 7183
imp 3064 3584
imp 229 7185
all 7186
* 685 5
s 5103
= 7188 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 379 7196
imp 3665 7197
imp 7187 7198
imp 3580 7199
all 7200
= 216 519
imp 7202 89
all 7203
imp 7204 89
= 59 690
imp 7206 89
all 7207
imp 7208 89
imp 363 7209
imp 229 7210
all 7211
* 1286 5
* 918 1
s 7214
= 7213 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 379 7222
imp 375 7223
imp 7212 7224
imp 7205 7225
all 7226
all 7227
spec 400 112 1005
spec 7228 17 7229
spec 7201 17 7230
spec 7184 5 7231
mp 359 7232 1005
mp 371 7233 1005
mp 1475 7234 1477
mp 7172 7235 1005
= 7 563
imp 7237 89
all 7238
imp 7239 89
* 5192 17
s 7241
= 5222 7242
imp 7243 89
all 7244
imp 7245 89
imp 7240 7246
all 7247
imp 7248 89
all 7249
imp 7250 89
= 7 1860
imp 7252 89
all 7253
imp 7254 89
* 1318 1
* 3836 17
s 7257
= 7256 7258
imp 7259 89
all 7260
imp 7261 89
imp 7255 7262
all 7263
imp 7264 89
all 7265
imp 7266 89
* 127 7242
+ 7268 17
* 5192 7269
s 7270
= 5222 7271
imp 7272 89
all 7273
imp 7274 89
imp 7240 7275
all 7276
* 17 5067
+ 7278 1
spec 7265 7279 1005
* 1286 1
= 7281 5
imp 7282 89
all 7283
imp 7284 89
s 5299
* 4902 7286
* 112 7286
+ 7288 5
* 1455 7289
s 7290
= 1 7271
* 5192 1
s 7293
* 127 7294
+ 7295 1
* 5192 7296
s 7297
* 5194 7294
= 7298 7299
* 3836 1
s 7301
* 5 7302
+ 7303 1
* 3836 7304
s 7305
* 3836 5
s 7307
* 7308 7302
= 7306 7309
all 7310
spec 411 1455 1005
spec 7311 112 7312
spec 7300 5 7313
refl 7291
law 7315
subst 7292 7291 7287 7314 7316
= 1 127
imp 7318 89
* 5194 7242
= 5222 7320
imp 7321 89
all 7322
imp 7323 89
* 3836 364
s 7325
= 7281 7326
imp 7327 89
all 7328
imp 7329 89
* 7326 5
= 7281 7331
imp 7332 89
all 7333
imp 7334 89
imp 7330 7335
= 5151 17
imp 7337 89
all 7338
imp 7339 89
= 5151 69
imp 7341 89
all 7342
imp 7343 89
imp 7340 7344
all 7345
* 193 512
s 7347
spec 249 7348 1005
spec 7346 4902 7349
spec 7336 7286 7350
= 7256 7326
imp 7352 89
all 7353
imp 7354 89
imp 5221 7355
spec 7356 1 1005
spec 209 127 4794
spec 252 1 1005
spec 251 127 7359
mp 7240 7360 1005
mp 2884 7358 7361
mp 7319 7362 1005
mp 1073 7357 7363
mp 5226 7351 7364
mp 7324 1005 7365
intro 7366
* 3836 112
s 7368
* 7326 7369
= 7256 7370
imp 7371 89
all 7372
imp 7373 89
subst 1552 1 127 1005 1640
* 1860 690
s 7376
* 7377 1
= 7378 5
imp 7379 89
all 7380
imp 7381 89
* 7286 4902
= 1 7320
* 5194 1
* 1 5194
= 7385 7386
spec 66 4902 1005
spec 7387 7286 7388
refl 7287
law 7390
subst 7384 7287 7383 7389 7391
* 563 519
s 7393
* 7394 1
= 7395 7242
imp 7396 89
all 7397
imp 7398 89
= 7378 7369
imp 7400 89
all 7401
imp 7402 89
* 7369 5
= 7378 7404
imp 7405 89
all 7406
imp 7407 89
imp 7403 7408
* 1916 793
s 7410
* 7411 1
= 7412 17
imp 7413 89
all 7414
imp 7415 89
= 7412 69
imp 7417 89
all 7418
imp 7419 89
imp 7416 7420
all 7421
* 561 512
s 7423
spec 249 7424 1005
spec 7422 7286 7425
spec 7409 4902 7426
* 7424 17
= 7428 7286
spec 7397 17 1005
mp 7429 7430 1005
intro 7431
mp 7399 7427 7432
subst 7382 7383 7287 7392 7433
subst 7374 127 1 7375 7434
mp 7324 1005 7435
intro 7436
mp 7319 7367 7437
intro 7438
dne 7439
subst 7285 7287 7291 7317 7440
intro 7441
gen 7442
mp 7277 7280 7443
intro 7444
mp 7267 1005 7445
intro 7446
gen 7447
mp 7165 1005 7448
intro 7449
dne 7450
mp 7251 1005 7451
intro 7452
gen 7453
mp 7168 7236 7454
intro 7455
dne 7456
mp 7161 1005 7457
intro 7458
gen 7459
mp 7079 7146 7460
intro 7461
dne 7462
intro 7463
intro 7464
gen 7465
mp 7094 7142 7466
mp 7082 7086 7467
intro 7468
intro 7469
gen 7470
gen 7471
mp 443 7075 7472
intro 7473
* 17 1971
+ 7475 5
* 112 7476
s 7477
= 7478 1
* 17 17
* 5 7480
* 1 7481
+ 2381 6144
+ 7482 7483
+ 51 7484
s 348
* 7486 1971
= 1 7487
= 7487 1
+ 51 6144
+ 51 2381
* 7490 7491
+ 51 6122
+ 51 6120
* 7493 7494
= 7495 1
+ 7482 6144
+ 7491 7497
* 5 6125
+ 7499 6122
+ 7494 7500
= 7501 1
+ 2381 7497
+ 51 7503
+ 6120 7500
+ 51 7505
= 7506 216
+ 7499 1
+ 6120 7508
+ 6120 1
+ 7499 7510
= 7509 7511
+ 6145 8
+ 6145 1
+ 5 7514
= 7513 7515
all 7516
spec 34 2381 1005
spec 7517 7482 7518
spec 7512 6144 7519
refl 7504
law 7521
subst 7507 7503 7484 7520 7522
+ 7494 1
+ 51 7510
= 7524 7525
+ 5646 1
= 7527 6980
all 7528
spec 23 51 1005
spec 7529 2381 7530
spec 7526 7497 7531
subst 7502 7504 7485 7523 7532
* 51 7491
* 6144 7491
+ 7534 7535
* 51 7494
* 6122 7494
+ 7537 7538
= 7539 1
+ 7491 7535
+ 7494 7538
= 7542 7524
= 7538 1
+ 6144 7482
+ 6122 1
+ 1 6122
= 7546 7547
spec 15 6144 1005
spec 7548 7482 7549
* 6144 2381
+ 6441 7551
* 6122 51
* 6122 6120
+ 7553 7554
= 7555 1
+ 6144 7551
+ 6122 7554
= 7558 7546
= 7554 1
* 1 7480
* 5 7561
* 5 6124
* 17 7563
= 7564 1
* 64 7480
spec 6450 7480 6451
* 59 7480
* 69 6124
* 1 6124
= 7569 7570
= 70 2381
spec 66 5 1005
spec 7572 1 7573
refl 7568
law 7575
subst 7571 59 64 7574 7576
= 1 7569
* 148 1
* 112 59
= 7579 7580
all 7581
spec 86 5 1005
spec 7582 1 7583
spec 84 7480 7584
subst 7578 7568 7562 7585 7576
subst 7565 7568 7566 7577 7586
subst 7565 7566 7482 7567 7587
* 17 2381
* 5 7589
* 112 6120
* 17 7591
= 7592 70
= 7591 1
* 2381 17
* 6120 1
* 5 238
= 7596 7597
spec 85 17 5989
spec 7598 17 7599
* 70 17
* 148 112
= 7602 6637
= 238 6637
spec 66 17 1005
spec 7604 1 7605
refl 7601
law 7607
subst 7603 70 2381 7606 7608
= 1 7602
spec 6380 1 6381
spec 7581 17 7611
subst 7610 7601 7589 7612 7608
subst 7594 7601 7595 7609 7613
subst 7594 7595 7561 7600 7614
refl 7590
law 7616
subst 7593 7589 7561 7615 7617
* 17 238
= 6468 7619
spec 7582 17 7583
spec 7620 2381 7621
subst 7560 7590 7562 7618 7622
subst 7560 7562 7482 7588 7623
refl 7557
law 7625
subst 7559 7551 7482 7624 7626
+ 1 7554
= 7555 7628
spec 53 6144 1005
refl 7552
law 7631
subst 7629 6441 6144 7630 7632
subst 7556 7557 7545 7627 7633
* 6122 216
+ 7553 6468
= 7635 7636
* 6147 8
* 6147 5
+ 7639 6374
= 7638 7640
all 7641
spec 74 6144 1005
spec 7642 51 7643
spec 7637 2381 7644
subst 7544 7552 7545 7634 7645
subst 7544 7545 7497 7550 7646
refl 7541
law 7648
subst 7543 7535 7497 7647 7649
+ 1 7538
= 7539 7651
= 7537 1
* 51 51
* 51 2381
+ 7654 7655
* 51 6120
+ 7654 7657
= 7658 1
+ 51 7655
+ 51 7657
= 7661 216
spec 56 2381 1005
refl 7660
law 7664
subst 7662 7655 2381 7663 7665
+ 1 7657
= 7658 7667
spec 56 51 1005
refl 7656
law 7670
subst 7668 7654 51 7669 7671
subst 7659 7660 7491 7666 7672
* 51 216
+ 7654 55
= 7674 7675
spec 6949 51 6950
spec 7676 2381 7677
subst 7653 7656 7491 7673 7678
refl 7536
law 7680
subst 7652 7534 7491 7679 7681
subst 7540 7541 7498 7650 7682
* 7493 1
+ 55 6468
= 7684 7685
spec 5650 6144 5651
spec 7686 7491 7687
subst 7496 7536 7498 7683 7688
subst 7496 7498 7485 7533 7689
* 7490 402
* 7493 1971
= 7692 7684
= 1971 1
+ 2381 51
+ 1 6120
= 7510 7696
spec 15 2381 1005
spec 7697 51 7698
s 2381
+ 6120 51
= 1 7701
= 7701 1
+ 2381 0
s 7704
+ 6120 0
s 7706
= 7707 193
add0 2381
law 7709
refl 7705
law 7711
subst 7708 7704 2381 7710 7712
addS 2381 0
law 7714
subst 7703 7705 7700 7713 7715
refl 7695
law 7717
subst 7702 7695 7700 7716 7718
= 1971 193
refl 402
law 7721
subst 7720 70 2381 7606 7722
subst 7694 7700 7695 7719 7723
subst 7694 7695 7491 7699 7724
refl 7691
law 7726
subst 7693 402 7491 7725 7727
* 1 1971
= 7487 7729
= 7486 1
+ 6144 51
spec 7548 51 7549
s 6144
+ 6122 51
= 1 7735
= 7735 1
+ 6144 0
s 7738
+ 6122 0
s 7740
= 7741 193
add0 6144
law 7743
refl 7739
law 7745
subst 7742 7738 6144 7744 7746
addS 6144 0
law 7748
subst 7737 7739 7734 7747 7749
refl 7732
law 7751
subst 7736 7732 7734 7750 7752
= 7486 193
spec 7604 5 7605
refl 407
law 7756
subst 7754 69 6144 7755 7757
subst 7731 7734 7732 7753 7758
subst 7731 7732 7490 7733 7759
refl 408
law 7761
subst 7730 407 7490 7760 7762
subst 7489 7691 7492 7728 7763
subst 7489 7492 7485 7690 7764
subst 7488 408 7485 7765 7762
+ 7484 51
+ 6120 6122
+ 7499 7768
+ 7769 51
= 7770 1
+ 51 7483
+ 7482 7772
+ 7499 216
+ 51 7508
= 7774 7775
* 17 6150
+ 7777 8
+ 7777 1
+ 5 7779
= 7778 7780
all 7781
spec 34 7482 1005
spec 7782 51 7783
spec 7776 7483 7784
+ 7483 51
+ 7482 7786
+ 7768 51
+ 7499 7788
= 7789 7508
= 7788 1
+ 2381 7490
+ 6120 216
= 7793 7525
spec 7517 51 7518
spec 7794 6144 7795
+ 2381 7732
+ 6120 7735
= 7798 7510
refl 7797
law 7800
subst 7799 7732 7490 7733 7801
+ 7768 1
+ 6120 7546
= 7803 7804
+ 6145 5
+ 7806 1
= 7807 7513
all 7808
spec 23 2381 1005
spec 7809 6144 7810
spec 7805 51 7811
subst 7791 7797 7792 7802 7812
subst 7791 7792 7772 7796 7813
refl 7787
law 7815
subst 7790 7786 7772 7814 7816
+ 7769 1
+ 7499 7803
= 7818 7819
+ 7777 5
+ 7821 1
= 7822 7778
all 7823
spec 23 7482 1005
spec 7824 7483 7825
spec 7820 51 7826
subst 7771 7787 7773 7817 7827
subst 7771 7773 7485 7785 7828
s 7484
= 1 7770
+ 7484 0
s 7832
+ 7769 0
s 7834
= 7835 193
add0 7484
law 7837
refl 7833
law 7839
subst 7836 7832 7484 7838 7840
addS 7484 0
law 7842
subst 7771 7833 7830 7841 7843
refl 7767
law 7845
subst 7831 7767 7830 7844 7846
= 7478 193
= 7477 1
* 1 6144
+ 7850 5
+ 1 7851
* 17 7852
* 5 6122
+ 7854 17
+ 5 7855
* 112 7856
= 7857 1
* 17 7851
+ 70 7859
* 112 7855
+ 148 7861
= 7862 1
+ 2381 7859
+ 6120 7861
= 7865 7510
= 7861 1
* 17 7850
+ 7868 69
* 112 7854
+ 7870 348
= 7871 1
+ 7482 69
+ 7499 348
= 7874 7508
refl 7873
law 7876
subst 7875 69 6144 7755 7877
+ 1 348
= 7871 7879
= 7870 1
* 17 6144
* 1 7882
* 5 6837
= 7884 59
= 6837 1
* 6144 17
spec 7620 17 7621
* 69 17
= 6843 6637
refl 7889
law 7891
subst 7890 69 6144 7755 7892
= 1 6843
* 348 1
* 112 70
= 7895 7896
spec 6380 5 6381
spec 7897 17 7898
subst 7894 7889 7882 7899 7892
subst 7886 7889 7887 7893 7900
subst 7886 7887 7481 7888 7901
refl 7883
law 7903
subst 7885 7882 7481 7902 7904
* 2381 6144
spec 7598 6144 7599
* 70 6144
* 148 6122
= 7909 6123
refl 7908
law 7911
subst 7910 70 2381 7606 7912
= 1 7909
spec 7581 6144 7611
subst 7914 7908 7868 7915 7912
subst 7881 7908 7906 7913 7916
subst 7881 7906 7883 7907 7917
subst 7881 7883 7482 7905 7918
refl 7869
law 7920
subst 7880 7868 7482 7919 7921
subst 7872 7873 7497 7878 7922
+ 7854 1
* 112 7924
+ 7870 238
= 7925 7926
spec 6347 7850 6348
spec 7927 5 7928
subst 7867 7869 7497 7923 7929
refl 7864
law 7931
subst 7866 7859 7497 7930 7932
+ 1 7861
= 7862 7934
refl 7860
law 7936
subst 7935 70 2381 7606 7937
subst 7863 7864 7503 7933 7938
spec 6347 1 6348
spec 5495 7851 7940
subst 7858 7860 7503 7939 7941
subst 7858 7503 7484 7520 7942
= 7477 238
= 7476 1
+ 7851 1
+ 7855 5
= 7947 1
+ 7850 13
+ 7854 8
+ 5 7924
= 7950 7951
* 17 6147
+ 7953 8
+ 7953 1
+ 5 7955
= 7954 7956
all 7957
spec 34 7850 1005
spec 7958 1 7959
spec 7952 5 7960
+ 7850 8
+ 7854 18
= 7963 7924
refl 7962
law 7965
subst 7964 8 13 5695 7966
+ 7855 1
+ 7854 25
= 7968 7969
+ 7953 5
+ 7971 1
= 7972 7954
all 7973
spec 23 7850 1005
spec 7974 5 7975
spec 7970 1 7976
subst 7948 7962 7949 7967 7977
subst 7948 7949 7852 7961 7978
= 7476 13
= 7475 1
* 5 7491
* 17 7494
= 7983 1
+ 5 7850
spec 4820 7850 4821
* 5 2381
+ 5479 7987
* 17 6120
+ 5482 7989
= 7990 1
+ 5 7987
+ 17 7989
= 7993 25
= 7989 1
* 64 17
spec 6450 17 6451
* 59 17
* 69 112
= 7999 6637
refl 7998
law 8001
subst 8000 59 64 7574 8002
= 1 7999
spec 84 17 7584
subst 8004 7998 7987 8005 8002
subst 7995 7998 7996 8003 8006
subst 7995 7996 7850 7997 8007
refl 7992
law 8009
subst 7994 7987 7850 8008 8010
+ 1 7989
= 7990 8012
refl 7988
law 8014
subst 8013 5479 5 5505 8015
subst 7991 7992 7985 8011 8016
spec 5512 2381 5513
subst 7984 7988 7985 8017 8018
subst 7984 7985 7851 7986 8019
= 7475 70
refl 403
law 8022
subst 8021 402 7491 7725 8023
subst 7981 7982 7851 8020 8024
refl 404
law 8026
subst 7980 403 7851 8025 8027
subst 7945 7946 7852 7979 8028
refl 405
law 8030
subst 7944 404 7852 8029 8031
subst 7849 7853 7484 7943 8032
refl 406
law 8034
subst 7848 405 7484 8033 8035
subst 7479 7830 7767 7847 8036
subst 7479 7767 7485 7829 8037
subst 7479 7485 408 7766 8038
gen 8039
gen 8040
gen 8041
mp 412 7474 8042
intro 8043
* 882 5
* 7424 1
s 8046
= 8045 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
= 58 364
imp 8055 89
all 8056
spec 3536 193 1005
spec 220 1 1005
mp 220 8058 8059
= 113 127
imp 8061 89
all 8062
imp 8063 89
imp 635 186
imp 1095 8065
spec 7127 17 7128
spec 8066 112 8067
+ 193 5
= 8069 17
spec 421 5 1005
+ 6 17
= 8072 1
+ 51 13
+ 168 5
= 1 8075
= 8075 1
+ 51 17
+ 8078 5
= 8079 1
+ 51 18
= 8081 216
refl 6980
law 8083
subst 8082 8 13 5695 8084
+ 8078 1
+ 51 25
= 8086 8087
spec 7529 5 7530
spec 8088 1 8089
subst 8080 6980 8074 8085 8090
= 8075 13
= 168 1
+ 5 51
spec 4820 51 4821
+ 17 51
= 1 8096
= 8096 1
+ 5 0
s 8099
+ 17 0
s 8101
= 8102 193
add0 5
law 8104
refl 8100
law 8106
subst 8103 8099 5 8105 8107
addS 5 0
law 8109
subst 8098 8100 6 8108 8110
refl 8094
law 8112
subst 8097 8094 6 8111 8113
subst 8093 8094 5646 8095 8114
refl 7
law 8116
subst 8092 6 5646 8115 8117
subst 8077 7527 8074 8091 8118
subst 8076 7 8074 8119 8117
+ 216 5
spec 7529 1 7530
spec 7528 5 8122
= 8072 42
= 6 1
+ 1 51
spec 15 1 1005
spec 14 51 8127
= 1 8094
= 8094 1
+ 1 0
s 8131
= 8100 193
add0 1
law 8134
refl 8132
law 8136
subst 8133 8131 1 8135 8137
addS 1 0
law 8139
subst 8130 8132 193 8138 8140
refl 8126
law 8142
subst 8129 8126 193 8141 8143
subst 8125 8126 216 8128 8144
refl 8069
law 8146
subst 8124 193 216 8145 8147
subst 8073 8121 8074 8123 8148
subst 8073 8074 7 8120 8149
subst 8073 7 17 1005 8150
mp 8070 8071 8151
intro 8152
mp 423 8068 8153
mp 8064 8154 1005
mp 1016 8060 8155
* 1162 5
s 7395
= 8157 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
* 882 1
* 881 881
* 881 8167
s 8168
= 8166 8169
imp 8170 89
all 8171
= 216 881
imp 8173 89
all 8174
imp 8175 89
spec 346 380 1005
= 216 568
imp 8178 89
all 8179
imp 8180 89
imp 229 8181
imp 5013 8182
spec 236 168 1005
spec 8183 364 8184
mp 5009 8185 5045
mp 3580 8186 1005
mp 8176 8177 8187
* 1440 5
s 7378
= 8189 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
* 561 17
* 561 1161
* 8198 8199
+ 8200 5
* 1162 8201
= 8202 8158
imp 8203 89
all 8204
imp 8205 89
* 283 5
* 283 881
* 8207 8208
+ 8209 1
spec 8195 8210 1005
* 882 8210
* 7424 8209
s 8213
= 8212 8214
spec 8204 8209 1005
= 8202 1
* 882 8209
+ 8218 8166
* 1162 8200
+ 8220 8157
= 8221 1
+ 8218 8169
* 1161 1161
* 1161 8224
s 8225
+ 8220 8226
= 8227 1
* 513 8209
s 8229
+ 8218 8230
* 845 8200
s 8232
+ 8220 8233
= 8234 1
+ 882 513
* 8236 8209
s 8237
+ 1162 845
* 8239 8200
s 8240
* 1 8200
s 8242
= 8241 8243
= 1 7394
= 7394 1
+ 283 168
* 8247 512
s 8248
+ 561 283
* 8250 519
s 8251
= 8252 1
+ 881 513
s 8254
= 1 8239
+ 1162 1
+ 1161 1
s 8258
= 8257 8259
spec 11 881 1005
spec 8260 513 8261
refl 8236
law 8263
subst 8256 8236 8255 8262 8264
= 8252 193
* 8250 1
+ 571 288
= 8267 8268
+ 563 5
* 8270 1
+ 4258 59
= 8271 8272
all 8273
spec 80 283 1005
spec 8274 168 8275
spec 8269 512 8276
refl 8249
law 8278
subst 8266 8248 8254 8277 8279
subst 8253 8255 8236 8265 8280
* 1 519
s 8282
= 7394 8283
+ 283 17
s 8285
= 1 8250
addS 283 17
law 8288
refl 8247
law 8290
subst 8287 8247 8286 8289 8291
= 563 193
+ 561 112
= 1 8294
refl 8285
law 8296
subst 8295 8285 127 1005 8297
refl 561
law 8299
subst 8293 127 8285 8298 8300
subst 5658 8286 8247 8292 8301
refl 7424
law 8303
subst 8284 561 8247 8302 8304
subst 8246 8249 8236 8281 8305
subst 8245 7424 8236 8306 8304
refl 8238
law 8308
subst 8244 8236 7424 8307 8309
+ 8218 8229
s 8311
+ 8220 8232
s 8313
= 8314 193
= 1 8240
* 8239 1
* 1162 1
* 845 1
+ 8318 8319
= 8317 8320
+ 1440 5
* 8322 1
* 1440 1
+ 8324 59
= 8323 8325
all 8326
spec 80 882 1005
spec 8327 513 8328
spec 8321 8209 8329
refl 8237
law 8331
subst 8316 8237 8311 8330 8332
refl 8312
law 8334
subst 8315 8311 8237 8333 8335
addS 8218 8229
law 8337
subst 8235 8312 8238 8336 8338
subst 8235 8238 8214 8310 8339
+ 8220 193
= 8227 8341
= 1 8232
= 8232 1
* 168 8207
* 512 8208
* 8345 8346
* 519 8199
* 1 8348
= 8349 8225
* 283 8198
= 1 8351
= 8351 1
* 168 5
* 283 8354
* 283 17
* 561 8356
= 8357 571
refl 8355
law 8359
subst 8358 8354 512 1005 8360
+ 7854 6120
+ 6144 8362
+ 5 8363
= 1 8357
= 8357 1
+ 5 6144
* 6289 8367
* 5628 6127
= 8369 1
+ 8367 8362
+ 6127 1
+ 17 7546
= 8372 8373
spec 5385 6144 5386
spec 8374 8362 8375
* 51 8367
* 112 8367
+ 8377 8378
* 51 6127
* 127 6127
+ 8380 8381
= 8382 1
+ 8367 8378
+ 6127 8381
= 8385 8372
= 8381 1
+ 6120 7854
+ 1 6145
= 7514 8389
spec 15 6120 1005
spec 8390 7854 8391
* 112 6144
+ 148 8393
* 127 6122
+ 146 8395
= 8396 1
+ 6120 8393
+ 6145 8395
= 8399 7514
= 8395 1
* 5 348
* 17 6115
= 8403 70
refl 8402
law 8405
subst 8404 348 6122 6542 8406
* 6120 17
* 6145 1
* 17 5992
= 8409 8410
spec 7582 112 7583
spec 8411 17 8412
* 148 17
* 146 112
= 8415 6637
refl 8414
law 8417
subst 8416 148 6120 6878 8418
= 1 8415
* 146 1
* 127 70
= 8421 8422
spec 6853 5 6854
spec 8423 17 8424
subst 8420 8414 8393 8425 8418
subst 8401 8414 8408 8419 8426
subst 8401 8408 8402 8413 8427
subst 8401 8402 7854 8407 8428
refl 8398
law 8430
subst 8400 8393 7854 8429 8431
+ 1 8395
= 8396 8433
refl 8394
law 8435
subst 8434 148 6120 6878 8436
subst 8397 8398 8388 8432 8437
* 127 25
+ 146 5992
= 8439 8440
* 364 8
+ 2665 5643
= 8442 8443
all 8444
spec 74 112 1005
spec 8445 5 8446
spec 8441 6144 8447
subst 8387 8394 8388 8438 8448
subst 8387 8388 8362 8392 8449
refl 8384
law 8451
subst 8386 8378 8362 8450 8452
+ 1 8381
= 8382 8454
= 8380 1
* 51 6144
+ 5954 8457
+ 5024 6924
= 8459 1
+ 5 8457
+ 17 6924
= 8462 25
spec 56 6144 1005
refl 8461
law 8465
subst 8463 8457 6144 8464 8466
+ 1 6924
= 8459 8468
refl 8458
law 8470
subst 8469 5954 5 6938 8471
subst 8460 8461 8367 8467 8472
spec 6945 6144 6951
subst 8456 8458 8367 8473 8474
refl 8379
law 8476
subst 8455 8377 8367 8475 8477
subst 8383 8384 8371 8453 8478
spec 7046 8367 7047
subst 8370 8379 8371 8479 8480
subst 8370 8371 8364 8376 8481
* 6289 8354
* 5628 8356
= 8484 7044
= 8356 1
* 8078 5
* 6289 17
= 8488 1
+ 5954 69
+ 5024 348
= 8491 1
+ 5 69
+ 17 348
= 8494 25
refl 8493
law 8496
subst 8495 69 6144 7755 8497
= 8491 7879
refl 8490
law 8500
subst 8499 5954 5 6938 8501
subst 8492 8493 8367 8498 8502
= 7025 7028
spec 5650 17 5651
spec 8504 5 8505
subst 8489 8490 8367 8503 8506
= 8356 2381
= 283 1
spec 3187 51 3188
= 1 6496
= 6496 1
= 6501 193
add0 17
law 8514
refl 8102
law 8516
subst 8513 8101 17 8515 8517
addS 17 0
law 8519
subst 8512 8102 168 8518 8520
refl 8096
law 8522
subst 8511 8096 168 8521 8523
subst 8509 8096 8078 8510 8524
refl 8354
law 8526
subst 8508 168 8078 8525 8527
subst 8486 8487 8367 8507 8528
refl 8483
law 8530
subst 8485 8354 8367 8529 8531
* 1 8356
= 8357 8533
subst 8534 283 6289 6514 8360
subst 8366 8483 8368 8532 8535
subst 8366 8368 8364 8482 8536
subst 8365 8355 8364 8537 8360
+ 5 6120
* 8078 8539
+ 17 6145
* 6289 8541
= 8542 1
+ 6144 7854
+ 8539 8544
+ 6122 7953
+ 8541 8546
= 8547 1
+ 6120 8544
+ 5 8549
+ 6145 8546
+ 17 8551
= 8552 25
= 8551 1
+ 6144 8388
+ 6145 7953
+ 6122 8556
= 8557 7546
refl 8555
law 8559
subst 8558 8388 8362 8392 8560
+ 6145 7546
+ 6122 7514
= 8562 8563
+ 6260 8
+ 6260 1
+ 5 8566
= 8565 8567
all 8568
spec 34 6120 1005
spec 8569 6144 8570
spec 8564 7854 8571
subst 8554 8555 8363 8561 8572
refl 8550
law 8574
subst 8553 8549 8363 8573 8575
+ 8541 1
+ 17 7514
= 8577 8578
spec 5385 6120 5386
spec 8579 8544 8580
subst 8548 8550 8364 8576 8581
* 51 8539
* 17 8539
+ 8583 8584
* 51 8541
* 112 8541
+ 8586 8587
= 8588 1
+ 8539 8584
+ 8541 8587
= 8591 8577
= 8587 1
+ 69 7989
* 112 6145
+ 348 8595
= 8596 1
+ 6144 7989
+ 6122 8595
= 8599 7546
= 8595 1
* 6144 112
spec 7620 112 7621
* 348 127
= 8604 5984
refl 7999
law 8606
subst 8605 69 6144 7755 8607
= 1 8604
spec 7897 112 7898
subst 8609 7999 7989 8610 8607
subst 8601 7999 8602 8608 8611
subst 8601 8602 7854 8603 8612
refl 8598
law 8614
subst 8600 7989 7854 8613 8615
+ 1 8595
= 8596 8617
refl 8594
law 8619
subst 8618 69 6144 7755 8620
subst 8597 8598 8544 8616 8621
* 112 25
+ 348 238
= 8623 8624
spec 6347 5 6348
spec 8625 6120 8626
subst 8593 8594 8544 8622 8627
refl 8590
law 8629
subst 8592 8584 8544 8628 8630
+ 1 8587
= 8588 8632
= 8586 1
+ 5954 7657
* 51 6145
+ 5024 8636
= 8637 1
+ 5 7657
+ 17 8636
= 8640 25
spec 56 6120 1005
refl 8639
law 8643
subst 8641 7657 6120 8642 8644
+ 1 8636
= 8637 8646
refl 8635
law 8648
subst 8647 5954 5 6938 8649
subst 8638 8639 8539 8645 8650
spec 6945 6120 6951
subst 8634 8635 8539 8651 8652
refl 8585
law 8654
subst 8633 8583 8539 8653 8655
subst 8589 8590 8545 8631 8656
spec 8504 8539 8505
subst 8543 8585 8545 8657 8658
subst 8543 8545 8364 8582 8659
* 8078 8207
* 6289 8198
= 8662 7025
= 8198 1
* 6289 5
* 5628 17
= 8666 1
+ 5954 148
+ 5024 146
= 8669 1
+ 5 148
+ 17 146
= 8672 25
refl 8671
law 8674
subst 8673 148 6120 6878 8675
+ 1 146
= 8669 8677
refl 8668
law 8679
subst 8678 5954 5 6938 8680
subst 8670 8671 8539 8676 8681
spec 7046 5 7047
subst 8667 8668 8539 8682 8683
= 8198 2381
refl 8207
law 8686
subst 8685 283 6289 6514 8687
subst 8664 8665 8539 8684 8688
refl 8661
law 8690
subst 8663 8207 8539 8689 8691
* 1 8198
= 8351 8693
refl 8345
law 8695
subst 8694 168 8078 8525 8696
subst 8353 8661 8540 8692 8697
subst 8353 8540 8364 8660 8698
subst 8353 8364 8355 8538 8699
subst 8353 8355 881 8361 8700
subst 8352 8345 881 8701 8696
* 1161 1
= 8703 8225
= 1 8348
= 8348 1
* 512 283
* 8707 881
* 519 561
* 8709 1161
* 1 1161
= 8710 8711
* 519 1
= 8713 8282
spec 66 512 1005
spec 8714 283 8715
refl 8708
law 8717
subst 8712 8707 881 8716 8718
= 1 8710
* 8709 1
* 519 571
= 8721 8722
* 690 5
* 8724 1
* 690 59
= 8725 8726
all 8727
spec 86 512 1005
spec 8728 283 8729
spec 8723 881 8730
subst 8720 8708 8346 8731 8718
subst 8706 8708 8167 8719 8732
refl 8346
law 8734
subst 8705 8346 8167 8733 8735
refl 8168
law 8737
subst 8704 8167 8346 8736 8738
subst 8350 881 8345 8702 8739
* 8198 1
* 845 8741
* 8351 8713
= 8742 8743
* 5120 59
* 690 1
* 568 8746
= 8745 8747
all 8748
* 4255 59
* 2838 70
= 8750 8751
all 8752
all 8753
spec 354 168 1005
spec 8754 512 8755
spec 8749 8207 8756
spec 8744 8208 8757
subst 8344 8347 8168 8740 8758
refl 8229
law 8760
subst 8343 8229 8168 8759 8761
refl 8223
law 8763
subst 8342 8168 8229 8762 8764
subst 8228 8231 8214 8340 8765
+ 8220 1
= 8221 8767
refl 8219
law 8769
subst 8768 8166 8169 1005 8770
subst 8222 8223 8214 8766 8771
+ 8200 1
* 1162 8773
+ 8220 8318
= 8774 8775
* 1440 8
+ 8189 8324
= 8777 8778
all 8779
spec 74 882 1005
spec 8780 8209 8781
spec 8776 1 8782
subst 8217 8219 8214 8772 8783
mp 8215 8216 8784
intro 8785
mp 8206 8211 8786
intro 8787
mp 8197 1005 8788
intro 8789
gen 8790
mp 8172 8188 8791
intro 8792
dne 8793
mp 8165 1005 8794
intro 8795
gen 8796
mp 8057 8156 8797
intro 8798
dne 8799
mp 8054 1005 8800
intro 8801
gen 8802
mp 378 1005 8803
intro 8804
dne 8805
intro 8806
intro 8807
intro 8808
intro 8809
gen 8810
gen 8811
gen 8812
gen 8813
mp 401 8044 8814
intro 8815
* 6115 69
= 8817 1
* 112 83
* 112 69
* 127 8820
= 8821 1
* 112 6449
* 146 148
= 1 8824
spec 8423 70 8424
refl 350
law 8827
subst 8825 350 8823 8826 8828
= 8821 5992
= 8820 1
* 17 148
= 1 8832
= 8832 1
= 8832 70
refl 6449
law 8836
subst 8835 70 2381 7606 8837
subst 8834 7987 7850 8008 8838
subst 8833 6449 7850 8839 8837
* 17 64
= 8393 1
* 1 69
= 8402 59
refl 8843
law 8845
subst 8844 69 6144 7755 8846
* 2381 5
spec 7598 5 7599
* 70 5
= 8414 2381
refl 8850
law 8852
subst 8851 70 2381 7606 8853
= 1 8414
spec 7581 5 7611
subst 8855 8850 8841 8856 8853
subst 8842 8850 8848 8854 8857
subst 8842 8848 8843 8849 8858
subst 8842 8843 7850 8847 8859
= 8820 238
refl 83
law 8862
subst 8861 59 64 7574 8863
subst 8831 8841 7850 8860 8864
subst 8831 7850 6449 8840 8865
refl 8819
law 8867
subst 8830 83 6449 8866 8868
subst 8822 8823 350 8829 8869
spec 6852 59 6855
subst 8818 8819 350 8870 8871
gen 8872
gen 8873
gen 8874
gen 8875
mp 355 8816 8876
intro 8877
spec 337 1 1005
mp 229 8879 1005
* 168 1
* 17 7480
s 8882
= 8881 8883
imp 8884 89
all 8885
imp 8886 89
s 59
* 6 8888
= 8889 341
spec 8885 8888 1005
s 64
* 193 8892
* 1 1
* 1 8894
s 8895
= 8893 8896
subst 3816 5 193 1005 3818
s 6
* 6 5
s 8900
* 8899 8901
= 8902 1
+ 8894 8895
+ 8894 8904
+ 8894 8905
+ 1 8906
+ 1 8907
+ 1 8908
+ 51 8909
+ 51 8910
* 193 193
* 193 8912
s 8913
* 6 6
* 6 8915
s 8916
= 1 8917
= 8917 1
+ 8910 51
+ 339 340
+ 339 8921
+ 339 8922
+ 5 8923
+ 5 8924
+ 5 8925
+ 51 8926
+ 8927 51
= 8928 1
+ 8909 51
+ 51 8930
+ 8926 51
+ 51 8932
= 8933 216
= 8932 1
+ 51 8908
+ 1 8936
spec 6981 8908 6983
+ 8908 51
+ 1 8939
+ 8925 51
+ 5 8941
= 8942 8
= 8941 1
+ 51 8907
+ 1 8945
spec 6981 8907 6983
+ 8907 51
+ 1 8948
+ 8924 51
+ 5 8950
= 8951 8
= 8950 1
+ 51 8906
+ 1 8954
spec 6981 8906 6983
+ 8906 51
+ 1 8957
+ 8923 51
+ 5 8959
= 8960 8
= 8959 1
+ 51 8905
+ 8894 8963
+ 339 216
+ 339 1
+ 51 8966
= 8965 8967
+ 7480 8
+ 7480 1
+ 5 8970
= 8969 8971
all 8972
spec 34 8894 1005
spec 8973 51 8974
spec 8968 8905 8975
+ 8905 51
+ 8894 8977
+ 8922 51
+ 339 8979
= 8980 8966
= 8979 1
+ 51 8904
+ 8894 8983
spec 8968 8904 8975
+ 8904 51
+ 8894 8986
+ 8921 51
+ 339 8988
= 8989 8966
= 8988 1
+ 51 8895
+ 8894 8992
spec 8968 8895 8975
+ 8895 51
+ 8894 8995
+ 340 51
+ 339 8997
= 8998 8966
+ 340 1
+ 1 340
= 9000 9001
spec 15 8895 1005
spec 9002 51 9003
refl 8996
law 9005
subst 8999 8995 8992 9004 9006
+ 8921 1
+ 339 9000
= 9008 9009
+ 7480 5
+ 9011 1
= 9012 8969
all 9013
spec 23 8894 1005
spec 9014 8895 9015
spec 9010 51 9016
subst 8991 8996 8993 9007 9017
subst 8991 8993 8983 8994 9018
refl 8987
law 9020
subst 8990 8986 8983 9019 9021
+ 8922 1
+ 339 9008
= 9023 9024
spec 9014 8904 9015
spec 9025 51 9026
subst 8982 8987 8984 9022 9027
subst 8982 8984 8963 8985 9028
refl 8978
law 9030
subst 8981 8977 8963 9029 9031
+ 8923 1
+ 339 9023
= 9033 9034
spec 9014 8905 9015
spec 9035 51 9036
subst 8962 8978 8964 9032 9037
subst 8962 8964 8954 8976 9038
refl 8958
law 9040
subst 8961 8957 8954 9039 9041
+ 8924 1
+ 5 9033
= 9043 9044
spec 22 8906 5428
spec 9045 51 9046
subst 8953 8958 8955 9042 9047
subst 8953 8955 8945 8956 9048
refl 8949
law 9050
subst 8952 8948 8945 9049 9051
+ 8925 1
+ 5 9043
= 9053 9054
spec 22 8907 5428
spec 9055 51 9056
subst 8944 8949 8946 9052 9057
subst 8944 8946 8936 8947 9058
refl 8940
law 9060
subst 8943 8939 8936 9059 9061
+ 8926 1
+ 5 9053
= 9063 9064
spec 22 8908 5428
spec 9065 51 9066
subst 8935 8940 8937 9062 9067
subst 8935 8937 8910 8938 9068
refl 8931
law 9070
subst 8934 8930 8910 9069 9071
+ 8927 1
+ 51 9063
= 9073 9074
spec 7529 8909 7530
spec 9075 51 9076
subst 8929 8931 8911 9072 9077
s 8910
= 1 8928
+ 8910 0
s 9081
+ 8927 0
s 9083
= 9084 193
add0 8910
law 9086
refl 9082
law 9088
subst 9085 9081 8910 9087 9089
addS 8910 0
law 9091
subst 8929 9082 9079 9090 9092
refl 8920
law 9094
subst 9080 8920 9079 9093 9095
= 8917 193
= 8916 1
+ 1 8894
+ 1 9099
+ 51 9100
* 216 9101
+ 5 339
+ 5 9103
+ 51 9104
* 5646 9105
= 9106 1
+ 1 8905
+ 9101 9108
+ 5 8922
+ 9105 9110
= 9111 1
+ 9100 9108
+ 51 9113
+ 9104 9110
+ 51 9115
= 9116 216
= 9115 1
+ 9099 9108
+ 1 9119
+ 9103 9110
+ 5 9121
= 9122 8
= 9121 1
+ 8894 9108
+ 1 9125
+ 339 9110
+ 5 9127
= 9128 8
+ 339 8
+ 5 8966
= 9130 9131
spec 8973 1 8974
spec 9132 8905 9133
refl 9126
law 9135
subst 9129 9125 8907 9134 9136
+ 9103 1
= 9138 9131
spec 22 8894 5428
spec 9139 9108 9140
subst 9124 9126 8908 9137 9141
refl 9120
law 9143
subst 9123 9119 8908 9142 9144
+ 9104 1
+ 5 9138
= 9146 9147
spec 22 9099 5428
spec 9148 9108 9149
subst 9118 9120 8909 9145 9150
refl 9114
law 9152
subst 9117 9113 8909 9151 9153
+ 9105 1
+ 51 9146
= 9155 9156
spec 7529 9100 7530
spec 9157 9108 9158
subst 9112 9114 8910 9154 9159
* 51 9101
* 1 9101
+ 9161 9162
* 51 9105
* 5 9105
+ 9164 9165
= 9166 1
+ 9101 9162
+ 9105 9165
= 9169 9155
= 9165 1
* 1 9100
+ 52 9172
* 5 9104
+ 5479 9174
= 9175 1
+ 1 9172
+ 5 9174
= 9178 8
= 9174 1
* 1 9099
+ 8894 9181
* 5 9103
+ 339 9183
= 9184 8966
* 5 8
+ 339 59
= 9186 9187
spec 73 1 5533
spec 9188 8894 9189
refl 9182
law 9191
subst 9185 9181 8904 9190 9192
spec 9188 9099 9189
subst 9180 9182 8905 9193 9194
refl 9177
law 9196
subst 9179 9172 8905 9195 9197
+ 1 9174
= 9175 9199
refl 9173
law 9201
subst 9200 52 1 5541 9202
subst 9176 9177 9108 9198 9203
spec 5548 9100 5549
subst 9171 9173 9108 9204 9205
refl 9168
law 9207
subst 9170 9162 9108 9206 9208
+ 1 9165
= 9166 9210
= 9164 1
* 51 9100
+ 7654 9213
* 51 9104
+ 7654 9215
= 9216 1
+ 51 9213
+ 51 9215
= 9219 216
= 9215 1
* 51 9099
+ 55 9222
* 51 9103
+ 5954 9224
= 9225 1
+ 1 9222
+ 5 9224
= 9228 8
= 9224 1
* 51 8894
+ 55 9231
* 51 339
+ 5954 9233
= 9234 1
+ 1 9231
+ 5 9233
= 9237 8
spec 56 8894 1005
refl 9236
law 9240
subst 9238 9231 8894 9239 9241
+ 1 9233
= 9234 9243
refl 9232
law 9245
subst 9244 55 1 6050 9246
subst 9235 9236 9099 9242 9247
spec 6949 1 6950
spec 6948 8894 9249
subst 9230 9232 9099 9248 9250
refl 9227
law 9252
subst 9229 9222 9099 9251 9253
+ 1 9224
= 9225 9255
refl 9223
law 9257
subst 9256 55 1 6050 9258
subst 9226 9227 9100 9254 9259
spec 6948 9099 9249
subst 9221 9223 9100 9260 9261
refl 9218
law 9263
subst 9220 9213 9100 9262 9264
+ 1 9215
= 9216 9266
refl 9214
law 9268
subst 9267 7654 51 7669 9269
subst 9217 9218 9101 9265 9270
spec 7676 9100 7677
subst 9212 9214 9101 9271 9272
refl 9163
law 9274
subst 9211 9161 9101 9273 9275
subst 9167 9168 9109 9209 9276
spec 5650 1 5651
spec 5649 9101 9278
subst 9107 9163 9109 9277 9279
subst 9107 9109 8910 9160 9280
* 216 8912
* 5646 8915
= 9283 5647
= 8915 1
* 216 216
* 5646 5646
= 9287 1
+ 216 9099
spec 7528 9099 8122
* 1 216
+ 7674 9291
* 51 5646
* 5 5646
+ 9293 9294
= 9295 1
+ 216 9291
+ 5646 9294
= 9298 7527
= 9294 1
+ 52 8894
+ 5479 339
+ 1 339
= 9302 9303
refl 9301
law 9305
subst 9304 52 1 5541 9306
spec 5548 1 5549
subst 9300 9301 9099 9307 9308
refl 9297
law 9310
subst 9299 9291 9099 9309 9311
+ 1 9294
= 9295 9313
= 9293 1
+ 7654 5954
= 9316 1
+ 51 55
+ 51 5954
= 9319 216
refl 9318
law 9321
subst 9320 55 1 6050 9322
+ 1 5954
= 9316 9324
refl 7675
law 9326
subst 9325 7654 51 7669 9327
subst 9317 9318 216 9323 9328
spec 7676 1 7677
subst 9315 7675 216 9329 9330
refl 9292
law 9332
subst 9314 7674 216 9331 9333
subst 9296 9297 9289 9312 9334
spec 5649 216 9278
subst 9288 9292 9289 9335 9336
subst 9288 9289 9101 9290 9337
* 216 193
* 5646 6
= 9340 5647
refl 9339
law 9342
subst 9341 193 216 8145 9343
* 1 6
= 8915 9345
refl 8912
law 9347
subst 9346 193 216 8145 9348
subst 9285 9339 9286 9344 9349
subst 9285 9286 9101 9338 9350
refl 9282
law 9352
subst 9284 8912 9101 9351 9353
* 1 8915
= 8916 9355
refl 8913
law 9357
subst 9356 193 216 8145 9358
subst 9098 9282 9102 9354 9359
subst 9098 9102 8910 9281 9360
refl 8914
law 9362
subst 9097 8913 8910 9361 9363
subst 8919 9079 8920 9096 9364
subst 8919 8920 8911 9078 9365
subst 8918 8914 8911 9366 9363
+ 51 216
+ 51 9099
* 9368 9369
+ 51 5646
+ 51 9103
* 9371 9372
= 9373 1
+ 1 9108
+ 51 9375
+ 9369 9376
+ 5 9110
+ 51 9378
+ 9372 9379
= 9380 1
+ 9099 9376
+ 51 9382
+ 9103 9379
+ 51 9384
= 9385 216
= 9384 1
+ 8894 9376
+ 1 9388
+ 339 9379
+ 5 9390
= 9391 8
= 9390 1
+ 8894 9375
+ 51 9394
+ 339 9378
+ 51 9396
= 9397 216
= 9396 1
spec 9132 9108 9133
subst 9399 9126 8908 9137 9400
refl 9395
law 9402
subst 9398 9394 8908 9401 9403
spec 8968 9375 8975
subst 9393 9395 8936 9404 9405
refl 9389
law 9407
subst 9392 9388 8936 9406 9408
spec 9139 9376 9140
subst 9387 9389 8937 9409 9410
subst 9387 8937 8910 8938 9411
refl 9383
law 9413
subst 9386 9382 8910 9412 9414
+ 9372 1
+ 51 9138
= 9416 9417
spec 7529 9099 7530
spec 9418 9376 9419
subst 9381 9383 8911 9415 9420
* 51 9369
* 216 9369
+ 9422 9423
* 51 9372
* 5646 9372
+ 9425 9426
= 9427 1
+ 9369 9423
+ 9372 9426
= 9430 9416
= 9426 1
+ 1 8904
+ 9369 9433
+ 5 8921
+ 9372 9435
= 9436 1
+ 9099 9433
+ 51 9438
+ 9103 9435
+ 51 9440
= 9441 216
= 9440 1
+ 8894 9433
+ 1 9444
+ 339 9435
+ 5 9446
= 9447 8
spec 9132 8904 9133
refl 9445
law 9450
subst 9448 9444 9108 9449 9451
spec 9139 9433 9140
subst 9443 9445 9375 9452 9453
refl 9439
law 9455
subst 9442 9438 9375 9454 9456
spec 9418 9433 9419
subst 9437 9439 9376 9457 9458
* 1 9369
+ 9422 9460
* 5 9372
+ 9425 9462
= 9463 1
+ 9369 9460
+ 9372 9462
= 9466 9416
= 9462 1
+ 52 9181
+ 5479 9183
= 9470 1
+ 1 9181
+ 5 9183
= 9473 8
refl 9472
law 9475
subst 9474 9181 8904 9190 9476
+ 1 9183
= 9470 9478
refl 9469
law 9480
subst 9479 52 1 5541 9481
subst 9471 9472 9433 9477 9482
spec 5548 9099 5549
subst 9468 9469 9433 9483 9484
refl 9465
law 9486
subst 9467 9460 9433 9485 9487
+ 1 9462
= 9463 9489
= 9425 1
+ 7654 9222
+ 7654 9224
= 9493 1
+ 51 9222
+ 51 9224
= 9496 216
refl 9495
law 9498
subst 9497 9222 9099 9251 9499
= 9493 9255
refl 9492
law 9502
subst 9501 7654 51 7669 9503
subst 9494 9495 9369 9500 9504
spec 7676 9099 7677
subst 9491 9492 9369 9505 9506
refl 9461
law 9508
subst 9490 9422 9369 9507 9509
subst 9464 9465 9434 9488 9510
spec 5649 9369 9278
subst 9432 9461 9434 9511 9512
subst 9432 9434 9376 9459 9513
refl 9429
law 9515
subst 9431 9423 9376 9514 9516
+ 1 9426
= 9427 9518
refl 9424
law 9520
subst 9519 9422 9369 9507 9521
subst 9428 9429 9377 9517 9522
* 9371 1
+ 55 5647
= 9524 9525
spec 5650 216 5651
spec 9526 9369 9527
subst 9374 9424 9377 9523 9528
subst 9374 9377 8911 9421 9529
* 193 1
s 9531
* 9368 9532
* 9371 8901
= 9534 9524
= 8901 1
+ 9099 51
+ 9103 51
= 9538 1
+ 51 8894
+ 1 9540
spec 6981 8894 6983
+ 8894 51
+ 1 9543
+ 339 51
+ 5 9545
= 9546 8
= 8966 9303
spec 15 8894 1005
spec 9548 51 9549
refl 9544
law 9551
subst 9547 9543 9540 9550 9552
spec 9139 51 9140
subst 9539 9544 9541 9553 9554
subst 9539 9541 9369 9542 9555
s 9099
= 1 9538
+ 9099 0
s 9559
+ 9103 0
s 9561
= 9562 193
add0 9099
law 9564
refl 9560
law 9566
subst 9563 9559 9099 9565 9567
addS 9099 0
law 9569
subst 9539 9560 9557 9568 9570
refl 9537
law 9572
subst 9558 9537 9557 9571 9573
= 8901 193
= 8900 1
* 216 1
* 5646 5
= 9578 1
+ 55 8894
+ 5954 339
= 9581 9303
refl 9580
law 9583
subst 9582 55 1 6050 9584
spec 5649 1 9278
subst 9579 9580 9099 9585 9586
= 8900 64
refl 9531
law 9589
subst 9588 193 216 8145 9590
subst 9576 9577 9099 9587 9591
refl 9532
law 9593
subst 9575 9531 9099 9592 9594
subst 9536 9557 9537 9574 9595
subst 9536 9537 9369 9556 9596
refl 9533
law 9598
subst 9535 9532 9369 9597 9599
* 1 8901
= 8902 9601
s 193
= 8899 1
+ 216 51
+ 5646 51
= 9606 1
+ 51 8126
+ 51 8094
= 9609 216
refl 9608
law 9611
subst 9610 8126 216 8128 9612
spec 7528 51 8122
subst 9607 9608 9368 9613 9614
s 216
= 1 9606
+ 216 0
s 9618
+ 5646 0
s 9620
= 9621 193
add0 216
law 9623
refl 9619
law 9625
subst 9622 9618 216 9624 9626
addS 216 0
law 9628
subst 9607 9619 9616 9627 9629
refl 9605
law 9631
subst 9617 9605 9616 9630 9632
= 8899 193
refl 9603
law 9635
subst 9634 193 216 8145 9636
subst 9604 9616 9605 9633 9637
subst 9604 9605 9368 9615 9638
* 9603 9532
refl 9640
law 9641
subst 9602 9603 9368 9639 9642
subst 8903 9533 9370 9600 9643
subst 8903 9370 8911 9530 9644
subst 8903 8911 8914 9367 9645
subst 8897 193 5 8898 9646
mp 8890 8891 9647
intro 9648
mp 8887 1005 9649
intro 9650
gen 9651
mp 196 8880 9652
intro 9653
dne 9654
intro 9655
gen 9656
mp 347 8878 9657
intro 9658
spec 198 1 1005
= 0 1
imp 9661 89
imp 229 9662
spec 189 0 1005
spec 9663 1 9664
mp 229 9665 1005
subst 1552 1 0 1005 1640
mp 9661 9666 9667
intro 9668
mp 192 9660 9669
intro 9670
gen 9671
mp 338 9659 9672
intro 9673
imp 316 89
all 9675
= 4076 17
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 616 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
* 193 5
spec 300 9687 1005
spec 9686 17 9688
imp 624 89
all 9690
imp 9691 89
spec 9690 1 1005
imp 4083 624
* 381 1
+ 9695 5
= 9696 512
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 1041 9701
imp 9702 89
imp 9703 1050
all 9704
= 309 519
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 307 9710
imp 9711 89
= 519 318
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 307 9717
imp 9718 89
imp 9712 9719
all 9720
all 9721
spec 329 112 1005
spec 9722 17 9723
spec 9705 5 9724
spec 9694 1 9725
mp 316 9726 1005
mp 325 9693 9727
intro 9728
mp 9692 1005 9729
intro 9730
gen 9731
mp 9676 9689 9732
intro 9733
dne 9734
gen 9735
gen 9736
gen 9737
mp 336 9674 9738
intro 9739
mp 315 1005 4199
intro 9741
dne 9742
mp 307 1005 9743
mp 313 1005 1005
intro 9745
intro 9746
mp 315 1005 9747
intro 9748
dne 9749
spec 464 1 1005
= 1 4212
subst 9752 309 127 1005 4220
subst 2032 309 318 4221 9753
mp 319 9751 9754
intro 9755
mp 466 1005 9756
intro 9757
gen 9758
mp 312 9750 9759
intro 9760
dne 9761
mp 322 9744 9762
intro 9763
intro 9764
gen 9765
gen 9766
gen 9767
gen 9768
mp 330 9740 9769
intro 9770
= 289 168
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 287 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 299 9781
all 9782
= 7 168
imp 9784 89
all 9785
imp 9786 89
+ 8881 5
= 9788 0
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9787 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
ind 299
+ 58 0
= 9800 0
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 220 9805
imp 9806 89
spec 9796 0 1005
mp 220 1005 8059
* 193 0
+ 9810 0
= 9811 0
spec 9802 0 1005
* 6 0
+ 9814 0
= 9815 1
mul0 193
law 9817
add0 9810
law 9819
subst 9816 9810 0 9818 9820
mp 9812 9813 9821
intro 9822
mp 9804 9809 9823
intro 9824
mp 9807 9808 9825
intro 9826
mp 9798 9799 9827
+ 571 5
= 9829 283
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 7150 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
mp 293 1005 1005
intro 9840
intro 9841
mp 295 1005 9842
intro 9843
dne 9844
+ 4258 5
= 9846 561
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 7240 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
= 6 283
imp 9857 89
s 168
+ 9859 1
= 9860 561
imp 9861 89
all 9862
imp 9863 89
+ 571 168
= 9865 283
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
spec 9854 6 1005
imp 8093 89
+ 823 1
= 9875 5
imp 9876 89
all 9877
imp 9878 89
imp 9874 9879
imp 3435 9880
spec 210 6 1005
spec 9881 283 9882
mp 3385 9883 1005
mp 9858 9884 1005
mp 9864 1005 9885
+ 288 6
= 9887 168
spec 9867 1 1005
+ 568 168
= 9890 1
s 289
s 4242
= 9893 193
refl 9892
law 9895
subst 9894 289 17 1005 9896
addS 288 5
law 9898
subst 9891 9892 168 9897 9899
mp 9888 9889 9900
intro 9901
mp 9869 9886 9902
intro 9903
mp 9872 9873 9904
intro 9905
mp 9856 1005 9906
intro 9907
+ 571 0
= 9909 283
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 5013 9914
imp 9915 89
spec 9854 0 1005
spec 220 112 1005
mp 5013 1005 9918
* 283 193
+ 9920 0
= 9921 168
spec 9911 193 1005
+ 4688 0
= 9924 1
+ 288 283
= 4528 1
+ 64 1
+ 64 168
= 9928 9929
= 1 561
= 1 168
refl 6
law 9933
subst 9932 6 283 1005 9934
refl 283
law 9936
subst 9931 283 6 9935 9937
+ 58 6
refl 9939
law 9940
subst 9930 6 283 9938 9941
subst 9927 9887 168 9900 9942
mulS 283 1
law 9944
add0 9920
law 9946
subst 9925 9920 9926 9945 9947
subst 9925 9926 168 9943 9948
mp 9922 9923 9949
intro 9950
mp 9913 9919 9951
intro 9952
mp 9916 9917 9953
intro 9954
mp 9856 1005 9955
intro 9956
mp 9858 9908 9957
intro 9958
dne 9959
mp 9856 1005 9960
intro 9961
gen 9962
mp 292 9845 9963
intro 9964
dne 9965
intro 9966
mp 295 1005 4417
intro 9968
dne 9969
mp 287 9967 9970
mp 9839 1005 9971
intro 9972
gen 9973
mp 298 1005 9974
intro 9975
dne 9976
intro 9977
gen 9978
mp 9783 9828 9979
gen 9980
mp 301 9771 9981
intro 9982
= 8 283
imp 9984 89
all 9985
imp 9986 89
imp 9987 268
imp 229 9988
all 9989
imp 9990 272
imp 9991 89
imp 9992 89
imp 229 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 280 9998
all 9999
= 8 0
imp 10001 89
all 10002
imp 10003 89
imp 10004 268
imp 229 10005
all 10006
imp 10007 200
imp 10008 89
imp 10009 89
imp 229 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
ind 280
= 59 168
imp 10017 89
all 10018
imp 10019 89
imp 10004 10020
imp 229 10021
all 10022
imp 102 89
imp 10023 10024
imp 10025 89
imp 10026 89
imp 220 10027
imp 10028 89
spec 10013 193 1005
= 216 0
imp 10031 89
all 10032
imp 10033 89
spec 181 0 1005
imp 108 229
imp 225 10036
all 10037
spec 125 51 1005
spec 10038 1 10039
spec 10037 0 10040
mp 229 10041 1005
mp 10004 10042 1005
mp 10034 10035 10043
intro 10044
dne 10045
intro 10046
intro 10047
gen 10048
mp 10023 1005 10049
mp 102 10050 4058
intro 10051
mp 10026 9809 10052
intro 10053
mp 10029 10030 10054
intro 10055
mp 10015 10016 10056
= 8 561
imp 10058 89
all 10059
imp 10060 89
imp 10061 268
imp 229 10062
all 10063
imp 635 89
imp 10064 10065
imp 10066 89
imp 10067 89
imp 229 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
* 5 168
= 216 10074
imp 10075 89
all 10076
imp 10077 89
* 17 283
= 59 10079
imp 10080 89
all 10081
imp 10082 89
imp 9987 10083
imp 229 10084
all 10085
= 113 10074
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10086 10091
imp 10092 89
imp 10093 89
imp 10078 10094
imp 10095 89
spec 10071 9345 1005
= 216 168
imp 10098 89
all 10099
imp 10100 89
spec 236 1 1005
spec 235 6 10102
mp 229 10103 1005
spec 220 5 1005
mp 10101 10104 10105
mp 10078 1005 10106
imp 9932 89
= 70 112
imp 10109 89
all 10110
imp 10111 89
= 70 148
imp 10113 89
all 10114
imp 10115 89
imp 10112 10116
spec 249 1 1005
spec 248 5 10118
spec 10117 168 10119
imp 363 416
imp 229 10121
spec 10122 1 1005
mp 229 10123 1005
spec 251 17 7359
spec 209 168 4794
mp 9987 10126 1005
mp 10108 10127 1005
mp 287 10125 10128
mp 264 10124 10129
mp 268 10120 10130
mp 10083 1005 10131
intro 10132
= 64 10074
spec 10081 5 1005
= 2381 10079
subst 1552 1 168 1005 1640
* 1 283
= 288 10138
spec 66 168 1005
spec 10139 5 10140
subst 10136 168 1 10137 10141
mp 10134 10135 10142
intro 10143
mp 10083 1005 10144
intro 10145
mp 10108 10133 10146
intro 10147
dne 10148
intro 10149
intro 10150
gen 10151
mp 10086 1005 10152
= 8 10074
imp 10154 89
all 10155
imp 10156 89
spec 3179 1 3180
spec 4953 9345 10158
mp 121 10159 1005
spec 259 1 1005
spec 258 6 10161
mp 10101 10162 10105
mp 10157 10160 10163
mp 10090 10153 10164
intro 10165
mp 10093 10107 10166
intro 10167
mp 10096 10097 10168
intro 10169
intro 10170
mp 121 1005 1005
intro 10172
intro 10173
mp 273 1005 10174
intro 10175
dne 10176
mp 121 10171 10177
intro 10178
mp 271 1005 1005
intro 10180
intro 10181
mp 273 1005 10182
intro 10183
dne 10184
mp 271 10179 10185
intro 10186
mp 274 1005 1005
intro 10188
intro 10189
mp 276 1005 10190
intro 10191
dne 10192
mp 274 10187 10193
intro 10194
mp 276 1005 3346
intro 10196
dne 10197
mp 229 10195 10198
intro 10199
mp 277 10200 1005
mp 10073 1005 10201
intro 10202
gen 10203
mp 279 1005 10204
intro 10205
dne 10206
intro 10207
gen 10208
mp 10000 10057 10209
gen 10210
mp 282 9983 10211
intro 10212
+ 5482 1
= 10214 69
imp 10215 89
all 10216
imp 10217 89
= 25 5482
imp 10219 89
all 10220
imp 10221 89
= 113 6334
imp 10223 89
all 10224
imp 10225 89
+ 6334 1
= 10227 5
imp 10228 89
all 10229
imp 10230 89
imp 10231 121
imp 10226 10232
spec 4954 5479 4955
spec 10233 59 10234
= 5 5479
spec 4801 5479 4802
= 1 5482
refl 5479
law 10239
subst 10238 5479 5 5505 10240
mp 10236 10237 10241
mp 10222 10235 10242
= 10227 148
imp 10244 89
all 10245
imp 10246 89
imp 229 10247
imp 1475 10248
= 147 2178
imp 10250 89
all 10251
imp 10252 89
imp 108 10253
imp 5005 10254
all 10255
= 2876 112
imp 10257 89
all 10258
imp 10259 89
* 364 17
+ 10261 1
= 10262 148
imp 10263 89
all 10264
imp 10265 89
imp 108 10266
imp 10260 10267
all 10268
all 10269
spec 157 5 1005
spec 10270 5 10271
spec 10256 51 10272
spec 10249 1 10273
mp 3377 10274 3379
mp 229 10275 1005
mp 10218 10243 10276
intro 10277
gen 10278
gen 10279
mp 260 10213 10280
intro 10281
+ 8096 1
= 10283 8094
imp 10284 89
all 10285
imp 10286 89
= 6212 18
imp 10288 89
all 10289
imp 10290 89
imp 10291 4951
all 10292
spec 166 5 1005
spec 10293 1 10294
spec 164 51 10295
= 169 8094
imp 10297 89
all 10298
imp 10299 89
= 10283 168
imp 10301 89
all 10302
imp 10303 89
+ 6496 1
= 10305 283
imp 10306 89
all 10307
imp 10308 89
= 10305 5
imp 10310 89
all 10311
imp 10312 89
imp 3435 10313
imp 10309 10314
+ 5659 1
= 10316 17
imp 10317 89
all 10318
imp 10319 89
= 10316 5
imp 10321 89
all 10322
imp 10323 89
imp 108 10324
imp 10320 10325
all 10326
spec 125 8094 1005
spec 10327 6 10328
spec 10315 8126 10329
= 8094 6
imp 8098 10313
spec 110 8094 1005
spec 10332 6 10333
subst 9932 6 5646 8115 9934
subst 8098 5646 6 10335 8095
mp 10331 10334 10336
mp 10304 10330 10337
= 7 8094
imp 10339 89
all 10340
imp 10341 89
= 665 168
imp 10343 89
all 10344
imp 10345 89
imp 186 3435
imp 10346 10347
spec 3448 193 3449
spec 10348 8126 10349
mp 173 10350 1005
= 193 8126
imp 8125 186
spec 110 193 1005
spec 10353 8126 10354
subst 8129 8126 216 8128 8143
subst 8125 216 8126 10356 8145
mp 10352 10355 10357
mp 10342 10351 10358
mp 10300 10338 10359
mp 10287 10296 10360
intro 10361
gen 10362
gen 10363
mp 253 10282 10364
intro 10365
= 5992 348
imp 10367 89
all 10368
imp 10369 89
* 112 64
= 10371 69
spec 10368 64 1005
* 127 6144
= 10374 1
* 238 5
* 2178 17
= 10377 2381
refl 10376
law 10379
subst 10378 238 17 1005 10380
= 1 10377
spec 6853 1 6854
spec 6379 5 10383
subst 10382 10376 10371 10384 10380
subst 10375 10376 69 10381 10385
mp 10372 10373 10386
intro 10387
mp 10370 1005 10388
intro 10389
gen 10390
mp 241 1005 10391
intro 10392
dne 10393
intro 10394
gen 10395
gen 10396
gen 10397
mp 250 10366 10398
intro 10399
+ 7654 1
= 10401 69
imp 10402 89
all 10403
imp 10404 89
= 216 7654
imp 10406 89
all 10407
imp 10408 89
= 10401 5
imp 10410 89
all 10411
imp 10412 89
imp 10413 229
imp 10409 10414
spec 10038 7654 10039
spec 10415 59 10416
= 51 7654
= 51 1
imp 10419 229
spec 110 51 1005
spec 10420 7654 10421
= 1 7654
refl 7654
law 10424
subst 10423 7654 51 7669 10425
mp 10418 10422 10426
mp 10409 10417 10427
= 10401 148
imp 10429 89
all 10430
imp 10431 89
imp 229 10432
imp 493 10433
= 5025 2178
imp 10435 89
all 10436
imp 10437 89
imp 108 10438
imp 359 10439
all 10440
spec 5040 5 5041
spec 10441 51 10442
spec 10434 1 10443
mp 225 10444 1005
mp 229 10445 1005
mp 10405 10428 10446
intro 10447
intro 10448
gen 10449
gen 10450
mp 237 10400 10451
intro 10452
imp 97 220
spec 175 0 1005
spec 10454 1 10455
mp 97 10456 7132
gen 10457
mp 221 10453 10458
intro 10459
spec 3448 1 3449
spec 7126 5 10461
spec 3788 1 3789
mp 108 10463 1005
mp 187 10464 1005
mp 186 10462 10465
mp 204 10466 1005
mp 3426 3427 10467
intro 10468
dne 10469
intro 10470
intro 10471
gen 10472
gen 10473
mp 215 10460 10474
intro 10475
mp 192 9660 1005
= 562 112
imp 10478 89
all 10479
imp 10480 89
spec 10479 1 1005
+ 561 5
= 10483 1
= 1 133
refl 135
law 10486
subst 10485 135 17 1005 10487
subst 1113 17 135 10488 1223
= 10483 128
+ 51 3186
+ 112 193
+ 127 6
= 1 10493
= 10493 1
+ 112 216
+ 127 5646
= 10497 1
+ 51 113
+ 51 2975
= 10500 216
spec 5884 1 5885
refl 10499
law 10503
subst 10501 113 3186 10502 10504
+ 127 216
+ 51 128
= 10506 10507
spec 5896 51 5897
spec 10508 1 10509
subst 10498 10499 10491 10505 10510
= 10493 128
refl 10492
law 10513
subst 10512 193 216 8145 10514
subst 10495 10496 10491 10511 10515
subst 10494 10492 10491 10516 10514
+ 6289 1
+ 5628 5
= 10519 1
+ 5628 1
= 10521 10507
spec 7529 112 7530
spec 10522 1 10523
subst 10520 10499 10491 10505 10524
= 10483 13
refl 665
law 10527
subst 10526 283 6289 6514 10528
subst 10484 10518 10491 10525 10529
subst 10484 10491 10492 10517 10530
subst 10490 193 5 8898 10531
subst 10484 135 17 10489 10532
mp 7121 10482 10533
intro 10534
mp 10481 1005 10535
intro 10536
gen 10537
mp 196 10477 10538
intro 10539
dne 10540
mp 7124 1005 10541
intro 10542
= 112 113
= 1 6500
refl 8101
law 10546
subst 10545 8101 17 8515 10547
subst 10544 0 1 9667 10548
subst 1138 25 5 1005 10549
mp 37 1005 10550
intro 10551
dne 10552
mp 7124 1005 10553
intro 10554
mp 192 10543 10555
intro 10556
dne 10557
mp 7124 1005 10558
intro 10559
gen 10560
mp 107 1005 10561
intro 10562
dne 10563
intro 10564
intro 10565
gen 10566
gen 10567
mp 211 10476 10568
intro 10569
imp 186 89
= 8 168
imp 10572 89
all 10573
imp 10574 89
imp 10571 10575
all 10576
imp 206 10577
all 10578
imp 97 89
imp 10580 10004
all 10581
ind 206
mp 97 1005 7132
intro 10584
dne 10585
intro 10586
gen 10587
mp 10582 10583 10588
= 25 283
imp 10590 89
all 10591
imp 10592 89
spec 175 1 1005
spec 174 17 10594
imp 10065 363
spec 10596 1 1005
= 562 6
imp 10598 89
all 10599
imp 10600 89
imp 635 10601
spec 175 17 1005
spec 10602 1 10603
mp 121 10604 1005
subst 3445 193 5 8898 10605
mp 7124 1005 10606
intro 10607
mp 272 10597 10608
mp 264 10595 10609
subst 10061 193 5 8898 10610
mp 10593 1005 10611
intro 10612
gen 10613
mp 196 10477 10614
intro 10615
dne 10616
mp 10575 1005 10617
intro 10618
spec 97 6 1005
subst 9987 0 1 9667 10620
mp 10575 1005 10621
intro 10622
mp 192 10619 10623
intro 10624
dne 10625
intro 10626
gen 10627
intro 10628
gen 10629
mp 10579 10589 10630
mp 207 10570 10631
intro 10632
= 193 0
imp 10634 89
= 6 193
imp 10636 89
all 10637
imp 10638 89
imp 10635 10639
imp 198 10640
all 10641
= 0 0
imp 10643 89
= 0 193
imp 10645 89
all 10646
imp 10647 89
imp 10644 10648
ind 198
refl 0
law 10651
mp 10643 1005 10652
intro 10653
dne 10654
intro 10655
mp 10649 10650 10656
= 193 193
spec 10637 1 1005
refl 193
law 10660
mp 10658 10659 10661
intro 10662
intro 10663
intro 10664
gen 10665
mp 10642 10657 10666
mp 199 10633 10667
intro 10668
mp 186 10462 1005
spec 110 1 1005
spec 109 5 10671
subst 3816 5 1 1005 3818
mp 1552 10672 10673
mp 204 10670 10674
mp 3426 3427 10675
intro 10676
intro 10677
gen 10678
gen 10679
mp 190 10669 10680
intro 10681
nz 1
law 10683
+ 5 193
= 10685 8099
+ 1 6
= 10687 8131
= 6 0
imp 10688 10689
+ 1 168
= 10691 13
= 168 5
imp 10692 10693
all 10694
spec 46 193 1005
spec 10695 0 10696
spec 10690 5 10697
+ 17 6
= 10699 1
= 1 8101
refl 8099
law 10702
subst 10701 8099 5 8105 10703
subst 8077 5 8099 10704 1005
+ 17 5646
= 10706 1
+ 17 216
= 10708 8087
spec 5737 51 5738
spec 10709 1 10710
subst 10707 6980 8074 8085 10711
= 10699 25
refl 10685
law 10714
subst 10713 193 216 8145 10715
subst 10700 6979 8074 10712 10716
subst 10700 8074 7 8120 10717
subst 10700 7 8099 10705 10718
mp 10686 10698 10719
mp 10634 10684 10720
mp 89 1005 10721
intro 10722
gen 10723
mp 179 1005 10724
intro 10725
dne 10726
intro 10727
gen 10728
mp 182 10682 10729
intro 10730
spec 10344 1 1005
+ 283 5
= 10733 193
= 1 135
refl 25
law 10736
subst 10735 25 5 1005 10737
subst 3816 5 25 10738 3818
= 10733 1
+ 51 42
s 25
s 135
= 1 10743
= 10743 1
+ 42 51
+ 5 112
+ 10747 51
= 10748 1
+ 1 8078
spec 6981 17 6983
+ 1 8096
+ 5 6496
= 10753 8
refl 10752
law 10755
subst 10754 8096 8078 8510 10756
+ 10747 1
= 10758 5735
spec 22 17 5428
spec 10759 51 10760
subst 10749 10752 10750 10757 10761
subst 10749 10750 10741 10751 10762
s 42
= 1 10748
+ 42 0
s 10766
+ 10747 0
s 10768
= 10769 193
add0 42
law 10771
refl 10767
law 10773
subst 10770 10766 42 10772 10774
addS 42 0
law 10776
subst 10749 10767 10764 10775 10777
refl 10746
law 10779
subst 10765 10746 10764 10778 10780
= 10743 193
spec 3187 1 3188
refl 10742
law 10784
subst 10782 25 42 10783 10785
subst 10745 10764 10746 10781 10786
subst 10745 10746 10741 10763 10787
subst 10744 10742 10741 10788 10785
+ 6289 5
= 10790 1
+ 51 135
= 10792 216
refl 8087
law 10794
subst 10793 25 42 10783 10795
= 10518 10499
spec 7529 17 7530
spec 10797 1 10798
subst 10791 8087 10741 10796 10799
= 10733 13
refl 169
law 10802
subst 10801 168 8078 8525 10803
subst 10740 8086 10741 10800 10804
subst 10740 10741 10742 10789 10805
subst 10734 25 5 10739 10806
mp 170 10732 10807
intro 10808
mp 10346 1005 10809
intro 10810
gen 10811
mp 107 1005 10812
intro 10813
dne 10814
intro 10815
gen 10816
gen 10817
mp 176 10731 10818
intro 10819
spec 130 1 1005
+ 113 5
= 10822 18
= 6212 113
= 2975 112
imp 10824 10825
= 2808 8
= 2807 5
imp 10827 10828
all 10829
spec 40 113 1005
spec 10830 17 10831
spec 10826 5 10832
+ 2975 17
= 10834 1
+ 1 10747
+ 133 5
= 1 10837
= 10837 1
+ 17 127
+ 10840 5
= 10841 1
+ 5 3186
spec 32 112 5753
+ 17 2975
= 10845 25
refl 5735
law 10847
subst 10846 113 3186 10502 10848
+ 10840 1
+ 17 128
= 10850 10851
spec 5385 112 5386
spec 10852 1 10853
subst 10842 5735 10843 10849 10854
subst 10842 10843 10836 10844 10855
= 10837 13
spec 5884 5 5885
refl 159
law 10859
subst 10857 135 10747 10858 10860
subst 10839 10758 10836 10856 10861
subst 10838 159 10836 10862 10860
+ 3186 5
+ 5 127
+ 10865 17
= 10866 1
+ 1 135
+ 5 133
= 10869 8
refl 10868
law 10871
subst 10870 135 10747 10858 10872
+ 10865 1
= 10874 5905
spec 22 112 5428
spec 10875 5 10876
subst 10867 10868 10836 10873 10877
= 10834 42
refl 10822
law 10880
subst 10879 113 3186 10502 10881
subst 10835 10864 10836 10878 10882
subst 10835 10836 159 10863 10883
subst 10835 159 18 1005 10884
mp 10823 10833 10885
mp 114 10821 10886
intro 10887
mp 132 1005 10888
intro 10889
gen 10890
mp 162 1005 10891
intro 10892
dne 10893
intro 10894
gen 10895
gen 10896
gen 10897
mp 167 10820 10898
intro 10899
* 364 112
+ 10901 1
= 10902 146
imp 10903 89
all 10904
imp 10905 89
* 512 127
+ 10907 1
= 10908 10901
imp 10909 89
all 10910
imp 10911 89
+ 6120 5992
+ 10901 10913
= 10914 146
spec 10910 10913 1005
+ 6145 64
+ 10907 10917
= 10918 6637
= 1 5268
refl 475
law 10921
subst 10920 475 127 1005 10922
subst 1970 127 475 10923 2294
* 5268 5
+ 6145 10925
+ 10907 10926
* 5268 1
= 10927 10928
= 1 2975
refl 113
law 10931
subst 10930 113 17 1005 10932
subst 1113 17 113 10933 1223
= 10927 1
+ 6120 6260
+ 5309 10936
+ 64 10937
* 475 113
* 5268 2975
= 1 10940
= 10940 1
+ 5 364
* 10943 3186
+ 17 512
* 10945 10865
= 10946 1
+ 64 6120
+ 5309 6260
+ 10948 10949
+ 6144 6145
* 127 512
+ 5328 10952
+ 10951 10953
= 10954 1
+ 6120 10949
+ 64 10956
+ 6145 10953
+ 6144 10958
= 10959 6163
+ 6145 5355
+ 5328 7514
= 10961 10962
spec 8569 5309 8570
spec 10963 6260 10964
refl 10957
law 10966
subst 10960 10956 10937 10965 10967
+ 10951 1
+ 6144 7514
= 10969 10970
spec 6280 6120 6281
spec 10971 10949 10972
subst 10955 10957 10938 10968 10973
* 5 3186
* 364 3186
+ 10975 10976
* 17 10865
* 512 10865
+ 10978 10979
= 10980 1
+ 10948 10976
+ 10951 10979
= 10983 10969
= 10979 1
+ 5643 10901
+ 5965 10907
= 10987 1
+ 5309 10901
+ 5328 10907
= 10990 5355
spec 5972 112 5973
refl 10989
law 10993
subst 10991 10901 6260 10992 10994
+ 1 10907
= 10987 10996
refl 10986
law 10998
subst 10997 5643 5309 5974 10999
subst 10988 10989 10949 10995 11000
* 512 8
+ 5965 5971
= 11002 11003
* 519 8
* 519 5
+ 11006 8713
= 11005 11007
all 11008
spec 74 364 1005
spec 11009 1 11010
spec 11004 112 11011
subst 10985 10986 10949 11001 11012
refl 10982
law 11014
subst 10984 10976 10949 11013 11015
+ 1 10979
= 10980 11017
= 10978 1
+ 59 6120
+ 69 6145
= 11021 8389
refl 11020
law 11023
subst 11022 59 64 7574 11024
spec 5496 1 5497
spec 72 112 11026
subst 11019 11020 10948 11025 11027
refl 10977
law 11029
subst 11018 10975 10948 11028 11030
subst 10981 10982 10950 11016 11031
* 10945 1
+ 70 5971
= 11033 11034
* 135 1
+ 238 59
= 11036 11037
all 11038
spec 80 5 1005
spec 11039 364 11040
spec 11035 3186 11041
subst 10947 10977 10950 11032 11042
subst 10947 10950 10938 10974 11043
* 10943 113
* 10945 2975
= 11046 11033
refl 11045
law 11048
subst 11047 113 3186 10502 11049
* 1 2975
= 10940 11051
spec 5590 5 5591
refl 10939
law 11054
subst 11052 475 10943 11053 11055
subst 10942 11045 10944 11050 11056
subst 10942 10944 10938 11044 11057
subst 10941 10939 10938 11058 11055
+ 5309 6120
+ 64 11060
+ 6260 11061
+ 5328 6145
+ 6144 11063
+ 10952 11064
= 11065 1
+ 6260 11060
+ 64 11067
+ 10952 11063
+ 6144 11069
= 11070 6163
= 11069 1
+ 6260 6120
+ 5309 11073
+ 10952 6145
+ 5328 11075
= 11076 5355
+ 10952 1
+ 1 10952
= 11078 11079
spec 15 6260 1005
spec 11080 6120 11081
refl 11074
law 11083
subst 11077 11073 10936 11082 11084
+ 10952 5355
+ 5328 11078
= 11086 11087
* 364 519
+ 11089 8
+ 11089 1
+ 5 11091
= 11090 11092
all 11093
spec 34 6260 1005
spec 11094 5309 11095
spec 11088 6120 11096
subst 11072 11074 10937 11085 11097
refl 11068
law 11099
subst 11071 11067 10937 11098 11100
+ 10952 6163
+ 6144 11078
= 11102 11103
spec 11094 64 11095
spec 11104 11060 11105
subst 11066 11068 10938 11101 11106
* 475 1
+ 6120 11108
+ 6260 11109
+ 10952 10926
= 11111 11078
= 10926 1
+ 64 5309
+ 6120 11114
+ 6144 5328
+ 6145 11116
= 11117 1
+ 6120 5309
+ 64 11119
+ 6145 5328
+ 6144 11121
= 11122 6163
spec 8390 5309 8391
refl 11120
law 11125
subst 11123 11119 11060 11124 11126
+ 6145 6163
= 11128 10970
spec 8569 64 8570
spec 11129 5309 11130
subst 11118 11120 11061 11127 11131
= 10926 7514
= 10925 1
* 10943 1
* 10945 5
= 11136 1
+ 59 5643
+ 69 5965
= 11139 1
+ 64 5643
+ 6144 5965
= 11142 6163
refl 11141
law 11144
subst 11143 5643 5309 5974 11145
= 11139 5978
refl 11138
law 11148
subst 11147 59 64 7574 11149
subst 11140 11141 11114 11146 11150
spec 11035 1 11041
subst 11137 11138 11114 11151 11152
= 10925 64
refl 11108
law 11155
subst 11154 475 10943 11053 11156
subst 11134 11135 11114 11153 11157
refl 11109
law 11159
subst 11133 11108 11114 11158 11160
subst 11113 11115 11061 11132 11161
refl 11110
law 11163
subst 11112 11109 11061 11162 11164
+ 1 10926
= 10927 11166
+ 10901 11109
refl 11168
law 11169
subst 11167 10901 6260 10992 11170
subst 10935 11110 11062 11165 11171
subst 10935 11062 10938 11107 11172
subst 10935 10938 10939 11059 11173
subst 10929 113 17 10934 11174
subst 10919 475 127 10924 11175
mp 10915 10916 11176
intro 11177
mp 10912 1005 11178
intro 11179
gen 11180
mp 116 1005 11181
intro 11182
dne 11183
mp 10906 1005 11184
intro 11185
gen 11186
mp 131 1005 11187
intro 11188
dne 11189
intro 11190
intro 11191
gen 11192
gen 11193
gen 11194
gen 11195
mp 158 10900 11196
intro 11197
+ 364 112
+ 11199 1
= 11200 133
imp 11201 89
all 11202
imp 11203 89
+ 512 127
+ 11205 1
= 11206 11199
imp 11207 89
all 11208
imp 11209 89
+ 11199 8
= 11211 133
spec 11208 8 1005
+ 11205 18
= 11214 3186
+ 5268 1
= 11214 11216
= 11214 1
+ 112 364
+ 5 11219
+ 1 11220
+ 475 113
+ 5268 2975
= 1 11223
= 11223 1
+ 10943 3186
+ 10945 10865
= 11227 1
+ 1 11219
+ 5 11229
spec 32 11219 5753
+ 364 3186
+ 5 11232
+ 512 10865
+ 17 11234
= 11235 25
= 11234 1
+ 1 11199
+ 5 11205
= 11239 8
spec 5590 112 5591
refl 11238
law 11242
subst 11240 11199 11219 11241 11243
+ 512 8
+ 5 2888
= 11245 11246
+ 519 8
+ 5 2458
= 11248 11249
all 11250
spec 34 364 1005
spec 11251 1 11252
spec 11247 112 11253
subst 11237 11238 11229 11244 11254
refl 11233
law 11256
subst 11236 11232 11229 11255 11257
+ 10945 1
+ 17 2888
= 11259 11260
spec 5385 364 5386
spec 11261 3186 11262
subst 11228 11233 11230 11258 11263
subst 11228 11230 11221 11231 11264
+ 10943 113
+ 10945 2975
= 11267 11259
refl 11266
law 11269
subst 11268 113 3186 10502 11270
+ 1 2975
= 11223 11272
refl 11222
law 11274
subst 11273 475 10943 11053 11275
subst 11225 11266 11226 11271 11276
subst 11225 11226 11221 11265 11277
subst 11224 11222 11221 11278 11275
+ 11219 13
+ 127 512
+ 11281 5437
= 11282 1
+ 1 10943
+ 112 11284
+ 5 10945
+ 127 11286
= 11287 1
+ 112 10943
+ 1 11289
+ 127 10945
+ 5 11291
= 11292 8
+ 127 25
= 11294 10851
spec 5896 5 5897
spec 11295 364 11296
refl 11290
law 11298
subst 11293 11289 11220 11297 11299
spec 5906 10943 5907
subst 11288 11290 11221 11300 11301
+ 364 13
+ 112 11303
+ 512 5437
+ 127 11305
= 11306 128
= 11305 1
+ 1 475
+ 5 5268
= 11310 8
refl 11309
law 11312
subst 11311 475 10943 11053 11313
spec 11247 5 11253
subst 11308 11309 11284 11314 11315
refl 11304
law 11317
subst 11307 11303 11284 11316 11318
+ 11281 1
+ 127 2888
= 11320 11321
+ 475 1
= 11323 5893
all 11324
spec 23 112 1005
spec 11325 364 11326
spec 11322 13 11327
subst 11283 11304 11285 11319 11328
subst 11283 11285 11221 11302 11329
+ 11219 8
+ 11281 18
= 11332 11320
refl 11331
law 11334
subst 11333 8 13 5695 11335
+ 1 18
= 11214 11337
refl 11211
law 11339
subst 11338 11199 11219 11241 11340
subst 11218 11331 11280 11336 11341
subst 11218 11280 11221 11330 11342
subst 11218 11221 11222 11279 11343
subst 11217 113 17 10934 11344
subst 11215 475 127 10924 11345
mp 11212 11213 11346
intro 11347
mp 11210 1005 11348
intro 11349
gen 11350
mp 116 1005 11351
intro 11352
dne 11353
mp 11204 1005 11354
intro 11355
gen 11356
mp 131 1005 11357
intro 11358
dne 11359
intro 11360
intro 11361
gen 11362
gen 11363
gen 11364
gen 11365
mp 145 11198 11366
intro 11367
= 5904 17
spec 10258 8 1005
+ 364 18
= 11371 1
= 11371 13
= 1 2807
subst 11374 2975 112 1005 2982
refl 112
law 11376
subst 7318 112 2975 11375 11377
+ 1 10865
+ 2807 5
= 1 11380
= 11380 1
+ 3183 5
= 11383 1
+ 5 4244
spec 32 127 5753
+ 17 475
= 11387 25
spec 5660 1 5661
refl 5905
law 11390
subst 11388 128 4244 11389 11391
+ 3183 1
+ 17 2876
= 11393 11394
spec 5385 127 5386
spec 11395 1 11396
subst 11384 5905 11385 11392 11397
subst 11384 11385 11379 11386 11398
= 11380 13
spec 5660 5 5661
refl 6212
law 11402
subst 11400 2975 10865 11401 11403
subst 11382 10874 11379 11399 11404
subst 11381 6212 11379 11405 11403
+ 127 13
+ 364 5437
= 11408 1
+ 5 2807
= 11410 8
refl 11272
law 11412
subst 11411 2975 10865 11401 11413
all 11247
spec 34 127 1005
spec 11415 1 11416
spec 5895 5 11417
subst 11409 11272 11379 11414 11418
= 11371 2876
refl 5904
law 11421
subst 11420 8 13 5695 11422
subst 11372 11407 11379 11419 11423
subst 11372 11379 6212 11406 11424
subst 11373 2975 112 11378 11425
subst 11372 113 17 10934 11426
mp 11369 11370 11427
intro 11428
mp 10260 1005 11429
intro 11430
gen 11431
mp 116 1005 11432
intro 11433
dne 11434
mp 4951 1005 11435
intro 11436
gen 11437
mp 116 1005 11438
intro 11439
dne 11440
intro 11441
intro 11442
gen 11443
gen 11444
gen 11445
mp 126 11368 11446
intro 11447
= 8099 1
spec 106 0 1005
= 8101 1
subst 11451 5 1 1005 8105
mp 11449 11450 11452
intro 11453
intro 11454
gen 11455
gen 11456
mp 111 11448 11457
intro 11458
= 8126 193
spec 100 51 1005
= 1 6
subst 11462 193 216 8145 10661
subst 8130 216 193 11463 8128
mp 11460 11461 11464
intro 11465
gen 11466
mp 103 11459 11467
intro 11468
spec 95 1 1005
spec 3 1 1005
mp 3 11470 11471
intro 11472
gen 11473
mp 98 11469 11474
intro 11475
= 8131 1
spec 90 0 1005
mp 11477 11478 8135
intro 11479
gen 11480
mp 93 11476 11481
intro 11482
* 69 193
* 5 193
* 17 11485
= 11484 11486
imp 84 11487
all 11488
* 59 0
* 1 0
* 5 11491
= 11490 11492
ind 84
* 69 0
= 11495 1
* 5 0
* 17 0
= 11498 70
= 1 11497
mul0 1
law 11501
refl 11491
law 11503
subst 11500 11491 0 11502 11504
refl 11497
law 11506
subst 11499 0 11491 11505 11507
= 1 11498
mul0 5
law 11510
subst 11509 11497 0 11511 11507
subst 9661 11497 11492 11508 11512
mul0 59
law 11514
subst 11496 0 11492 11513 11515
mp 11493 11494 11516
* 348 6
= 11518 1
+ 82 69
* 348 5
+ 11521 348
= 11522 1
+ 83 69
+ 8820 348
= 11525 1
+ 59 5
* 17 11527
+ 69 17
* 112 11529
= 11530 238
* 17 6
= 1 11532
mulS 5 1
law 11534
refl 11485
law 11536
subst 11533 11485 11527 11535 11537
refl 11528
law 11539
subst 11531 11527 11485 11538 11540
= 1 11530
+ 69 1
* 112 11543
+ 8820 238
= 11544 11545
spec 6347 59 6348
spec 11546 5 11547
subst 11542 11528 11524 11548 11540
subst 11526 11528 11486 11541 11549
= 11522 7879
refl 11520
law 11552
subst 11551 82 83 1005 11553
subst 11523 11524 11486 11550 11554
mulS 69 1
law 11556
subst 11519 11520 11486 11555 11557
intro 11558
gen 11559
mp 11489 11517 11560
gen 11561
gen 11562
mp 87 11483 11563
intro 11564
+ 112 17
* 11566 5
= 11567 1
* 1 18
* 5 11566
= 11570 1
+ 2381 64
+ 6120 6144
= 11573 1
+ 70 64
+ 148 6144
+ 148 1
= 11576 11577
spec 66 1 1005
spec 65 5 11579
refl 11575
law 11581
subst 11578 64 59 11580 11582
+ 1 6144
= 11573 11584
spec 65 17 11579
refl 11572
law 11587
subst 11585 2381 70 11586 11588
subst 11574 11575 77 11583 11589
* 5 113
+ 6120 59
= 11591 11592
spec 73 17 5533
spec 11593 5 11594
subst 11571 11572 77 11590 11595
* 11566 1
* 1 11566
= 11597 11598
spec 66 18 1005
spec 11599 1 11600
subst 11568 11569 77 11596 11601
gen 11602
gen 11603
gen 11604
mp 81 11565 11605
intro 11606
* 17 10685
* 17 193
+ 69 11609
= 11608 11610
imp 72 11611
all 11612
* 5 8131
+ 59 11497
= 11614 11615
ind 72
* 17 8099
= 11618 1
= 69 1
+ 59 0
+ 69 0
= 11622 11543
refl 11621
law 11624
subst 11623 0 11497 11512 11625
= 1 11622
add0 59
law 11628
subst 11627 11621 59 11629 11625
subst 11620 11621 11615 11626 11630
= 11618 70
refl 11614
law 11633
subst 11632 8131 1 8135 11634
subst 11619 59 11615 11631 11635
mp 11616 11617 11636
* 112 10699
= 11638 1
* 17 9
s 18
* 112 11641
= 11642 1
+ 68 17
* 112 18
+ 11645 112
= 11646 1
+ 71 17
+ 348 148
+ 11649 112
= 11650 1
+ 70 17
+ 69 11652
+ 148 112
+ 348 11654
+ 348 1
= 11655 11656
* 112 6
= 1 11658
mulS 17 1
law 11660
refl 11609
law 11662
subst 11659 11609 11652 11661 11663
refl 11653
law 11665
subst 11657 11652 11609 11664 11666
+ 11649 1
+ 348 11577
= 11668 11669
+ 6115 5
+ 11671 1
+ 6115 8
= 11672 11673
all 11674
spec 23 69 1005
spec 11675 70 11676
spec 11670 17 11677
subst 11651 11653 11610 11667 11678
= 11646 3186
refl 11644
law 11681
subst 11680 68 71 1005 11682
subst 11647 11648 11610 11679 11683
mulS 17 8
law 11685
subst 11643 11644 11610 11684 11686
= 11638 238
addS 5 1
law 11689
refl 11608
law 11691
subst 11688 10685 9 11690 11692
subst 11639 11640 11610 11687 11693
intro 11694
gen 11695
mp 11613 11637 11696
gen 11697
gen 11698
mp 75 11607 11699
intro 11700
= 11485 9687
imp 65 11702
all 11703
= 11491 48
ind 65
= 11497 1
* 0 5
= 1 11708
spec 49 1 1005
refl 48
law 11711
subst 11709 48 0 11710 11712
subst 11707 0 48 11713 11502
mp 11705 11706 11714
= 11532 1
= 11529 1
+ 64 5
* 6 17
= 1 11719
spec 62 1 1005
spec 61 5 11721
refl 9687
law 11723
subst 11720 9687 11718 11722 11724
= 11529 42
refl 11527
law 11727
subst 11726 59 64 1005 11728
subst 11717 11718 9687 11725 11729
subst 11716 11527 9687 11730 11535
intro 11731
gen 11732
mp 11704 11715 11733
gen 11734
mp 67 11701 11735
intro 11736
* 6 193
+ 11485 193
= 11738 11739
imp 61 11740
all 11741
+ 11491 0
= 9810 11743
ind 61
= 9814 1
+ 11497 0
= 1 11747
add0 11491
law 11749
refl 11743
law 11751
subst 11748 11743 11491 11750 11752
subst 9661 11491 11743 11753 11505
subst 11746 0 11743 11754 9818
mp 11744 11745 11755
* 168 6
= 11757 1
+ 8354 168
= 11759 1
+ 60 6
+ 69 5
+ 11762 168
= 11763 1
+ 60 5
s 11765
+ 11762 17
s 11767
= 11768 1
+ 11527 1
s 11770
+ 11529 5
s 11772
= 11773 1
+ 11527 193
+ 11529 6
= 11776 10687
refl 11775
law 11778
subst 11777 11527 11485 11538 11779
= 1 11776
addS 11527 1
law 11782
subst 11781 11775 11771 11783 11779
subst 11774 11775 11739 11780 11784
= 11768 193
+ 11762 1
+ 11543 5
= 11787 11788
+ 445 1
+ 11656 5
= 11790 11791
all 11792
spec 29 59 1005
spec 11793 1 11794
spec 11789 5 11795
refl 11766
law 11797
subst 11786 11765 11770 11796 11798
subst 11769 11771 11739 11785 11799
addS 60 5
law 11801
subst 11764 11766 11739 11800 11802
= 11759 10691
subst 11804 58 60 1005 9941
subst 11760 11761 11739 11803 11805
mulS 6 1
law 11807
subst 11758 9939 11739 11806 11808
intro 11809
gen 11810
mp 11742 11756 11811
gen 11812
mp 63 11737 11813
intro 11814
* 51 193
= 11816 193
imp 56 11817
all 11818
* 51 0
= 11820 0
ind 56
mul0 51
law 11823
mp 11821 11822 11824
* 51 6
= 11826 1
+ 55 51
+ 5954 51
= 11829 1
+ 55 0
s 11831
+ 5954 0
s 11833
= 11834 1
s 55
s 5954
= 11837 193
refl 11836
law 11839
subst 11838 55 1 1005 11840
= 11834 193
add0 55
law 11843
refl 11832
law 11845
subst 11842 11831 55 11844 11846
subst 11835 11836 193 11841 11847
addS 55 0
law 11849
subst 11830 11832 193 11848 11850
mulS 51 1
law 11852
subst 11827 11828 193 11851 11853
intro 11854
gen 11855
mp 11819 11825 11856
mp 57 11815 11857
intro 11858
= 5479 1
+ 11491 1
+ 11497 5
= 11862 1
= 11862 13
refl 11861
law 11865
subst 11864 11491 0 11502 11866
subst 11863 2 1 11471 11867
mulS 1 0
law 11869
subst 11860 11861 1 11868 11870
gen 11871
mp 54 11859 11872
intro 11873
* 0 193
= 11875 0
imp 49 11876
all 11877
* 0 0
= 11879 0
ind 49
mul0 0
law 11882
mp 11880 11881 11883
* 0 6
= 11885 1
+ 48 0
+ 11708 0
= 11888 1
add0 48
law 11890
subst 11889 48 0 1005 11891
mulS 0 1
law 11893
subst 11886 11887 0 11892 11894
intro 11895
gen 11896
mp 11878 11884 11897
mp 50 11874 11898
intro 11899
= 113 25
imp 11901 1859
= 128 8
= 127 5
imp 11903 11904
all 11905
spec 40 17 1005
spec 11906 5 11907
spec 11902 1 11908
= 135 1
= 10747 1
spec 14 5 8127
subst 11911 13 8 11912 1005
subst 11910 42 8 11913 10783
mp 36 11909 11914
intro 11915
gen 11916
gen 11917
gen 11918
mp 47 11900 11919
intro 11920
+ 17 193
= 11922 10685
imp 11923 37
imp 38 11924
all 11925
= 8099 8131
imp 11927 104
ind 38
subst 11451 8131 1 8135 1005
subst 1436 8099 1 11930 10704
intro 11931
mp 11928 11929 11932
= 10742 9
inj 25 8
law 11935
+ 112 6
= 11937 1
subst 11938 10685 9 11690 1005
= 1 11937
addS 17 1
law 11941
refl 11922
law 11943
subst 11940 11922 10742 11942 11944
subst 10745 11922 9 11939 11945
mp 11934 11936 11946
mp 36 1005 11947
intro 11948
intro 11949
gen 11950
mp 11926 11933 11951
gen 11952
gen 11953
mp 41 11921 11954
intro 11955
+ 112 18
= 11957 1
+ 11566 5
= 11959 1
+ 5437 1
+ 17 112
+ 11962 1
= 11963 6190
spec 5385 17 5386
spec 11964 1 11965
= 11959 13
spec 3187 5 3188
refl 19
law 11969
subst 11967 18 5437 11968 11970
subst 11960 11961 31 11966 11971
= 1 11959
+ 11566 1
= 11974 6189
spec 6214 5 6215
spec 11975 1 11976
subst 11973 19 20 11977 11970
subst 11958 19 31 11972 11978
gen 11979
gen 11980
gen 11981
mp 35 11956 11982
intro 11983
+ 17 13
+ 135 17
= 1 11986
spec 6214 1 6215
spec 5384 5 11988
refl 26
law 11990
subst 11987 26 11985 11989 11991
= 11957 113
refl 20
law 11994
subst 11993 8 13 5695 11995
subst 11958 11985 26 11992 11996
subst 11960 20 26 11997 11977
gen 11998
gen 11999
gen 12000
mp 30 11984 12001
intro 12002
+ 18 193
+ 17 10685
= 12004 12005
imp 21 12006
all 12007
+ 8 0
+ 5 8131
= 12009 12010
ind 21
+ 18 0
= 12013 1
= 18 25
= 1 8099
refl 8131
law 12017
subst 12016 8131 1 8135 12018
refl 8
law 12020
subst 12015 1 8131 12019 12021
add0 8
law 12023
subst 12014 8 12010 12022 12024
mp 12011 12012 12025
+ 11566 6
= 12027 1
s 19
s 11959
= 12030 1
s 20
s 11957
= 12033 1
+ 17 9
+ 112 11641
= 12036 113
= 1 10699
subst 12038 10685 9 11690 10715
refl 12035
law 12040
subst 12037 9 10685 12039 12041
= 1 12036
addS 17 8
law 12044
subst 12043 12035 12032 12045 12041
subst 12034 12035 12005 12042 12046
= 12030 193
refl 12029
law 12049
subst 12048 19 20 1005 12050
subst 12031 12032 12005 12047 12051
addS 18 1
law 12053
subst 12028 12029 12005 12052 12054
intro 12055
gen 12056
mp 12008 12026 12057
gen 12058
gen 12059
mp 24 12003 12060
intro 12061
= 10685 8069
imp 14 12063
all 12064
= 8131 2
ind 14
+ 0 5
= 1 12068
refl 2
law 12070
subst 12069 2 1 11471 12071
subst 11449 1 2 12072 8135
mp 12066 12067 12073
= 11641 1
s 13
= 1 8072
spec 11 1 1005
spec 10 5 12078
subst 12077 8069 12076 12079 8147
= 11641 193
refl 9
law 12082
subst 12081 8 13 1005 12083
subst 12075 12076 8069 12080 12084
subst 10700 9 8069 12085 11690
intro 12086
gen 12087
mp 12065 12074 12088
gen 12089
mp 16 12062 12090
intro 12091
+ 6 193
s 10685
= 12093 12094
imp 10 12095
all 12096
+ 193 0
= 12098 8132
ind 10
+ 6 0
= 12101 1
subst 10636 1 8131 12019 10661
add0 193
law 12104
subst 12102 193 8132 12103 12105
mp 12099 12100 12106
+ 168 6
= 12108 1
s 7
s 8075
= 12111 1
s 9
s 11641
= 12114 193
refl 12113
law 12116
subst 12115 9 10685 12039 12117
= 12111 193
refl 12110
law 12120
subst 12119 7 9 1005 12121
subst 12112 12113 12094 12118 12122
addS 6 1
law 12124
subst 12109 12110 12094 12123 12125
intro 12126
gen 12127
mp 12097 12107 12128
gen 12129
mp 12 12092 12130
intro 12131
+ 0 193
= 12133 193
imp 3 12134
all 12135
+ 0 0
= 12137 0
ind 3
add0 0
law 12140
mp 12138 12139 12141
+ 0 6
= 12143 1
s 2
s 12068
= 12146 193
refl 12145
law 12148
subst 12147 2 1 1005 12149
addS 0 1
law 12151
subst 12144 12145 193 12150 12152
intro 12153
gen 12154
mp 12136 12142 12155
mp 4 12132 12156"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (n12 = n13))))))) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n12 * n13))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n12 * n13))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (n9 = n10))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8))))))) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n6) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n6) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (n12 = n13))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n12 * n13))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n12 * n13))))))))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (n9 = n10))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → (n7 = n8))))))) → (((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + n5)))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n6) * n3))) + n5))))))) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n6) * n3))) + n5)))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n6) * n1))) + n5))))))))))))))))) :=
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
