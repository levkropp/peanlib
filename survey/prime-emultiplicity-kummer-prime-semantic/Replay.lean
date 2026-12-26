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
* 23 5
s 108
+ 109 3
= 110 55
imp 111 9
all 112
imp 113 9
+ 60 108
= 39 115
imp 116 9
all 117
imp 118 9
imp 119 9
imp 114 120
imp 121 9
imp 48 122
imp 29 123
all 124
all 125
imp 126 91
imp 127 9
imp 128 9
imp 22 129
imp 130 9
imp 131 9
all 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
all 140
* 23 49
s 142
= 31 143
imp 144 9
all 145
imp 146 9
v n8
* 3 143
+ 149 5
= 148 150
imp 151 9
all 152
imp 153 9
imp 154 9
imp 147 155
imp 156 9
imp 157 48
imp 29 158
all 159
all 160
imp 161 9
imp 90 162
imp 163 9
imp 164 9
all 165
imp 166 9
imp 167 9
all 168
imp 169 9
all 170
all 171
all 172
all 173
v n15
= 4 175
imp 176 9
all 177
imp 178 9
* 5 3
v n16
= 180 181
imp 182 9
all 183
imp 184 9
= 3 1
imp 186 9
= 3 175
imp 187 188
imp 185 189
all 190
imp 191 9
imp 179 192
imp 193 9
v n14
v n13
+ 195 196
s 197
+ 198 3
= 199 196
imp 200 9
all 201
imp 202 9
v n9
= 204 0
imp 203 205
+ 196 3
= 207 197
imp 208 9
all 209
imp 210 9
+ 181 32
v n17
+ 213 181
= 212 214
v n22
v n21
+ 216 217
= 24 218
imp 219 9
all 220
imp 221 9
imp 222 123
all 223
all 224
v n5
s 226
+ 227 3
v n20
v n19
+ 229 230
s 231
* 232 5
s 233
= 228 234
imp 235 9
all 236
imp 237 9
* 3 234
+ 239 226
= 13 240
imp 241 9
all 242
imp 243 9
imp 244 9
imp 238 245
imp 246 9
imp 247 9
imp 225 248
imp 249 9
imp 250 9
imp 22 251
imp 252 9
imp 253 9
all 254
imp 255 9
imp 256 9
all 257
imp 258 9
= 24 217
imp 260 9
all 261
imp 262 9
imp 263 123
all 264
all 265
+ 75 3
s 230
* 268 5
s 269
= 267 270
imp 271 9
all 272
imp 273 9
* 3 270
+ 275 39
= 13 276
imp 277 9
all 278
imp 279 9
imp 280 9
imp 274 281
imp 282 9
imp 283 9
imp 266 284
imp 285 9
imp 286 9
imp 22 287
imp 288 9
imp 289 9
all 290
imp 291 9
imp 292 9
all 293
imp 294 9
= 24 148
imp 296 9
all 297
imp 298 9
imp 299 123
all 300
all 301
s 25
* 303 5
s 304
= 74 305
imp 306 9
all 307
imp 308 9
* 3 305
+ 310 32
= 13 311
imp 312 9
all 313
imp 314 9
imp 315 9
imp 309 316
imp 317 9
imp 318 9
imp 302 319
imp 320 9
imp 321 9
imp 22 322
imp 323 9
imp 324 9
all 325
imp 326 9
imp 327 9
all 328
imp 329 9
* 180 196
= 331 13
imp 332 9
imp 330 333
imp 334 9
imp 335 9
imp 295 336
imp 337 9
imp 338 9
imp 259 339
imp 340 9
imp 341 9
imp 215 342
imp 343 9
imp 344 9
all 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 353 9
all 354
imp 355 9
imp 211 356
imp 357 9
imp 206 358
imp 359 9
+ 181 3
= 361 1
imp 362 9
all 363
imp 364 9
imp 365 205
v n10
= 367 0
imp 368 205
= 24 175
imp 370 9
all 371
imp 372 9
* 5 217
s 374
+ 375 3
= 376 55
imp 377 9
all 378
imp 379 9
+ 60 374
= 39 381
imp 382 9
all 383
imp 384 9
imp 385 9
imp 380 386
imp 387 9
imp 48 388
imp 373 389
all 390
all 391
s 196
* 393 5
s 394
= 74 395
imp 396 9
all 397
imp 398 9
* 3 395
+ 400 32
= 13 401
imp 402 9
all 403
imp 404 9
imp 405 9
imp 399 406
imp 407 9
imp 408 9
imp 392 409
imp 410 9
imp 411 9
imp 22 412
imp 413 9
imp 414 9
all 415
imp 416 9
imp 417 9
all 418
imp 419 9
* 3 5
v n11
= 421 422
imp 423 9
imp 420 424
imp 425 9
imp 426 9
all 427
imp 428 9
= 4 181
imp 430 9
all 431
imp 432 9
imp 368 9
* 181 3
= 435 5
imp 436 9
all 437
imp 438 9
imp 439 9
imp 434 440
imp 433 441
imp 442 9
imp 429 443
imp 444 9
imp 445 9
imp 369 446
imp 447 9
imp 448 9
imp 366 449
imp 450 9
imp 451 9
all 452
imp 453 9
imp 194 454
imp 194 9
= 148 0
imp 456 457
imp 458 9
imp 455 459
imp 460 9
s 195
+ 462 3
* 1 49
s 464
= 463 465
imp 466 9
all 467
imp 468 9
* 3 465
+ 470 195
= 148 471
imp 472 9
all 473
imp 474 9
imp 475 9
imp 469 476
imp 477 9
+ 393 3
* 1 226
s 480
= 479 481
imp 482 9
all 483
imp 484 9
* 3 481
+ 486 196
= 25 487
imp 488 9
all 489
imp 490 9
imp 491 9
imp 485 492
imp 493 9
* 1 32
s 495
= 199 496
imp 497 9
all 498
imp 499 9
* 3 496
+ 501 197
= 39 502
imp 503 9
all 504
imp 505 9
imp 506 9
imp 500 507
imp 508 9
+ 1 3
= 510 7
imp 511 9
all 512
imp 513 9
+ 14 0
= 13 515
imp 516 9
all 517
imp 518 9
imp 519 9
imp 514 520
imp 521 9
v n12
s 523
* 524 49
s 525
= 510 526
imp 527 9
all 528
imp 529 9
* 3 526
+ 531 0
= 148 532
imp 533 9
all 534
imp 535 9
imp 536 9
imp 530 537
imp 538 9
* 524 226
s 540
= 510 541
imp 542 9
all 543
imp 544 9
* 3 541
+ 546 0
= 25 547
imp 548 9
all 549
imp 550 9
imp 551 9
imp 545 552
imp 553 9
* 524 32
s 555
= 510 556
imp 557 9
all 558
imp 559 9
* 3 556
+ 561 0
= 39 562
imp 563 9
all 564
imp 565 9
imp 566 9
imp 560 567
imp 568 9
s 422
+ 570 3
* 524 5
s 572
= 571 573
imp 574 9
all 575
imp 576 9
* 3 573
+ 578 422
= 13 579
imp 580 9
all 581
imp 582 9
imp 583 9
imp 577 584
imp 585 9
= 228 213
imp 587 9
all 588
imp 589 9
* 227 523
s 591
= 267 592
imp 593 9
all 594
imp 595 9
* 3 592
+ 597 39
= 196 598
imp 599 9
all 600
imp 601 9
imp 602 9
imp 596 603
imp 604 9
* 227 367
s 606
= 74 607
imp 608 9
all 609
imp 610 9
* 3 607
+ 612 32
= 422 613
imp 614 9
all 615
imp 616 9
imp 617 9
imp 611 618
imp 619 9
* 227 148
s 621
= 24 622
imp 623 9
all 624
imp 625 9
* 3 622
+ 627 13
= 204 628
imp 629 9
all 630
imp 631 9
imp 632 9
imp 626 633
imp 634 9
* 227 25
s 636
= 31 637
imp 638 9
all 639
imp 640 9
* 3 637
+ 642 5
= 49 643
imp 644 9
all 645
imp 646 9
imp 647 9
imp 641 648
imp 649 9
v n27
= 651 0
= 49 0
imp 652 653
v n28
= 510 655
imp 656 9
all 657
imp 658 9
v n29
= 31 660
imp 661 9
all 662
imp 663 9
* 655 148
+ 665 3
= 666 523
imp 667 9
imp 664 668
imp 669 9
imp 670 9
all 671
imp 672 9
imp 659 673
imp 674 9
imp 654 675
imp 676 9
= 25 0
imp 652 678
* 655 49
+ 680 3
= 681 422
imp 682 9
imp 664 683
imp 684 9
imp 685 9
all 686
imp 687 9
imp 659 688
imp 689 9
imp 679 690
imp 691 9
= 226 0
imp 652 693
* 655 25
+ 695 3
= 696 367
imp 697 9
imp 664 698
imp 699 9
imp 700 9
all 701
imp 702 9
imp 659 703
imp 704 9
imp 694 705
imp 706 9
s 213
= 24 708
imp 709 9
all 710
imp 711 9
v n32
* 5 713
s 714
+ 715 3
= 716 55
imp 717 9
all 718
imp 719 9
+ 60 714
= 39 721
imp 722 9
all 723
imp 724 9
imp 725 9
imp 720 726
imp 727 9
imp 48 728
imp 712 729
all 730
all 731
+ 303 3
s 175
s 734
* 735 5
s 736
= 733 737
imp 738 9
all 739
imp 740 9
* 3 737
+ 742 25
= 13 743
imp 744 9
all 745
imp 746 9
imp 747 9
imp 741 748
imp 749 9
imp 750 9
imp 732 751
imp 752 9
imp 753 9
imp 22 754
imp 755 9
imp 756 9
all 757
imp 758 9
imp 759 9
all 760
imp 761 9
= 74 39
imp 763 9
all 764
imp 765 9
* 32 49
+ 767 13
v n26
= 768 769
imp 770 9
imp 766 771
imp 772 9
= 24 39
imp 774 9
all 775
imp 776 9
* 32 25
+ 778 5
v n25
= 779 780
imp 781 9
imp 777 782
imp 783 9
= 31 39
imp 785 9
all 786
imp 787 9
* 32 226
+ 789 3
+ 769 780
= 790 791
imp 792 9
imp 788 793
imp 794 9
+ 32 13
s 796
+ 797 3
= 798 39
imp 799 9
all 800
imp 801 9
= 39 0
imp 802 803
+ 39 3
= 805 796
imp 806 9
all 807
imp 808 9
= 39 1
imp 809 810
s 148
+ 812 3
s 393
* 814 229
s 815
= 813 816
imp 817 9
all 818
imp 819 9
* 3 816
+ 821 148
= 217 822
imp 823 9
all 824
imp 825 9
imp 826 9
imp 820 827
imp 828 9
s 49
+ 830 3
v n18
* 814 832
s 833
= 831 834
imp 835 9
all 836
imp 837 9
* 3 834
+ 839 49
= 230 840
imp 841 9
all 842
imp 843 9
imp 844 9
imp 838 845
imp 846 9
* 814 181
s 848
= 733 849
imp 850 9
all 851
imp 852 9
* 3 849
+ 854 25
= 213 855
imp 856 9
all 857
imp 858 9
imp 859 9
imp 853 860
imp 861 9
+ 204 226
s 863
+ 864 3
* 814 195
s 866
= 865 867
imp 868 9
all 869
imp 870 9
* 3 867
+ 872 863
= 175 873
imp 874 9
all 875
imp 876 9
imp 877 9
imp 871 878
imp 879 9
imp 880 9
imp 862 881
imp 882 9
imp 883 9
imp 847 884
imp 885 9
imp 886 9
imp 829 887
imp 888 9
imp 889 9
imp 811 890
imp 891 9
imp 892 9
imp 804 893
imp 894 9
imp 895 9
imp 795 896
imp 897 9
imp 898 9
imp 784 899
imp 900 9
imp 901 9
imp 773 902
imp 903 9
imp 904 9
imp 762 905
imp 906 9
imp 907 9
imp 707 908
imp 909 9
imp 910 9
imp 692 911
imp 912 9
imp 913 9
imp 677 914
imp 915 9
imp 916 9
all 917
imp 918 9
imp 919 9
all 920
imp 921 9
imp 922 9
all 923
imp 924 9
imp 925 9
all 926
imp 927 9
imp 928 9
all 929
imp 930 9
imp 931 9
all 932
imp 933 9
imp 934 9
all 935
imp 936 9
imp 937 9
all 938
imp 939 9
imp 650 940
imp 635 941
imp 620 942
imp 605 943
imp 590 944
all 945
all 946
all 947
all 948
all 949
= 148 367
imp 950 951
imp 586 952
imp 569 953
imp 554 954
imp 539 955
imp 522 956
imp 509 957
imp 494 958
imp 478 959
imp 461 960
imp 360 961
imp 194 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
imp 978 9
imp 174 979
imp 980 9
imp 981 9
imp 141 982
imp 983 9
imp 984 9
imp 107 985
imp 986 9"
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
* 183 5
s 924
+ 925 1
= 926 288
imp 927 89
all 928
imp 929 89
+ 293 924
= 142 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 281 938
imp 266 939
all 940
all 941
imp 942 306
imp 943 89
imp 944 89
imp 262 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 770 939
all 954
all 955
imp 956 864
imp 957 89
imp 958 89
imp 262 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 880 939
all 968
all 969
* 648 127
s 971
+ 972 1
= 973 889
imp 974 89
all 975
imp 976 89
+ 894 971
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 970 986
imp 987 89
imp 988 89
imp 262 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 967 997
all 998
all 999
imp 967 89
all 1001
imp 1002 89
all 1003
= 649 127
imp 1005 89
all 1006
imp 1007 89
s 161
+ 1009 1
= 1010 163
imp 1011 89
all 1012
imp 1013 89
imp 123 1014
imp 328 1015
imp 1008 1016
all 1017
all 1018
all 1019
all 1020
= 143 51
imp 1022 89
all 1023
imp 1024 89
= 5 0
imp 1025 1026
= 17 0
imp 1028 1026
= 184 606
imp 1030 89
all 1031
imp 1032 89
* 5 810
s 1034
+ 1035 1
= 1036 288
imp 1037 89
all 1038
imp 1039 89
+ 293 1034
= 142 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 281 1048
imp 1033 1049
all 1050
all 1051
* 650 5
s 1053
= 752 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 127
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
imp 1067 89
imp 1052 1068
imp 1069 89
imp 1070 89
imp 262 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
= 64 127
imp 1080 89
imp 1079 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
= 247 142
imp 1087 89
all 1088
imp 1089 89
imp 1028 89
* 142 1
= 1092 5
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1090 1098
imp 1099 89
imp 1086 1100
imp 1101 89
imp 1102 89
imp 1029 1103
imp 1104 89
imp 1105 89
imp 1027 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
all 1114
all 1115
= 247 17
imp 1117 89
all 1118
imp 1119 89
= 1 51
imp 1121 89
= 1 17
imp 1122 1123
imp 503 1124
all 1125
imp 1126 89
imp 1120 1127
imp 1128 89
= 128 51
imp 1130 89
all 1131
imp 1132 89
imp 1133 1026
= 127 0
imp 1135 1026
* 5 777
s 1137
+ 1138 1
= 1139 288
imp 1140 89
all 1141
imp 1142 89
+ 293 1137
= 142 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 281 1151
imp 1033 1152
all 1153
all 1154
imp 1155 1068
imp 1156 89
imp 1157 89
imp 262 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 64 142
imp 1167 89
imp 1166 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
= 247 127
imp 1174 89
all 1175
imp 1176 89
imp 1135 89
= 341 5
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1178 1183
imp 1177 1184
imp 1185 89
imp 1173 1186
imp 1187 89
imp 1188 89
imp 1136 1189
imp 1190 89
imp 1191 89
imp 1134 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1129 1197
imp 1129 89
imp 1199 206
imp 1200 89
imp 1198 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
all 1206
all 1207
= 184 777
imp 1209 89
all 1210
imp 1211 89
imp 1212 939
all 1213
all 1214
* 876 5
s 1216
= 752 1217
imp 1218 89
all 1219
imp 1220 89
* 1 1217
+ 1222 127
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1221 1228
imp 1229 89
imp 1230 89
imp 1215 1231
imp 1232 89
imp 1233 89
imp 262 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
= 1 127
imp 1122 1243
imp 584 1244
all 1245
imp 1246 89
imp 1177 1247
imp 1248 89
imp 1025 1028
imp 1026 1028
imp 1212 1049
all 1252
all 1253
imp 1254 1231
imp 1255 89
imp 1256 89
imp 262 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
= 64 17
imp 1266 89
imp 1265 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1026 89
imp 1273 1097
imp 1090 1274
imp 1275 89
imp 1272 1276
imp 1277 89
imp 1278 89
imp 1251 1279
imp 1280 89
imp 1281 89
imp 1250 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1249 1287
imp 1249 89
imp 1289 1026
imp 1290 89
imp 1288 1291
imp 1292 89
imp 1293 89
imp 1242 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
all 1302
all 1303
= 752 249
imp 1305 89
all 1306
imp 1307 89
+ 254 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1308 1314
imp 1315 89
imp 1316 89
imp 942 1317
imp 1318 89
imp 1319 89
imp 262 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 1121
all 1329
= 752 889
imp 1331 89
all 1332
imp 1333 89
+ 894 127
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 970 1343
imp 1344 89
imp 1345 89
imp 262 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1033 939
all 1355
all 1356
imp 1357 1068
imp 1358 89
imp 1359 89
imp 262 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 183 1
= 5 1369
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1354 1376
all 1377
all 1378
= 649 1054
imp 1380 89
all 1381
imp 1382 89
+ 1059 142
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1357 1392
imp 1393 89
imp 1394 89
imp 262 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1368 119
imp 1403 1404
all 1405
all 1406
all 1407
s 606
+ 1409 1
= 1410 599
imp 1411 89
all 1412
imp 1413 89
= 142 0
imp 1414 1415
+ 599 1
= 1417 606
imp 1418 89
all 1419
imp 1420 89
+ 810 127
v n10
= 1422 1423
v n15
= 184 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 939
all 1430
all 1431
+ 650 1
v n13
s 1434
* 1435 5
s 1436
= 1433 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 282
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 89
imp 1432 1451
imp 1452 89
imp 1453 89
imp 262 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
v n14
= 184 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 939
all 1468
all 1469
v n12
s 1471
* 1472 5
s 1473
= 649 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 142
= 17 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
imp 1487 89
imp 1470 1488
imp 1489 89
imp 1490 89
imp 262 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
* 59 777
= 1500 17
imp 1501 89
imp 1242 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 89
imp 1462 1508
imp 1509 89
imp 1510 89
imp 1424 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1421 1525
imp 1526 89
imp 1416 1527
imp 1528 89
+ 282 127
= 1530 599
v n11
= 184 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 939
all 1537
all 1538
s 810
* 1540 5
s 1541
= 1433 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 282
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
imp 1555 89
imp 1539 1556
imp 1557 89
imp 1558 89
imp 262 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 184 1423
imp 1568 89
all 1569
imp 1570 89
imp 1571 939
all 1572
all 1573
s 777
* 1575 5
s 1576
= 649 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 142
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 1574 1591
imp 1592 89
imp 1593 89
imp 262 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
* 59 142
= 1603 17
imp 1242 1604
imp 1602 1605
imp 1567 1606
imp 1531 1607
imp 1529 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
all 1615
+ 599 282
s 1617
+ 1618 1
= 1619 282
imp 1620 89
all 1621
imp 1622 89
imp 1623 1135
+ 282 1
= 1625 1617
imp 1626 89
all 1627
imp 1628 89
+ 777 127
+ 810 777
= 1630 1631
+ 1463 1434
= 184 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 939
all 1638
all 1639
+ 1471 1532
s 1641
* 1642 5
s 1643
= 1433 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 282
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1640 1658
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
= 184 1434
imp 1670 89
all 1671
imp 1672 89
imp 1673 939
all 1674
all 1675
s 1532
* 1677 5
s 1678
= 649 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 142
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1676 1693
imp 1694 89
imp 1695 89
imp 262 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
* 59 606
= 1705 17
imp 1706 89
imp 1242 1707
imp 1708 89
imp 1709 89
imp 1704 1710
imp 1711 89
imp 1712 89
imp 1669 1713
imp 1714 89
imp 1715 89
imp 1632 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1629 1730
imp 1731 89
imp 1624 1732
imp 1733 89
= 1433 1577
imp 1735 89
all 1736
imp 1737 89
+ 1582 282
= 17 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
imp 1746 89
imp 1574 1747
imp 1748 89
imp 1749 89
imp 262 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 184 810
imp 1759 89
all 1760
imp 1761 89
imp 1762 939
all 1763
all 1764
* 1409 5
s 1766
= 649 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 142
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 89
imp 1765 1781
imp 1782 89
imp 1783 89
imp 262 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
+ 1423 810
= 184 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 939
all 1798
all 1799
+ 777 606
s 1801
* 1802 5
s 1803
= 752 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 127
= 17 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1817 89
imp 1800 1818
imp 1819 89
imp 1820 89
imp 262 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
* 436 5
= 1830 1
imp 1829 1831
imp 1792 1832
imp 1758 1833
imp 1734 1834
all 1835
all 1836
all 1837
all 1838
all 1839
all 1840
= 70 5
imp 1842 89
all 1843
imp 1844 89
imp 1845 1182
imp 345 1846
all 1847
all 1848
all 1849
* 5 599
s 1851
+ 1852 1
= 1853 288
imp 1854 89
all 1855
imp 1856 89
+ 293 1851
= 142 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 281 1865
imp 266 1866
all 1867
all 1868
imp 1869 1317
imp 1870 89
imp 1871 89
imp 262 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1121
all 1881
all 1882
imp 883 1343
imp 1884 89
imp 1885 89
imp 262 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
* 1 127
= 5 1895
imp 1896 89
imp 1166 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1894 1902
all 1903
all 1904
all 1905
imp 1155 1392
imp 1907 89
imp 1908 89
imp 262 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1166 119
imp 1917 1918
all 1919
all 1920
all 1921
all 1922
imp 770 1049
all 1924
all 1925
imp 1926 864
imp 1927 89
imp 1928 89
imp 262 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
+ 777 599
= 184 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 1049
all 1943
all 1944
* 282 127
s 1946
+ 1947 1
+ 599 142
s 1949
* 1950 5
s 1951
= 1948 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 1946
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1945 1966
imp 1967 89
imp 1968 89
imp 262 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1937 1977
all 1978
all 1979
imp 875 1980
all 1981
all 1982
all 1983
= 649 1217
imp 1985 89
all 1986
imp 1987 89
+ 1222 142
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1988 1994
imp 1995 89
imp 1996 89
imp 1254 1997
imp 1998 89
imp 1999 89
imp 262 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1079 1845
imp 2008 2009
imp 147 2010
all 2011
all 2012
all 2013
all 2014
all 2015
* 436 1
= 2017 163
imp 2018 89
all 2019
imp 2020 89
imp 2021 1845
imp 1091 2022
all 2023
all 2024
all 2025
= 247 282
imp 2027 89
all 2028
imp 2029 89
* 5 1423
s 2031
+ 2032 1
= 2033 288
imp 2034 89
all 2035
imp 2036 89
+ 293 2031
= 142 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 281 2045
imp 1033 2046
all 2047
all 2048
imp 2049 1068
imp 2050 89
imp 2051 89
imp 262 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 1080
all 2061
* 282 1
= 2063 5
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 1762 2046
all 2069
all 2070
= 752 1767
imp 2072 89
all 2073
imp 2074 89
+ 1772 127
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2083 89
imp 2071 2084
imp 2085 89
imp 2086 89
imp 262 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 584
all 2096
= 143 17
imp 2098 89
all 2099
imp 2100 89
imp 2097 2101
imp 2101 2097
imp 2103 89
imp 2102 2104
imp 2105 89
imp 2068 2106
imp 2062 2107
imp 1091 2108
imp 2030 2109
all 2110
all 2111
all 2112
all 2113
all 2114
= 1625 51
imp 2116 89
all 2117
imp 2118 89
imp 2119 1028
imp 1135 1028
imp 1212 2046
all 2122
all 2123
imp 2124 1231
imp 2125 89
imp 2126 89
imp 262 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
* 1 17
= 2136 142
imp 2137 89
imp 2135 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 2063 17
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 1178 2148
imp 2030 2149
imp 2150 89
imp 2143 2151
imp 2152 89
imp 2153 89
imp 2121 2154
imp 2155 89
imp 2156 89
imp 2120 2157
imp 2158 89
imp 1079 1080
imp 2159 2160
all 2161
all 2162
all 2163
all 2164
all 2165
all 2160
imp 1108 2167
all 2168
all 2169
all 2170
all 2171
imp 1108 1099
all 2173
all 2174
all 2175
all 2176
imp 1079 584
all 2178
imp 1108 2179
all 2180
all 2181
all 2182
all 2183
= 0 0
imp 2185 1026
= 64 0
imp 2187 89
imp 1166 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2185 89
imp 2194 1183
imp 1177 2195
imp 2196 89
imp 2193 2197
imp 2198 89
imp 2199 89
imp 2186 2200
imp 2201 89
imp 2202 89
imp 1134 2203
imp 2204 89
imp 2205 1026
all 2206
all 2207
all 2208
imp 1108 1027
all 2210
all 2211
all 2212
all 2213
= 1417 51
imp 2215 89
all 2216
imp 2217 89
imp 2218 1135
imp 1415 1135
* 5 1532
s 2221
+ 2222 1
= 2223 288
imp 2224 89
all 2225
imp 2226 89
+ 293 2221
= 142 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 281 2235
imp 1762 2236
all 2237
all 2238
imp 2239 2084
imp 2240 89
imp 2241 89
imp 262 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 1895 282
imp 2251 89
imp 2250 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 247 599
imp 2258 89
all 2259
imp 2260 89
imp 1415 89
* 599 1
= 2263 127
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2261 2269
imp 2270 89
imp 2257 2271
imp 2272 89
imp 2273 89
imp 2220 2274
imp 2275 89
imp 2276 89
imp 2219 2277
imp 2278 89
imp 2218 1026
imp 1415 1026
imp 1033 2236
all 2282
all 2283
imp 2284 1068
imp 2285 89
imp 2286 89
imp 262 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
= 64 282
imp 2296 89
imp 2295 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 2263 5
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2262 2307
imp 2261 2308
imp 2309 89
imp 2302 2310
imp 2311 89
imp 2312 89
imp 2281 2313
imp 2314 89
imp 2315 89
imp 2280 2316
imp 2317 89
= 127 5
imp 2318 2319
imp 2279 2320
all 2321
all 2322
all 2323
all 2324
all 2325
all 2326
imp 2318 89
all 2328
imp 2329 89
imp 2330 1123
all 2331
imp 1108 2332
all 2333
all 2334
all 2335
all 2336
imp 231 89
all 2338
imp 2339 89
imp 2340 206
all 2341
imp 371 371
imp 102 2343
all 2344
imp 2345 89
imp 92 2346
imp 2347 89
imp 2348 89
imp 102 2349
imp 2350 89
all 2351
+ 69 1
= 2353 127
imp 2354 89
imp 510 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 332 2363
all 2364
all 2365
imp 1028 1243
+ 341 5
= 2368 142
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 510 2373
imp 2374 89
imp 580 2375
imp 2376 89
imp 2367 2377
imp 2378 89
imp 2357 2379
all 2380
all 2381
all 2382
all 2383
imp 1026 1123
+ 70 5
= 2386 127
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 466 2391
imp 2392 89
imp 328 2393
imp 2394 89
imp 2385 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
all 2400
all 2401
imp 503 371
imp 584 2403
all 2404
imp 2405 89
imp 371 2406
imp 2407 89
imp 2408 89
imp 503 2409
imp 2410 89
imp 584 371
imp 503 2412
all 2413
imp 2414 89
imp 503 2415
imp 2416 89
imp 2417 89
imp 371 2418
imp 2419 89
imp 2411 2420
all 2421
all 2422
all 2423
= 341 18
imp 2425 89
all 2426
imp 2427 89
imp 2428 1182
imp 345 2429
all 2430
all 2431
all 2432
imp 2428 345
imp 1182 2434
all 2435
all 2436
all 2437
+ 17 163
+ 0 341
= 2439 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 1845
all 2448
all 2449
* 282 5
+ 142 2451
+ 127 2063
= 2452 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
+ 127 2451
+ 17 2063
= 2461 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 2452 2462
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2469 2476
imp 2460 2477
all 2478
all 2479
all 2480
all 2481
* 142 5
+ 127 2483
+ 17 1092
= 2484 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
+ 17 2483
+ 127 1092
= 2493 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2492 2501
all 2502
all 2503
all 2504
= 1092 127
imp 2506 89
all 2507
imp 2508 89
imp 2492 2469
imp 2509 2510
all 2511
all 2512
all 2513
all 2514
imp 1845 2447
all 2516
all 2517
imp 455 371
imp 584 2519
all 2520
imp 2521 89
imp 584 2522
imp 2523 89
imp 2524 89
imp 503 2525
imp 2526 89
imp 503 2519
all 2528
imp 2529 89
imp 584 2530
imp 2531 89
imp 2532 89
imp 371 2533
imp 2534 89
imp 2527 2535
imp 2460 2536
all 2537
all 2538
all 2539
all 2540
= 7 142
imp 2542 89
all 2543
imp 2544 89
+ 436 1
= 2546 142
imp 2547 89
imp 2545 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 580 2553
imp 2554 89
imp 1029 2555
imp 2556 89
imp 2357 2557
all 2558
all 2559
all 2560
all 2561
imp 1026 206
imp 328 2360
imp 2564 89
imp 2563 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
all 2570
all 2571
= 752 282
imp 2573 89
all 2574
imp 2575 89
* 142 127
+ 2577 17
= 2578 282
imp 2579 89
imp 2576 2580
imp 2581 89
= 7 282
imp 2583 89
all 2584
imp 2585 89
+ 2483 1
= 2587 282
imp 2588 89
imp 2586 2589
imp 2590 89
= 17 1
imp 2592 89
imp 2319 2593
imp 2594 89
imp 2591 2595
imp 2582 2596
all 2597
all 2598
all 2599
all 2600
all 2601
all 2602
imp 2379 2357
imp 2557 2604
imp 580 2605
all 2606
all 2607
all 2608
all 2609
imp 2379 2354
imp 2557 2611
all 2612
all 2613
all 2614
all 2615
+ 142 341
= 2439 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2397 2624
all 2625
all 2626
all 2627
= 5 17
imp 1135 2629
= 184 142
imp 2631 89
all 2632
imp 2633 89
+ 1092 17
= 2635 127
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 447 2642
imp 2643 89
imp 2630 2644
imp 2645 89
imp 455 2412
all 2647
imp 2648 89
imp 503 2649
imp 2650 89
imp 2651 89
imp 584 2652
imp 2653 89
imp 2535 2654
imp 2646 2655
all 2656
all 2657
all 2658
all 2659
imp 2411 89
all 2661
imp 2662 89
imp 462 2663
all 2664
all 2665
all 2666
all 2663
all 2668
imp 1845 2021
all 2670
all 2671
all 2672
= 341 282
imp 2674 89
all 2675
imp 2676 89
= 341 142
imp 2678 89
all 2679
imp 2680 89
= 59 599
imp 2682 89
all 2683
imp 2684 89
imp 455 584
imp 2685 2686
all 2687
imp 2688 89
imp 2681 2689
imp 2690 89
imp 2691 89
imp 2677 2692
imp 2693 89
* 17 282
= 59 2695
imp 2696 89
all 2697
imp 2698 89
* 17 142
= 59 2700
imp 2701 89
all 2702
imp 2703 89
* 17 127
= 59 2705
imp 2706 89
all 2707
imp 2708 89
imp 2704 2709
imp 2699 2710
imp 2694 2711
all 2712
all 2713
all 2714
all 2715
all 2716
imp 119 1845
all 2718
all 2719
imp 371 1121
imp 503 2721
all 2722
= 55 17
imp 2724 89
all 2725
imp 2726 89
= 59 51
imp 2728 89
all 2729
imp 2730 89
imp 371 2731
imp 503 2732
all 2733
imp 2734 89
imp 97 2735
imp 2736 89
imp 2737 89
imp 2727 2738
imp 2739 89
imp 2723 2740
all 2741
all 2742
imp 503 1121
imp 371 2744
all 2745
= 59 436
imp 2747 89
all 2748
imp 2749 89
imp 2750 503
imp 503 2750
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2746 2755
all 2756
all 2757
all 2758
imp 584 1121
imp 371 2760
all 2761
imp 2750 371
imp 371 2750
imp 2764 89
imp 2763 2765
imp 2766 89
imp 2762 2767
all 2768
all 2769
all 2770
imp 345 89
imp 349 89
imp 1183 2773
imp 2772 2774
imp 1249 2775
all 2776
all 2777
all 2778
= 247 606
imp 2780 89
all 2781
imp 2782 89
= 59 777
imp 2784 89
all 2785
imp 2786 89
= 1 606
imp 1122 2788
imp 2787 2789
all 2790
imp 2791 89
imp 2783 2792
imp 2793 89
= 282 0
imp 2795 89
+ 606 1
= 2797 51
imp 2798 89
all 2799
imp 2800 89
imp 2801 1135
imp 2795 1135
* 5 1471
s 2804
+ 2805 1
= 2806 288
imp 2807 89
all 2808
imp 2809 89
+ 293 2804
= 142 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 281 2818
imp 1762 2819
all 2820
all 2821
imp 2822 2084
imp 2823 89
imp 2824 89
imp 262 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 2136 599
imp 2834 89
imp 2833 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
* 606 1
= 2841 17
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2796 2846
imp 2783 2847
imp 2848 89
imp 2840 2849
imp 2850 89
imp 2851 89
imp 2803 2852
imp 2853 89
imp 2854 89
imp 2802 2855
imp 2856 89
imp 2801 1028
imp 1415 1028
imp 1212 2819
all 2860
all 2861
imp 2862 1231
imp 2863 89
imp 2864 89
imp 262 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 2297
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 2841 5
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2262 2883
imp 2783 2884
imp 2885 89
imp 2878 2886
imp 2887 89
imp 2888 89
imp 2859 2889
imp 2890 89
imp 2891 89
imp 2858 2892
imp 2893 89
+ 127 17
= 2895 0
imp 2801 2896
* 282 142
= 2898 0
imp 2899 2896
= 184 1631
imp 2901 89
all 2902
imp 2903 89
imp 2904 2819
all 2905
all 2906
+ 606 599
s 2908
* 2909 5
s 2910
= 752 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 127
= 17 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
imp 2924 89
imp 2907 2925
imp 2926 89
imp 2927 89
imp 262 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
* 1 69
* 599 282
= 2937 2938
imp 2939 89
imp 2936 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2899 89
= 2841 69
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2946 2951
imp 2783 2952
imp 2953 89
imp 2945 2954
imp 2955 89
imp 2956 89
imp 2900 2957
imp 2958 89
imp 2959 89
imp 2897 2960
imp 2961 89
imp 2894 2962
imp 2857 2963
imp 2262 2964
imp 2796 2965
imp 2794 2966
all 2967
all 2968
all 2969
all 2970
all 2971
all 2972
all 2973
imp 2899 1135
= 64 2938
imp 2976 89
imp 2833 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2946 2883
imp 2783 2983
imp 2984 89
imp 2982 2985
imp 2986 89
imp 2987 89
imp 2975 2988
imp 2989 89
imp 2990 89
imp 2802 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2795 1028
= 64 599
imp 2998 89
imp 2873 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2796 2883
imp 2783 3005
imp 3006 89
imp 3004 3007
imp 3008 89
imp 3009 89
imp 2997 3010
imp 3011 89
imp 3012 89
imp 2858 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 2801 1026
imp 1033 2819
all 3020
all 3021
imp 3022 1068
imp 3023 89
imp 3024 89
imp 262 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 2297
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 2886
imp 3039 89
imp 3040 89
imp 2281 3041
imp 3042 89
imp 3043 89
imp 3019 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 17 8
imp 3049 3050
imp 3018 3051
imp 2996 3052
all 3053
all 3054
all 3055
imp 207 3056
imp 1273 3057
imp 1249 3058
all 3059
all 3060
all 3061
= 59 606
imp 3063 89
all 3064
imp 3065 89
= 1 599
imp 1122 3067
imp 3066 3068
all 3069
imp 3070 89
imp 2261 3071
imp 3072 89
imp 3073 2996
imp 3073 89
imp 3075 1028
imp 3076 89
imp 3074 3077
imp 3078 89
imp 3073 3018
imp 3075 1026
imp 3081 89
imp 3080 3082
imp 3083 89
imp 3073 3049
imp 3075 206
imp 3086 89
imp 3085 3087
imp 3088 89
imp 3089 3050
imp 3084 3090
imp 3079 3091
all 3092
all 3093
all 3094
imp 207 3095
imp 1273 3096
all 3097
all 3098
all 3099
imp 967 332
all 3101
all 3102
= 752 17
imp 3104 89
all 3105
imp 3106 89
imp 3107 206
imp 1604 89
imp 1242 3109
imp 3110 89
imp 3111 89
imp 1602 3112
imp 3113 89
imp 3114 89
imp 1567 3115
imp 3116 89
imp 3117 89
imp 1531 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 462 3132
imp 3133 89
imp 3108 3134
imp 3135 89
imp 3136 332
imp 462 3137
all 3138
all 3139
all 3140
imp 2135 1168
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 1178 2068
imp 2030 3147
imp 3148 89
imp 3146 3149
imp 3150 89
imp 3151 89
imp 2121 3152
imp 3153 89
imp 3154 89
imp 2120 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 2119 1026
imp 2060 1168
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 3149
imp 3167 89
imp 3168 89
imp 1136 3169
imp 3170 89
imp 3171 89
imp 3161 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 119
imp 3160 3178
all 3179
all 3180
all 3181
all 3182
imp 1265 2297
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 2262 1097
imp 1090 3189
imp 3190 89
imp 3188 3191
imp 3192 89
imp 3193 89
imp 2859 3194
imp 3195 89
imp 3196 89
imp 1250 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 1249 3202
imp 3203 1291
imp 3204 89
imp 1079 2297
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 3191
imp 3211 89
imp 3212 89
imp 2281 3213
imp 3214 89
imp 3215 89
imp 1027 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 1249 3221
imp 1289 206
imp 3223 89
imp 3222 3224
imp 3225 89
imp 3226 119
imp 3205 3227
all 3228
all 3229
all 3230
all 3231
imp 1765 2084
imp 3233 89
imp 3234 89
imp 262 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 1 142
imp 1122 3244
imp 455 3245
all 3246
imp 3247 89
imp 1090 3248
imp 3249 89
imp 2119 1135
imp 1026 1135
imp 2095 1267
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 1273 2068
imp 2030 3258
imp 3259 89
imp 3257 3260
imp 3261 89
imp 3262 89
imp 3252 3263
imp 3264 89
imp 3265 89
imp 3251 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3250 3271
imp 3250 89
imp 3273 1028
imp 3274 89
imp 3272 3275
imp 3276 89
imp 3277 89
imp 3243 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 2135 1267
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 3260
imp 3289 89
imp 3290 89
imp 1251 3291
imp 3292 89
imp 3293 89
imp 2120 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3250 3299
imp 3273 1026
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
imp 3243 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 119
imp 3283 3311
all 3312
all 3313
all 3314
all 3315
+ 777 1434
+ 3317 1471
+ 3318 5
+ 1532 1423
+ 3320 810
= 3319 3321
+ 606 142
= 1423 3323
+ 599 127
= 810 3325
+ 282 17
= 777 3327
+ 142 127
+ 3329 1
= 17 3330
+ 282 1434
+ 3332 1471
+ 3333 8
+ 1532 606
+ 3335 599
= 3334 3336
imp 3331 3337
imp 3328 3338
imp 3326 3339
imp 3324 3340
imp 3322 3341
all 3342
all 3343
all 3344
all 3345
all 3346
all 3347
all 3348
all 3349
all 3350
all 3351
all 3352
all 3353
all 3354
all 3355
= 752 1577
imp 3357 89
all 3358
imp 3359 89
+ 1582 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 89
imp 1574 3369
imp 3370 89
imp 3371 89
imp 262 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
= 1 282
imp 1122 3381
imp 2685 3382
all 3383
imp 3384 89
imp 2030 3385
imp 3386 89
imp 2218 1415
imp 1026 1415
imp 1571 2236
all 3390
all 3391
imp 3392 3369
imp 3393 89
imp 3394 89
imp 262 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 1267
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 1273 2307
imp 2261 3409
imp 3410 89
imp 3408 3411
imp 3412 89
imp 3413 89
imp 3389 3414
imp 3415 89
imp 3416 89
imp 3388 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3387 3422
imp 3387 89
imp 3424 1135
imp 3425 89
imp 3423 3426
imp 3427 89
imp 3428 89
imp 3380 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
s 1423
= 184 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 939
all 3440
all 3441
s 1575
* 3443 5
s 3444
= 752 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 127
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
imp 3458 89
imp 3442 3459
imp 3460 89
imp 3461 89
imp 262 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2250 1267
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 3411
imp 3476 89
imp 3477 89
imp 3252 3478
imp 3479 89
imp 3480 89
imp 2219 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3387 3486
imp 3424 1028
imp 3488 89
imp 3487 3489
imp 3490 89
imp 3491 89
imp 3470 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
= 650 0
imp 3498 1026
= 64 876
imp 3500 89
imp 2060 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3498 89
imp 3507 2068
imp 2030 3508
imp 3509 89
imp 3506 3510
imp 3511 89
imp 3512 89
imp 3499 3513
imp 3514 89
imp 3515 89
imp 3161 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3250 3521
imp 3273 206
imp 3523 89
imp 3522 3524
imp 3525 89
= 5 25
imp 3526 3527
imp 3497 3528
imp 3434 3529
all 3530
all 3531
all 3532
all 3533
all 3534
imp 1845 89
imp 1111 206
all 3537
imp 3536 3538
all 3539
all 3540
imp 371 89
imp 1203 206
all 3543
imp 3542 3544
all 3545
all 3546
imp 207 123
imp 1845 3548
all 3549
all 3550
= 2578 0
imp 3552 1026
+ 2898 127
= 64 3554
imp 3555 89
imp 2060 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3552 89
imp 3562 2068
imp 2030 3563
imp 3564 89
imp 3561 3565
imp 3566 89
imp 3567 89
imp 3553 3568
imp 3569 89
imp 3570 89
imp 3161 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3250 3576
imp 3577 3524
imp 3578 89
imp 3579 206
all 3580
imp 510 3581
imp 332 3582
all 3583
all 3584
all 3585
* 1423 810
+ 3587 777
= 184 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 939
all 3593
all 3594
* 777 606
+ 3596 599
s 3597
* 3598 5
s 3599
= 752 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 127
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
imp 3613 89
imp 3595 3614
imp 3615 89
imp 3616 89
imp 262 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 2833 1267
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 1273 2883
imp 2783 3631
imp 3632 89
imp 3630 3633
imp 3634 89
imp 3635 89
imp 3252 3636
imp 3637 89
imp 3638 89
imp 2802 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3073 3644
imp 3645 3077
imp 3646 89
imp 3647 89
imp 3625 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
= 184 3587
imp 3654 89
all 3655
imp 3656 89
imp 3657 939
all 3658
all 3659
s 3596
* 3661 5
s 3662
= 752 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 127
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3660 3677
imp 3678 89
imp 3679 89
imp 262 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 2873 1267
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 3633
imp 3694 89
imp 3695 89
imp 1251 3696
imp 3697 89
imp 3698 89
imp 2858 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3073 3704
imp 3705 3082
imp 3706 89
imp 3707 89
imp 3688 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 119
imp 3653 3714
all 3715
all 3716
imp 510 3717
all 3718
all 3719
all 3720
imp 875 332
all 3722
all 3723
imp 332 3724
all 3725
imp 770 2046
all 3727
all 3728
imp 3729 864
imp 3730 89
imp 3731 89
imp 262 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
= 150 0
imp 2218 3741
* 1 142
= 3743 0
imp 3744 3741
+ 810 606
= 184 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 2236
all 3751
all 3752
+ 606 282
s 3754
* 3755 5
s 3756
= 752 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 127
= 17 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
imp 3770 89
imp 3753 3771
imp 3772 89
imp 3773 89
imp 262 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
= 1895 283
imp 3783 89
imp 3782 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3744 89
imp 3790 2268
imp 2261 3791
imp 3792 89
imp 3789 3793
imp 3794 89
imp 3795 89
imp 3745 3796
imp 3797 89
imp 3798 89
imp 3742 3799
imp 3800 89
imp 3740 3801
imp 2279 3802
imp 2262 3803
imp 2261 3804
all 3805
all 3806
all 3807
all 3808
all 3809
all 3810
= 1433 1217
imp 3812 89
all 3813
imp 3814 89
+ 1222 282
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 2124 3824
imp 3825 89
imp 3826 89
imp 262 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
= 884 0
imp 3836 1028
* 142 599
= 64 3838
imp 3839 89
imp 2873 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3836 89
imp 3846 2883
imp 2783 3847
imp 3848 89
imp 3845 3849
imp 3850 89
imp 3851 89
imp 3837 3852
imp 3853 89
imp 3854 89
imp 2858 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2795 1026
imp 3033 2999
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 3007
imp 3867 89
imp 3868 89
imp 3861 3869
imp 3870 89
imp 3871 89
imp 3019 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
+ 1 127
= 5 3878
imp 3877 3879
imp 3860 3880
imp 3835 3881
all 3882
all 3883
all 3884
imp 1273 3885
imp 1177 3886
all 3887
all 3888
all 3889
= 184 51
imp 3891 89
all 3892
imp 3893 89
imp 3894 302
all 3895
all 3896
* 246 5
s 3898
= 752 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 127
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
imp 3912 89
imp 3897 3913
imp 3914 89
imp 3915 89
imp 262 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
all 3924
= 2577 0
imp 3926 1028
= 64 2898
imp 3928 89
imp 2135 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3926 89
imp 3935 2068
imp 2030 3936
imp 3937 89
imp 3934 3938
imp 3939 89
imp 3940 89
imp 3927 3941
imp 3942 89
imp 3943 89
imp 2120 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
+ 1 51
= 5 3950
imp 3177 3951
imp 3949 3952
all 3953
all 3954
imp 207 3955
imp 1120 3956
all 3957
all 3958
* 1423 1540
= 184 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 939
all 3965
all 3966
* 777 1409
s 3968
* 3969 5
s 3970
= 752 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 127
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
imp 3967 3985
imp 3986 89
imp 3987 89
imp 262 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 2801 1415
imp 1571 2819
all 3998
all 3999
imp 4000 3369
imp 4001 89
imp 4002 89
imp 262 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 1267
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 3633
imp 4017 89
imp 4018 89
imp 3389 4019
imp 4020 89
imp 4021 89
imp 3997 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3073 4027
imp 3075 1135
imp 4029 89
imp 4028 4030
imp 4031 89
imp 4032 89
imp 3996 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 3688 3648
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 648 0
imp 4044 1026
= 64 650
imp 4046 89
imp 2295 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4044 89
imp 4053 2307
imp 2261 4054
imp 4055 89
imp 4052 4056
imp 4057 89
imp 4058 89
imp 4045 4059
imp 4060 89
imp 4061 89
imp 2280 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 3387 4067
imp 3424 206
imp 4069 89
imp 4068 4070
imp 4071 89
+ 8 51
= 17 4073
imp 4072 4074
imp 4043 4075
imp 4038 4076
all 4077
all 4078
all 4079
imp 1129 4080
all 4081
all 4082
= 247 5
imp 4084 89
all 4085
imp 4086 89
= 1 5
imp 1122 4088
imp 371 4089
all 4090
imp 4091 89
imp 4087 4092
imp 4093 89
* 810 777
= 184 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 939
all 4100
all 4101
* 606 599
s 4103
* 4104 5
s 4105
= 752 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 127
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4102 4120
imp 4121 89
imp 4122 89
imp 262 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 3492
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 2218 1028
imp 1212 2236
all 4138
all 4139
imp 4140 1231
imp 4141 89
imp 4142 89
imp 262 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 1267
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 3411
imp 4157 89
imp 4158 89
imp 1251 4159
imp 4160 89
imp 4161 89
imp 4137 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 3387 4167
imp 3424 1026
imp 4169 89
imp 4168 4170
imp 4171 89
imp 4172 89
imp 1242 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
= 5 42
imp 4178 4179
imp 4136 4180
all 4181
all 4182
all 4183
imp 4094 4184
all 4185
imp 1028 206
+ 163 1
= 4188 17
imp 4189 89
imp 2545 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 580 4195
imp 4196 89
imp 4187 4197
imp 4198 89
imp 3243 3648
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 1242 3708
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 4179
imp 4204 4210
all 4211
all 4212
imp 4199 4213
imp 1249 4214
all 4215
all 4216
all 4217
= 4188 142
imp 4219 89
imp 2545 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 580 4225
imp 4226 89
imp 4187 4227
imp 4228 89
imp 4229 119
imp 2557 4230
all 4231
all 4232
all 4233
all 4234
s 150
+ 4236 1
= 4237 18
imp 4238 89
all 4239
imp 4240 89
imp 4241 3107
all 4242
all 4243
all 4244
s 148
+ 4246 1
= 4247 150
imp 4248 89
all 4249
imp 4250 89
imp 123 4251
imp 1008 4252
all 4253
all 4254
all 4255
all 4256
* 599 5
+ 4258 1
+ 2938 127
* 599 142
+ 4261 17
+ 4260 4262
= 4259 4263
= 7 606
imp 4265 89
all 4266
imp 4267 89
= 649 606
imp 4269 89
all 4270
imp 4271 89
= 752 606
imp 4273 89
all 4274
imp 4275 89
s 3329
+ 4277 1
= 4278 606
imp 4279 89
all 4280
imp 4281 89
+ 282 142
= 5 4283
imp 4282 4284
= 2797 3329
imp 4286 89
all 4287
imp 4288 89
+ 4283 51
= 5 4290
imp 4289 4291
imp 4292 89
imp 4285 4293
imp 4294 89
imp 4276 4295
imp 4272 4296
imp 4268 4297
imp 4264 4298
all 4299
all 4300
all 4301
all 4302
all 4303
all 4304
all 4305
= 649 777
imp 4307 89
all 4308
imp 4309 89
+ 4103 127
= 4311 810
imp 4312 89
imp 4310 4313
imp 4314 89
= 752 777
imp 4316 89
all 4317
imp 4318 89
* 606 282
+ 4320 17
= 4321 777
imp 4322 89
imp 4319 4323
imp 4324 89
* 606 142
+ 4326 5
= 4327 1631
imp 4328 89
imp 1212 4329
imp 4330 89
= 4278 777
imp 4332 89
all 4333
imp 4334 89
imp 4335 206
+ 777 1
= 4337 3329
imp 4338 89
all 4339
imp 4340 89
imp 4341 1121
+ 1617 1
= 142 4343
imp 4342 4344
imp 4336 4345
imp 4331 4346
imp 4325 4347
imp 4315 4348
all 4349
all 4350
all 4351
all 4352
all 4353
all 4354
all 4355
all 4356
all 4357
all 4358
= 48 5
imp 4360 89
all 4361
imp 4362 89
imp 4363 206
all 4364
imp 371 119
imp 1845 4366
all 4367
all 4368
imp 2731 1121
all 4370
= 25 51
imp 4372 89
all 4373
imp 4374 89
imp 4375 3538
all 4376
all 4377
= 51 0
imp 4379 1026
= 64 51
imp 4381 89
imp 1166 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4379 89
imp 4388 1183
imp 1177 4389
imp 4390 89
imp 4387 4391
imp 4392 89
imp 4393 89
imp 4380 4394
imp 4395 89
imp 4396 89
imp 1134 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 206
all 4403
all 4404
imp 1129 4402
imp 4406 1201
imp 4407 89
imp 4408 206
all 4409
all 4410
imp 1328 1294
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 206
all 4417
all 4418
v n16
= 247 4420
imp 4421 89
all 4422
imp 4423 89
v n17
= 59 4425
imp 4426 89
all 4427
imp 4428 89
= 1 4420
imp 1122 4430
imp 4429 4431
all 4432
imp 4433 89
imp 4424 4434
imp 4435 89
v n20
= 184 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 939
all 4442
all 4443
v n18
s 4445
* 4446 5
s 4447
= 752 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 127
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4444 4462
imp 4463 89
imp 4464 89
imp 262 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
= 247 4425
imp 4474 89
all 4475
imp 4476 89
= 59 4445
imp 4478 89
all 4479
imp 4480 89
= 1 4425
imp 1122 4482
imp 4481 4483
all 4484
imp 4485 89
imp 4477 4486
imp 4487 89
+ 4445 1
= 4489 51
imp 4490 89
all 4491
imp 4492 89
= 1471 0
imp 4493 4494
imp 1026 4494
= 184 4445
imp 4497 89
all 4498
imp 4499 89
v n23
* 5 4501
s 4502
+ 4503 1
= 4504 288
imp 4505 89
all 4506
imp 4507 89
+ 293 4502
= 142 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 281 4516
imp 4500 4517
all 4518
all 4519
s 4420
* 4521 5
s 4522
= 752 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 127
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
imp 4536 89
imp 4520 4537
imp 4538 89
imp 4539 89
imp 262 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 1267
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
= 247 4445
imp 4554 89
all 4555
imp 4556 89
* 4445 1
= 4558 5
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 1273 4563
imp 4557 4564
imp 4565 89
imp 4553 4566
imp 4567 89
imp 4568 89
imp 4496 4569
imp 4570 89
imp 4571 89
imp 4495 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4488 4577
imp 4488 89
= 1532 0
imp 4579 4580
imp 4581 89
imp 4578 4582
imp 4583 89
imp 4584 89
imp 4473 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
v n19
= 184 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 939
all 4596
all 4597
s 4425
* 4599 5
s 4600
= 752 4601
imp 4602 89
all 4603
imp 4604 89
* 1 4601
+ 4606 127
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4605 4612
imp 4613 89
imp 4614 89
imp 4598 4615
imp 4616 89
imp 4617 89
imp 262 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4493 4580
imp 1026 4580
= 184 4425
imp 4629 89
all 4630
imp 4631 89
imp 4632 4517
all 4633
all 4634
s 1425
* 4636 5
s 4637
= 752 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 127
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4635 4652
imp 4653 89
imp 4654 89
imp 262 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 1267
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 4566
imp 4669 89
imp 4670 89
imp 4628 4671
imp 4672 89
imp 4673 89
imp 4627 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4488 4679
= 1423 0
imp 4579 4681
imp 4682 89
imp 4680 4683
imp 4684 89
imp 4685 89
imp 4626 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
+ 4437 4591
= 184 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 939
all 4697
all 4698
+ 4445 4425
s 4700
* 4701 5
s 4702
= 752 4703
imp 4704 89
all 4705
imp 4706 89
* 1 4703
+ 4708 127
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4707 4714
imp 4715 89
imp 4716 89
imp 4699 4717
imp 4718 89
imp 4719 89
imp 262 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4493 4681
imp 1026 4681
= 184 4420
imp 4731 89
all 4732
imp 4733 89
imp 4734 4517
all 4735
all 4736
s 1463
* 4738 5
s 4739
= 752 4740
imp 4741 89
all 4742
imp 4743 89
* 1 4740
+ 4745 127
= 17 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4744 4751
imp 4752 89
imp 4753 89
imp 4737 4754
imp 4755 89
imp 4756 89
imp 262 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 1267
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 4566
imp 4771 89
imp 4772 89
imp 4730 4773
imp 4774 89
imp 4775 89
imp 4729 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4488 4781
= 810 0
imp 4579 4783
imp 4784 89
imp 4782 4785
imp 4786 89
imp 4787 89
imp 4728 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
+ 4636 1
* 51 606
s 4795
= 4794 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 1425
= 777 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
+ 4738 1
* 51 282
s 4811
= 4810 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 1463
= 599 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
+ 1425 1463
s 4826
+ 4827 1
* 51 127
s 4829
= 4828 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 4826
= 142 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
= 319 249
imp 4844 89
all 4845
imp 4846 89
+ 254 0
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4847 4853
imp 4854 89
* 1435 606
s 4856
= 319 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 0
= 777 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
* 1435 282
s 4871
= 319 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 0
= 599 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
* 1435 127
s 4886
= 319 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 0
= 142 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
+ 1472 1
= 4901 1437
imp 4902 89
all 4903
imp 4904 89
+ 1442 1471
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4905 4911
imp 4912 89
= 1433 4445
imp 4914 89
all 4915
imp 4916 89
* 650 1471
s 4918
= 649 4919
imp 4920 89
all 4921
imp 4922 89
* 1 4919
+ 4924 142
= 1434 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4923 4930
imp 4931 89
* 650 1423
s 4933
= 752 4934
imp 4935 89
all 4936
imp 4937 89
* 1 4934
+ 4939 127
= 1532 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4938 4945
imp 4946 89
* 650 777
s 4948
= 184 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 17
= 810 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
* 650 599
s 4963
= 7 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 5
= 606 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
v n28
= 4978 0
= 606 0
imp 4979 4980
v n29
= 319 4982
imp 4983 89
all 4984
imp 4985 89
v n30
= 7 4987
imp 4988 89
all 4989
imp 4990 89
* 4982 777
+ 4992 1
= 4993 1471
imp 4994 89
imp 4991 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 4986 5000
imp 5001 89
imp 4981 5002
imp 5003 89
= 599 0
imp 4979 5005
* 4982 606
+ 5007 1
= 5008 1532
imp 5009 89
imp 4991 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4986 5015
imp 5016 89
imp 5006 5017
imp 5018 89
imp 4979 2795
* 4982 599
+ 5021 1
= 5022 1423
imp 5023 89
imp 4991 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 4986 5029
imp 5030 89
imp 5020 5031
imp 5032 89
= 184 4599
imp 5034 89
all 5035
imp 5036 89
v n33
* 5 5038
s 5039
+ 5040 1
= 5041 288
imp 5042 89
all 5043
imp 5044 89
+ 293 5039
= 142 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5045 5051
imp 5052 89
imp 281 5053
imp 5037 5054
all 5055
all 5056
+ 876 1
s 4636
* 5059 5
s 5060
= 5058 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 599
= 17 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 5074 89
imp 5057 5075
imp 5076 89
imp 5077 89
imp 262 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 752 142
imp 5087 89
all 5088
imp 5089 89
* 127 606
+ 5091 17
v n27
= 5092 5093
imp 5094 89
imp 5090 5095
imp 5096 89
* 127 599
+ 5098 5
v n26
= 5099 5100
imp 5101 89
imp 2634 5102
imp 5103 89
+ 884 1
+ 5093 5100
= 5105 5106
imp 5107 89
imp 2545 5108
imp 5109 89
s 2895
+ 5111 1
= 5112 142
imp 5113 89
all 5114
imp 5115 89
imp 5116 1415
= 143 2895
imp 5118 89
all 5119
imp 5120 89
= 142 51
imp 5121 5122
+ 1575 1
s 1435
* 5125 4437
s 5126
= 5124 5127
imp 5128 89
all 5129
imp 5130 89
v n21
* 1 5127
+ 5133 777
= 5132 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5131 5139
imp 5140 89
* 5125 4445
s 5142
= 1410 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 606
= 4591 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
* 5125 4420
s 5157
= 5058 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 599
= 4425 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
+ 810 282
s 5172
+ 5173 1
* 5125 1463
s 5175
= 5174 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 5172
= 1425 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 89
imp 5171 5190
imp 5191 89
imp 5192 89
imp 5156 5193
imp 5194 89
imp 5195 89
imp 5141 5196
imp 5197 89
imp 5198 89
imp 5123 5199
imp 5200 89
imp 5201 89
imp 5117 5202
imp 5203 89
imp 5204 89
imp 5110 5205
imp 5206 89
imp 5207 89
imp 5104 5208
imp 5209 89
imp 5210 89
imp 5097 5211
imp 5212 89
imp 5213 89
imp 5086 5214
imp 5215 89
imp 5216 89
imp 5033 5217
imp 5218 89
imp 5219 89
imp 5019 5220
imp 5221 89
imp 5222 89
imp 5004 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 4977 5249
imp 4962 5250
imp 4947 5251
imp 4932 5252
imp 4917 5253
all 5254
all 5255
all 5256
all 5257
all 5258
+ 1793 1532
= 5260 777
imp 5259 5261
imp 4913 5262
imp 4900 5263
imp 4885 5264
imp 4870 5265
imp 4855 5266
imp 4843 5267
imp 4825 5268
imp 4809 5269
imp 4793 5270
imp 4691 5271
imp 4590 5272
imp 4436 5273
all 5274
all 5275
all 5276
all 5277
all 5278
all 5279
all 5280
all 5281
all 5282
all 5283
all 5284
all 5285
all 5286
all 5287
all 5288
all 5289
= 247 1425
imp 5291 89
all 5292
imp 5293 89
= 59 4420
imp 5295 89
all 5296
imp 5297 89
= 1 1425
imp 1122 5299
imp 5298 5300
all 5301
imp 5302 89
imp 5294 5303
imp 5304 89
s 1633
+ 5306 1
= 5307 1434
imp 5308 89
all 5309
imp 5310 89
imp 5311 4783
+ 1434 1
= 5313 1633
imp 5314 89
all 5315
imp 5316 89
+ 4420 127
+ 4425 4420
= 5318 5319
v n22
+ 5321 5132
= 184 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 939
all 5327
all 5328
s 4692
* 5330 5
s 5331
= 1433 5332
imp 5333 89
all 5334
imp 5335 89
* 1 5332
+ 5337 282
= 17 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5336 5343
imp 5344 89
imp 5345 89
imp 5329 5346
imp 5347 89
imp 5348 89
imp 262 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
= 184 5132
imp 5358 89
all 5359
imp 5360 89
imp 5361 939
all 5362
all 5363
s 4591
* 5365 5
s 5366
= 649 5367
imp 5368 89
all 5369
imp 5370 89
* 1 5367
+ 5372 142
= 17 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5371 5378
imp 5379 89
imp 5380 89
imp 5364 5381
imp 5382 89
imp 5383 89
imp 262 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
* 59 1434
= 5393 17
imp 5394 89
imp 1242 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5400 89
imp 5357 5401
imp 5402 89
imp 5403 89
imp 5320 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5317 5418
imp 5419 89
imp 5312 5420
imp 5421 89
+ 4420 1
= 5423 51
imp 5424 89
all 5425
imp 5426 89
imp 5427 4783
imp 4681 4783
* 5 5132
s 5430
+ 5431 1
= 5432 288
imp 5433 89
all 5434
imp 5435 89
+ 293 5430
= 142 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5436 5442
imp 5443 89
imp 281 5444
imp 1429 5445
all 5446
all 5447
= 752 1437
imp 5449 89
all 5450
imp 5451 89
+ 1442 127
= 17 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 89
imp 5448 5461
imp 5462 89
imp 5463 89
imp 262 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
= 64 1532
imp 5473 89
imp 5472 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 4681 89
* 4420 1
= 5481 5
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5480 5486
imp 4424 5487
imp 5488 89
imp 5479 5489
imp 5490 89
imp 5491 89
imp 5429 5492
imp 5493 89
imp 5494 89
imp 5428 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5305 5500
imp 5305 89
= 777 0
imp 5502 5503
imp 5504 89
imp 5501 5505
imp 5506 89
= 4810 4796
imp 5508 89
all 5509
imp 5510 89
+ 4801 1463
= 777 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5511 5517
imp 5518 89
+ 1435 1
= 5520 4812
imp 5521 89
all 5522
imp 5523 89
+ 4817 1434
= 599 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
= 5307 4830
imp 5533 89
all 5534
imp 5535 89
+ 4835 1633
= 142 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
* 1472 606
s 5545
= 319 5546
imp 5547 89
all 5548
imp 5549 89
* 1 5546
+ 5551 0
= 777 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5550 5557
imp 5558 89
* 1472 282
s 5560
= 319 5561
imp 5562 89
all 5563
imp 5564 89
* 1 5561
+ 5566 0
= 599 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5565 5572
imp 5573 89
* 1472 127
s 5575
= 319 5576
imp 5577 89
all 5578
imp 5579 89
* 1 5576
+ 5581 0
= 142 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
+ 1677 1
= 5590 1474
imp 5591 89
all 5592
imp 5593 89
+ 1479 1532
= 17 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
= 1433 4425
imp 5603 89
all 5604
imp 5605 89
= 5093 0
imp 5607 4980
= 319 4978
imp 5609 89
all 5610
imp 5611 89
= 7 4982
imp 5613 89
all 5614
imp 5615 89
* 4978 777
+ 5617 1
= 5618 1471
imp 5619 89
imp 5616 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5612 5625
imp 5626 89
imp 5608 5627
imp 5628 89
imp 5607 5005
* 4978 606
+ 5631 1
= 5632 1532
imp 5633 89
imp 5616 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5612 5639
imp 5640 89
imp 5630 5641
imp 5642 89
imp 5607 2795
* 4978 599
+ 5645 1
= 5646 1423
imp 5647 89
imp 5616 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5612 5653
imp 5654 89
imp 5644 5655
imp 5656 89
v n32
* 5 5658
s 5659
+ 5660 1
= 5661 288
imp 5662 89
all 5663
imp 5664 89
+ 293 5659
= 142 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 281 5673
imp 5037 5674
all 5675
all 5676
imp 5677 5075
imp 5678 89
imp 5679 89
imp 262 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
= 5092 5100
imp 5689 89
imp 5090 5690
imp 5691 89
v n25
= 5099 5693
imp 5694 89
imp 2634 5695
imp 5696 89
+ 5100 5693
= 5105 5698
imp 5699 89
imp 2545 5700
imp 5701 89
imp 5702 5205
imp 5703 89
imp 5704 89
imp 5697 5705
imp 5706 89
imp 5707 89
imp 5692 5708
imp 5709 89
imp 5710 89
imp 5688 5711
imp 5712 89
imp 5713 89
imp 5657 5714
imp 5715 89
imp 5716 89
imp 5643 5717
imp 5718 89
imp 5719 89
imp 5629 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 4977 5746
imp 4962 5747
imp 4947 5748
imp 4932 5749
imp 5606 5750
all 5751
all 5752
all 5753
all 5754
all 5755
= 777 1423
imp 5756 5757
imp 5602 5758
imp 5589 5759
imp 5574 5760
imp 5559 5761
imp 4855 5762
imp 5544 5763
imp 5532 5764
imp 5519 5765
imp 5507 5766
imp 5422 5767
imp 5305 5768
all 5769
all 5770
all 5771
all 5772
all 5773
all 5774
all 5775
all 5776
all 5777
all 5778
all 5779
all 5780
all 5781
all 5782
all 5783
imp 5784 89
imp 803 5785
imp 5786 89
imp 5787 89
imp 1004 5788
imp 5789 89
hyp
mp 923 5791 5791
mp 1004 5791 5791
mp 803 5791 5791
mp 5784 5794 5791
intro 5795
mp 5787 5793 5796
intro 5797
mp 5790 5792 5798
intro 5799
intro 5800
imp 4493 1028
imp 1212 4517
all 5803
all 5804
imp 5805 1231
imp 5806 89
imp 5807 89
imp 262 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 1267
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 4566
imp 5822 89
imp 5823 89
imp 1251 5824
imp 5825 89
imp 5826 89
imp 5802 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 4488 5832
imp 4579 1026
imp 5834 89
imp 5833 5835
imp 5836 89
imp 5837 89
imp 4473 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
= 752 5367
imp 5846 89
all 5847
imp 5848 89
+ 5372 127
= 17 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5849 5855
imp 5856 89
imp 5857 89
imp 5364 5858
imp 5859 89
imp 5860 89
imp 262 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 1294
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
spec 1303 1434 5791
spec 5877 1463 5878
= 810 1532
= 59 4591
imp 5881 89
all 5882
imp 5883 89
= 1 4445
imp 1122 5885
imp 5884 5886
all 5887
imp 5888 89
imp 4557 5889
imp 5890 89
+ 4591 1
= 5892 51
imp 5893 89
all 5894
imp 5895 89
imp 5896 1028
v n24
* 5 5898
s 5899
+ 5900 1
= 5901 288
imp 5902 89
all 5903
imp 5904 89
+ 293 5899
= 142 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 281 5913
imp 1212 5914
all 5915
all 5916
imp 5917 1231
imp 5918 89
imp 5919 89
imp 262 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 1267
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
= 247 4591
imp 5934 89
all 5935
imp 5936 89
* 4591 1
= 5938 5
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 1273 5943
imp 5937 5944
imp 5945 89
imp 5933 5946
imp 5947 89
imp 5948 89
imp 1251 5949
imp 5950 89
imp 5951 89
imp 5897 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5891 5957
imp 5891 89
imp 5959 1026
imp 5960 89
imp 5958 5961
imp 5962 89
imp 5963 89
imp 4473 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
spec 5877 1425 5878
= 1423 1471
= 752 5332
imp 5974 89
all 5975
imp 5976 89
+ 5337 127
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5977 5983
imp 5984 89
imp 5985 89
imp 5329 5986
imp 5987 89
imp 5988 89
imp 262 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
= 59 4437
imp 5998 89
all 5999
imp 6000 89
= 1 4591
imp 1122 6002
imp 6001 6003
all 6004
imp 6005 89
imp 5937 6006
imp 6007 89
+ 4437 1
= 6009 51
imp 6010 89
all 6011
imp 6012 89
imp 6013 1028
* 5 5693
s 6015
+ 6016 1
= 6017 288
imp 6018 89
all 6019
imp 6020 89
+ 293 6015
= 142 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 281 6029
imp 1212 6030
all 6031
all 6032
imp 6033 1231
imp 6034 89
imp 6035 89
imp 262 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 1267
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
= 247 4437
imp 6050 89
all 6051
imp 6052 89
* 4437 1
= 6054 5
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 1273 6059
imp 6053 6060
imp 6061 89
imp 6049 6062
imp 6063 89
imp 6064 89
imp 1251 6065
imp 6066 89
imp 6067 89
imp 6014 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6008 6073
imp 6008 89
imp 6075 1026
imp 6076 89
imp 6074 6077
imp 6078 89
imp 6079 89
imp 5997 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
+ 4501 5321
= 184 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 939
all 6093
all 6094
+ 5132 4437
s 6096
* 6097 5
s 6098
= 752 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 127
= 17 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
imp 6112 89
imp 6095 6113
imp 6114 89
imp 6115 89
imp 262 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 1294
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
spec 1303 4826 5791
spec 6132 4420 6133
= 1532 1434
= 184 5321
imp 6136 89
all 6137
imp 6138 89
imp 6139 939
all 6140
all 6141
s 4437
* 6143 5
s 6144
= 752 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 127
= 17 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
imp 6158 89
imp 6142 6159
imp 6160 89
imp 6161 89
imp 262 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6013 1415
imp 1571 6030
all 6172
all 6173
imp 6174 3369
imp 6175 89
imp 6176 89
imp 262 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 1267
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 6062
imp 6191 89
imp 6192 89
imp 3389 6193
imp 6194 89
imp 6195 89
imp 6171 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6008 6201
imp 6075 1135
imp 6203 89
imp 6202 6204
imp 6205 89
imp 6206 89
imp 6170 6207
imp 6208 89
imp 6209 89
all 6210
= 1471 1463
= 59 5132
imp 6213 89
all 6214
imp 6215 89
= 1 4437
imp 1122 6217
imp 6216 6218
all 6219
imp 6220 89
imp 6053 6221
imp 6222 89
+ 5132 1
= 6224 51
imp 6225 89
all 6226
imp 6227 89
imp 6228 1415
* 5 5100
s 6230
+ 6231 1
= 6232 288
imp 6233 89
all 6234
imp 6235 89
+ 293 6230
= 142 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 281 6244
imp 1571 6245
all 6246
all 6247
imp 6248 3369
imp 6249 89
imp 6250 89
imp 262 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 1267
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
= 247 5132
imp 6265 89
all 6266
imp 6267 89
* 5132 1
= 6269 5
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 1273 6274
imp 6268 6275
imp 6276 89
imp 6264 6277
imp 6278 89
imp 6279 89
imp 3389 6280
imp 6281 89
imp 6282 89
imp 6229 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6223 6288
imp 6223 89
imp 6290 1135
imp 6291 89
imp 6289 6292
imp 6293 89
imp 6294 89
imp 6170 6295
imp 6296 89
imp 6297 89
all 6298
= 1434 1425
+ 5898 4501
= 184 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 939
all 6306
all 6307
s 5322
* 6309 5
s 6310
= 752 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 127
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
imp 6324 89
imp 6308 6325
imp 6326 89
imp 6327 89
imp 262 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
= 59 5321
imp 6337 89
all 6338
imp 6339 89
= 1 5132
imp 1122 6341
imp 6340 6342
all 6343
imp 6344 89
imp 6268 6345
imp 6346 89
+ 5321 1
= 6348 51
imp 6349 89
all 6350
imp 6351 89
imp 6352 1415
* 5 5093
s 6354
+ 6355 1
= 6356 288
imp 6357 89
all 6358
imp 6359 89
+ 293 6354
= 142 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 281 6368
imp 1571 6369
all 6370
all 6371
imp 6372 3369
imp 6373 89
imp 6374 89
imp 262 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 1267
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
= 247 5321
imp 6389 89
all 6390
imp 6391 89
* 5321 1
= 6393 5
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 1273 6398
imp 6392 6399
imp 6400 89
imp 6388 6401
imp 6402 89
imp 6403 89
imp 3389 6404
imp 6405 89
imp 6406 89
imp 6353 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6347 6412
imp 6347 89
imp 6414 1135
imp 6415 89
imp 6413 6416
imp 6417 89
imp 6418 89
imp 6336 6419
imp 6420 89
imp 6421 89
all 6422
= 1463 4420
= 59 4501
imp 6425 89
all 6426
imp 6427 89
= 1 5321
imp 1122 6429
imp 6428 6430
all 6431
imp 6432 89
imp 6392 6433
imp 6434 89
+ 4501 1
= 6436 51
imp 6437 89
all 6438
imp 6439 89
imp 6440 1026
* 4425 142
= 6442 0
imp 6443 1026
* 5 4978
s 6445
+ 6446 1
= 6447 288
imp 6448 89
all 6449
imp 6450 89
+ 293 6445
= 142 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6451 6457
imp 6458 89
imp 281 6459
imp 1033 6460
all 6461
all 6462
imp 6463 1068
imp 6464 89
imp 6465 89
imp 262 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
* 4445 282
= 64 6475
imp 6476 89
imp 6474 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
= 247 4501
imp 6483 89
all 6484
imp 6485 89
imp 6443 89
* 4501 1
= 6488 5
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6487 6493
imp 6486 6494
imp 6495 89
imp 6482 6496
imp 6497 89
imp 6498 89
imp 6444 6499
imp 6500 89
imp 6501 89
imp 6441 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6435 6507
imp 6435 89
imp 6509 206
imp 6510 89
imp 6508 6511
imp 6512 89
imp 6513 89
all 6514
= 6475 0
imp 6516 1026
* 4591 599
= 64 6518
imp 6519 89
imp 1166 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6516 89
imp 6526 1183
imp 1177 6527
imp 6528 89
imp 6525 6529
imp 6530 89
imp 6531 89
imp 6517 6532
imp 6533 89
imp 6534 89
imp 1134 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 1129 6540
imp 6541 1201
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
* 1425 17
spec 1207 6547 5791
spec 6546 4437 6548
= 1425 4425
imp 6440 2795
* 6442 127
= 6552 0
imp 6553 2795
imp 1536 6460
all 6555
all 6556
= 752 1542
imp 6558 89
all 6559
imp 6560 89
+ 1547 127
= 17 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 89
imp 6557 6570
imp 6571 89
imp 6572 89
imp 262 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
* 6475 142
= 64 6582
imp 6583 89
imp 6581 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6553 89
imp 6590 6493
imp 6486 6591
imp 6592 89
imp 6589 6593
imp 6594 89
imp 6595 89
imp 6554 6596
imp 6597 89
imp 6598 89
imp 6551 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6435 6604
imp 6509 1415
imp 6606 89
imp 6605 6607
imp 6608 89
+ 1617 1425
+ 1617 4425
= 6610 6611
+ 1 4420
+ 1 4445
= 6613 6614
= 4420 4445
imp 6615 6616
+ 1 4425
= 6618 13
= 4425 5
imp 6619 6620
all 6621
spec 46 1425 5791
spec 6622 4425 6623
spec 6617 1617 6624
+ 2908 4420
= 6626 1
+ 1425 599
+ 6628 282
+ 4420 606
+ 6630 599
= 6631 1
+ 1 282
+ 5 599
= 6634 1
+ 2908 4445
= 1 6636
= 1433 5898
imp 6638 89
all 6639
imp 6640 89
* 650 4591
s 6642
= 649 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 142
= 4437 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
* 650 4425
s 6657
= 752 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 127
= 4445 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
* 650 1425
s 6672
= 184 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 17
= 4420 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
* 650 1434
s 6687
= 7 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 5
= 1463 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
v n34
= 6702 0
imp 6703 4980
v n35
= 319 6705
imp 6706 89
all 6707
imp 6708 89
v n36
= 7 6710
imp 6711 89
all 6712
imp 6713 89
* 6705 777
+ 6715 1
= 6716 1471
imp 6717 89
imp 6714 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6709 6723
imp 6724 89
imp 6704 6725
imp 6726 89
imp 6703 5005
* 6705 606
+ 6729 1
= 6730 1532
imp 6731 89
imp 6714 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6709 6737
imp 6738 89
imp 6728 6739
imp 6740 89
imp 6703 2795
* 6705 599
+ 6743 1
= 6744 1423
imp 6745 89
imp 6714 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6709 6751
imp 6752 89
imp 6742 6753
imp 6754 89
v n39
* 5 6756
s 6757
+ 6758 1
= 6759 288
imp 6760 89
all 6761
imp 6762 89
+ 293 6757
= 142 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
imp 281 6771
imp 5037 6772
all 6773
all 6774
imp 6775 5075
imp 6776 89
imp 6777 89
imp 262 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
= 5092 5038
imp 6787 89
imp 5090 6788
imp 6789 89
= 5099 5658
imp 6791 89
imp 2634 6792
imp 6793 89
+ 5038 5658
= 5105 6795
imp 6796 89
imp 2545 6797
imp 6798 89
* 5125 5093
s 6800
= 5124 6801
imp 6802 89
all 6803
imp 6804 89
* 1 6801
+ 6806 777
= 4978 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6805 6812
imp 6813 89
* 5125 5693
s 6815
= 1410 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 606
= 5100 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
* 5125 4501
s 6830
= 5058 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 599
= 5898 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
* 5125 5132
s 6845
= 5174 6846
imp 6847 89
all 6848
imp 6849 89
* 1 6846
+ 6851 5172
= 5321 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
imp 6859 89
imp 6844 6860
imp 6861 89
imp 6862 89
imp 6829 6863
imp 6864 89
imp 6865 89
imp 6814 6866
imp 6867 89
imp 6868 89
imp 5123 6869
imp 6870 89
imp 6871 89
imp 5117 6872
imp 6873 89
imp 6874 89
imp 6799 6875
imp 6876 89
imp 6877 89
imp 6794 6878
imp 6879 89
imp 6880 89
imp 6790 6881
imp 6882 89
imp 6883 89
imp 6786 6884
imp 6885 89
imp 6886 89
imp 6755 6887
imp 6888 89
imp 6889 89
imp 6741 6890
imp 6891 89
imp 6892 89
imp 6727 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6701 6919
imp 6686 6920
imp 6671 6921
imp 6656 6922
imp 6641 6923
all 6924
all 6925
all 6926
all 6927
all 6928
+ 4446 1
* 5365 777
s 6931
= 6930 6932
imp 6933 89
all 6934
imp 6935 89
* 1 6932
+ 6937 4445
= 810 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6936 6943
imp 6944 89
* 5365 1423
s 6946
= 319 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 0
= 1532 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
* 5365 1471
s 6961
= 319 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 0
= 1434 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
* 5365 1463
s 6976
= 319 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 0
= 1425 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
* 51 777
s 6991
= 319 6992
imp 6993 89
all 6994
imp 6995 89
* 1 6992
+ 6997 0
= 810 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6996 7003
imp 7004 89
+ 6097 1
* 51 1423
s 7007
= 7006 7008
imp 7009 89
all 7010
imp 7011 89
* 1 7008
+ 7013 6096
= 1532 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7012 7019
imp 7020 89
+ 6143 1
* 51 1471
s 7023
= 7022 7024
imp 7025 89
all 7026
imp 7027 89
* 1 7024
+ 7029 4437
= 1434 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7028 7035
imp 7036 89
s 5132
+ 7038 1
* 51 1463
s 7040
= 7039 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5132
= 1425 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
= 184 5698
imp 7055 89
all 7056
imp 7057 89
imp 7058 939
all 7059
all 7060
s 6301
* 7062 5
s 7063
= 752 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 127
= 17 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
imp 7077 89
imp 7061 7078
imp 7079 89
imp 7080 89
imp 262 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
= 59 5898
imp 7090 89
all 7091
imp 7092 89
= 1 4501
imp 1122 7094
imp 7093 7095
all 7096
imp 7097 89
imp 6486 7098
imp 7099 89
+ 5898 1
= 7101 51
imp 7102 89
all 7103
imp 7104 89
imp 7105 5005
imp 1026 5005
= 184 1471
imp 7108 89
all 7109
imp 7110 89
* 5 4982
s 7112
+ 7113 1
= 7114 288
imp 7115 89
all 7116
imp 7117 89
+ 293 7112
= 142 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 281 7126
imp 7111 7127
all 7128
all 7129
* 3435 5
s 7131
= 752 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 127
= 17 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
imp 7145 89
imp 7130 7146
imp 7147 89
imp 7148 89
imp 262 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 1267
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
= 247 5898
imp 7163 89
all 7164
imp 7165 89
* 5898 1
= 7167 5
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 1273 7172
imp 7166 7173
imp 7174 89
imp 7162 7175
imp 7176 89
imp 7177 89
imp 7107 7178
imp 7179 89
imp 7180 89
imp 7106 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7100 7186
imp 7100 89
imp 7188 2795
imp 7189 89
imp 7187 7190
imp 7191 89
imp 7192 89
imp 7089 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
= 184 5693
imp 7199 89
all 7200
imp 7201 89
imp 7202 939
all 7203
all 7204
s 4501
* 7206 5
s 7207
= 752 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 127
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
imp 7221 89
imp 7205 7222
imp 7223 89
imp 7224 89
imp 262 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7105 4980
imp 1026 4980
imp 1673 7127
all 7236
all 7237
= 752 1679
imp 7239 89
all 7240
imp 7241 89
+ 1684 127
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 89
imp 7238 7251
imp 7252 89
imp 7253 89
imp 262 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 1267
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 7175
imp 7268 89
imp 7269 89
imp 7235 7270
imp 7271 89
imp 7272 89
imp 7234 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7100 7278
imp 7188 5005
imp 7280 89
imp 7279 7281
imp 7282 89
imp 7283 89
imp 7233 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
= 184 5100
imp 7290 89
all 7291
imp 7292 89
imp 7293 939
all 7294
all 7295
s 5898
* 7297 5
s 7298
= 752 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 127
= 17 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
imp 7312 89
imp 7296 7313
imp 7314 89
imp 7315 89
imp 262 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7105 5503
imp 1026 5503
imp 1467 7127
all 7327
all 7328
= 752 1474
imp 7330 89
all 7331
imp 7332 89
+ 1479 127
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 89
imp 7329 7342
imp 7343 89
imp 7344 89
imp 262 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 1267
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 7175
imp 7359 89
imp 7360 89
imp 7326 7361
imp 7362 89
imp 7363 89
imp 7325 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7100 7369
imp 7188 4980
imp 7371 89
imp 7370 7372
imp 7373 89
imp 7374 89
imp 7324 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
= 184 5093
imp 7381 89
all 7382
imp 7383 89
imp 7384 939
all 7385
all 7386
s 5693
* 7388 5
s 7389
= 752 7390
imp 7391 89
all 7392
imp 7393 89
* 1 7390
+ 7395 127
= 17 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7394 7401
imp 7402 89
imp 7403 89
imp 7387 7404
imp 7405 89
imp 7406 89
imp 262 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
= 59 5693
imp 7416 89
all 7417
imp 7418 89
= 1 5898
imp 1122 7420
imp 7419 7421
all 7422
imp 7423 89
imp 7166 7424
imp 7425 89
+ 5693 1
= 7427 51
imp 7428 89
all 7429
imp 7430 89
imp 7431 4783
imp 1026 4783
* 5 4987
s 7434
+ 7435 1
= 7436 288
imp 7437 89
all 7438
imp 7439 89
+ 293 7434
= 142 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 281 7448
imp 1429 7449
all 7450
all 7451
imp 7452 5461
imp 7453 89
imp 7454 89
imp 262 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 1267
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
= 247 5693
imp 7469 89
all 7470
imp 7471 89
* 5693 1
= 7473 5
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 1273 7478
imp 7472 7479
imp 7480 89
imp 7468 7481
imp 7482 89
imp 7483 89
imp 7433 7484
imp 7485 89
imp 7486 89
imp 7432 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7426 7492
imp 7426 89
imp 7494 5503
imp 7495 89
imp 7493 7496
imp 7497 89
imp 7498 89
imp 7415 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7431 5503
imp 1467 7449
all 7506
all 7507
imp 7508 7342
imp 7509 89
imp 7510 89
imp 262 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 1267
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 7481
imp 7525 89
imp 7526 89
imp 7326 7527
imp 7528 89
imp 7529 89
imp 7505 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7426 7535
imp 7494 4980
imp 7537 89
imp 7536 7538
imp 7539 89
imp 7540 89
imp 7324 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
= 184 5106
imp 7547 89
all 7548
imp 7549 89
imp 7550 939
all 7551
all 7552
+ 5693 5898
s 7554
* 7555 5
s 7556
= 752 7557
imp 7558 89
all 7559
imp 7560 89
* 1 7557
+ 7562 127
= 17 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7561 7568
imp 7569 89
imp 7570 89
imp 7553 7571
imp 7572 89
imp 7573 89
imp 262 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7431 4980
imp 1673 7449
all 7584
all 7585
imp 7586 7251
imp 7587 89
imp 7588 89
imp 262 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 1267
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 7481
imp 7603 89
imp 7604 89
imp 7235 7605
imp 7606 89
imp 7607 89
imp 7583 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7426 7613
imp 7494 5005
imp 7615 89
imp 7614 7616
imp 7617 89
imp 7618 89
imp 7582 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
s 5321
+ 7625 1
* 51 1425
s 7627
= 7626 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 5321
= 4420 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
* 51 1434
s 7642
= 7039 7643
imp 7644 89
all 7645
imp 7646 89
* 1 7643
+ 7648 5132
= 1463 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7647 7654
imp 7655 89
+ 6309 1
* 51 1532
s 7658
= 7657 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 5322
= 1471 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
= 1423 4848
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 4847 7677
imp 7678 89
* 6143 1425
s 7680
= 319 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 0
= 4420 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
* 6143 1434
s 7695
= 319 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 0
= 1463 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
* 6143 1532
s 7710
= 319 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 0
= 1471 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
+ 5365 1
= 7725 6145
imp 7726 89
all 7727
imp 7728 89
+ 6150 4591
= 1423 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7729 7735
imp 7736 89
= 1433 5693
imp 7738 89
all 7739
imp 7740 89
* 650 4437
s 7742
= 649 7743
imp 7744 89
all 7745
imp 7746 89
* 1 7743
+ 7748 142
= 5132 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7747 7754
imp 7755 89
* 650 4445
s 7757
= 752 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 127
= 4591 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
* 650 4420
s 7772
= 184 7773
imp 7774 89
all 7775
imp 7776 89
* 1 7773
+ 7778 17
= 4425 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7777 7784
imp 7785 89
= 1425 4970
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 4968 7791
imp 7792 89
= 6705 0
imp 7794 4980
= 319 6710
imp 7796 89
all 7797
imp 7798 89
v n37
= 7 7800
imp 7801 89
all 7802
imp 7803 89
* 6710 777
+ 7805 1
= 7806 1471
imp 7807 89
imp 7804 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7799 7813
imp 7814 89
imp 7795 7815
imp 7816 89
imp 7794 5005
* 6710 606
+ 7819 1
= 7820 1532
imp 7821 89
imp 7804 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7799 7827
imp 7828 89
imp 7818 7829
imp 7830 89
imp 7794 2795
* 6710 599
+ 7833 1
= 7834 1423
imp 7835 89
imp 7804 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7799 7841
imp 7842 89
imp 7832 7843
imp 7844 89
v n40
* 5 7846
s 7847
+ 7848 1
= 7849 288
imp 7850 89
all 7851
imp 7852 89
+ 293 7847
= 142 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 281 7861
imp 5037 7862
all 7863
all 7864
imp 7865 5075
imp 7866 89
imp 7867 89
imp 262 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
= 5092 6702
imp 7877 89
imp 5090 7878
imp 7879 89
= 5099 5038
imp 7881 89
imp 2634 7882
imp 7883 89
+ 6702 5038
= 5105 7885
imp 7886 89
imp 2545 7887
imp 7888 89
* 5125 4978
s 7890
= 5124 7891
imp 7892 89
all 7893
imp 7894 89
* 1 7891
+ 7896 777
= 4982 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7895 7902
imp 7903 89
* 5125 5100
s 7905
= 1410 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 606
= 5093 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
* 5125 5898
s 7920
= 5058 7921
imp 7922 89
all 7923
imp 7924 89
* 1 7921
+ 7926 599
= 5693 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
= 4501 5182
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 5180 7939
imp 7940 89
imp 7941 89
imp 7934 7942
imp 7943 89
imp 7944 89
imp 7919 7945
imp 7946 89
imp 7947 89
imp 7904 7948
imp 7949 89
imp 7950 89
imp 5123 7951
imp 7952 89
imp 7953 89
imp 5117 7954
imp 7955 89
imp 7956 89
imp 7889 7957
imp 7958 89
imp 7959 89
imp 7884 7960
imp 7961 89
imp 7962 89
imp 7880 7963
imp 7964 89
imp 7965 89
imp 7876 7966
imp 7967 89
imp 7968 89
imp 7845 7969
imp 7970 89
imp 7971 89
imp 7831 7972
imp 7973 89
imp 7974 89
imp 7817 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 7793 8001
imp 7786 8002
imp 7771 8003
imp 7756 8004
imp 7741 8005
all 8006
all 8007
all 8008
all 8009
all 8010
= 6636 282
imp 8011 8012
imp 7737 8013
imp 7724 8014
imp 7709 8015
imp 7694 8016
imp 7679 8017
imp 7672 8018
imp 7656 8019
imp 7641 8020
imp 7624 8021
imp 7546 8022
imp 7504 8023
imp 7100 8024
= 184 4978
imp 8026 89
all 8027
imp 8028 89
imp 8029 939
all 8030
all 8031
s 5100
* 8033 5
s 8034
= 752 8035
imp 8036 89
all 8037
imp 8038 89
* 1 8035
+ 8040 127
= 17 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8039 8046
imp 8047 89
imp 8048 89
imp 8032 8049
imp 8050 89
imp 8051 89
imp 262 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
= 59 5100
imp 8061 89
all 8062
imp 8063 89
= 1 5693
imp 1122 8065
imp 8064 8066
all 8067
imp 8068 89
imp 7472 8069
imp 8070 89
+ 5100 1
= 8072 51
imp 8073 89
all 8074
imp 8075 89
imp 8076 4681
v n31
* 5 8078
s 8079
+ 8080 1
= 8081 288
imp 8082 89
all 8083
imp 8084 89
+ 293 8079
= 142 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 281 8093
imp 4734 8094
all 8095
all 8096
imp 8097 4754
imp 8098 89
imp 8099 89
imp 262 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 1267
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
= 247 5100
imp 8114 89
all 8115
imp 8116 89
* 5100 1
= 8118 5
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 1273 8123
imp 8117 8124
imp 8125 89
imp 8113 8126
imp 8127 89
imp 8128 89
imp 4730 8129
imp 8130 89
imp 8131 89
imp 8077 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8071 8137
imp 8071 89
imp 8139 4783
imp 8140 89
imp 8138 8141
imp 8142 89
imp 8143 89
imp 8060 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8076 4783
imp 1429 8094
all 8151
all 8152
imp 8153 5461
imp 8154 89
imp 8155 89
imp 262 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 1267
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 8126
imp 8170 89
imp 8171 89
imp 7433 8172
imp 8173 89
imp 8174 89
imp 8150 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8071 8180
imp 8139 5503
imp 8182 89
imp 8181 8183
imp 8184 89
imp 8185 89
imp 7415 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
+ 4978 5093
= 184 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 939
all 8197
all 8198
s 5698
* 8200 5
s 8201
= 752 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 127
= 17 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 8215 89
imp 8199 8216
imp 8217 89
imp 8218 89
imp 262 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8076 5503
imp 1467 8094
all 8229
all 8230
imp 8231 7342
imp 8232 89
imp 8233 89
imp 262 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 1267
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 8126
imp 8248 89
imp 8249 89
imp 7326 8250
imp 8251 89
imp 8252 89
imp 8228 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8071 8258
imp 8139 4980
imp 8260 89
imp 8259 8261
imp 8262 89
imp 8263 89
imp 8227 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
+ 7206 1
* 51 4420
s 8271
= 8270 8272
imp 8273 89
all 8274
imp 8275 89
* 1 8272
+ 8277 4501
= 4425 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8276 8283
imp 8284 89
= 7626 7041
imp 8286 89
all 8287
imp 8288 89
+ 7046 5321
= 1425 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
s 6088
+ 8298 1
= 8299 7024
imp 8300 89
all 8301
imp 8302 89
+ 7029 6088
= 1434 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
* 7038 4420
s 8312
= 319 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 0
= 4425 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
* 7038 1463
s 8327
= 319 8328
imp 8329 89
all 8330
imp 8331 89
* 1 8328
+ 8333 0
= 1425 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
* 7038 1471
s 8342
= 319 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 0
= 1434 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
* 7038 5
s 8357
= 7022 8358
imp 8359 89
all 8360
imp 8361 89
* 1 8358
+ 8363 4437
= 17 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8362 8369
imp 8370 89
= 1433 5100
imp 8372 89
all 8373
imp 8374 89
* 650 5132
s 8376
= 649 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 142
= 5321 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
= 752 6643
imp 8391 89
all 8392
imp 8393 89
+ 6648 127
= 4437 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
= 184 6658
imp 8403 89
all 8404
imp 8405 89
+ 6663 17
= 4445 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8406 8412
imp 8413 89
= 6710 0
imp 8415 4980
= 319 7800
imp 8417 89
all 8418
imp 8419 89
v n38
= 7 8421
imp 8422 89
all 8423
imp 8424 89
* 7800 777
+ 8426 1
= 8427 1471
imp 8428 89
imp 8425 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8420 8434
imp 8435 89
imp 8416 8436
imp 8437 89
imp 8415 5005
* 7800 606
+ 8440 1
= 8441 1532
imp 8442 89
imp 8425 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8420 8448
imp 8449 89
imp 8439 8450
imp 8451 89
imp 8415 2795
* 7800 599
+ 8454 1
= 8455 1423
imp 8456 89
imp 8425 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8420 8462
imp 8463 89
imp 8453 8464
imp 8465 89
v n41
* 5 8467
s 8468
+ 8469 1
= 8470 288
imp 8471 89
all 8472
imp 8473 89
+ 293 8468
= 142 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8474 8480
imp 8481 89
imp 281 8482
imp 5037 8483
all 8484
all 8485
imp 8486 5075
imp 8487 89
imp 8488 89
imp 262 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
= 5092 6705
imp 8498 89
imp 5090 8499
imp 8500 89
= 5099 6702
imp 8502 89
imp 2634 8503
imp 8504 89
+ 6705 6702
= 5105 8506
imp 8507 89
imp 2545 8508
imp 8509 89
* 5125 4982
s 8511
= 5124 8512
imp 8513 89
all 8514
imp 8515 89
* 1 8512
+ 8517 777
= 4987 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8516 8523
imp 8524 89
= 1410 6801
imp 8526 89
all 8527
imp 8528 89
+ 6806 606
= 4978 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
= 5058 6816
imp 8538 89
all 8539
imp 8540 89
+ 6821 599
= 5100 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
imp 8549 5190
imp 8550 89
imp 8551 89
imp 8537 8552
imp 8553 89
imp 8554 89
imp 8525 8555
imp 8556 89
imp 8557 89
imp 5123 8558
imp 8559 89
imp 8560 89
imp 5117 8561
imp 8562 89
imp 8563 89
imp 8510 8564
imp 8565 89
imp 8566 89
imp 8505 8567
imp 8568 89
imp 8569 89
imp 8501 8570
imp 8571 89
imp 8572 89
imp 8497 8573
imp 8574 89
imp 8575 89
imp 8466 8576
imp 8577 89
imp 8578 89
imp 8452 8579
imp 8580 89
imp 8581 89
imp 8438 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 4977 8608
imp 8414 8609
imp 8402 8610
imp 8390 8611
imp 8375 8612
all 8613
all 8614
all 8615
all 8616
all 8617
+ 1801 4591
= 8619 599
imp 8618 8620
imp 8371 8621
imp 8356 8622
imp 8341 8623
imp 8326 8624
imp 4855 8625
imp 8311 8626
imp 8297 8627
imp 8285 8628
imp 8269 8629
imp 8191 8630
imp 8149 8631
imp 7426 8632
all 8633
= 184 4982
imp 8635 89
all 8636
imp 8637 89
imp 8638 939
all 8639
all 8640
s 5093
* 8642 5
s 8643
= 752 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 127
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
imp 8657 89
imp 8641 8658
imp 8659 89
imp 8660 89
imp 262 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
= 59 5093
imp 8670 89
all 8671
imp 8672 89
= 1 5100
imp 1122 8674
imp 8673 8675
all 8676
imp 8677 89
imp 8117 8678
imp 8679 89
+ 5093 1
= 8681 51
imp 8682 89
all 8683
imp 8684 89
imp 8685 4580
imp 4632 5674
all 8687
all 8688
imp 8689 4652
imp 8690 89
imp 8691 89
imp 262 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 1267
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
= 247 5093
imp 8706 89
all 8707
imp 8708 89
* 5093 1
= 8710 5
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 1273 8715
imp 8709 8716
imp 8717 89
imp 8705 8718
imp 8719 89
imp 8720 89
imp 4628 8721
imp 8722 89
imp 8723 89
imp 8686 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8680 8729
imp 8680 89
imp 8731 4681
imp 8732 89
imp 8730 8733
imp 8734 89
imp 8735 89
imp 8669 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8685 4681
imp 4734 5674
all 8743
all 8744
imp 8745 4754
imp 8746 89
imp 8747 89
imp 262 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 1267
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 8718
imp 8762 89
imp 8763 89
imp 4730 8764
imp 8765 89
imp 8766 89
imp 8742 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8680 8772
imp 8731 4783
imp 8774 89
imp 8773 8775
imp 8776 89
imp 8777 89
imp 8060 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
+ 4982 4978
= 184 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 939
all 8789
all 8790
s 5106
* 8792 5
s 8793
= 752 8794
imp 8795 89
all 8796
imp 8797 89
* 1 8794
+ 8799 127
= 17 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8798 8805
imp 8806 89
imp 8807 89
imp 8791 8808
imp 8809 89
imp 8810 89
imp 262 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8685 4783
imp 1429 5674
all 8821
all 8822
imp 8823 5461
imp 8824 89
imp 8825 89
imp 262 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 1267
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 8718
imp 8840 89
imp 8841 89
imp 7433 8842
imp 8843 89
imp 8844 89
imp 8820 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8680 8850
imp 8731 5503
imp 8852 89
imp 8851 8853
imp 8854 89
imp 8855 89
imp 8819 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
+ 7297 1
* 51 4425
s 8863
= 8862 8864
imp 8865 89
all 8866
imp 8867 89
* 1 8864
+ 8869 5898
= 4445 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8868 8875
imp 8876 89
= 8270 7628
imp 8878 89
all 8879
imp 8880 89
+ 7633 4501
= 4420 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8881 8887
imp 8888 89
+ 7062 1
= 8890 4830
imp 8891 89
all 8892
imp 8893 89
+ 4835 6301
= 1463 8895
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8894 8900
imp 8901 89
* 7625 4425
s 8903
= 319 8904
imp 8905 89
all 8906
imp 8907 89
* 1 8904
+ 8909 0
= 4445 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8908 8915
imp 8916 89
* 7625 1425
s 8918
= 319 8919
imp 8920 89
all 8921
imp 8922 89
* 1 8919
+ 8924 0
= 4420 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8923 8930
imp 8931 89
* 7625 127
s 8933
= 319 8934
imp 8935 89
all 8936
imp 8937 89
* 1 8934
+ 8939 0
= 1463 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8938 8945
imp 8946 89
* 7625 5
s 8948
= 7039 8949
imp 8950 89
all 8951
imp 8952 89
* 1 8949
+ 8954 5132
= 17 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8953 8960
imp 8961 89
= 1433 5093
imp 8963 89
all 8964
imp 8965 89
* 650 5321
s 8967
= 649 8968
imp 8969 89
all 8970
imp 8971 89
* 1 8968
+ 8973 142
= 4501 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8972 8979
imp 8980 89
= 752 7743
imp 8982 89
all 8983
imp 8984 89
+ 7748 127
= 5132 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
= 4591 4955
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 4953 8998
imp 8999 89
= 7800 0
imp 9001 4980
= 319 8421
imp 9003 89
all 9004
imp 9005 89
= 7 6756
imp 9007 89
all 9008
imp 9009 89
* 8421 777
+ 9011 1
= 9012 1471
imp 9013 89
imp 9010 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9006 9019
imp 9020 89
imp 9002 9021
imp 9022 89
imp 9001 5005
* 8421 606
+ 9025 1
= 9026 1532
imp 9027 89
imp 9010 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9006 9033
imp 9034 89
imp 9024 9035
imp 9036 89
imp 9001 2795
* 8421 599
+ 9039 1
= 9040 1423
imp 9041 89
imp 9010 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9006 9047
imp 9048 89
imp 9038 9049
imp 9050 89
v n42
* 5 9052
s 9053
+ 9054 1
= 9055 288
imp 9056 89
all 9057
imp 9058 89
+ 293 9053
= 142 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9059 9065
imp 9066 89
imp 281 9067
imp 5037 9068
all 9069
all 9070
imp 9071 5075
imp 9072 89
imp 9073 89
imp 262 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
= 5092 6710
imp 9083 89
imp 5090 9084
imp 9085 89
= 5099 6705
imp 9087 89
imp 2634 9088
imp 9089 89
+ 6710 6705
= 5105 9091
imp 9092 89
imp 2545 9093
imp 9094 89
* 5125 4987
s 9096
= 5124 9097
imp 9098 89
all 9099
imp 9100 89
* 1 9097
+ 9102 777
= 8078 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
= 1410 7891
imp 9111 89
all 9112
imp 9113 89
+ 7896 606
= 4982 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9114 9120
imp 9121 89
= 5093 5164
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 5162 9127
imp 9128 89
imp 9129 5190
imp 9130 89
imp 9131 89
imp 9122 9132
imp 9133 89
imp 9134 89
imp 9110 9135
imp 9136 89
imp 9137 89
imp 5123 9138
imp 9139 89
imp 9140 89
imp 5117 9141
imp 9142 89
imp 9143 89
imp 9095 9144
imp 9145 89
imp 9146 89
imp 9090 9147
imp 9148 89
imp 9149 89
imp 9086 9150
imp 9151 89
imp 9152 89
imp 9082 9153
imp 9154 89
imp 9155 89
imp 9051 9156
imp 9157 89
imp 9158 89
imp 9037 9159
imp 9160 89
imp 9161 89
imp 9023 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 4977 9188
imp 9000 9189
imp 8993 9190
imp 8981 9191
imp 8966 9192
all 9193
all 9194
all 9195
all 9196
all 9197
+ 1631 4437
= 9199 606
imp 9198 9200
imp 8962 9201
imp 8947 9202
imp 8932 9203
imp 8917 9204
imp 4855 9205
imp 8902 9206
imp 8889 9207
imp 8877 9208
imp 8861 9209
imp 8783 9210
imp 8741 9211
imp 8071 9212
all 9213
all 9214
= 184 4987
imp 9216 89
all 9217
imp 9218 89
imp 9219 939
all 9220
all 9221
s 4978
* 9223 5
s 9224
= 752 9225
imp 9226 89
all 9227
imp 9228 89
* 1 9225
+ 9230 127
= 17 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9229 9236
imp 9237 89
imp 9238 89
imp 9222 9239
imp 9240 89
imp 9241 89
imp 262 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
= 59 4978
imp 9251 89
all 9252
imp 9253 89
= 1 5093
imp 1122 9255
imp 9254 9256
all 9257
imp 9258 89
imp 8709 9259
imp 9260 89
+ 4978 1
= 9262 51
imp 9263 89
all 9264
imp 9265 89
imp 9266 4494
imp 4500 5054
all 9268
all 9269
imp 9270 4537
imp 9271 89
imp 9272 89
imp 262 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 1267
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
= 247 4978
imp 9287 89
all 9288
imp 9289 89
* 4978 1
= 9291 5
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 1273 9296
imp 9290 9297
imp 9298 89
imp 9286 9299
imp 9300 89
imp 9301 89
imp 4496 9302
imp 9303 89
imp 9304 89
imp 9267 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9261 9310
imp 9261 89
imp 9312 4580
imp 9313 89
imp 9311 9314
imp 9315 89
imp 9316 89
imp 9250 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9266 4580
imp 4632 5054
all 9324
all 9325
imp 9326 4652
imp 9327 89
imp 9328 89
imp 262 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 1267
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 9299
imp 9343 89
imp 9344 89
imp 4628 9345
imp 9346 89
imp 9347 89
imp 9323 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9261 9353
imp 9312 4681
imp 9355 89
imp 9354 9356
imp 9357 89
imp 9358 89
imp 8669 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
+ 4987 4982
= 184 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 939
all 9370
all 9371
s 8192
* 9373 5
s 9374
= 752 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 127
= 17 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
imp 9388 89
imp 9372 9389
imp 9390 89
imp 9391 89
imp 262 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9266 4681
imp 4734 5054
all 9402
all 9403
imp 9404 4754
imp 9405 89
imp 9406 89
imp 262 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 1267
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 9299
imp 9421 89
imp 9422 89
imp 4730 9423
imp 9424 89
imp 9425 89
imp 9401 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9261 9431
imp 9312 4783
imp 9433 89
imp 9432 9434
imp 9435 89
imp 9436 89
imp 9400 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
+ 7388 1
* 51 4445
s 9444
= 9443 9445
imp 9446 89
all 9447
imp 9448 89
* 1 9445
+ 9450 5693
= 4591 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9449 9456
imp 9457 89
= 8862 8272
imp 9459 89
all 9460
imp 9461 89
+ 8277 5898
= 4425 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 9462 9468
imp 9469 89
+ 7555 1
= 9471 4830
imp 9472 89
all 9473
imp 9474 89
+ 4835 7554
= 142 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
* 7206 4445
s 9484
= 319 9485
imp 9486 89
all 9487
imp 9488 89
* 1 9485
+ 9490 0
= 4591 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9489 9496
imp 9497 89
* 7206 4420
s 9499
= 319 9500
imp 9501 89
all 9502
imp 9503 89
* 1 9500
+ 9505 0
= 4425 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
* 7206 127
s 9514
= 319 9515
imp 9516 89
all 9517
imp 9518 89
* 1 9515
+ 9520 0
= 142 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9519 9526
imp 9527 89
= 7626 7208
imp 9529 89
all 9530
imp 9531 89
+ 7213 5321
= 17 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9532 9538
imp 9539 89
= 1433 4978
imp 9541 89
all 9542
imp 9543 89
* 650 4501
s 9545
= 649 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 142
= 5898 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
= 752 8377
imp 9560 89
all 9561
imp 9562 89
+ 8382 127
= 5321 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
= 8421 0
imp 9572 4980
= 319 6756
imp 9574 89
all 9575
imp 9576 89
= 7 7846
imp 9578 89
all 9579
imp 9580 89
* 6756 777
+ 9582 1
= 9583 1471
imp 9584 89
imp 9581 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9577 9590
imp 9591 89
imp 9573 9592
imp 9593 89
imp 9572 5005
* 6756 606
+ 9596 1
= 9597 1532
imp 9598 89
imp 9581 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9577 9604
imp 9605 89
imp 9595 9606
imp 9607 89
imp 9572 2795
* 6756 599
+ 9610 1
= 9611 1423
imp 9612 89
imp 9581 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9577 9618
imp 9619 89
imp 9609 9620
imp 9621 89
v n43
* 5 9623
s 9624
+ 9625 1
= 9626 288
imp 9627 89
all 9628
imp 9629 89
+ 293 9624
= 142 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9630 9636
imp 9637 89
imp 281 9638
imp 5037 9639
all 9640
all 9641
imp 9642 5075
imp 9643 89
imp 9644 89
imp 262 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
= 5092 7800
imp 9654 89
imp 5090 9655
imp 9656 89
= 5099 6710
imp 9658 89
imp 2634 9659
imp 9660 89
+ 7800 6710
= 5105 9662
imp 9663 89
imp 2545 9664
imp 9665 89
* 5125 8078
s 9667
= 5124 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 777
= 5658 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
= 1410 8512
imp 9682 89
all 9683
imp 9684 89
+ 8517 606
= 4987 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 9693 5193
imp 9694 89
imp 9695 89
imp 9681 9696
imp 9697 89
imp 9698 89
imp 5123 9699
imp 9700 89
imp 9701 89
imp 5117 9702
imp 9703 89
imp 9704 89
imp 9666 9705
imp 9706 89
imp 9707 89
imp 9661 9708
imp 9709 89
imp 9710 89
imp 9657 9711
imp 9712 89
imp 9713 89
imp 9653 9714
imp 9715 89
imp 9716 89
imp 9622 9717
imp 9718 89
imp 9719 89
imp 9608 9720
imp 9721 89
imp 9722 89
imp 9594 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 4977 9749
imp 4962 9750
imp 9571 9751
imp 9559 9752
imp 9544 9753
all 9754
all 9755
all 9756
all 9757
all 9758
+ 1793 5132
= 9760 777
imp 9759 9761
imp 9540 9762
imp 9528 9763
imp 9513 9764
imp 9498 9765
imp 4855 9766
imp 9483 9767
imp 9470 9768
imp 9458 9769
imp 9442 9770
imp 9364 9771
imp 9322 9772
imp 8680 9773
all 9774
all 9775
all 9776
= 184 8078
imp 9778 89
all 9779
imp 9780 89
imp 9781 939
all 9782
all 9783
s 4982
* 9785 5
s 9786
= 752 9787
imp 9788 89
all 9789
imp 9790 89
* 1 9787
+ 9792 127
= 17 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9791 9798
imp 9799 89
imp 9800 89
imp 9784 9801
imp 9802 89
imp 9803 89
imp 262 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
= 59 4982
imp 9813 89
all 9814
imp 9815 89
= 1 4978
imp 1122 9817
imp 9816 9818
all 9819
imp 9820 89
imp 9290 9821
imp 9822 89
+ 4982 1
= 9824 51
imp 9825 89
all 9826
imp 9827 89
= 1434 0
imp 9828 9829
imp 1026 9829
* 5 6702
s 9832
+ 9833 1
= 9834 288
imp 9835 89
all 9836
imp 9837 89
+ 293 9832
= 142 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 281 9846
imp 4595 9847
all 9848
all 9849
imp 9850 4615
imp 9851 89
imp 9852 89
imp 262 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 1267
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
= 247 4982
imp 9867 89
all 9868
imp 9869 89
* 4982 1
= 9871 5
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 1273 9876
imp 9870 9877
imp 9878 89
imp 9866 9879
imp 9880 89
imp 9881 89
imp 9831 9882
imp 9883 89
imp 9884 89
imp 9830 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9823 9890
imp 9823 89
imp 9892 4494
imp 9893 89
imp 9891 9894
imp 9895 89
imp 9896 89
imp 9812 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9828 4494
imp 4500 9847
all 9904
all 9905
imp 9906 4537
imp 9907 89
imp 9908 89
imp 262 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 1267
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 9879
imp 9923 89
imp 9924 89
imp 4496 9925
imp 9926 89
imp 9927 89
imp 9903 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9823 9933
imp 9892 4580
imp 9935 89
imp 9934 9936
imp 9937 89
imp 9938 89
imp 9250 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
+ 8078 4987
= 184 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 939
all 9950
all 9951
s 8784
* 9953 5
s 9954
= 752 9955
imp 9956 89
all 9957
imp 9958 89
* 1 9955
+ 9960 127
= 17 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9959 9966
imp 9967 89
imp 9968 89
imp 9952 9969
imp 9970 89
imp 9971 89
imp 262 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9828 4580
imp 4632 9847
all 9982
all 9983
imp 9984 4652
imp 9985 89
imp 9986 89
imp 262 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 1267
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 9879
imp 10001 89
imp 10002 89
imp 4628 10003
imp 10004 89
imp 10005 89
imp 9981 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 9823 10011
imp 9892 4681
imp 10013 89
imp 10012 10014
imp 10015 89
imp 10016 89
imp 9980 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
+ 8033 1
* 51 4591
s 10024
= 10023 10025
imp 10026 89
all 10027
imp 10028 89
* 1 10025
+ 10030 5100
= 4437 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10029 10036
imp 10037 89
= 9443 4812
imp 10039 89
all 10040
imp 10041 89
+ 4817 5693
= 4445 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10042 10048
imp 10049 89
+ 8200 1
= 10051 4830
imp 10052 89
all 10053
imp 10054 89
+ 4835 5698
= 142 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10055 10061
imp 10062 89
* 7297 4591
s 10064
= 319 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 0
= 4437 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
* 7297 282
s 10079
= 319 10080
imp 10081 89
all 10082
imp 10083 89
* 1 10080
+ 10085 0
= 4445 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10084 10091
imp 10092 89
* 7297 127
s 10094
= 319 10095
imp 10096 89
all 10097
imp 10098 89
* 1 10095
+ 10100 0
= 142 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10099 10106
imp 10107 89
= 8270 7299
imp 10109 89
all 10110
imp 10111 89
+ 7304 4501
= 17 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10112 10118
imp 10119 89
= 1433 4982
imp 10121 89
all 10122
imp 10123 89
* 650 5898
s 10125
= 649 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 142
= 5693 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
= 4501 4940
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 4938 10144
imp 10145 89
= 6756 0
imp 10147 4980
= 319 7846
imp 10149 89
all 10150
imp 10151 89
= 7 8467
imp 10153 89
all 10154
imp 10155 89
* 7846 777
+ 10157 1
= 10158 1471
imp 10159 89
imp 10156 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10152 10165
imp 10166 89
imp 10148 10167
imp 10168 89
imp 10147 5005
* 7846 606
+ 10171 1
= 10172 1532
imp 10173 89
imp 10156 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10152 10179
imp 10180 89
imp 10170 10181
imp 10182 89
imp 10147 2795
* 7846 599
+ 10185 1
= 10186 1423
imp 10187 89
imp 10156 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10152 10193
imp 10194 89
imp 10184 10195
imp 10196 89
v n44
* 5 10198
s 10199
+ 10200 1
= 10201 288
imp 10202 89
all 10203
imp 10204 89
+ 293 10199
= 142 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10205 10211
imp 10212 89
imp 281 10213
imp 5037 10214
all 10215
all 10216
imp 10217 5075
imp 10218 89
imp 10219 89
imp 262 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
= 5092 8421
imp 10229 89
imp 5090 10230
imp 10231 89
= 5099 7800
imp 10233 89
imp 2634 10234
imp 10235 89
+ 8421 7800
= 5105 10237
imp 10238 89
imp 2545 10239
imp 10240 89
* 5125 5658
s 10242
= 5124 10243
imp 10244 89
all 10245
imp 10246 89
* 1 10243
+ 10248 777
= 5038 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10247 10254
imp 10255 89
= 8078 5149
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 5147 10261
imp 10262 89
imp 10263 5193
imp 10264 89
imp 10265 89
imp 10256 10266
imp 10267 89
imp 10268 89
imp 5123 10269
imp 10270 89
imp 10271 89
imp 5117 10272
imp 10273 89
imp 10274 89
imp 10241 10275
imp 10276 89
imp 10277 89
imp 10236 10278
imp 10279 89
imp 10280 89
imp 10232 10281
imp 10282 89
imp 10283 89
imp 10228 10284
imp 10285 89
imp 10286 89
imp 10197 10287
imp 10288 89
imp 10289 89
imp 10183 10290
imp 10291 89
imp 10292 89
imp 10169 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 4977 10319
imp 4962 10320
imp 10146 10321
imp 10139 10322
imp 10124 10323
all 10324
all 10325
all 10326
all 10327
all 10328
+ 3320 5321
= 10330 810
imp 10329 10331
imp 10120 10332
imp 10108 10333
imp 10093 10334
imp 10078 10335
imp 4855 10336
imp 10063 10337
imp 10050 10338
imp 10038 10339
imp 10022 10340
imp 9944 10341
imp 9902 10342
imp 9261 10343
all 10344
all 10345
all 10346
all 10347
= 184 5658
imp 10349 89
all 10350
imp 10351 89
imp 10352 939
all 10353
all 10354
s 4987
* 10356 5
s 10357
= 752 10358
imp 10359 89
all 10360
imp 10361 89
* 1 10358
+ 10363 127
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10362 10369
imp 10370 89
imp 10371 89
imp 10355 10372
imp 10373 89
imp 10374 89
imp 262 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
= 59 4987
imp 10384 89
all 10385
imp 10386 89
= 1 4982
imp 1122 10388
imp 10387 10389
all 10390
imp 10391 89
imp 9870 10392
imp 10393 89
+ 4987 1
= 10395 51
imp 10396 89
all 10397
imp 10398 89
= 1463 0
imp 10399 10400
imp 1026 10400
* 5 6705
s 10403
+ 10404 1
= 10405 288
imp 10406 89
all 10407
imp 10408 89
+ 293 10403
= 142 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10409 10415
imp 10416 89
imp 281 10417
imp 4441 10418
all 10419
all 10420
imp 10421 4462
imp 10422 89
imp 10423 89
imp 262 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 1267
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
= 247 4987
imp 10438 89
all 10439
imp 10440 89
* 4987 1
= 10442 5
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 1273 10447
imp 10441 10448
imp 10449 89
imp 10437 10450
imp 10451 89
imp 10452 89
imp 10402 10453
imp 10454 89
imp 10455 89
imp 10401 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10394 10461
imp 10394 89
imp 10463 9829
imp 10464 89
imp 10462 10465
imp 10466 89
imp 10467 89
imp 10383 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10399 9829
imp 4595 10418
all 10475
all 10476
imp 10477 4615
imp 10478 89
imp 10479 89
imp 262 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 1267
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 10450
imp 10494 89
imp 10495 89
imp 9831 10496
imp 10497 89
imp 10498 89
imp 10474 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10394 10504
imp 10463 4494
imp 10506 89
imp 10505 10507
imp 10508 89
imp 10509 89
imp 9812 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
+ 5658 8078
= 184 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 939
all 10521
all 10522
s 9365
* 10524 5
s 10525
= 752 10526
imp 10527 89
all 10528
imp 10529 89
* 1 10526
+ 10531 127
= 17 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10530 10537
imp 10538 89
imp 10539 89
imp 10523 10540
imp 10541 89
imp 10542 89
imp 262 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10399 4494
imp 4500 10418
all 10553
all 10554
imp 10555 4537
imp 10556 89
imp 10557 89
imp 262 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 1267
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 10450
imp 10572 89
imp 10573 89
imp 4496 10574
imp 10575 89
imp 10576 89
imp 10552 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10394 10582
imp 10463 4580
imp 10584 89
imp 10583 10585
imp 10586 89
imp 10587 89
imp 10551 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
+ 8642 1
* 51 4437
s 10595
= 10594 10596
imp 10597 89
all 10598
imp 10599 89
* 1 10596
+ 10601 5093
= 5132 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
= 10023 4812
imp 10610 89
all 10611
imp 10612 89
+ 4817 5100
= 599 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10613 10619
imp 10620 89
+ 8792 1
= 10622 4830
imp 10623 89
all 10624
imp 10625 89
+ 4835 5106
= 142 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
* 7388 4437
s 10635
= 319 10636
imp 10637 89
all 10638
imp 10639 89
* 1 10636
+ 10641 0
= 5132 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10640 10647
imp 10648 89
* 7388 282
s 10650
= 319 10651
imp 10652 89
all 10653
imp 10654 89
* 1 10651
+ 10656 0
= 599 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 10655 10662
imp 10663 89
* 7388 127
s 10665
= 319 10666
imp 10667 89
all 10668
imp 10669 89
* 1 10666
+ 10671 0
= 142 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10670 10677
imp 10678 89
= 8862 7390
imp 10680 89
all 10681
imp 10682 89
+ 7395 5898
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
= 1433 4987
imp 10692 89
all 10693
imp 10694 89
* 650 5693
s 10696
= 649 10697
imp 10698 89
all 10699
imp 10700 89
* 1 10697
+ 10702 142
= 5100 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10701 10708
imp 10709 89
= 7846 0
imp 10711 4980
= 319 8467
imp 10713 89
all 10714
imp 10715 89
= 7 9052
imp 10717 89
all 10718
imp 10719 89
* 8467 777
+ 10721 1
= 10722 1471
imp 10723 89
imp 10720 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10716 10729
imp 10730 89
imp 10712 10731
imp 10732 89
imp 10711 5005
* 8467 606
+ 10735 1
= 10736 1532
imp 10737 89
imp 10720 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10716 10743
imp 10744 89
imp 10734 10745
imp 10746 89
imp 10711 2795
* 8467 599
+ 10749 1
= 10750 1423
imp 10751 89
imp 10720 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10716 10757
imp 10758 89
imp 10748 10759
imp 10760 89
v n45
* 5 10762
s 10763
+ 10764 1
= 10765 288
imp 10766 89
all 10767
imp 10768 89
+ 293 10763
= 142 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 281 10777
imp 5037 10778
all 10779
all 10780
imp 10781 5075
imp 10782 89
imp 10783 89
imp 262 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
= 5092 6756
imp 10793 89
imp 5090 10794
imp 10795 89
= 5099 8421
imp 10797 89
imp 2634 10798
imp 10799 89
+ 6756 8421
= 5105 10801
imp 10802 89
imp 2545 10803
imp 10804 89
* 5125 5038
s 10806
= 5124 10807
imp 10808 89
all 10809
imp 10810 89
* 1 10807
+ 10812 777
= 6702 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10811 10818
imp 10819 89
imp 10820 5196
imp 10821 89
imp 10822 89
imp 5123 10823
imp 10824 89
imp 10825 89
imp 5117 10826
imp 10827 89
imp 10828 89
imp 10805 10829
imp 10830 89
imp 10831 89
imp 10800 10832
imp 10833 89
imp 10834 89
imp 10796 10835
imp 10836 89
imp 10837 89
imp 10792 10838
imp 10839 89
imp 10840 89
imp 10761 10841
imp 10842 89
imp 10843 89
imp 10747 10844
imp 10845 89
imp 10846 89
imp 10733 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 4977 10873
imp 4962 10874
imp 4947 10875
imp 10710 10876
imp 10695 10877
all 10878
all 10879
all 10880
all 10881
all 10882
+ 1641 4501
= 10884 1423
imp 10883 10885
imp 10691 10886
imp 10679 10887
imp 10664 10888
imp 10649 10889
imp 4855 10890
imp 10634 10891
imp 10621 10892
imp 10609 10893
imp 10593 10894
imp 10515 10895
imp 10473 10896
imp 9823 10897
all 10898
all 10899
all 10900
all 10901
all 10902
= 184 5038
imp 10904 89
all 10905
imp 10906 89
imp 10907 939
all 10908
all 10909
s 8078
* 10911 5
s 10912
= 752 10913
imp 10914 89
all 10915
imp 10916 89
* 1 10913
+ 10918 127
= 17 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
imp 10926 89
imp 10910 10927
imp 10928 89
imp 10929 89
imp 262 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
= 59 8078
imp 10939 89
all 10940
imp 10941 89
= 1 4987
imp 1122 10943
imp 10942 10944
all 10945
imp 10946 89
imp 10441 10947
imp 10948 89
+ 8078 1
= 10950 51
imp 10951 89
all 10952
imp 10953 89
= 1425 0
imp 10954 10955
imp 1026 10955
* 5 6710
s 10958
+ 10959 1
= 10960 288
imp 10961 89
all 10962
imp 10963 89
+ 293 10958
= 142 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10964 10970
imp 10971 89
imp 281 10972
imp 5361 10973
all 10974
all 10975
imp 10976 5858
imp 10977 89
imp 10978 89
imp 262 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 1267
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
= 247 8078
imp 10993 89
all 10994
imp 10995 89
* 8078 1
= 10997 5
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 1273 11002
imp 10996 11003
imp 11004 89
imp 10992 11005
imp 11006 89
imp 11007 89
imp 10957 11008
imp 11009 89
imp 11010 89
imp 10956 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 10949 11016
imp 10949 89
imp 11018 10400
imp 11019 89
imp 11017 11020
imp 11021 89
imp 11022 89
imp 10938 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 10954 10400
imp 4441 10973
all 11030
all 11031
imp 11032 4462
imp 11033 89
imp 11034 89
imp 262 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 1267
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 11005
imp 11049 89
imp 11050 89
imp 10402 11051
imp 11052 89
imp 11053 89
imp 11029 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 10949 11059
imp 11018 9829
imp 11061 89
imp 11060 11062
imp 11063 89
imp 11064 89
imp 10383 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
= 184 6795
imp 11071 89
all 11072
imp 11073 89
imp 11074 939
all 11075
all 11076
s 9945
* 11078 5
s 11079
= 752 11080
imp 11081 89
all 11082
imp 11083 89
* 1 11080
+ 11085 127
= 17 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11084 11091
imp 11092 89
imp 11093 89
imp 11077 11094
imp 11095 89
imp 11096 89
imp 262 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 10954 9829
imp 4595 10973
all 11107
all 11108
imp 11109 4615
imp 11110 89
imp 11111 89
imp 262 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 1267
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 11005
imp 11126 89
imp 11127 89
imp 9831 11128
imp 11129 89
imp 11130 89
imp 11106 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 10949 11136
imp 11018 4494
imp 11138 89
imp 11137 11139
imp 11140 89
imp 11141 89
imp 11105 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
+ 9223 1
= 11148 4796
imp 11149 89
all 11150
imp 11151 89
+ 4801 4978
= 5321 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11152 11158
imp 11159 89
= 10594 4812
imp 11161 89
all 11162
imp 11163 89
+ 4817 5093
= 599 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11164 11170
imp 11171 89
+ 9373 1
= 11173 4830
imp 11174 89
all 11175
imp 11176 89
+ 4835 8192
= 142 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
* 8033 606
s 11186
= 319 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 0
= 5321 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
* 8033 282
s 11201
= 319 11202
imp 11203 89
all 11204
imp 11205 89
* 1 11202
+ 11207 0
= 599 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11206 11213
imp 11214 89
* 8033 127
s 11216
= 319 11217
imp 11218 89
all 11219
imp 11220 89
* 1 11217
+ 11222 0
= 142 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11221 11228
imp 11229 89
= 9443 8035
imp 11231 89
all 11232
imp 11233 89
+ 8040 5693
= 17 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
= 1433 8078
imp 11243 89
all 11244
imp 11245 89
= 5093 4925
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 4923 11251
imp 11252 89
= 8467 0
imp 11254 4980
= 319 9052
imp 11256 89
all 11257
imp 11258 89
= 7 9623
imp 11260 89
all 11261
imp 11262 89
* 9052 777
+ 11264 1
= 11265 1471
imp 11266 89
imp 11263 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11259 11272
imp 11273 89
imp 11255 11274
imp 11275 89
imp 11254 5005
* 9052 606
+ 11278 1
= 11279 1532
imp 11280 89
imp 11263 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11259 11286
imp 11287 89
imp 11277 11288
imp 11289 89
imp 11254 2795
* 9052 599
+ 11292 1
= 11293 1423
imp 11294 89
imp 11263 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11259 11300
imp 11301 89
imp 11291 11302
imp 11303 89
v n46
* 5 11305
s 11306
+ 11307 1
= 11308 288
imp 11309 89
all 11310
imp 11311 89
+ 293 11306
= 142 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 281 11320
imp 5037 11321
all 11322
all 11323
imp 11324 5075
imp 11325 89
imp 11326 89
imp 262 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
= 5092 7846
imp 11336 89
imp 5090 11337
imp 11338 89
= 5099 6756
imp 11340 89
imp 2634 11341
imp 11342 89
+ 7846 6756
= 5105 11344
imp 11345 89
imp 2545 11346
imp 11347 89
= 6705 5134
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 5131 11353
imp 11354 89
imp 11355 5196
imp 11356 89
imp 11357 89
imp 5123 11358
imp 11359 89
imp 11360 89
imp 5117 11361
imp 11362 89
imp 11363 89
imp 11348 11364
imp 11365 89
imp 11366 89
imp 11343 11367
imp 11368 89
imp 11369 89
imp 11339 11370
imp 11371 89
imp 11372 89
imp 11335 11373
imp 11374 89
imp 11375 89
imp 11304 11376
imp 11377 89
imp 11378 89
imp 11290 11379
imp 11380 89
imp 11381 89
imp 11276 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 4977 11408
imp 4962 11409
imp 4947 11410
imp 11253 11411
imp 11246 11412
all 11413
all 11414
all 11415
all 11416
all 11417
+ 1434 1471
+ 11419 5898
= 11420 1532
imp 11418 11421
imp 11242 11422
imp 11230 11423
imp 11215 11424
imp 11200 11425
imp 4855 11426
imp 11185 11427
imp 11172 11428
imp 11160 11429
imp 11147 11430
imp 11070 11431
imp 11028 11432
imp 10394 11433
all 11434
all 11435
all 11436
all 11437
all 11438
all 11439
= 184 6702
imp 11441 89
all 11442
imp 11443 89
imp 11444 939
all 11445
all 11446
s 5658
* 11448 5
s 11449
= 752 11450
imp 11451 89
all 11452
imp 11453 89
* 1 11450
+ 11455 127
= 17 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
imp 11463 89
imp 11447 11464
imp 11465 89
imp 11466 89
imp 262 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
= 59 5658
imp 11476 89
all 11477
imp 11478 89
= 1 8078
imp 1122 11480
imp 11479 11481
all 11482
imp 11483 89
imp 10996 11484
imp 11485 89
+ 5658 1
= 11487 51
imp 11488 89
all 11489
imp 11490 89
= 4420 0
imp 11491 11492
imp 1026 11492
* 5 7800
s 11495
+ 11496 1
= 11497 288
imp 11498 89
all 11499
imp 11500 89
+ 293 11495
= 142 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
imp 281 11509
imp 6139 11510
all 11511
all 11512
imp 11513 6159
imp 11514 89
imp 11515 89
imp 262 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 1267
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
= 247 5658
imp 11530 89
all 11531
imp 11532 89
* 5658 1
= 11534 5
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 1273 11539
imp 11533 11540
imp 11541 89
imp 11529 11542
imp 11543 89
imp 11544 89
imp 11494 11545
imp 11546 89
imp 11547 89
imp 11493 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11486 11553
imp 11486 89
imp 11555 10955
imp 11556 89
imp 11554 11557
imp 11558 89
imp 11559 89
imp 11475 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11491 10955
imp 5361 11510
all 11567
all 11568
imp 11569 5858
imp 11570 89
imp 11571 89
imp 262 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 1267
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 11542
imp 11586 89
imp 11587 89
imp 10957 11588
imp 11589 89
imp 11590 89
imp 11566 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 11486 11596
imp 11555 10400
imp 11598 89
imp 11597 11599
imp 11600 89
imp 11601 89
imp 10938 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
= 184 7885
imp 11608 89
all 11609
imp 11610 89
imp 11611 939
all 11612
all 11613
s 10516
* 11615 5
s 11616
= 752 11617
imp 11618 89
all 11619
imp 11620 89
* 1 11617
+ 11622 127
= 17 11623
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
imp 11621 11628
imp 11629 89
imp 11630 89
imp 11614 11631
imp 11632 89
imp 11633 89
imp 262 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11491 10400
imp 4441 11510
all 11644
all 11645
imp 11646 4462
imp 11647 89
imp 11648 89
imp 262 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 1267
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 11542
imp 11663 89
imp 11664 89
imp 10402 11665
imp 11666 89
imp 11667 89
imp 11643 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11486 11673
imp 11555 9829
imp 11675 89
imp 11674 11676
imp 11677 89
imp 11678 89
imp 11642 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
+ 9785 1
= 11685 4796
imp 11686 89
all 11687
imp 11688 89
+ 4801 4982
= 777 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11689 11695
imp 11696 89
= 11148 4812
imp 11698 89
all 11699
imp 11700 89
+ 4817 4978
= 599 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11701 11707
imp 11708 89
+ 9953 1
= 11710 4830
imp 11711 89
all 11712
imp 11713 89
+ 4835 8784
= 142 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
* 8642 606
s 11723
= 319 11724
imp 11725 89
all 11726
imp 11727 89
* 1 11724
+ 11729 0
= 777 11730
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
imp 11728 11735
imp 11736 89
* 8642 282
s 11738
= 319 11739
imp 11740 89
all 11741
imp 11742 89
* 1 11739
+ 11744 0
= 599 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11743 11750
imp 11751 89
* 8642 127
s 11753
= 319 11754
imp 11755 89
all 11756
imp 11757 89
* 1 11754
+ 11759 0
= 142 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11758 11765
imp 11766 89
= 10023 8644
imp 11768 89
all 11769
imp 11770 89
+ 8649 5100
= 17 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 11771 11777
imp 11778 89
= 1433 5658
imp 11780 89
all 11781
imp 11782 89
= 9052 0
imp 11784 4980
= 319 9623
imp 11786 89
all 11787
imp 11788 89
= 7 10198
imp 11790 89
all 11791
imp 11792 89
* 9623 777
+ 11794 1
= 11795 1471
imp 11796 89
imp 11793 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11789 11802
imp 11803 89
imp 11785 11804
imp 11805 89
imp 11784 5005
* 9623 606
+ 11808 1
= 11809 1532
imp 11810 89
imp 11793 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11789 11816
imp 11817 89
imp 11807 11818
imp 11819 89
imp 11784 2795
* 9623 599
+ 11822 1
= 11823 1423
imp 11824 89
imp 11793 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11789 11830
imp 11831 89
imp 11821 11832
imp 11833 89
v n47
* 5 11835
s 11836
+ 11837 1
= 11838 288
imp 11839 89
all 11840
imp 11841 89
+ 293 11836
= 142 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11842 11848
imp 11849 89
imp 281 11850
imp 5037 11851
all 11852
all 11853
imp 11854 5075
imp 11855 89
imp 11856 89
imp 262 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
= 5092 8467
imp 11866 89
imp 5090 11867
imp 11868 89
= 5099 7846
imp 11870 89
imp 2634 11871
imp 11872 89
+ 8467 7846
= 5105 11874
imp 11875 89
imp 2545 11876
imp 11877 89
imp 11878 5205
imp 11879 89
imp 11880 89
imp 11873 11881
imp 11882 89
imp 11883 89
imp 11869 11884
imp 11885 89
imp 11886 89
imp 11865 11887
imp 11888 89
imp 11889 89
imp 11834 11890
imp 11891 89
imp 11892 89
imp 11820 11893
imp 11894 89
imp 11895 89
imp 11806 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 4977 11922
imp 4962 11923
imp 4947 11924
imp 4932 11925
imp 11783 11926
all 11927
all 11928
all 11929
all 11930
all 11931
+ 1633 5693
= 11933 1471
imp 11932 11934
imp 11779 11935
imp 11767 11936
imp 11752 11937
imp 11737 11938
imp 4855 11939
imp 11722 11940
imp 11709 11941
imp 11697 11942
imp 11684 11943
imp 11607 11944
imp 11565 11945
imp 10949 11946
all 11947
all 11948
all 11949
all 11950
all 11951
all 11952
all 11953
= 184 6705
imp 11955 89
all 11956
imp 11957 89
imp 11958 939
all 11959
all 11960
s 5038
* 11962 5
s 11963
= 752 11964
imp 11965 89
all 11966
imp 11967 89
* 1 11964
+ 11969 127
= 17 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 11968 11975
imp 11976 89
imp 11977 89
imp 11961 11978
imp 11979 89
imp 11980 89
imp 262 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
= 59 5038
imp 11990 89
all 11991
imp 11992 89
= 1 5658
imp 1122 11994
imp 11993 11995
all 11996
imp 11997 89
imp 11533 11998
imp 11999 89
+ 5038 1
= 12001 51
imp 12002 89
all 12003
imp 12004 89
= 4425 0
imp 12005 12006
imp 1026 12006
= 184 4501
imp 12009 89
all 12010
imp 12011 89
* 5 8421
s 12013
+ 12014 1
= 12015 288
imp 12016 89
all 12017
imp 12018 89
+ 293 12013
= 142 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 281 12027
imp 12012 12028
all 12029
all 12030
= 752 8358
imp 12032 89
all 12033
imp 12034 89
+ 8363 127
= 17 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12035 12041
imp 12042 89
imp 12043 89
imp 12031 12044
imp 12045 89
imp 12046 89
imp 262 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 1267
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
= 247 5038
imp 12061 89
all 12062
imp 12063 89
* 5038 1
= 12065 5
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 1273 12070
imp 12064 12071
imp 12072 89
imp 12060 12073
imp 12074 89
imp 12075 89
imp 12008 12076
imp 12077 89
imp 12078 89
imp 12007 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12000 12084
imp 12000 89
imp 12086 11492
imp 12087 89
imp 12085 12088
imp 12089 89
imp 12090 89
imp 11989 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12005 11492
imp 6139 12028
all 12098
all 12099
imp 12100 6159
imp 12101 89
imp 12102 89
imp 262 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 1267
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 12073
imp 12117 89
imp 12118 89
imp 11494 12119
imp 12120 89
imp 12121 89
imp 12097 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12000 12127
imp 12086 10955
imp 12129 89
imp 12128 12130
imp 12131 89
imp 12132 89
imp 11475 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
= 184 8506
imp 12139 89
all 12140
imp 12141 89
imp 12142 939
all 12143
all 12144
s 6795
* 12146 5
s 12147
= 752 12148
imp 12149 89
all 12150
imp 12151 89
* 1 12148
+ 12153 127
= 17 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12152 12159
imp 12160 89
imp 12161 89
imp 12145 12162
imp 12163 89
imp 12164 89
imp 262 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12005 4681
imp 4734 12028
all 12175
all 12176
imp 12177 4754
imp 12178 89
imp 12179 89
imp 262 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 1267
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 12073
imp 12194 89
imp 12195 89
imp 4730 12196
imp 12197 89
imp 12198 89
imp 12174 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12000 12204
imp 12086 4783
imp 12206 89
imp 12205 12207
imp 12208 89
imp 12209 89
imp 12173 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
+ 10356 1
= 12216 4796
imp 12217 89
all 12218
imp 12219 89
+ 4801 4987
= 777 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12220 12226
imp 12227 89
= 11685 4812
imp 12229 89
all 12230
imp 12231 89
+ 4817 4982
= 599 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12232 12238
imp 12239 89
+ 10524 1
= 12241 4830
imp 12242 89
all 12243
imp 12244 89
+ 4835 9365
= 142 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12245 12251
imp 12252 89
* 9223 606
s 12254
= 319 12255
imp 12256 89
all 12257
imp 12258 89
* 1 12255
+ 12260 0
= 777 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12259 12266
imp 12267 89
* 9223 282
s 12269
= 319 12270
imp 12271 89
all 12272
imp 12273 89
* 1 12270
+ 12275 0
= 599 12276
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 12274 12281
imp 12282 89
* 9223 127
s 12284
= 319 12285
imp 12286 89
all 12287
imp 12288 89
* 1 12285
+ 12290 0
= 142 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12289 12296
imp 12297 89
= 10594 9225
imp 12299 89
all 12300
imp 12301 89
+ 9230 5093
= 17 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12302 12308
imp 12309 89
= 1433 5038
imp 12311 89
all 12312
imp 12313 89
= 9623 0
imp 12315 4980
= 319 10198
imp 12317 89
all 12318
imp 12319 89
= 7 10762
imp 12321 89
all 12322
imp 12323 89
* 10198 777
+ 12325 1
= 12326 1471
imp 12327 89
imp 12324 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12320 12333
imp 12334 89
imp 12316 12335
imp 12336 89
imp 12315 5005
* 10198 606
+ 12339 1
= 12340 1532
imp 12341 89
imp 12324 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12320 12347
imp 12348 89
imp 12338 12349
imp 12350 89
imp 12315 2795
* 10198 599
+ 12353 1
= 12354 1423
imp 12355 89
imp 12324 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12320 12361
imp 12362 89
imp 12352 12363
imp 12364 89
v n48
* 5 12366
s 12367
+ 12368 1
= 12369 288
imp 12370 89
all 12371
imp 12372 89
+ 293 12367
= 142 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
imp 281 12381
imp 5037 12382
all 12383
all 12384
imp 12385 5075
imp 12386 89
imp 12387 89
imp 262 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
= 5092 9052
imp 12397 89
imp 5090 12398
imp 12399 89
= 5099 8467
imp 12401 89
imp 2634 12402
imp 12403 89
+ 9052 8467
= 5105 12405
imp 12406 89
imp 2545 12407
imp 12408 89
imp 12409 5205
imp 12410 89
imp 12411 89
imp 12404 12412
imp 12413 89
imp 12414 89
imp 12400 12415
imp 12416 89
imp 12417 89
imp 12396 12418
imp 12419 89
imp 12420 89
imp 12365 12421
imp 12422 89
imp 12423 89
imp 12351 12424
imp 12425 89
imp 12426 89
imp 12337 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 4977 12453
imp 4962 12454
imp 4947 12455
imp 4932 12456
imp 12314 12457
all 12458
all 12459
all 12460
all 12461
all 12462
+ 4826 5100
= 12464 777
imp 12463 12465
imp 12310 12466
imp 12298 12467
imp 12283 12468
imp 12268 12469
imp 4855 12470
imp 12253 12471
imp 12240 12472
imp 12228 12473
imp 12215 12474
imp 12138 12475
imp 12096 12476
imp 11486 12477
all 12478
all 12479
all 12480
all 12481
all 12482
all 12483
all 12484
all 12485
= 184 6710
imp 12487 89
all 12488
imp 12489 89
imp 12490 939
all 12491
all 12492
s 6702
* 12494 5
s 12495
= 752 12496
imp 12497 89
all 12498
imp 12499 89
* 1 12496
+ 12501 127
= 17 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12500 12507
imp 12508 89
imp 12509 89
imp 12493 12510
imp 12511 89
imp 12512 89
imp 262 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
= 59 6702
imp 12522 89
all 12523
imp 12524 89
= 1 5038
imp 1122 12526
imp 12525 12527
all 12528
imp 12529 89
imp 12064 12530
imp 12531 89
+ 6702 1
= 12533 51
imp 12534 89
all 12535
imp 12536 89
= 4445 0
imp 12537 12538
imp 1026 12538
= 184 5898
imp 12541 89
all 12542
imp 12543 89
imp 12544 6772
all 12545
all 12546
= 752 8949
imp 12548 89
all 12549
imp 12550 89
+ 8954 127
= 17 12552
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 12551 12557
imp 12558 89
imp 12559 89
imp 12547 12560
imp 12561 89
imp 12562 89
imp 262 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 1267
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
= 247 6702
imp 12577 89
all 12578
imp 12579 89
* 6702 1
= 12581 5
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 1273 12586
imp 12580 12587
imp 12588 89
imp 12576 12589
imp 12590 89
imp 12591 89
imp 12540 12592
imp 12593 89
imp 12594 89
imp 12539 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12532 12600
imp 12532 89
imp 12602 12006
imp 12603 89
imp 12601 12604
imp 12605 89
imp 12606 89
imp 12521 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12537 4580
imp 4632 6772
all 12614
all 12615
imp 12616 4652
imp 12617 89
imp 12618 89
imp 262 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 1267
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 12589
imp 12633 89
imp 12634 89
imp 4628 12635
imp 12636 89
imp 12637 89
imp 12613 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12532 12643
imp 12602 4681
imp 12645 89
imp 12644 12646
imp 12647 89
imp 12648 89
imp 11989 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
= 184 9091
imp 12655 89
all 12656
imp 12657 89
imp 12658 939
all 12659
all 12660
s 7885
* 12662 5
s 12663
= 752 12664
imp 12665 89
all 12666
imp 12667 89
* 1 12664
+ 12669 127
= 17 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12668 12675
imp 12676 89
imp 12677 89
imp 12661 12678
imp 12679 89
imp 12680 89
imp 262 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12537 4681
imp 4734 6772
all 12691
all 12692
imp 12693 4754
imp 12694 89
imp 12695 89
imp 262 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 1267
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 12589
imp 12710 89
imp 12711 89
imp 4730 12712
imp 12713 89
imp 12714 89
imp 12690 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12532 12720
imp 12602 4783
imp 12722 89
imp 12721 12723
imp 12724 89
imp 12725 89
imp 12689 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
+ 10911 1
= 12732 4796
imp 12733 89
all 12734
imp 12735 89
+ 4801 8078
= 777 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
= 12216 4812
imp 12745 89
all 12746
imp 12747 89
+ 4817 4987
= 599 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12748 12754
imp 12755 89
+ 11078 1
= 12757 4830
imp 12758 89
all 12759
imp 12760 89
+ 4835 9945
= 142 12762
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 12761 12767
imp 12768 89
* 9785 606
s 12770
= 319 12771
imp 12772 89
all 12773
imp 12774 89
* 1 12771
+ 12776 0
= 777 12777
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 12775 12782
imp 12783 89
* 9785 282
s 12785
= 319 12786
imp 12787 89
all 12788
imp 12789 89
* 1 12786
+ 12791 0
= 599 12792
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12790 12797
imp 12798 89
* 9785 127
s 12800
= 319 12801
imp 12802 89
all 12803
imp 12804 89
* 1 12801
+ 12806 0
= 142 12807
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 12805 12812
imp 12813 89
= 11148 9787
imp 12815 89
all 12816
imp 12817 89
+ 9792 4978
= 17 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12818 12824
imp 12825 89
= 1433 6702
imp 12827 89
all 12828
imp 12829 89
= 10198 0
imp 12831 4980
= 319 10762
imp 12833 89
all 12834
imp 12835 89
= 7 11305
imp 12837 89
all 12838
imp 12839 89
* 10762 777
+ 12841 1
= 12842 1471
imp 12843 89
imp 12840 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12836 12849
imp 12850 89
imp 12832 12851
imp 12852 89
imp 12831 5005
* 10762 606
+ 12855 1
= 12856 1532
imp 12857 89
imp 12840 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12836 12863
imp 12864 89
imp 12854 12865
imp 12866 89
imp 12831 2795
* 10762 599
+ 12869 1
= 12870 1423
imp 12871 89
imp 12840 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12836 12877
imp 12878 89
imp 12868 12879
imp 12880 89
v n49
* 5 12882
s 12883
+ 12884 1
= 12885 288
imp 12886 89
all 12887
imp 12888 89
+ 293 12883
= 142 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 281 12897
imp 5037 12898
all 12899
all 12900
imp 12901 5075
imp 12902 89
imp 12903 89
imp 262 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
= 5092 9623
imp 12913 89
imp 5090 12914
imp 12915 89
= 5099 9052
imp 12917 89
imp 2634 12918
imp 12919 89
+ 9623 9052
= 5105 12921
imp 12922 89
imp 2545 12923
imp 12924 89
imp 12925 5205
imp 12926 89
imp 12927 89
imp 12920 12928
imp 12929 89
imp 12930 89
imp 12916 12931
imp 12932 89
imp 12933 89
imp 12912 12934
imp 12935 89
imp 12936 89
imp 12881 12937
imp 12938 89
imp 12939 89
imp 12867 12940
imp 12941 89
imp 12942 89
imp 12853 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 4977 12969
imp 4962 12970
imp 4947 12971
imp 4932 12972
imp 12830 12973
all 12974
all 12975
all 12976
all 12977
all 12978
+ 4420 810
+ 12980 5093
= 12981 777
imp 12979 12982
imp 12826 12983
imp 12814 12984
imp 12799 12985
imp 12784 12986
imp 4855 12987
imp 12769 12988
imp 12756 12989
imp 12744 12990
imp 12731 12991
imp 12654 12992
imp 12612 12993
imp 12000 12994
all 12995
all 12996
all 12997
all 12998
all 12999
all 13000
all 13001
all 13002
all 13003
= 184 7800
imp 13005 89
all 13006
imp 13007 89
imp 13008 939
all 13009
all 13010
s 6705
* 13012 5
s 13013
= 752 13014
imp 13015 89
all 13016
imp 13017 89
* 1 13014
+ 13019 127
= 17 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13018 13025
imp 13026 89
imp 13027 89
imp 13011 13028
imp 13029 89
imp 13030 89
imp 262 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
= 59 6705
imp 13040 89
all 13041
imp 13042 89
= 1 6702
imp 1122 13044
imp 13043 13045
all 13046
imp 13047 89
imp 12580 13048
imp 13049 89
+ 6705 1
= 13051 51
imp 13052 89
all 13053
imp 13054 89
imp 13055 4494
imp 4500 7862
all 13057
all 13058
imp 13059 4537
imp 13060 89
imp 13061 89
imp 262 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 1267
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
= 247 6705
imp 13076 89
all 13077
imp 13078 89
* 6705 1
= 13080 5
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 1273 13085
imp 13079 13086
imp 13087 89
imp 13075 13088
imp 13089 89
imp 13090 89
imp 4496 13091
imp 13092 89
imp 13093 89
imp 13056 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13050 13099
imp 13050 89
imp 13101 4580
imp 13102 89
imp 13100 13103
imp 13104 89
imp 13105 89
imp 13039 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13055 4580
imp 4632 7862
all 13113
all 13114
imp 13115 4652
imp 13116 89
imp 13117 89
imp 262 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 1267
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 13088
imp 13132 89
imp 13133 89
imp 4628 13134
imp 13135 89
imp 13136 89
imp 13112 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13050 13142
imp 13101 4681
imp 13144 89
imp 13143 13145
imp 13146 89
imp 13147 89
imp 12521 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
= 184 9662
imp 13154 89
all 13155
imp 13156 89
imp 13157 939
all 13158
all 13159
s 8506
* 13161 5
s 13162
= 752 13163
imp 13164 89
all 13165
imp 13166 89
* 1 13163
+ 13168 127
= 17 13169
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 13167 13174
imp 13175 89
imp 13176 89
imp 13160 13177
imp 13178 89
imp 13179 89
imp 262 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13055 4681
imp 4734 7862
all 13190
all 13191
imp 13192 4754
imp 13193 89
imp 13194 89
imp 262 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 1267
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 13088
imp 13209 89
imp 13210 89
imp 4730 13211
imp 13212 89
imp 13213 89
imp 13189 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13050 13219
imp 13101 4783
imp 13221 89
imp 13220 13222
imp 13223 89
imp 13224 89
imp 13188 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
+ 11448 1
= 13231 4796
imp 13232 89
all 13233
imp 13234 89
+ 4801 5658
= 777 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13235 13241
imp 13242 89
= 12732 4812
imp 13244 89
all 13245
imp 13246 89
+ 4817 8078
= 599 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
+ 11615 1
= 13256 4830
imp 13257 89
all 13258
imp 13259 89
+ 4835 10516
= 142 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13260 13266
imp 13267 89
* 10356 606
s 13269
= 319 13270
imp 13271 89
all 13272
imp 13273 89
* 1 13270
+ 13275 0
= 777 13276
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 13274 13281
imp 13282 89
* 10356 282
s 13284
= 319 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 0
= 599 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
* 10356 127
s 13299
= 319 13300
imp 13301 89
all 13302
imp 13303 89
* 1 13300
+ 13305 0
= 142 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13304 13311
imp 13312 89
= 11685 10358
imp 13314 89
all 13315
imp 13316 89
+ 10363 4982
= 17 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
= 1433 6705
imp 13326 89
all 13327
imp 13328 89
= 10762 0
imp 13330 4980
= 319 11305
imp 13332 89
all 13333
imp 13334 89
= 7 11835
imp 13336 89
all 13337
imp 13338 89
* 11305 777
+ 13340 1
= 13341 1471
imp 13342 89
imp 13339 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13335 13348
imp 13349 89
imp 13331 13350
imp 13351 89
imp 13330 5005
* 11305 606
+ 13354 1
= 13355 1532
imp 13356 89
imp 13339 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13335 13362
imp 13363 89
imp 13353 13364
imp 13365 89
imp 13330 2795
* 11305 599
+ 13368 1
= 13369 1423
imp 13370 89
imp 13339 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13335 13376
imp 13377 89
imp 13367 13378
imp 13379 89
v n50
* 5 13381
s 13382
+ 13383 1
= 13384 288
imp 13385 89
all 13386
imp 13387 89
+ 293 13382
= 142 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
imp 281 13396
imp 5037 13397
all 13398
all 13399
imp 13400 5075
imp 13401 89
imp 13402 89
imp 262 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
= 5092 10198
imp 13412 89
imp 5090 13413
imp 13414 89
= 5099 9623
imp 13416 89
imp 2634 13417
imp 13418 89
+ 10198 9623
= 5105 13420
imp 13421 89
imp 2545 13422
imp 13423 89
imp 13424 5205
imp 13425 89
imp 13426 89
imp 13419 13427
imp 13428 89
imp 13429 89
imp 13415 13430
imp 13431 89
imp 13432 89
imp 13411 13433
imp 13434 89
imp 13435 89
imp 13380 13436
imp 13437 89
imp 13438 89
imp 13366 13439
imp 13440 89
imp 13441 89
imp 13352 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 4977 13468
imp 4962 13469
imp 4947 13470
imp 4932 13471
imp 13329 13472
all 13473
all 13474
all 13475
all 13476
all 13477
+ 1793 4978
= 13479 777
imp 13478 13480
imp 13325 13481
imp 13313 13482
imp 13298 13483
imp 13283 13484
imp 4855 13485
imp 13268 13486
imp 13255 13487
imp 13243 13488
imp 13230 13489
imp 13153 13490
imp 13111 13491
imp 12532 13492
all 13493
all 13494
all 13495
all 13496
all 13497
all 13498
all 13499
all 13500
all 13501
all 13502
= 184 8421
imp 13504 89
all 13505
imp 13506 89
imp 13507 939
all 13508
all 13509
s 6710
* 13511 5
s 13512
= 752 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 127
= 17 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
imp 13526 89
imp 13510 13527
imp 13528 89
imp 13529 89
imp 262 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
= 59 6710
imp 13539 89
all 13540
imp 13541 89
= 1 6705
imp 1122 13543
imp 13542 13544
all 13545
imp 13546 89
imp 13079 13547
imp 13548 89
+ 6710 1
= 13550 51
imp 13551 89
all 13552
imp 13553 89
imp 13554 4494
imp 4500 8483
all 13556
all 13557
imp 13558 4537
imp 13559 89
imp 13560 89
imp 262 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 1267
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
= 247 6710
imp 13575 89
all 13576
imp 13577 89
* 6710 1
= 13579 5
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 1273 13584
imp 13578 13585
imp 13586 89
imp 13574 13587
imp 13588 89
imp 13589 89
imp 4496 13590
imp 13591 89
imp 13592 89
imp 13555 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13549 13598
imp 13549 89
imp 13600 4580
imp 13601 89
imp 13599 13602
imp 13603 89
imp 13604 89
imp 13538 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13554 4580
imp 4632 8483
all 13612
all 13613
imp 13614 4652
imp 13615 89
imp 13616 89
imp 262 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 1267
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 13587
imp 13631 89
imp 13632 89
imp 4628 13633
imp 13634 89
imp 13635 89
imp 13611 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13549 13641
imp 13600 4681
imp 13643 89
imp 13642 13644
imp 13645 89
imp 13646 89
imp 13039 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
= 184 10237
imp 13653 89
all 13654
imp 13655 89
imp 13656 939
all 13657
all 13658
s 9091
* 13660 5
s 13661
= 752 13662
imp 13663 89
all 13664
imp 13665 89
* 1 13662
+ 13667 127
= 17 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13666 13673
imp 13674 89
imp 13675 89
imp 13659 13676
imp 13677 89
imp 13678 89
imp 262 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13554 4681
imp 4734 8483
all 13689
all 13690
imp 13691 4754
imp 13692 89
imp 13693 89
imp 262 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 1267
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 13587
imp 13708 89
imp 13709 89
imp 4730 13710
imp 13711 89
imp 13712 89
imp 13688 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13549 13718
imp 13600 4783
imp 13720 89
imp 13719 13721
imp 13722 89
imp 13723 89
imp 13687 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
+ 11962 1
= 13730 4796
imp 13731 89
all 13732
imp 13733 89
+ 4801 5038
= 777 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13734 13740
imp 13741 89
= 13231 4812
imp 13743 89
all 13744
imp 13745 89
+ 4817 5658
= 599 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
+ 12146 1
= 13755 4830
imp 13756 89
all 13757
imp 13758 89
+ 4835 6795
= 142 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
* 10911 606
s 13768
= 319 13769
imp 13770 89
all 13771
imp 13772 89
* 1 13769
+ 13774 0
= 777 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13773 13780
imp 13781 89
* 10911 282
s 13783
= 319 13784
imp 13785 89
all 13786
imp 13787 89
* 1 13784
+ 13789 0
= 599 13790
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 13788 13795
imp 13796 89
* 10911 127
s 13798
= 319 13799
imp 13800 89
all 13801
imp 13802 89
* 1 13799
+ 13804 0
= 142 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13803 13810
imp 13811 89
= 4901 10913
imp 13813 89
all 13814
imp 13815 89
+ 10918 1471
= 17 13817
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 13816 13822
imp 13823 89
= 1433 6710
imp 13825 89
all 13826
imp 13827 89
= 11305 0
imp 13829 4980
= 319 11835
imp 13831 89
all 13832
imp 13833 89
= 7 12366
imp 13835 89
all 13836
imp 13837 89
* 11835 777
+ 13839 1
= 13840 1471
imp 13841 89
imp 13838 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13834 13847
imp 13848 89
imp 13830 13849
imp 13850 89
imp 13829 5005
* 11835 606
+ 13853 1
= 13854 1532
imp 13855 89
imp 13838 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13834 13861
imp 13862 89
imp 13852 13863
imp 13864 89
imp 13829 2795
* 11835 599
+ 13867 1
= 13868 1423
imp 13869 89
imp 13838 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13834 13875
imp 13876 89
imp 13866 13877
imp 13878 89
v n51
* 5 13880
s 13881
+ 13882 1
= 13883 288
imp 13884 89
all 13885
imp 13886 89
+ 293 13881
= 142 13888
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13887 13893
imp 13894 89
imp 281 13895
imp 5037 13896
all 13897
all 13898
imp 13899 5075
imp 13900 89
imp 13901 89
imp 262 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
= 5092 10762
imp 13911 89
imp 5090 13912
imp 13913 89
= 5099 10198
imp 13915 89
imp 2634 13916
imp 13917 89
+ 10762 10198
= 5105 13919
imp 13920 89
imp 2545 13921
imp 13922 89
imp 13923 5205
imp 13924 89
imp 13925 89
imp 13918 13926
imp 13927 89
imp 13928 89
imp 13914 13929
imp 13930 89
imp 13931 89
imp 13910 13932
imp 13933 89
imp 13934 89
imp 13879 13935
imp 13936 89
imp 13937 89
imp 13865 13938
imp 13939 89
imp 13940 89
imp 13851 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 4977 13967
imp 4962 13968
imp 4947 13969
imp 4932 13970
imp 13828 13971
all 13972
all 13973
all 13974
all 13975
all 13976
imp 13977 5261
imp 13824 13978
imp 13812 13979
imp 13797 13980
imp 13782 13981
imp 4855 13982
imp 13767 13983
imp 13754 13984
imp 13742 13985
imp 13729 13986
imp 13652 13987
imp 13610 13988
imp 13050 13989
all 13990
all 13991
all 13992
all 13993
all 13994
all 13995
all 13996
all 13997
all 13998
all 13999
all 14000
= 184 6756
imp 14002 89
all 14003
imp 14004 89
imp 14005 939
all 14006
all 14007
s 7800
* 14009 5
s 14010
= 752 14011
imp 14012 89
all 14013
imp 14014 89
* 1 14011
+ 14016 127
= 17 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14015 14022
imp 14023 89
imp 14024 89
imp 14008 14025
imp 14026 89
imp 14027 89
imp 262 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
= 59 7800
imp 14037 89
all 14038
imp 14039 89
= 1 6710
imp 1122 14041
imp 14040 14042
all 14043
imp 14044 89
imp 13578 14045
imp 14046 89
+ 7800 1
= 14048 51
imp 14049 89
all 14050
imp 14051 89
imp 14052 4494
imp 4500 9068
all 14054
all 14055
imp 14056 4537
imp 14057 89
imp 14058 89
imp 262 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 1267
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
= 247 7800
imp 14073 89
all 14074
imp 14075 89
* 7800 1
= 14077 5
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 1273 14082
imp 14076 14083
imp 14084 89
imp 14072 14085
imp 14086 89
imp 14087 89
imp 4496 14088
imp 14089 89
imp 14090 89
imp 14053 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14047 14096
imp 14047 89
imp 14098 4580
imp 14099 89
imp 14097 14100
imp 14101 89
imp 14102 89
imp 14036 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14052 4580
imp 4632 9068
all 14110
all 14111
imp 14112 4652
imp 14113 89
imp 14114 89
imp 262 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 1267
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 14085
imp 14129 89
imp 14130 89
imp 4628 14131
imp 14132 89
imp 14133 89
imp 14109 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14047 14139
imp 14098 4681
imp 14141 89
imp 14140 14142
imp 14143 89
imp 14144 89
imp 13538 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
= 184 10801
imp 14151 89
all 14152
imp 14153 89
imp 14154 939
all 14155
all 14156
s 9662
* 14158 5
s 14159
= 752 14160
imp 14161 89
all 14162
imp 14163 89
* 1 14160
+ 14165 127
= 17 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14164 14171
imp 14172 89
imp 14173 89
imp 14157 14174
imp 14175 89
imp 14176 89
imp 262 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14052 4681
imp 4734 9068
all 14187
all 14188
imp 14189 4754
imp 14190 89
imp 14191 89
imp 262 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 1267
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 14085
imp 14206 89
imp 14207 89
imp 4730 14208
imp 14209 89
imp 14210 89
imp 14186 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14047 14216
imp 14098 4783
imp 14218 89
imp 14217 14219
imp 14220 89
imp 14221 89
imp 14185 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
+ 12494 1
= 14228 4796
imp 14229 89
all 14230
imp 14231 89
+ 4801 6702
= 777 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
= 13730 4812
imp 14241 89
all 14242
imp 14243 89
+ 4817 5038
= 599 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14244 14250
imp 14251 89
+ 12662 1
= 14253 4830
imp 14254 89
all 14255
imp 14256 89
+ 4835 7885
= 142 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14257 14263
imp 14264 89
= 11835 0
imp 14266 4980
= 319 12366
imp 14268 89
all 14269
imp 14270 89
= 7 12882
imp 14272 89
all 14273
imp 14274 89
* 12366 777
+ 14276 1
= 14277 1471
imp 14278 89
imp 14275 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14271 14284
imp 14285 89
imp 14267 14286
imp 14287 89
imp 14266 5005
* 12366 606
+ 14290 1
= 14291 1532
imp 14292 89
imp 14275 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14271 14298
imp 14299 89
imp 14289 14300
imp 14301 89
imp 14266 2795
* 12366 599
+ 14304 1
= 14305 1423
imp 14306 89
imp 14275 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14271 14312
imp 14313 89
imp 14303 14314
imp 14315 89
v n52
* 5 14317
s 14318
+ 14319 1
= 14320 288
imp 14321 89
all 14322
imp 14323 89
+ 293 14318
= 142 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14324 14330
imp 14331 89
imp 281 14332
imp 5037 14333
all 14334
all 14335
imp 14336 5075
imp 14337 89
imp 14338 89
imp 262 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
= 5092 11305
imp 14348 89
imp 5090 14349
imp 14350 89
= 5099 10762
imp 14352 89
imp 2634 14353
imp 14354 89
+ 11305 10762
= 5105 14356
imp 14357 89
imp 2545 14358
imp 14359 89
imp 14360 5205
imp 14361 89
imp 14362 89
imp 14355 14363
imp 14364 89
imp 14365 89
imp 14351 14366
imp 14367 89
imp 14368 89
imp 14347 14369
imp 14370 89
imp 14371 89
imp 14316 14372
imp 14373 89
imp 14374 89
imp 14302 14375
imp 14376 89
imp 14377 89
imp 14288 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 4977 14404
imp 4962 14405
imp 4947 14406
imp 4932 14407
imp 4917 14408
all 14409
all 14410
all 14411
all 14412
all 14413
imp 14414 5261
imp 4913 14415
imp 4900 14416
imp 4885 14417
imp 4870 14418
imp 4855 14419
imp 14265 14420
imp 14252 14421
imp 14240 14422
imp 14227 14423
imp 14150 14424
imp 14108 14425
imp 13549 14426
all 14427
all 14428
all 14429
all 14430
all 14431
all 14432
all 14433
all 14434
all 14435
all 14436
all 14437
all 14438
= 184 7846
imp 14440 89
all 14441
imp 14442 89
imp 14443 939
all 14444
all 14445
s 8421
* 14447 5
s 14448
= 752 14449
imp 14450 89
all 14451
imp 14452 89
* 1 14449
+ 14454 127
= 17 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14453 14460
imp 14461 89
imp 14462 89
imp 14446 14463
imp 14464 89
imp 14465 89
imp 262 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
= 59 8421
imp 14475 89
all 14476
imp 14477 89
= 1 7800
imp 1122 14479
imp 14478 14480
all 14481
imp 14482 89
imp 14076 14483
imp 14484 89
+ 8421 1
= 14486 51
imp 14487 89
all 14488
imp 14489 89
imp 14490 4494
imp 4500 9639
all 14492
all 14493
imp 14494 4537
imp 14495 89
imp 14496 89
imp 262 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14505 1267
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
= 247 8421
imp 14511 89
all 14512
imp 14513 89
* 8421 1
= 14515 5
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 1273 14520
imp 14514 14521
imp 14522 89
imp 14510 14523
imp 14524 89
imp 14525 89
imp 4496 14526
imp 14527 89
imp 14528 89
imp 14491 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14485 14534
imp 14485 89
imp 14536 4580
imp 14537 89
imp 14535 14538
imp 14539 89
imp 14540 89
imp 14474 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14490 4580
imp 4632 9639
all 14548
all 14549
imp 14550 4652
imp 14551 89
imp 14552 89
imp 262 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 1267
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 14523
imp 14567 89
imp 14568 89
imp 4628 14569
imp 14570 89
imp 14571 89
imp 14547 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14485 14577
imp 14536 4681
imp 14579 89
imp 14578 14580
imp 14581 89
imp 14582 89
imp 4626 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
+ 7846 4591
= 184 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 939
all 14594
all 14595
+ 8421 4425
s 14597
* 14598 5
s 14599
= 752 14600
imp 14601 89
all 14602
imp 14603 89
* 1 14600
+ 14605 127
= 17 14606
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14604 14611
imp 14612 89
imp 14613 89
imp 14596 14614
imp 14615 89
imp 14616 89
imp 262 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14490 4681
imp 4734 9639
all 14627
all 14628
imp 14629 4754
imp 14630 89
imp 14631 89
imp 262 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 1267
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 14523
imp 14646 89
imp 14647 89
imp 4730 14648
imp 14649 89
imp 14650 89
imp 14626 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14485 14656
imp 14536 4783
imp 14658 89
imp 14657 14659
imp 14660 89
imp 14661 89
imp 14625 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
+ 13012 1
= 14668 4796
imp 14669 89
all 14670
imp 14671 89
+ 4801 6705
= 777 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14672 14678
imp 14679 89
+ 6705 1463
s 14681
+ 14682 1
= 14683 4830
imp 14684 89
all 14685
imp 14686 89
+ 4835 14681
= 142 14688
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 14687 14693
imp 14694 89
= 12366 0
imp 14696 4980
= 319 12882
imp 14698 89
all 14699
imp 14700 89
= 7 13381
imp 14702 89
all 14703
imp 14704 89
* 12882 777
+ 14706 1
= 14707 1471
imp 14708 89
imp 14705 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14701 14714
imp 14715 89
imp 14697 14716
imp 14717 89
imp 14696 5005
* 12882 606
+ 14720 1
= 14721 1532
imp 14722 89
imp 14705 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14701 14728
imp 14729 89
imp 14719 14730
imp 14731 89
imp 14696 2795
* 12882 599
+ 14734 1
= 14735 1423
imp 14736 89
imp 14705 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14701 14742
imp 14743 89
imp 14733 14744
imp 14745 89
v n53
* 5 14747
s 14748
+ 14749 1
= 14750 288
imp 14751 89
all 14752
imp 14753 89
+ 293 14748
= 142 14755
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 14754 14760
imp 14761 89
imp 281 14762
imp 5037 14763
all 14764
all 14765
imp 14766 5075
imp 14767 89
imp 14768 89
imp 262 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
= 5092 11835
imp 14778 89
imp 5090 14779
imp 14780 89
+ 11835 5100
= 5105 14782
imp 14783 89
imp 2545 14784
imp 14785 89
imp 14786 5205
imp 14787 89
imp 14788 89
imp 5104 14789
imp 14790 89
imp 14791 89
imp 14781 14792
imp 14793 89
imp 14794 89
imp 14777 14795
imp 14796 89
imp 14797 89
imp 14746 14798
imp 14799 89
imp 14800 89
imp 14732 14801
imp 14802 89
imp 14803 89
imp 14718 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 4977 14830
imp 4962 14831
imp 4947 14832
imp 4932 14833
imp 4917 14834
all 14835
all 14836
all 14837
all 14838
all 14839
imp 14840 5261
imp 4913 14841
imp 4900 14842
imp 4885 14843
imp 4870 14844
imp 4855 14845
imp 14695 14846
imp 4825 14847
imp 14680 14848
imp 14667 14849
imp 14588 14850
imp 14546 14851
imp 14047 14852
all 14853
all 14854
all 14855
all 14856
all 14857
all 14858
all 14859
all 14860
all 14861
all 14862
all 14863
all 14864
all 14865
= 59 6756
imp 14867 89
all 14868
imp 14869 89
= 1 8421
imp 1122 14871
imp 14870 14872
all 14873
imp 14874 89
imp 14514 14875
imp 14876 89
+ 6756 1
= 14878 51
imp 14879 89
all 14880
imp 14881 89
imp 14882 4494
imp 4500 10214
all 14884
all 14885
imp 14886 4537
imp 14887 89
imp 14888 89
imp 262 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 1267
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
= 247 6756
imp 14903 89
all 14904
imp 14905 89
* 6756 1
= 14907 5
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 1273 14912
imp 14906 14913
imp 14914 89
imp 14902 14915
imp 14916 89
imp 14917 89
imp 4496 14918
imp 14919 89
imp 14920 89
imp 14883 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14877 14926
imp 14877 89
imp 14928 4580
imp 14929 89
imp 14927 14930
imp 14931 89
imp 14932 89
imp 4473 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14882 4580
imp 4632 10214
all 14940
all 14941
imp 14942 4652
imp 14943 89
imp 14944 89
imp 262 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14953 1267
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 14958 14915
imp 14959 89
imp 14960 89
imp 4628 14961
imp 14962 89
imp 14963 89
imp 14939 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14877 14969
imp 14928 4681
imp 14971 89
imp 14970 14972
imp 14973 89
imp 14974 89
imp 4626 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14882 4681
imp 4734 10214
all 14982
all 14983
imp 14984 4754
imp 14985 89
imp 14986 89
imp 262 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 1267
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 15000 14915
imp 15001 89
imp 15002 89
imp 4730 15003
imp 15004 89
imp 15005 89
imp 14981 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 14877 15011
imp 14928 4783
imp 15013 89
imp 15012 15014
imp 15015 89
imp 15016 89
imp 4728 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
= 12882 0
imp 15023 4980
= 319 13381
imp 15025 89
all 15026
imp 15027 89
= 7 13880
imp 15029 89
all 15030
imp 15031 89
* 13381 777
+ 15033 1
= 15034 1471
imp 15035 89
imp 15032 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15028 15041
imp 15042 89
imp 15024 15043
imp 15044 89
imp 15023 5005
* 13381 606
+ 15047 1
= 15048 1532
imp 15049 89
imp 15032 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15028 15055
imp 15056 89
imp 15046 15057
imp 15058 89
imp 15023 2795
* 13381 599
+ 15061 1
= 15062 1423
imp 15063 89
imp 15032 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15028 15069
imp 15070 89
imp 15060 15071
imp 15072 89
v n54
* 5 15074
s 15075
+ 15076 1
= 15077 288
imp 15078 89
all 15079
imp 15080 89
+ 293 15075
= 142 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
imp 15081 15087
imp 15088 89
imp 281 15089
imp 5037 15090
all 15091
all 15092
imp 15093 5075
imp 15094 89
imp 15095 89
imp 262 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 5214
imp 15105 89
imp 15106 89
imp 15073 15107
imp 15108 89
imp 15109 89
imp 15059 15110
imp 15111 89
imp 15112 89
imp 15045 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 4977 15139
imp 4962 15140
imp 4947 15141
imp 4932 15142
imp 4917 15143
all 15144
all 15145
all 15146
all 15147
all 15148
imp 15149 5261
imp 4913 15150
imp 4900 15151
imp 4885 15152
imp 4870 15153
imp 4855 15154
imp 4843 15155
imp 4825 15156
imp 4809 15157
imp 15022 15158
imp 14980 15159
imp 14938 15160
imp 14485 15161
all 15162
all 15163
all 15164
all 15165
all 15166
all 15167
all 15168
all 15169
all 15170
all 15171
all 15172
all 15173
all 15174
all 15175
spec 5289 5132 5791
spec 15176 4437 15177
spec 14866 4591 15178
spec 14439 4445 15179
spec 14001 4425 15180
spec 13503 599 15181
spec 13004 282 15182
spec 12486 142 15183
spec 11954 1463 15184
spec 11440 1434 15185
spec 10903 1471 15186
spec 10348 1532 15187
spec 9777 1423 15188
spec 9215 810 15189
spec 8634 777 15190
spec 8025 606 15191
mp 6435 15192 5791
mp 7380 15193 5791
mp 7289 15194 5791
mp 7198 15195 5791
mp 7054 15196 5791
mp 7037 15197 5791
mp 7021 15198 5791
mp 7005 15199 5791
mp 6990 15200 5791
mp 6975 15201 5791
mp 6960 15202 5791
mp 6945 15203 5791
mp 6929 15204 5791
refl 6611
law 15206
subst 6637 6611 142 15205 15207
imp 6440 5005
imp 1135 5005
imp 7111 6460
all 15211
all 15212
imp 15213 7146
imp 15214 89
imp 15215 89
imp 262 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 1168
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 1178 6493
imp 6486 15230
imp 15231 89
imp 15229 15232
imp 15233 89
imp 15234 89
imp 15210 15235
imp 15236 89
imp 15237 89
imp 15209 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 6435 15243
imp 6509 2795
imp 15245 89
imp 15244 15246
imp 15247 89
= 6582 0
imp 15249 5005
* 6518 282
= 64 15251
imp 15252 89
imp 7157 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15249 89
imp 15259 7172
imp 7166 15260
imp 15261 89
imp 15258 15262
imp 15263 89
imp 15264 89
imp 15250 15265
imp 15266 89
imp 15267 89
imp 7106 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 7100 15273
imp 15274 7190
imp 15275 89
imp 7105 1028
imp 6516 1028
imp 1212 7127
all 15279
all 15280
imp 15281 1231
imp 15282 89
imp 15283 89
imp 262 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 6520
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 6526 7172
imp 7166 15298
imp 15299 89
imp 15297 15300
imp 15301 89
imp 15302 89
imp 15278 15303
imp 15304 89
imp 15305 89
imp 15277 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 7100 15311
imp 7188 1026
imp 15313 89
imp 15312 15314
imp 15315 89
imp 7105 1026
imp 1033 7127
all 15318
all 15319
imp 15320 1068
imp 15321 89
imp 15322 89
imp 262 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 15331 2297
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 2262 7172
imp 7166 15337
imp 15338 89
imp 15336 15339
imp 15340 89
imp 15341 89
imp 2281 15342
imp 15343 89
imp 15344 89
imp 15317 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 7100 15350
imp 7188 206
imp 15352 89
imp 15351 15353
imp 15354 89
= 282 8
imp 15355 15356
imp 15316 15357
imp 15276 15358
= 15251 0
imp 15360 4980
* 4437 606
* 15362 599
= 64 15363
imp 15364 89
imp 7597 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 15360 89
imp 15371 7478
imp 7472 15372
imp 15373 89
imp 15370 15374
imp 15375 89
imp 15376 89
imp 15361 15377
imp 15378 89
imp 15379 89
imp 7583 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 7426 15385
imp 15386 7616
imp 15387 89
imp 7431 1028
= 6518 0
imp 15390 1028
imp 1212 7449
all 15392
all 15393
imp 15394 1231
imp 15395 89
imp 15396 89
imp 262 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
= 64 15362
imp 15406 89
imp 15405 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
imp 15390 89
imp 15413 7478
imp 7472 15414
imp 15415 89
imp 15412 15416
imp 15417 89
imp 15418 89
imp 15391 15419
imp 15420 89
imp 15421 89
imp 15389 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 7426 15427
imp 7494 1026
imp 15429 89
imp 15428 15430
imp 15431 89
imp 7431 1026
imp 1033 7449
all 15434
all 15435
imp 15436 1068
imp 15437 89
imp 15438 89
imp 262 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 2999
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 2796 7478
imp 7472 15453
imp 15454 89
imp 15452 15455
imp 15456 89
imp 15457 89
imp 3861 15458
imp 15459 89
imp 15460 89
imp 15433 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 7426 15466
imp 7494 206
imp 15468 89
imp 15467 15469
imp 15470 89
= 599 8
imp 15471 15472
imp 15432 15473
imp 15388 15474
all 15475
imp 8076 1135
= 15363 0
imp 15478 1135
imp 1762 8094
all 15480
all 15481
imp 15482 2084
imp 15483 89
imp 15484 89
imp 262 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
* 5132 777
* 15494 606
= 64 15495
imp 15496 89
imp 15493 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15478 89
imp 15503 8123
imp 8117 15504
imp 15505 89
imp 15502 15506
imp 15507 89
imp 15508 89
imp 15479 15509
imp 15510 89
imp 15511 89
imp 15477 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 8071 15517
imp 8139 1028
imp 15519 89
imp 15518 15520
imp 15521 89
imp 8076 1028
= 15362 0
imp 15524 1028
imp 1212 8094
all 15526
all 15527
imp 15528 1231
imp 15529 89
imp 15530 89
imp 262 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
= 64 15494
imp 15540 89
imp 15539 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15524 89
imp 15547 8123
imp 8117 15548
imp 15549 89
imp 15546 15550
imp 15551 89
imp 15552 89
imp 15525 15553
imp 15554 89
imp 15555 89
imp 15523 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 8071 15561
imp 8139 1026
imp 15563 89
imp 15562 15564
imp 15565 89
imp 8076 1026
imp 5005 1026
imp 1033 8094
all 15569
all 15570
imp 15571 1068
imp 15572 89
imp 15573 89
imp 262 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
= 64 606
imp 15583 89
imp 15582 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 5005 89
imp 15590 8123
imp 8117 15591
imp 15592 89
imp 15589 15593
imp 15594 89
imp 15595 89
imp 15568 15596
imp 15597 89
imp 15598 89
imp 15567 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 8071 15604
imp 8139 206
imp 15606 89
imp 15605 15607
imp 15608 89
imp 15609 3050
imp 15566 15610
imp 15522 15611
all 15612
all 15613
* 4420 127
= 15615 0
imp 15616 89
imp 8685 1135
* 15494 142
= 15619 0
imp 15620 1135
imp 1762 5674
all 15622
all 15623
imp 15624 2084
imp 15625 89
imp 15626 89
imp 262 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
* 5321 810
* 15636 282
= 64 15637
imp 15638 89
imp 15635 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15620 89
imp 15645 8715
imp 8709 15646
imp 15647 89
imp 15644 15648
imp 15649 89
imp 15650 89
imp 15621 15651
imp 15652 89
imp 15653 89
imp 15618 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 8680 15659
imp 8731 1028
imp 15661 89
imp 15660 15662
imp 15663 89
imp 8685 1028
= 15494 0
imp 15666 1028
imp 1212 5674
all 15668
all 15669
imp 15670 1231
imp 15671 89
imp 15672 89
imp 262 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
= 64 15636
imp 15682 89
imp 15681 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15666 89
imp 15689 8715
imp 8709 15690
imp 15691 89
imp 15688 15692
imp 15693 89
imp 15694 89
imp 15667 15695
imp 15696 89
imp 15697 89
imp 15665 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 8680 15703
imp 8731 1026
imp 15705 89
imp 15704 15706
imp 15707 89
imp 8685 1026
imp 1033 5674
all 15710
all 15711
imp 15712 1068
imp 15713 89
imp 15714 89
imp 262 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 2297
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 2262 8715
imp 8709 15729
imp 15730 89
imp 15728 15731
imp 15732 89
imp 15733 89
imp 2281 15734
imp 15735 89
imp 15736 89
imp 15709 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 8680 15742
imp 8731 206
imp 15744 89
imp 15743 15745
imp 15746 89
imp 15747 3050
imp 15708 15748
imp 15664 15749
all 15750
all 15751
all 15752
imp 207 15753
imp 6487 15754
imp 9266 1135
imp 1762 5054
all 15757
all 15758
imp 15759 2084
imp 15760 89
imp 15761 89
imp 262 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 2977
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 2946 9296
imp 9290 15776
imp 15777 89
imp 15775 15778
imp 15779 89
imp 15780 89
imp 2975 15781
imp 15782 89
imp 15783 89
imp 15756 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 9261 15789
imp 9312 1028
imp 15791 89
imp 15790 15792
imp 15793 89
imp 9266 1028
imp 1212 5054
all 15796
all 15797
imp 15798 1231
imp 15799 89
imp 15800 89
imp 262 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 2999
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 2796 9296
imp 9290 15815
imp 15816 89
imp 15814 15817
imp 15818 89
imp 15819 89
imp 2997 15820
imp 15821 89
imp 15822 89
imp 15795 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 9261 15828
imp 9312 1026
imp 15830 89
imp 15829 15831
imp 15832 89
imp 9266 1026
imp 1033 5054
all 15835
all 15836
imp 15837 1068
imp 15838 89
imp 15839 89
imp 262 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 2297
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 2262 9296
imp 9290 15854
imp 15855 89
imp 15853 15856
imp 15857 89
imp 15858 89
imp 2281 15859
imp 15860 89
imp 15861 89
imp 15834 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 9261 15867
imp 9312 206
imp 15869 89
imp 15868 15870
imp 15871 89
imp 15872 3050
imp 15833 15873
imp 15794 15874
all 15875
all 15876
all 15877
imp 207 15878
imp 1273 15879
all 15880
spec 3099 5132 5791
spec 15881 15615 15882
spec 15755 17 15883
= 0 15615
= 319 6442
imp 15886 89
all 15887
imp 15888 89
= 0 1
imp 15890 89
imp 332 15891
spec 204 0 5791
spec 15892 15615 15893
= 319 4425
imp 15895 89
all 15896
imp 15897 89
= 319 4445
imp 15899 89
all 15900
imp 15901 89
* 4445 5
= 319 15903
imp 15904 89
all 15905
imp 15906 89
imp 332 15907
imp 15902 15908
spec 339 4420 5791
spec 15909 127 15910
= 7006 4437
imp 15912 89
all 15913
imp 15914 89
imp 15915 11492
= 6009 6096
imp 15917 89
all 15918
imp 15919 89
+ 4501 127
= 15921 6301
= 1433 8794
imp 15923 89
all 15924
imp 15925 89
+ 8799 282
= 17 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15926 15932
imp 15933 89
imp 15934 89
imp 8791 15935
imp 15936 89
imp 15937 89
imp 262 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
= 649 8035
imp 15947 89
all 15948
imp 15949 89
+ 8040 142
= 17 15951
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
imp 15950 15956
imp 15957 89
imp 15958 89
imp 8032 15959
imp 15960 89
imp 15961 89
imp 262 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
* 59 4437
= 15971 17
imp 15972 89
imp 1242 15973
imp 15974 89
imp 15975 89
imp 15970 15976
imp 15977 89
imp 15978 89
imp 15946 15979
imp 15980 89
imp 15981 89
imp 15922 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
imp 15920 15996
imp 15997 89
imp 15916 15998
imp 15999 89
= 6224 5322
imp 16001 89
all 16002
imp 16003 89
= 7657 5132
imp 16005 89
all 16006
imp 16007 89
imp 16008 206
+ 5898 127
= 16010 7554
= 1433 9375
imp 16012 89
all 16013
imp 16014 89
+ 9380 282
= 17 16016
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 16015 16021
imp 16022 89
imp 16023 89
imp 9372 16024
imp 16025 89
imp 16026 89
imp 262 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
= 649 8644
imp 16036 89
all 16037
imp 16038 89
+ 8649 142
= 17 16040
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 16039 16045
imp 16046 89
imp 16047 89
imp 8641 16048
imp 16049 89
imp 16050 89
imp 262 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 3112
imp 16060 89
imp 16061 89
imp 16035 16062
imp 16063 89
imp 16064 89
imp 16011 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16004 16079
imp 16080 89
imp 16009 16081
imp 16082 89
imp 16083 332
imp 16004 16084
= 25 6088
imp 16086 89
all 16087
imp 16088 89
= 8299 17
imp 16090 89
all 16091
imp 16092 89
imp 16093 206
= 1530 5698
= 1433 9955
imp 16096 89
all 16097
imp 16098 89
+ 9960 282
= 17 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16099 16105
imp 16106 89
imp 16107 89
imp 9952 16108
imp 16109 89
imp 16110 89
imp 262 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 3115
imp 16120 89
imp 16121 89
imp 16095 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 16089 16136
imp 16137 89
imp 16094 16138
imp 16139 89
imp 16140 332
imp 16089 16141
all 16142
spec 3140 4692 5791
spec 16143 4591 16144
spec 16085 4420 16145
+ 4591 4437
= 16147 4692
spec 15918 4437 5791
= 1 6096
+ 1 5132
= 6224 16151
spec 15 4437 5791
spec 16152 4591 16153
refl 4692
law 16155
subst 16150 4692 16147 16154 16156
mp 16148 16149 16157
intro 16158
mp 15920 16146 16159
mp 16000 16160 5791
mp 15898 15911 16161
= 5058 7208
imp 16163 89
all 16164
imp 16165 89
+ 7213 599
= 17 16167
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 16166 16172
imp 16173 89
imp 16174 89
imp 7205 16175
imp 16176 89
imp 16177 89
imp 262 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 7324 332
spec 3102 4437 5791
spec 16187 127 16188
mp 16186 16189 5791
mp 447 16162 16190
mp 15889 15894 16191
= 1 6442
refl 15615
law 16194
subst 16193 15615 0 5791 16195
mp 15885 16192 16196
intro 16197
mp 15617 15884 16198
= 0 17
spec 15892 17 15893
imp 12544 939
all 16202
all 16203
= 1433 8949
imp 16205 89
all 16206
imp 16207 89
+ 8954 282
= 17 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16208 16214
imp 16215 89
imp 16216 89
imp 16204 16217
imp 16218 89
imp 16219 89
imp 262 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 7233 332
spec 3102 4591 5791
spec 16229 17 16230
mp 16228 16231 5791
mp 580 16201 16232
refl 17
law 16234
subst 1243 17 0 5791 16235
mp 16200 16233 16236
intro 16237
mp 1091 16199 16238
spec 15614 142 16239
spec 15476 1 16240
spec 15359 282 16241
mp 6609 16242 5791
mp 6513 16243 5791
mp 15248 16244 5791
refl 142
law 16246
subst 3381 142 6633 16245 16247
subst 6635 142 6611 15208 16248
+ 1 599
= 6631 16250
imp 6440 4980
imp 1415 4980
imp 1673 6460
all 16254
all 16255
imp 16256 7251
imp 16257 89
imp 16258 89
imp 262 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 2297
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 2262 6493
imp 6486 16273
imp 16274 89
imp 16272 16275
imp 16276 89
imp 16277 89
imp 16253 16278
imp 16279 89
imp 16280 89
imp 16252 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 6435 16286
imp 6509 5005
imp 16288 89
imp 16287 16289
imp 16290 89
imp 6440 11492
imp 12006 11492
imp 6139 6460
all 16294
all 16295
imp 16296 6159
imp 16297 89
imp 16298 89
imp 262 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
= 64 4445
imp 16308 89
imp 16307 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 12006 89
imp 16315 6493
imp 6486 16316
imp 16317 89
imp 16314 16318
imp 16319 89
imp 16320 89
imp 16293 16321
imp 16322 89
imp 16323 89
imp 16292 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 6435 16329
imp 6509 10955
imp 16331 89
imp 16330 16332
imp 16333 89
imp 7105 12006
imp 12538 12006
imp 12012 7127
all 16337
all 16338
imp 16339 12044
imp 16340 89
imp 16341 89
imp 262 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
= 64 4591
imp 16351 89
imp 16350 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 12538 89
imp 16358 7172
imp 7166 16359
imp 16360 89
imp 16357 16361
imp 16362 89
imp 16363 89
imp 16336 16364
imp 16365 89
imp 16366 89
imp 16335 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 7100 16372
imp 7188 11492
imp 16374 89
imp 16373 16375
imp 16376 89
imp 15331 2999
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 2796 7172
imp 7166 16383
imp 16384 89
imp 16382 16385
imp 16386 89
imp 16387 89
imp 3861 16388
imp 16389 89
imp 16390 89
imp 15317 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 7100 16396
imp 16397 15353
imp 16398 89
= 5 5423
imp 16399 16400
imp 16377 16401
imp 15316 16402
imp 7431 1135
imp 15390 1135
imp 1762 7449
all 16406
all 16407
imp 16408 2084
imp 16409 89
imp 16410 89
imp 262 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 16419 15407
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 15416
imp 16425 89
imp 16426 89
imp 16405 16427
imp 16428 89
imp 16429 89
imp 16404 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 7426 16435
imp 7494 1028
imp 16437 89
imp 16436 16438
imp 16439 89
= 4591 0
imp 16441 1028
= 64 4437
imp 16443 89
imp 15405 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16441 89
imp 16450 7478
imp 7472 16451
imp 16452 89
imp 16449 16453
imp 16454 89
imp 16455 89
imp 16442 16456
imp 16457 89
imp 16458 89
imp 15389 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 7426 16464
imp 16465 15430
imp 16466 89
imp 15447 15584
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
imp 15590 7478
imp 7472 16473
imp 16474 89
imp 16472 16475
imp 16476 89
imp 16477 89
imp 15568 16478
imp 16479 89
imp 16480 89
imp 15433 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 7426 16486
imp 16487 15469
imp 16488 89
imp 16489 3050
imp 16467 16490
imp 16440 16491
all 16492
imp 15524 1135
imp 15493 15541
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16499 15550
imp 16500 89
imp 16501 89
imp 16494 16502
imp 16503 89
imp 16504 89
imp 15477 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 8071 16510
imp 16511 15520
imp 16512 89
= 4437 0
imp 16514 1028
= 64 5132
imp 16516 89
imp 15539 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16514 89
imp 16523 8123
imp 8117 16524
imp 16525 89
imp 16522 16526
imp 16527 89
imp 16528 89
imp 16515 16529
imp 16530 89
imp 16531 89
imp 15523 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 8071 16537
imp 16538 15564
imp 16539 89
imp 4980 1026
= 64 777
imp 16542 89
imp 15582 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 4980 89
imp 16549 8123
imp 8117 16550
imp 16551 89
imp 16548 16552
imp 16553 89
imp 16554 89
imp 16541 16555
imp 16556 89
imp 16557 89
imp 15567 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 8071 16563
imp 16564 15607
imp 16565 89
imp 16566 3050
imp 16540 16567
imp 16513 16568
all 16569
all 16570
imp 11492 89
* 5132 142
= 16573 0
imp 16574 1135
* 5321 282
= 64 16576
imp 16577 89
imp 15635 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
imp 16574 89
imp 16584 8715
imp 8709 16585
imp 16586 89
imp 16583 16587
imp 16588 89
imp 16589 89
imp 16575 16590
imp 16591 89
imp 16592 89
imp 15618 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 8680 16598
imp 16599 15662
imp 16600 89
= 5132 0
imp 16602 1028
= 64 5321
imp 16604 89
imp 15681 16605
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
imp 16602 89
imp 16611 8715
imp 8709 16612
imp 16613 89
imp 16610 16614
imp 16615 89
imp 16616 89
imp 16603 16617
imp 16618 89
imp 16619 89
imp 15665 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 8680 16625
imp 16626 15706
imp 16627 89
imp 16628 15748
imp 16601 16629
all 16630
all 16631
all 16632
imp 207 16633
imp 16315 16634
spec 15881 4420 15882
spec 16635 127 16636
= 0 4420
spec 15892 4420 15893
mp 15898 16639 16161
refl 4420
law 16641
subst 4482 4420 0 5791 16642
mp 16638 16640 16643
intro 16644
mp 16572 16637 16645
= 0 127
spec 15892 127 15893
mp 447 16648 16190
refl 127
law 16650
subst 3244 127 0 5791 16651
mp 16647 16649 16652
intro 16653
mp 1178 16646 16654
spec 16571 1 16655
spec 16493 1425 16656
spec 16403 599 16657
mp 6513 16658 5791
mp 16334 16659 5791
mp 16291 16660 5791
refl 1
law 16662
subst 4088 1 6628 16661 16663
refl 6629
law 16665
subst 16251 6628 1 16664 16666
subst 6632 6633 6611 16249 16667
+ 599 1425
+ 282 16669
= 1 6631
+ 16669 282
+ 606 4420
+ 16673 599
= 16674 1
+ 282 1425
+ 599 16676
+ 606 1417
+ 599 2797
= 16678 16679
+ 777 8
+ 5 4337
= 16681 16682
all 16683
spec 34 599 5791
spec 16684 282 16685
spec 16680 1425 16686
+ 1425 282
+ 599 16688
+ 4420 599
+ 606 16690
= 16691 2797
= 5423 6613
spec 15 1425 5791
spec 16693 282 16694
refl 16689
law 16696
subst 16692 16688 16676 16695 16697
+ 16673 1
+ 606 5423
= 16699 16700
+ 777 5
+ 16702 1
= 16703 16681
all 16704
spec 23 599 5791
spec 16705 1425 16706
spec 16701 282 16707
subst 16675 16689 16677 16698 16708
subst 16675 16677 16670 16687 16709
spec 16693 599 16694
subst 16251 6628 16669 16711 16666
subst 6632 16672 16670 16710 16712
subst 16671 6629 16670 16713 16666
+ 282 599
+ 16715 1425
+ 599 606
+ 16717 1
= 16718 16679
+ 606 5
+ 16720 1
+ 606 8
= 16721 16722
all 16723
spec 23 282 5791
spec 16724 599 16725
spec 16719 1425 16726
= 6626 6613
+ 1 606
= 2797 16729
spec 15 599 5791
spec 16730 282 16731
refl 6610
law 16733
subst 16728 1617 16715 16732 16734
subst 6627 16716 16670 16727 16735
subst 6627 16670 6629 16714 16736
subst 6627 6629 6611 16668 16737
mp 6612 6625 16738
intro 16739
* 15615 17
= 1 6552
= 184 7554
imp 16743 89
all 16744
imp 16745 89
imp 16746 939
all 16747
all 16748
* 8298 5
s 16750
= 649 16751
imp 16752 89
all 16753
imp 16754 89
* 1 16751
+ 16756 142
= 17 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16755 16762
imp 16763 89
imp 16764 89
imp 16749 16765
imp 16766 89
imp 16767 89
imp 262 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16008 12006
* 59 5132
= 16778 17
imp 16779 89
imp 1242 16780
imp 16781 89
imp 16782 89
imp 16059 16783
imp 16784 89
imp 16785 89
imp 16035 16786
imp 16787 89
imp 16788 89
imp 16011 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16004 16803
imp 16804 89
imp 16777 16805
imp 16806 89
= 1410 7299
imp 16808 89
all 16809
imp 16810 89
+ 7304 606
= 17 16812
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 16811 16817
imp 16818 89
imp 16819 89
imp 7296 16820
imp 16821 89
imp 16822 89
imp 262 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
= 6552 1
imp 7089 16832
imp 16186 16833
imp 16831 16834
imp 16807 16835
= 8299 5321
imp 16837 89
all 16838
imp 16839 89
imp 16840 12538
= 6348 6088
imp 16842 89
all 16843
imp 16844 89
+ 5693 127
= 16846 5698
= 649 9225
imp 16848 89
all 16849
imp 16850 89
+ 9230 142
= 17 16852
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 16851 16857
imp 16858 89
imp 16859 89
imp 9222 16860
imp 16861 89
imp 16862 89
imp 262 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
* 59 5321
= 16872 17
imp 16873 89
imp 1242 16874
imp 16875 89
imp 16876 89
imp 16871 16877
imp 16878 89
imp 16879 89
imp 16119 16880
imp 16881 89
imp 16882 89
imp 16847 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16845 16897
imp 16898 89
imp 16841 16899
imp 16900 89
= 5124 7390
imp 16902 89
all 16903
imp 16904 89
+ 7395 777
= 17 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
imp 16905 16911
imp 16912 89
imp 16913 89
imp 7387 16914
imp 16915 89
imp 16916 89
imp 262 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
= 649 7299
imp 16926 89
all 16927
imp 16928 89
+ 7304 142
= 17 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16929 16935
imp 16936 89
imp 16937 89
imp 7296 16938
imp 16939 89
imp 16940 89
imp 262 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
* 6475 5
= 16950 1
imp 7582 16951
imp 16949 16952
imp 16925 16953
imp 16901 16954
all 16955
= 8890 4501
imp 16957 89
all 16958
imp 16959 89
imp 16960 16441
= 6436 6301
imp 16962 89
all 16963
imp 16964 89
+ 5100 127
= 16966 5106
= 1433 10526
imp 16968 89
all 16969
imp 16970 89
+ 10531 282
= 17 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16971 16977
imp 16978 89
imp 16979 89
imp 10523 16980
imp 16981 89
imp 16982 89
imp 262 16983
imp 16984 89
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
= 649 9787
imp 16992 89
all 16993
imp 16994 89
+ 9792 142
= 17 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16995 17001
imp 17002 89
imp 17003 89
imp 9784 17004
imp 17005 89
imp 17006 89
imp 262 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
* 59 4501
= 17016 17
imp 17017 89
imp 1242 17018
imp 17019 89
imp 17020 89
imp 17015 17021
imp 17022 89
imp 17023 89
imp 16991 17024
imp 17025 89
imp 17026 89
imp 16967 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 16965 17041
imp 17042 89
imp 16961 17043
imp 17044 89
= 1433 8035
imp 17046 89
all 17047
imp 17048 89
+ 8040 282
= 17 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 17049 17055
imp 17056 89
imp 17057 89
imp 8032 17058
imp 17059 89
imp 17060 89
imp 262 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
= 649 7390
imp 17070 89
all 17071
imp 17072 89
+ 7395 142
= 17 17074
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 17073 17079
imp 17080 89
imp 17081 89
imp 7387 17082
imp 17083 89
imp 17084 89
imp 262 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
* 4591 17
* 17094 5
= 17095 1
imp 8227 17096
imp 17093 17097
imp 17069 17098
imp 17045 17099
all 17100
all 17101
= 9471 5898
imp 17103 89
all 17104
imp 17105 89
imp 17106 1135
= 7101 7554
imp 17108 89
all 17109
imp 17110 89
+ 5093 127
= 17112 8192
= 1433 11080
imp 17114 89
all 17115
imp 17116 89
+ 11085 282
= 17 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
imp 17117 17123
imp 17124 89
imp 17125 89
imp 11077 17126
imp 17127 89
imp 17128 89
imp 262 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
= 649 10358
imp 17138 89
all 17139
imp 17140 89
+ 10363 142
= 17 17142
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 17141 17147
imp 17148 89
imp 17149 89
imp 10355 17150
imp 17151 89
imp 17152 89
imp 262 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 1710
imp 17162 89
imp 17163 89
imp 17137 17164
imp 17165 89
imp 17166 89
imp 17113 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 17111 17181
imp 17182 89
imp 17107 17183
imp 17184 89
= 1433 8644
imp 17186 89
all 17187
imp 17188 89
+ 8649 282
= 17 17190
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
imp 17189 17195
imp 17196 89
imp 17197 89
imp 8641 17198
imp 17199 89
imp 17200 89
imp 262 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 8819 1831
imp 15970 17210
imp 17209 17211
imp 17185 17212
all 17213
all 17214
all 17215
+ 5100 282
s 17217
+ 17218 1
= 17219 282
imp 17220 89
all 17221
imp 17222 89
imp 17223 1135
= 1625 17217
imp 17225 89
all 17226
imp 17227 89
+ 4982 777
= 1630 17229
+ 6702 1434
= 184 17231
imp 17232 89
all 17233
imp 17234 89
imp 17235 939
all 17236
all 17237
+ 5658 1532
s 17239
* 17240 5
s 17241
= 1433 17242
imp 17243 89
all 17244
imp 17245 89
* 1 17242
+ 17247 282
= 17 17248
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
imp 17246 17253
imp 17254 89
imp 17255 89
imp 17238 17256
imp 17257 89
imp 17258 89
imp 262 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 17267 1713
imp 17268 89
imp 17269 89
imp 17230 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17228 17284
imp 17285 89
imp 17224 17286
imp 17287 89
= 1433 9225
imp 17289 89
all 17290
imp 17291 89
+ 9230 282
= 17 17293
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 17292 17298
imp 17299 89
imp 17300 89
imp 9222 17301
imp 17302 89
imp 17303 89
imp 262 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
+ 4987 810
= 184 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 939
all 17318
all 17319
+ 4978 606
s 17321
* 17322 5
s 17323
= 752 17324
imp 17325 89
all 17326
imp 17327 89
* 1 17324
+ 17329 127
= 17 17330
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
imp 17328 17335
imp 17336 89
imp 17337 89
imp 17320 17338
imp 17339 89
imp 17340 89
imp 262 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 17349 1831
imp 1792 17350
imp 17312 17351
imp 17288 17352
all 17353
all 17354
all 17355
all 17356
spec 1840 4437 5791
spec 17357 4591 17358
spec 17216 4420 17359
spec 17102 127 17360
spec 16956 17 17361
spec 16836 5 17362
mp 16000 17363 5791
mp 16186 17364 5791
mp 16228 17365 5791
mp 16776 17366 5791
refl 16741
law 17368
subst 16742 16741 5 17367 17369
subst 7192 5 16741 17370 5791
mp 6609 16740 17371
mp 6550 5791 17372
intro 17373
gen 17374
mp 6515 6549 17375
intro 17376
dne 17377
intro 17378
mp 6418 5791 5791
intro 17380
intro 17381
mp 6420 5791 17382
intro 17383
dne 17384
mp 6418 17379 17385
intro 17386
mp 6336 5791 5791
intro 17388
intro 17389
mp 6420 5791 17390
intro 17391
dne 17392
mp 6336 17387 17393
intro 17394
mp 6421 17395 5791
mp 6424 5791 17396
intro 17397
gen 17398
mp 6423 5791 17399
intro 17400
dne 17401
intro 17402
mp 6294 5791 5791
intro 17404
intro 17405
mp 6296 5791 17406
intro 17407
dne 17408
mp 6294 17403 17409
intro 17410
mp 6170 5791 5791
intro 17412
intro 17413
mp 6296 5791 17414
intro 17415
dne 17416
mp 6170 17411 17417
intro 17418
mp 6297 17419 5791
mp 6300 5791 17420
intro 17421
gen 17422
mp 6299 5791 17423
intro 17424
dne 17425
intro 17426
mp 6206 5791 5791
intro 17428
intro 17429
mp 6208 5791 17430
intro 17431
dne 17432
mp 6206 17427 17433
intro 17434
mp 6208 5791 17414
intro 17436
dne 17437
mp 6170 17435 17438
intro 17439
mp 6209 17440 5791
mp 6212 5791 17441
intro 17442
gen 17443
mp 6211 5791 17444
intro 17445
dne 17446
mp 6135 5791 17447
intro 17448
gen 17449
mp 6087 6134 17450
intro 17451
dne 17452
mp 5973 5791 17453
intro 17454
gen 17455
mp 5971 5972 17456
intro 17457
dne 17458
mp 5880 5791 17459
intro 17460
gen 17461
mp 5845 5879 17462
intro 17463
dne 17464
intro 17465
intro 17466
intro 17467
intro 17468
intro 17469
intro 17470
intro 17471
intro 17472
intro 17473
intro 17474
intro 17475
intro 17476
gen 17477
gen 17478
gen 17479
gen 17480
gen 17481
gen 17482
gen 17483
gen 17484
gen 17485
gen 17486
gen 17487
gen 17488
gen 17489
gen 17490
gen 17491
mp 5784 5801 17492
intro 17493
= 8 1463
imp 17495 89
all 17496
imp 17497 89
* 1575 1425
s 17499
= 1410 17500
imp 17501 89
all 17502
imp 17503 89
* 1 17500
+ 17505 606
= 4420 17506
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 17504 17511
imp 17512 89
* 1575 1434
s 17514
= 5058 17515
imp 17516 89
all 17517
imp 17518 89
* 1 17515
+ 17520 599
= 1463 17521
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 17519 17526
imp 17527 89
* 1575 1532
s 17529
= 1433 17530
imp 17531 89
all 17532
imp 17533 89
* 1 17530
+ 17535 282
= 1471 17536
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
imp 17534 17541
imp 17542 89
* 1575 810
s 17544
= 649 17545
imp 17546 89
all 17547
imp 17548 89
* 1 17545
+ 17550 142
= 1423 17551
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 17549 17556
imp 17557 89
imp 7111 939
all 17559
all 17560
imp 17561 7146
imp 17562 89
imp 17563 89
imp 262 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 8076 1415
imp 1571 8094
all 17574
all 17575
imp 17576 3369
imp 17577 89
imp 17578 89
imp 262 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 1267
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17592 8126
imp 17593 89
imp 17594 89
imp 3389 17595
imp 17596 89
imp 17597 89
imp 17573 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 8071 17603
imp 8139 1135
imp 17605 89
imp 17604 17606
imp 17607 89
imp 17608 89
imp 17572 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 1539 6570
imp 17615 89
imp 17616 89
imp 262 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 15493 1267
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17630 8126
imp 17631 89
imp 17632 89
imp 3252 17633
imp 17634 89
imp 17635 89
imp 15477 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 8071 17641
imp 17642 15520
imp 17643 89
imp 17644 89
imp 17625 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 15539 1267
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 8126
imp 17656 89
imp 17657 89
imp 1251 17658
imp 17659 89
imp 17660 89
imp 15523 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 8071 17666
imp 17667 15564
imp 17668 89
imp 17669 89
imp 3380 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
+ 6614 4425
+ 17676 127
+ 4420 17
+ 17678 5
= 17677 17679
imp 17675 17680
imp 17650 17681
imp 17614 17682
imp 17558 17683
imp 17543 17684
imp 17528 17685
imp 17513 17686
all 17687
all 17688
all 17689
all 17690
all 17691
all 17692
all 17693
imp 17498 17694
all 17695
imp 1328 5964
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
all 17702
imp 4416 89
all 17704
imp 17705 89
spec 1303 0 5791
spec 17706 1425 17707
+ 3320 1471
= 17709 810
imp 1328 6080
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
spec 17706 4420 17707
+ 1641 1434
= 17719 1423
imp 6228 1028
imp 1212 6245
all 17722
all 17723
imp 17724 1231
imp 17725 89
imp 17726 89
imp 262 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 1267
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 6277
imp 17741 89
imp 17742 89
imp 1251 17743
imp 17744 89
imp 17745 89
imp 17721 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 6223 17751
imp 6290 1026
imp 17753 89
imp 17752 17754
imp 17755 89
imp 17756 89
imp 1328 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
spec 17706 4425 17707
+ 11419 1463
= 17766 1532
+ 1633 1425
= 17768 1
+ 1 1434
+ 17770 1471
+ 17771 1463
+ 5 1463
+ 17773 1434
+ 17774 1425
= 17775 1
+ 1532 17
+ 17777 5
+ 1471 1
+ 17779 17
= 17780 1471
imp 1328 6295
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 6352 1028
imp 1212 6369
all 17788
all 17789
imp 17790 1231
imp 17791 89
imp 17792 89
imp 262 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 1267
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17806 6401
imp 17807 89
imp 17808 89
imp 1251 17809
imp 17810 89
imp 17811 89
imp 17787 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 6347 17817
imp 6414 1026
imp 17819 89
imp 17818 17820
imp 17821 89
imp 17822 89
imp 1328 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17828 206
spec 4418 4445 5791
spec 17829 17 17830
mp 17786 17831 5791
subst 1243 17 0 17832 16235
+ 1471 0
+ 17834 1
= 17835 1471
imp 6228 1135
imp 1762 6245
all 17838
all 17839
imp 17840 2084
imp 17841 89
imp 17842 89
imp 262 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 1267
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 17856 6277
imp 17857 89
imp 17858 89
imp 3252 17859
imp 17860 89
imp 17861 89
imp 17837 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 6223 17867
imp 6290 1028
imp 17869 89
imp 17868 17870
imp 17871 89
imp 17872 89
imp 1328 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
spec 17829 5 17830
mp 17878 17879 5791
refl 5
law 17881
subst 1123 5 0 17880 17882
+ 17834 0
= 17884 1
+ 1532 0
add0 1532
law 17887
+ 1 0
= 17884 17889
+ 17886 0
refl 17891
law 17892
subst 17890 17886 1532 17888 17893
subst 17885 17886 1532 17888 17894
subst 17836 0 5 17883 17895
subst 17781 0 17 17833 17896
* 4521 142
s 17898
= 4794 17899
imp 17900 89
all 17901
imp 17902 89
* 1 17899
+ 17904 1425
= 282 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17903 17910
imp 17911 89
* 4521 599
s 17913
= 319 17914
imp 17915 89
all 17916
imp 17917 89
* 1 17914
+ 17919 0
= 606 17920
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
imp 17918 17925
imp 17926 89
* 4521 777
s 17928
= 319 17929
imp 17930 89
all 17931
imp 17932 89
* 1 17929
+ 17934 0
= 810 17935
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 17933 17940
imp 17941 89
* 4521 1423
s 17943
= 319 17944
imp 17945 89
all 17946
imp 17947 89
* 1 17944
+ 17949 0
= 1532 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17948 17955
imp 17956 89
* 4599 1532
s 17958
= 319 17959
imp 17960 89
all 17961
imp 17962 89
* 1 17959
+ 17964 0
= 1471 17965
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 17963 17970
imp 17971 89
* 4599 810
s 17973
= 319 17974
imp 17975 89
all 17976
imp 17977 89
* 1 17974
+ 17979 0
= 1423 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 17978 17985
imp 17986 89
* 4599 606
s 17988
= 319 17989
imp 17990 89
all 17991
imp 17992 89
* 1 17989
+ 17994 0
= 777 17995
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 17993 18000
imp 18001 89
+ 4521 1
* 4599 282
s 18004
= 18003 18005
imp 18006 89
all 18007
imp 18008 89
* 1 18005
+ 18010 4420
= 599 18011
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
imp 18009 18016
imp 18017 89
imp 6352 2795
imp 1026 2795
imp 1536 6369
all 18021
all 18022
imp 18023 6570
imp 18024 89
imp 18025 89
imp 262 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 1267
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 6401
imp 18040 89
imp 18041 89
imp 18020 18042
imp 18043 89
imp 18044 89
imp 18019 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 6347 18050
imp 6414 1415
imp 18052 89
imp 18051 18053
imp 18054 89
imp 18055 89
imp 1328 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 1328 6419
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
+ 1 1463
+ 18067 1434
+ 18068 1425
+ 1471 127
+ 18070 17
= 18069 18071
imp 17828 18072
imp 18066 18073
imp 18061 18074
imp 18018 18075
imp 18002 18076
imp 17987 18077
imp 17972 18078
* 4446 1471
s 18080
= 319 18081
imp 18082 89
all 18083
imp 18084 89
* 1 18081
+ 18086 0
= 1434 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18085 18092
imp 18093 89
* 4446 1423
s 18095
= 319 18096
imp 18097 89
all 18098
imp 18099 89
* 1 18096
+ 18101 0
= 1532 18102
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
imp 18100 18107
imp 18108 89
* 4446 777
s 18110
= 319 18111
imp 18112 89
all 18113
imp 18114 89
* 1 18111
+ 18116 0
= 810 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18115 18122
imp 18123 89
+ 4599 1
* 4446 599
s 18126
= 18125 18127
imp 18128 89
all 18129
imp 18130 89
* 1 18127
+ 18132 4425
= 606 18133
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 18131 18138
imp 18139 89
imp 15224 1267
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 1273 6493
imp 6486 18146
imp 18147 89
imp 18145 18148
imp 18149 89
imp 18150 89
imp 7107 18151
imp 18152 89
imp 18153 89
imp 15209 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 6435 18159
imp 18160 15246
imp 18161 89
imp 18162 89
imp 1328 18163
imp 18164 89
imp 18165 89
all 18166
imp 18167 89
imp 6440 1135
imp 1762 6460
all 18170
all 18171
imp 18172 2084
imp 18173 89
imp 18174 89
imp 262 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 1267
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 18148
imp 18189 89
imp 18190 89
imp 3252 18191
imp 18192 89
imp 18193 89
imp 18169 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 6435 18199
imp 6509 1028
imp 18201 89
imp 18200 18202
imp 18203 89
imp 18204 89
imp 1328 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 6440 1028
imp 1212 6460
all 18212
all 18213
imp 18214 1231
imp 18215 89
imp 18216 89
imp 262 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 1267
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 18148
imp 18231 89
imp 18232 89
imp 1251 18233
imp 18234 89
imp 18235 89
imp 18211 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
imp 6435 18241
imp 6509 1026
imp 18243 89
imp 18242 18244
imp 18245 89
imp 18246 89
imp 1328 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
+ 1 1425
+ 18253 1463
+ 18254 4420
+ 1434 142
+ 18256 5
= 18255 18257
imp 18252 18258
imp 18210 18259
imp 18168 18260
imp 18140 18261
imp 18124 18262
imp 18109 18263
imp 18094 18264
all 18265
* 5365 1434
s 18267
= 319 18268
imp 18269 89
all 18270
imp 18271 89
* 1 18268
+ 18273 0
= 1463 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 18272 18279
imp 18280 89
* 5365 1532
s 18282
= 319 18283
imp 18284 89
all 18285
imp 18286 89
* 1 18283
+ 18288 0
= 1471 18289
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 18287 18294
imp 18295 89
* 5365 810
s 18297
= 319 18298
imp 18299 89
all 18300
imp 18301 89
* 1 18298
+ 18303 0
= 1423 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18302 18309
imp 18310 89
* 5365 606
s 18312
= 6930 18313
imp 18314 89
all 18315
imp 18316 89
* 1 18313
+ 18318 4445
= 777 18319
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 18317 18324
imp 18325 89
imp 7105 1415
imp 1571 7127
all 18328
all 18329
imp 18330 3369
imp 18331 89
imp 18332 89
imp 262 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 1267
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
imp 18346 7175
imp 18347 89
imp 18348 89
imp 3389 18349
imp 18350 89
imp 18351 89
imp 18327 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 7100 18357
imp 7188 1135
imp 18359 89
imp 18358 18360
imp 18361 89
imp 18362 89
imp 1328 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 7105 1135
imp 1762 7127
all 18370
all 18371
imp 18372 2084
imp 18373 89
imp 18374 89
imp 262 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 1267
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18388 7175
imp 18389 89
imp 18390 89
imp 3252 18391
imp 18392 89
imp 18393 89
imp 18369 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 7100 18399
imp 7188 1028
imp 18401 89
imp 18400 18402
imp 18403 89
imp 18404 89
imp 1328 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 15292 1267
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18415 7175
imp 18416 89
imp 18417 89
imp 1251 18418
imp 18419 89
imp 18420 89
imp 15277 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 7100 18426
imp 18427 15314
imp 18428 89
imp 18429 89
imp 1328 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
+ 6613 1425
+ 18436 4425
+ 1463 17
+ 18438 5
= 18437 18439
imp 18435 18440
imp 18410 18441
imp 18368 18442
imp 18326 18443
imp 18311 18444
imp 18296 18445
imp 18281 18446
all 18447
all 18448
* 6143 1463
s 18450
= 319 18451
imp 18452 89
all 18453
imp 18454 89
* 1 18451
+ 18456 0
= 1425 18457
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 18455 18462
imp 18463 89
* 6143 1471
s 18465
= 319 18466
imp 18467 89
all 18468
imp 18469 89
* 1 18466
+ 18471 0
= 1434 18472
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
imp 18470 18477
imp 18478 89
* 6143 1423
s 18480
= 319 18481
imp 18482 89
all 18483
imp 18484 89
* 1 18481
+ 18486 0
= 1532 18487
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
imp 18485 18492
imp 18493 89
* 6143 777
s 18495
= 649 18496
imp 18497 89
all 18498
imp 18499 89
* 1 18496
+ 18501 142
= 810 18502
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 18500 18507
imp 18508 89
imp 7431 1415
imp 1571 7449
all 18511
all 18512
imp 18513 3369
imp 18514 89
imp 18515 89
imp 262 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 1267
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18529 7481
imp 18530 89
imp 18531 89
imp 3389 18532
imp 18533 89
imp 18534 89
imp 18510 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 7426 18540
imp 7494 1135
imp 18542 89
imp 18541 18543
imp 18544 89
imp 18545 89
imp 1328 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 16419 1267
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 7481
imp 18557 89
imp 18558 89
imp 3252 18559
imp 18560 89
imp 18561 89
imp 16404 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 7426 18567
imp 18568 16438
imp 18569 89
imp 18570 89
imp 1328 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
imp 15405 1267
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 7481
imp 18582 89
imp 18583 89
imp 1251 18584
imp 18585 89
imp 18586 89
imp 15389 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 7426 18592
imp 18593 15430
imp 18594 89
imp 18595 89
imp 1328 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
+ 6618 4420
+ 18602 127
+ 1425 17
+ 18604 5
= 18603 18605
imp 18601 18606
imp 18576 18607
imp 18551 18608
imp 18509 18609
imp 18494 18610
imp 18479 18611
imp 18464 18612
all 18613
all 18614
all 18615
* 7038 1425
s 18617
= 319 18618
imp 18619 89
all 18620
imp 18621 89
* 1 18618
+ 18623 0
= 4420 18624
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 18622 18629
imp 18630 89
* 7038 1434
s 18632
= 319 18633
imp 18634 89
all 18635
imp 18636 89
* 1 18633
+ 18638 0
= 1463 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18637 18644
imp 18645 89
* 7038 1532
s 18647
= 1433 18648
imp 18649 89
all 18650
imp 18651 89
* 1 18648
+ 18653 282
= 1471 18654
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 18652 18659
imp 18660 89
* 7038 810
s 18662
= 649 18663
imp 18664 89
all 18665
imp 18666 89
* 1 18663
+ 18668 142
= 1423 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18667 18674
imp 18675 89
imp 1328 17609
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 1328 17645
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
imp 18686 17681
imp 18681 18687
imp 18676 18688
imp 18661 18689
imp 18646 18690
imp 18631 18691
all 18692
all 18693
all 18694
all 18695
* 7625 4420
s 18697
= 319 18698
imp 18699 89
all 18700
imp 18701 89
* 1 18698
+ 18703 0
= 4425 18704
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
imp 18702 18709
imp 18710 89
* 7625 1463
s 18712
= 5058 18713
imp 18714 89
all 18715
imp 18716 89
* 1 18713
+ 18718 599
= 1425 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
imp 18717 18724
imp 18725 89
* 7625 1471
s 18727
= 1433 18728
imp 18729 89
all 18730
imp 18731 89
* 1 18728
+ 18733 282
= 1434 18734
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 18732 18739
imp 18740 89
* 7625 1423
s 18742
= 649 18743
imp 18744 89
all 18745
imp 18746 89
* 1 18743
+ 18748 142
= 1532 18749
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
imp 18747 18754
imp 18755 89
imp 8685 1415
imp 1571 5674
all 18758
all 18759
imp 18760 3369
imp 18761 89
imp 18762 89
imp 262 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 1267
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 18776 8718
imp 18777 89
imp 18778 89
imp 3389 18779
imp 18780 89
imp 18781 89
imp 18757 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 8680 18787
imp 8731 1135
imp 18789 89
imp 18788 18790
imp 18791 89
imp 18792 89
imp 1328 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 15635 1267
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 8718
imp 18804 89
imp 18805 89
imp 3252 18806
imp 18807 89
imp 18808 89
imp 15618 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 8680 18814
imp 18815 15662
imp 18816 89
imp 18817 89
imp 17625 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
imp 15681 1267
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 8718
imp 18829 89
imp 18830 89
imp 1251 18831
imp 18832 89
imp 18833 89
imp 15665 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 8680 18839
imp 18840 15706
imp 18841 89
imp 18842 89
imp 3380 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
+ 1 4591
+ 18849 4445
+ 18850 127
+ 4425 17
+ 18852 5
= 18851 18853
imp 18848 18854
imp 18823 18855
imp 18798 18856
imp 18756 18857
imp 18741 18858
imp 18726 18859
imp 18711 18860
all 18861
all 18862
all 18863
all 18864
all 18865
* 7206 4425
s 18867
= 1410 18868
imp 18869 89
all 18870
imp 18871 89
* 1 18868
+ 18873 606
= 4445 18874
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 18872 18879
imp 18880 89
* 7206 1425
s 18882
= 5058 18883
imp 18884 89
all 18885
imp 18886 89
* 1 18883
+ 18888 599
= 4420 18889
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 18887 18894
imp 18895 89
* 7206 1434
s 18897
= 1433 18898
imp 18899 89
all 18900
imp 18901 89
* 1 18898
+ 18903 282
= 1463 18904
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
imp 18902 18909
imp 18910 89
* 7206 1532
s 18912
= 649 18913
imp 18914 89
all 18915
imp 18916 89
* 1 18913
+ 18918 142
= 1471 18919
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
imp 18917 18924
imp 18925 89
imp 9266 1415
imp 1571 5054
all 18928
all 18929
imp 18930 3369
imp 18931 89
imp 18932 89
imp 262 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
imp 18941 1267
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 9299
imp 18947 89
imp 18948 89
imp 3389 18949
imp 18950 89
imp 18951 89
imp 18927 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 9261 18957
imp 9312 1135
imp 18959 89
imp 18958 18960
imp 18961 89
imp 18962 89
imp 17572 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 15770 1267
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
imp 18973 9299
imp 18974 89
imp 18975 89
imp 3252 18976
imp 18977 89
imp 18978 89
imp 15756 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
imp 9261 18984
imp 18985 15792
imp 18986 89
imp 18987 89
imp 17625 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 15809 1267
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 9299
imp 18999 89
imp 19000 89
imp 1251 19001
imp 19002 89
imp 19003 89
imp 15795 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
imp 9261 19009
imp 19010 15831
imp 19011 89
imp 19012 89
imp 3380 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
+ 1 4437
+ 19019 4591
+ 19020 127
+ 4445 17
+ 19022 5
= 19021 19023
imp 19018 19024
imp 18993 19025
imp 18968 19026
imp 18926 19027
imp 18911 19028
imp 18896 19029
imp 18881 19030
all 19031
all 19032
all 19033
all 19034
all 19035
all 19036
= 5423 4420
imp 19038 89
all 19039
imp 19040 89
= 8 4425
imp 19042 89
all 19043
imp 19044 89
* 1575 4445
s 19046
= 1410 19047
imp 19048 89
all 19049
imp 19050 89
* 1 19047
+ 19052 606
= 4591 19053
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 19051 19058
imp 19059 89
* 1575 4420
s 19061
= 5058 19062
imp 19063 89
all 19064
imp 19065 89
* 1 19062
+ 19067 599
= 4425 19068
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
imp 19066 19073
imp 19074 89
* 1575 1463
s 19076
= 1433 19077
imp 19078 89
all 19079
imp 19080 89
* 1 19077
+ 19082 282
= 1425 19083
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
imp 19081 19088
imp 19089 89
* 1575 1471
s 19091
= 649 19092
imp 19093 89
all 19094
imp 19095 89
* 1 19092
+ 19097 142
= 1434 19098
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
imp 19096 19103
imp 19104 89
imp 9828 1415
imp 1571 9847
all 19107
all 19108
imp 19109 3369
imp 19110 89
imp 19111 89
imp 262 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 19120 1267
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 9879
imp 19126 89
imp 19127 89
imp 3389 19128
imp 19129 89
imp 19130 89
imp 19106 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 9823 19136
imp 9892 1135
imp 19138 89
imp 19137 19139
imp 19140 89
imp 19141 89
imp 17572 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 9828 1135
imp 1762 9847
all 19149
all 19150
imp 19151 2084
imp 19152 89
imp 19153 89
imp 262 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 1267
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19167 9879
imp 19168 89
imp 19169 89
imp 3252 19170
imp 19171 89
imp 19172 89
imp 19148 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 9823 19178
imp 9892 1028
imp 19180 89
imp 19179 19181
imp 19182 89
imp 19183 89
imp 17625 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 9828 1028
imp 1212 9847
all 19191
all 19192
imp 19193 1231
imp 19194 89
imp 19195 89
imp 262 19196
imp 19197 89
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
all 19202
imp 19203 89
imp 19204 1267
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
imp 19209 9879
imp 19210 89
imp 19211 89
imp 1251 19212
imp 19213 89
imp 19214 89
imp 19190 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 9823 19220
imp 9892 1026
imp 19222 89
imp 19221 19223
imp 19224 89
imp 19225 89
imp 3380 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
+ 16151 4437
+ 19232 127
+ 4591 17
+ 19234 5
= 19233 19235
imp 19231 19236
imp 19189 19237
imp 19147 19238
imp 19105 19239
imp 19090 19240
imp 19075 19241
imp 19060 19242
all 19243
all 19244
all 19245
all 19246
all 19247
all 19248
all 19249
imp 19045 19250
spec 19251 1425 5791
spec 107 1425 5791
mp 19041 19252 19253
spec 19037 0 19254
spec 18866 0 19255
spec 18696 0 19256
spec 18616 1463 19257
spec 18449 17 19258
spec 18266 5 19259
spec 18079 1 19260
mp 17957 19261 5791
mp 17942 19262 5791
mp 17927 19263 5791
mp 17912 19264 5791
mp 17786 19265 5791
mp 17878 19266 5791
mp 17762 19267 5791
subst 17776 17778 1532 17897 19268
= 17768 18069
spec 17829 1 17830
mp 17762 19271 5791
subst 4088 1 0 19272 16663
+ 1434 1463
+ 1471 19274
+ 0 1434
+ 19276 1471
+ 19277 1463
+ 0 1463
+ 19279 1434
+ 19280 1425
= 1 19281
= 19281 1
+ 1471 1434
+ 19284 1463
+ 19274 1
+ 1463 1
+ 1434 19287
= 19286 19288
+ 1463 5
+ 19290 1
+ 1463 8
= 19291 19292
all 19293
spec 23 1471 5791
spec 19294 1434 19295
spec 19289 1463 19296
= 19281 18253
= 19280 1
= 19287 18067
spec 15 1434 5791
spec 19300 1471 19301
= 19280 17770
spec 3 1434 5791
refl 19277
law 19305
subst 19303 19276 1434 19304 19306
subst 19299 11419 19284 19302 19307
refl 19278
law 19309
subst 19298 19277 19284 19308 19310
subst 19283 19285 19275 19297 19311
subst 19282 19278 19275 19312 19310
= 17768 18253
refl 17766
law 19315
subst 19314 11419 19284 19302 19316
subst 17769 19285 19275 19297 19317
subst 17769 19275 19278 19313 19318
subst 19270 0 1 19273 19319
subst 17769 17772 1532 19269 19320
mp 17767 5791 19321
intro 19322
gen 19323
mp 17764 17765 19324
intro 19325
dne 19326
mp 17720 5791 19327
intro 19328
gen 19329
mp 17717 17718 19330
intro 19331
dne 19332
mp 17710 5791 19333
intro 19334
gen 19335
mp 17703 17708 19336
intro 19337
dne 19338
intro 19339
= 7 1463
imp 19341 89
all 19342
imp 19343 89
* 3443 1425
s 19345
= 1410 19346
imp 19347 89
all 19348
imp 19349 89
* 1 19346
+ 19351 606
= 4420 19352
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
imp 19350 19357
imp 19358 89
* 3443 1434
s 19360
= 5058 19361
imp 19362 89
all 19363
imp 19364 89
* 1 19361
+ 19366 599
= 1463 19367
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19365 19372
imp 19373 89
* 3443 1532
s 19375
= 1433 19376
imp 19377 89
all 19378
imp 19379 89
* 1 19376
+ 19381 282
= 1471 19382
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
imp 19380 19387
imp 19388 89
* 3443 810
s 19390
= 649 19391
imp 19392 89
all 19393
imp 19394 89
* 1 19391
+ 19396 142
= 1423 19397
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 19395 19402
imp 19403 89
imp 19404 17683
imp 19389 19405
imp 19374 19406
imp 19359 19407
all 19408
all 19409
all 19410
all 19411
all 19412
all 19413
all 19414
imp 19344 19415
imp 17695 19416
all 19417
= 2 1434
imp 19419 89
all 19420
imp 19421 89
= 1410 7041
imp 19423 89
all 19424
imp 19425 89
+ 7046 606
= 1425 19427
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 19426 19432
imp 19433 89
= 5058 7024
imp 19435 89
all 19436
imp 19437 89
+ 7029 599
= 1434 19439
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
imp 19438 19444
imp 19445 89
= 1433 7008
imp 19447 89
all 19448
imp 19449 89
+ 7013 282
= 1532 19451
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 19450 19456
imp 19457 89
= 649 6992
imp 19459 89
all 19460
imp 19461 89
+ 6997 142
= 810 19463
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
imp 19462 19468
imp 19469 89
imp 17572 18546
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 17625 18571
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 3380 18596
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19485 18606
imp 19480 19486
imp 19475 19487
imp 19470 19488
imp 19458 19489
imp 19446 19490
imp 19434 19491
all 19492
all 19493
all 19494
all 19495
all 19496
all 19497
all 19498
imp 19422 19499
ind 17695
+ 5 4445
+ 19502 4425
+ 19503 142
+ 5423 17
= 19504 19505
imp 7431 16441
imp 1026 16441
imp 7202 7449
all 19509
all 19510
imp 19511 7222
imp 19512 89
imp 19513 89
imp 262 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 1267
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19527 7481
imp 19528 89
imp 19529 89
imp 19508 19530
imp 19531 89
imp 19532 89
imp 19507 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 7426 19538
imp 7494 12538
imp 19540 89
imp 19539 19541
imp 19542 89
imp 19543 89
imp 7415 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 7415 18546
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 8076 2795
imp 1536 8094
all 19556
all 19557
imp 19558 6570
imp 19559 89
imp 19560 89
imp 262 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
all 19567
imp 19568 89
imp 19569 1267
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 8126
imp 19575 89
imp 19576 89
imp 18020 19577
imp 19578 89
imp 19579 89
imp 19555 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 8071 19585
imp 8139 1415
imp 19587 89
imp 19586 19588
imp 19589 89
imp 19590 89
imp 8060 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 8060 17670
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
= 127 1
imp 19601 19602
imp 19596 19603
imp 8669 18818
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 8669 18843
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 119
imp 19609 19615
all 19616
imp 9250 3278
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 9250 3305
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 119
imp 19622 19628
all 19629
all 19630
spec 3315 5132 5791
spec 19631 5321 19632
spec 19617 17 19633
spec 19604 4425 19634
imp 967 19591
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
= 5124 7628
imp 19641 89
all 19642
imp 19643 89
+ 7633 777
= 4420 19645
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
imp 19644 19650
imp 19651 89
= 7 7628
imp 19653 89
all 19654
imp 19655 89
+ 7633 5
= 4420 19657
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 19656 19662
imp 19663 89
= 606 1
imp 19664 19665
imp 19652 19666
= 184 8272
imp 19668 89
all 19669
imp 19670 89
+ 8277 17
= 4425 19672
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
imp 19671 19677
imp 19678 89
= 7 8272
imp 19680 89
all 19681
imp 19682 89
+ 8277 5
= 4425 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19683 19689
imp 19690 89
imp 19691 119
imp 19679 19692
all 19693
* 386 4425
s 19695
= 184 19696
imp 19697 89
all 19698
imp 19699 89
* 1 19696
+ 19701 17
= 4445 19702
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19700 19707
imp 19708 89
= 7 19696
imp 19710 89
all 19711
imp 19712 89
+ 19701 5
= 4445 19714
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
imp 19713 19719
imp 19720 89
imp 19721 119
imp 19709 19722
all 19723
all 19724
= 4591 549
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 547 19730
imp 19731 89
= 4591 704
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
imp 703 19737
imp 19738 89
imp 19739 119
imp 19732 19740
all 19741
all 19742
all 19743
spec 717 1463 5791
spec 19744 1434 19745
spec 19725 0 19746
spec 19694 599 19747
spec 19667 5132 19748
mp 19434 19749 5791
mp 8297 19750 5791
subst 19640 599 5132 19751 5791
mp 19554 19635 19752
mp 19549 19753 5791
subst 1243 17 4425 19754 16235
+ 4420 4445
+ 19756 1
= 19504 19757
imp 7431 12538
imp 12544 7449
all 19760
all 19761
imp 19762 12560
imp 19763 89
imp 19764 89
imp 262 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
imp 19773 1267
imp 19774 89
imp 19775 89
all 19776
imp 19777 89
imp 19778 7481
imp 19779 89
imp 19780 89
imp 12540 19781
imp 19782 89
imp 19783 89
imp 19759 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 7426 19789
imp 7494 12006
imp 19791 89
imp 19790 19792
imp 19793 89
imp 19794 89
imp 7324 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
imp 7324 18571
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 7415 17609
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
imp 7415 17670
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 2592
imp 19810 19816
imp 8060 18818
imp 19818 89
imp 19819 89
all 19820
imp 19821 89
imp 8060 18843
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 19827 119
imp 19822 19828
all 19829
imp 8669 3278
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 8669 3305
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 19840 119
imp 19835 19841
all 19842
all 19843
spec 3315 4437 5791
spec 19844 5321 19845
spec 19830 5 19846
spec 19817 4420 19847
imp 967 17609
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
= 7039 7024
imp 19854 89
all 19855
imp 19856 89
+ 7029 5132
= 1434 19858
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 19857 19863
imp 19864 89
= 1410 7643
imp 19866 89
all 19867
imp 19868 89
+ 7648 606
= 1463 19870
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 19869 19875
imp 19876 89
= 7 7643
imp 19878 89
all 19879
imp 19880 89
+ 7648 5
= 1463 19882
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
imp 19881 19887
imp 19888 89
= 599 1
imp 19889 19890
imp 19877 19891
= 184 7041
imp 19893 89
all 19894
imp 19895 89
+ 7046 17
= 1425 19897
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 19896 19902
imp 19903 89
= 7 7041
imp 19905 89
all 19906
imp 19907 89
+ 7046 5
= 1425 19909
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
imp 19908 19914
imp 19915 89
imp 19916 119
imp 19904 19917
all 19918
* 386 1425
s 19920
= 184 19921
imp 19922 89
all 19923
imp 19924 89
* 1 19921
+ 19926 17
= 4420 19927
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 19925 19932
imp 19933 89
= 7 19921
imp 19935 89
all 19936
imp 19937 89
+ 19926 5
= 4420 19939
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19938 19944
imp 19945 89
imp 19946 119
imp 19934 19947
all 19948
all 19949
= 4425 549
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 547 19955
imp 19956 89
= 4425 704
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
imp 703 19962
imp 19963 89
imp 19964 119
imp 19957 19965
all 19966
all 19967
all 19968
spec 717 1471 5791
spec 19969 1532 19970
spec 19950 0 19971
spec 19919 282 19972
spec 19892 4437 19973
mp 19446 19974 5791
mp 19865 19975 5791
subst 19853 282 4437 19976 5791
mp 19805 19848 19977
mp 19800 19978 5791
subst 1123 5 4420 19979 17882
+ 17676 142
+ 19756 4425
= 19981 19982
imp 7431 12006
imp 12012 7449
all 19985
all 19986
imp 19987 12044
imp 19988 89
imp 19989 89
imp 262 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19998 1267
imp 19999 89
imp 20000 89
all 20001
imp 20002 89
imp 20003 7481
imp 20004 89
imp 20005 89
imp 12008 20006
imp 20007 89
imp 20008 89
imp 19984 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 7426 20014
imp 7494 11492
imp 20016 89
imp 20015 20017
imp 20018 89
imp 20019 89
imp 7582 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 7582 18596
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 8227 17645
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 8227 17670
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 20040 119
imp 20035 20041
imp 8819 18818
imp 20043 89
imp 20044 89
all 20045
imp 20046 89
imp 8819 18843
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 119
imp 20047 20053
all 20054
imp 9400 3278
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
imp 9400 3305
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 119
imp 20060 20066
all 20067
all 20068
spec 3315 6096 5791
spec 20069 5321 20070
spec 20055 1 20071
spec 20042 1425 20072
imp 967 17645
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
= 7657 7008
imp 20079 89
all 20080
imp 20081 89
+ 7013 5322
= 1532 20083
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 20082 20088
imp 20089 89
= 5058 7659
imp 20091 89
all 20092
imp 20093 89
+ 7664 599
= 1471 20095
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20094 20100
imp 20101 89
= 7 7659
imp 20103 89
all 20104
imp 20105 89
+ 7664 5
= 1471 20107
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 20106 20112
imp 20113 89
= 282 1
imp 20114 20115
imp 20102 20116
= 184 7024
imp 20118 89
all 20119
imp 20120 89
+ 7029 17
= 1434 20122
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
imp 20121 20127
imp 20128 89
= 7 7024
imp 20130 89
all 20131
imp 20132 89
+ 7029 5
= 1434 20134
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
imp 20133 20139
imp 20140 89
imp 20141 119
imp 20129 20142
all 20143
* 386 1434
s 20145
= 184 20146
imp 20147 89
all 20148
imp 20149 89
* 1 20146
+ 20151 17
= 1463 20152
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
imp 20150 20157
imp 20158 89
= 7 20146
imp 20160 89
all 20161
imp 20162 89
+ 20151 5
= 1463 20164
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
imp 20163 20169
imp 20170 89
imp 20171 119
imp 20159 20172
all 20173
all 20174
= 1425 549
imp 20176 89
all 20177
imp 20178 89
imp 20179 89
imp 547 20180
imp 20181 89
= 1425 704
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 703 20187
imp 20188 89
imp 20189 119
imp 20182 20190
all 20191
all 20192
all 20193
spec 717 1423 5791
spec 20194 810 20195
spec 20175 0 20196
spec 20144 142 20197
spec 20117 6096 20198
mp 19458 20199 5791
mp 20090 20200 5791
subst 20078 142 6096 20201 5791
mp 20030 20073 20202
mp 20025 20203 5791
subst 4088 1 1425 20204 16663
+ 19982 1
= 20206 19982
* 51 810
s 20208
= 1433 20209
imp 20210 89
all 20211
imp 20212 89
* 1 20209
+ 20214 282
= 1423 20215
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
imp 20213 20220
imp 20221 89
= 7 20209
imp 20223 89
all 20224
imp 20225 89
+ 20214 5
= 1423 20227
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 20226 20232
imp 20233 89
= 142 1
imp 20234 20235
imp 20222 20236
= 184 7008
imp 20238 89
all 20239
imp 20240 89
+ 7013 17
= 1532 20242
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
imp 20241 20247
imp 20248 89
= 7 7008
imp 20250 89
all 20251
imp 20252 89
+ 7013 5
= 1532 20254
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
imp 20253 20259
imp 20260 89
imp 20261 119
imp 20249 20262
all 20263
* 386 1532
s 20265
= 184 20266
imp 20267 89
all 20268
imp 20269 89
* 1 20266
+ 20271 17
= 1471 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 20270 20277
imp 20278 89
= 7 20266
imp 20280 89
all 20281
imp 20282 89
+ 20271 5
= 1471 20284
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
imp 20283 20289
imp 20290 89
imp 20291 119
imp 20279 20292
all 20293
all 20294
= 1434 549
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 547 20300
imp 20301 89
= 1434 704
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 703 20307
imp 20308 89
imp 20309 119
imp 20302 20310
all 20311
all 20312
all 20313
spec 717 777 5791
spec 20314 606 20315
spec 20295 0 20316
spec 20264 127 20317
spec 20237 0 20318
mp 19470 20319 5791
mp 7005 20320 5791
subst 3244 127 0 20321 16651
+ 19982 0
= 20323 1
+ 4420 4425
+ 1425 20325
+ 1425 4425
+ 20327 4420
= 1 19982
= 19982 1
+ 1425 5319
+ 4420 4700
= 20332 5423
= 4489 6614
spec 15 4425 5791
spec 20334 4420 20335
refl 20331
law 20337
subst 20333 5319 20325 20336 20338
+ 4420 4489
= 19757 20340
+ 4425 5
+ 20342 1
+ 4425 8
= 20343 20344
all 20345
spec 23 1425 5791
spec 20346 4425 20347
spec 20341 4420 20348
subst 20330 20331 20326 20339 20349
refl 20328
law 20351
subst 20329 20328 20326 20350 20352
+ 20326 0
add0 20326
law 20355
= 20323 17889
+ 20328 0
refl 20358
law 20359
subst 20357 20328 20326 20350 20360
subst 20324 20354 20326 20356 20361
subst 20324 20326 20328 20353 20362
subst 20207 0 127 20322 20363
subst 19983 1425 1 20205 20364
subst 19758 4420 5 19980 20365
subst 19506 4425 17 19755 20366
intro 20367
intro 20368
intro 20369
intro 20370
intro 20371
intro 20372
intro 20373
gen 20374
gen 20375
gen 20376
gen 20377
gen 20378
gen 20379
gen 20380
intro 20381
mp 19500 19501 20382
* 1540 4420
s 20384
= 7 20385
imp 20386 89
all 20387
imp 20388 89
* 1 20385
+ 20390 5
= 4425 20391
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 20389 20396
imp 20397 89
imp 20398 89
all 20399
* 183 4425
s 20401
= 7 20402
imp 20403 89
all 20404
imp 20405 89
* 1 20402
+ 20407 5
= 4445 20408
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
imp 20406 20413
imp 20414 89
imp 20415 89
all 20416
imp 20417 89
= 4591 274
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
imp 272 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
all 20428
spec 423 1425 5791
spec 20429 1463 20430
spec 20418 606 20431
+ 5 4591
+ 20433 4445
+ 20434 142
+ 4425 127
+ 20436 17
= 20435 20437
* 3435 1425
s 20439
= 7 20440
imp 20441 89
all 20442
imp 20443 89
* 1 20440
+ 20445 5
= 4420 20446
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
imp 20444 20451
imp 20452 89
imp 20453 89
all 20454
* 183 4420
s 20456
= 7 20457
imp 20458 89
all 20459
imp 20460 89
* 1 20457
+ 20462 5
= 4425 20463
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 20461 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
= 4445 274
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
imp 272 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
all 20483
spec 423 1463 5791
spec 20484 1434 20485
spec 20473 777 20486
+ 17 4437
+ 20488 4591
+ 20489 282
+ 4445 142
+ 20491 127
= 20490 20492
* 1677 1463
s 20494
= 7 20495
imp 20496 89
all 20497
imp 20498 89
* 1 20495
+ 20500 5
= 1425 20501
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 20499 20506
imp 20507 89
imp 20508 89
all 20509
* 183 1425
s 20511
= 7 20512
imp 20513 89
all 20514
imp 20515 89
* 1 20512
+ 20517 5
= 4420 20518
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
imp 20516 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
= 4425 274
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 272 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
all 20538
spec 423 1434 5791
spec 20539 1471 20540
spec 20528 810 20541
+ 127 5132
+ 20543 4437
+ 20544 599
+ 4591 282
+ 20546 142
= 20545 20547
* 1472 1434
s 20549
= 7 20550
imp 20551 89
all 20552
imp 20553 89
* 1 20550
+ 20555 5
= 1463 20556
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
imp 20554 20561
imp 20562 89
imp 20563 89
all 20564
* 183 1463
s 20566
= 7 20567
imp 20568 89
all 20569
imp 20570 89
* 1 20567
+ 20572 5
= 1425 20573
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
imp 20571 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
= 4420 274
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
imp 272 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
all 20593
spec 423 1471 5791
spec 20594 1532 20595
spec 20583 1423 20596
+ 142 5321
+ 20598 5132
+ 20599 606
+ 4437 599
+ 20601 282
= 20600 20602
imp 10954 1028
imp 1212 10973
all 20605
all 20606
imp 20607 1231
imp 20608 89
imp 20609 89
imp 262 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20618 1267
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 11005
imp 20624 89
imp 20625 89
imp 1251 20626
imp 20627 89
imp 20628 89
imp 20604 20629
imp 20630 89
imp 20631 89
all 20632
imp 20633 89
imp 10949 20634
imp 11018 1026
imp 20636 89
imp 20635 20637
imp 20638 89
imp 20639 89
imp 3380 20640
imp 20641 89
imp 20642 89
all 20643
imp 20644 89
imp 20645 89
all 20646
imp 17625 1294
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
spec 1303 127 5791
spec 20655 5093 20656
+ 282 4501
+ 20658 5321
+ 20659 777
+ 5132 606
+ 20661 599
= 20660 20662
imp 11491 1028
imp 1212 11510
all 20665
all 20666
imp 20667 1231
imp 20668 89
imp 20669 89
imp 262 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 1267
imp 20679 89
imp 20680 89
all 20681
imp 20682 89
imp 20683 11542
imp 20684 89
imp 20685 89
imp 1251 20686
imp 20687 89
imp 20688 89
imp 20664 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 11486 20694
imp 11555 1026
imp 20696 89
imp 20695 20697
imp 20698 89
imp 20699 89
imp 3380 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
spec 20655 4978 20656
+ 599 5898
+ 20709 4501
+ 20710 810
+ 5321 777
+ 20712 606
= 20711 20713
imp 12005 1028
imp 1212 12028
all 20716
all 20717
imp 20718 1231
imp 20719 89
imp 20720 89
imp 262 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
imp 20729 1267
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 20734 12073
imp 20735 89
imp 20736 89
imp 1251 20737
imp 20738 89
imp 20739 89
imp 20715 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 12000 20745
imp 12086 1026
imp 20747 89
imp 20746 20748
imp 20749 89
imp 20750 89
imp 3380 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
all 20757
spec 20655 4982 20656
+ 606 5693
+ 20760 5898
+ 20761 1423
+ 4501 810
+ 20763 777
= 20762 20764
= 9583 1425
imp 20766 89
imp 9581 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
imp 9577 20772
imp 20773 89
imp 9573 20774
imp 20775 89
= 9597 1463
imp 20777 89
imp 9581 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 9577 20783
imp 20784 89
imp 9595 20785
imp 20786 89
= 9611 1434
imp 20788 89
imp 9581 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 9577 20794
imp 20795 89
imp 9609 20796
imp 20797 89
= 184 8642
imp 20799 89
all 20800
imp 20801 89
imp 20802 9639
all 20803
all 20804
s 7388
* 20806 5
s 20807
= 5058 20808
imp 20809 89
all 20810
imp 20811 89
* 1 20808
+ 20813 599
= 17 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
imp 20812 20819
imp 20820 89
imp 20821 89
imp 20805 20822
imp 20823 89
imp 20824 89
imp 262 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
s 7206
* 20834 4987
s 20835
= 5124 20836
imp 20837 89
all 20838
imp 20839 89
* 1 20836
+ 20841 777
= 8078 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20840 20847
imp 20848 89
* 20834 4978
s 20850
= 1410 20851
imp 20852 89
all 20853
imp 20854 89
* 1 20851
+ 20856 606
= 4982 20857
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 20855 20862
imp 20863 89
* 20834 5100
s 20865
= 5058 20866
imp 20867 89
all 20868
imp 20869 89
* 1 20866
+ 20871 599
= 5093 20872
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
imp 20870 20877
imp 20878 89
+ 1471 282
s 20880
+ 20881 1
* 20834 5898
s 20883
= 20882 20884
imp 20885 89
all 20886
imp 20887 89
* 1 20884
+ 20889 20880
= 5693 20890
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
imp 20888 20895
imp 20896 89
imp 20897 89
imp 20879 20898
imp 20899 89
imp 20900 89
imp 20864 20901
imp 20902 89
imp 20903 89
imp 20849 20904
imp 20905 89
imp 20906 89
imp 5123 20907
imp 20908 89
imp 20909 89
imp 5117 20910
imp 20911 89
imp 20912 89
imp 9666 20913
imp 20914 89
imp 20915 89
imp 9661 20916
imp 20917 89
imp 20918 89
imp 9657 20919
imp 20920 89
imp 20921 89
imp 20833 20922
imp 20923 89
imp 20924 89
imp 20798 20925
imp 20926 89
imp 20927 89
imp 20787 20928
imp 20929 89
imp 20930 89
imp 20776 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
all 20955
* 4636 4420
s 20957
= 649 20958
imp 20959 89
all 20960
imp 20961 89
* 1 20958
+ 20963 142
= 4425 20964
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
imp 20962 20969
imp 20970 89
* 4636 4445
s 20972
= 1433 20973
imp 20974 89
all 20975
imp 20976 89
* 1 20973
+ 20978 282
= 4591 20979
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
imp 20977 20984
imp 20985 89
* 4636 4437
s 20987
= 5058 20988
imp 20989 89
all 20990
imp 20991 89
* 1 20988
+ 20993 599
= 5132 20994
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
imp 20992 20999
imp 21000 89
* 4636 5321
s 21002
= 1410 21003
imp 21004 89
all 21005
imp 21006 89
* 1 21003
+ 21008 606
= 4501 21009
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
imp 21007 21014
imp 21015 89
= 4794 4978
imp 21017 89
all 21018
imp 21019 89
= 18003 4982
imp 21021 89
all 21022
imp 21023 89
* 4521 4501
s 21025
= 5124 21026
imp 21027 89
all 21028
imp 21029 89
* 1 21026
+ 21031 777
= 5898 21032
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
imp 21030 21037
imp 21038 89
* 4521 5132
s 21040
= 1410 21041
imp 21042 89
all 21043
imp 21044 89
* 1 21041
+ 21046 606
= 5321 21047
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
imp 21045 21052
imp 21053 89
* 4521 4591
s 21055
= 5058 21056
imp 21057 89
all 21058
imp 21059 89
* 1 21056
+ 21061 599
= 4437 21062
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
imp 21060 21067
imp 21068 89
* 4521 4425
s 21070
= 7 21071
imp 21072 89
all 21073
imp 21074 89
* 1 21071
+ 21076 5
= 4445 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 21075 21082
imp 21083 89
= 10158 4420
imp 21085 89
imp 10156 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 10152 21091
imp 21092 89
imp 10148 21093
imp 21094 89
= 10172 1425
imp 21096 89
imp 10156 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 10152 21102
imp 21103 89
imp 10170 21104
imp 21105 89
= 10186 1463
imp 21107 89
imp 10156 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 10152 21113
imp 21114 89
imp 10184 21115
imp 21116 89
= 184 9223
imp 21118 89
all 21119
imp 21120 89
imp 21121 10214
all 21122
all 21123
s 8033
* 21125 5
s 21126
= 5058 21127
imp 21128 89
all 21129
imp 21130 89
* 1 21127
+ 21132 599
= 17 21133
imp 21134 89
all 21135
imp 21136 89
imp 21137 89
imp 21131 21138
imp 21139 89
imp 21140 89
imp 21124 21141
imp 21142 89
imp 21143 89
imp 262 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
s 7297
* 21153 8078
s 21154
= 5124 21155
imp 21156 89
all 21157
imp 21158 89
* 1 21155
+ 21160 777
= 5658 21161
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 21159 21166
imp 21167 89
* 21153 4982
s 21169
= 1410 21170
imp 21171 89
all 21172
imp 21173 89
* 1 21170
+ 21175 606
= 4987 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21174 21181
imp 21182 89
* 21153 5093
s 21184
= 5058 21185
imp 21186 89
all 21187
imp 21188 89
* 1 21185
+ 21190 599
= 4978 21191
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
imp 21189 21196
imp 21197 89
* 21153 5693
s 21199
= 5174 21200
imp 21201 89
all 21202
imp 21203 89
* 1 21200
+ 21205 5172
= 5100 21206
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
imp 21204 21211
imp 21212 89
imp 21213 89
imp 21198 21214
imp 21215 89
imp 21216 89
imp 21183 21217
imp 21218 89
imp 21219 89
imp 21168 21220
imp 21221 89
imp 21222 89
imp 5123 21223
imp 21224 89
imp 21225 89
imp 5117 21226
imp 21227 89
imp 21228 89
imp 10241 21229
imp 21230 89
imp 21231 89
imp 10236 21232
imp 21233 89
imp 21234 89
imp 10232 21235
imp 21236 89
imp 21237 89
imp 21152 21238
imp 21239 89
imp 21240 89
imp 21117 21241
imp 21242 89
imp 21243 89
imp 21106 21244
imp 21245 89
imp 21246 89
imp 21095 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21084 21273
imp 21069 21274
imp 21054 21275
imp 21039 21276
imp 21024 21277
= 18125 4987
imp 21279 89
all 21280
imp 21281 89
+ 1540 1
* 4599 5898
s 21284
= 21283 21285
imp 21286 89
all 21287
imp 21288 89
* 1 21285
+ 21290 810
= 5693 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 21289 21296
imp 21297 89
* 4599 5321
s 21299
= 5124 21300
imp 21301 89
all 21302
imp 21303 89
* 1 21300
+ 21305 777
= 4501 21306
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 21304 21311
imp 21312 89
* 4599 4437
s 21314
= 184 21315
imp 21316 89
all 21317
imp 21318 89
* 1 21315
+ 21320 17
= 5132 21321
imp 21322 89
all 21323
imp 21324 89
imp 21325 89
imp 21319 21326
imp 21327 89
* 4599 4445
s 21329
= 7 21330
imp 21331 89
all 21332
imp 21333 89
* 1 21330
+ 21335 5
= 4591 21336
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
imp 21334 21341
imp 21342 89
= 10722 4425
imp 21344 89
imp 10720 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 10716 21350
imp 21351 89
imp 10712 21352
imp 21353 89
= 10736 4420
imp 21355 89
imp 10720 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 10716 21361
imp 21362 89
imp 10734 21363
imp 21364 89
= 184 9785
imp 21366 89
all 21367
imp 21368 89
imp 21369 10778
all 21370
all 21371
s 8642
* 21373 5
s 21374
= 5058 21375
imp 21376 89
all 21377
imp 21378 89
* 1 21375
+ 21380 599
= 17 21381
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
imp 21379 21386
imp 21387 89
imp 21388 89
imp 21372 21389
imp 21390 89
imp 21391 89
imp 262 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
* 20806 5658
s 21401
= 5124 21402
imp 21403 89
all 21404
imp 21405 89
* 1 21402
+ 21407 777
= 5038 21408
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 21406 21413
imp 21414 89
* 20806 4987
s 21416
= 1410 21417
imp 21418 89
all 21419
imp 21420 89
* 1 21417
+ 21422 606
= 8078 21423
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
imp 21421 21428
imp 21429 89
* 20806 4978
s 21431
= 5058 21432
imp 21433 89
all 21434
imp 21435 89
* 1 21432
+ 21437 599
= 4982 21438
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
imp 21436 21443
imp 21444 89
* 20806 5100
s 21446
= 5174 21447
imp 21448 89
all 21449
imp 21450 89
* 1 21447
+ 21452 5172
= 5093 21453
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
imp 21451 21458
imp 21459 89
imp 21460 89
imp 21445 21461
imp 21462 89
imp 21463 89
imp 21430 21464
imp 21465 89
imp 21466 89
imp 21415 21467
imp 21468 89
imp 21469 89
imp 5123 21470
imp 21471 89
imp 21472 89
imp 5117 21473
imp 21474 89
imp 21475 89
imp 10805 21476
imp 21477 89
imp 21478 89
imp 10800 21479
imp 21480 89
imp 21481 89
imp 10796 21482
imp 21483 89
imp 21484 89
imp 21400 21485
imp 21486 89
imp 21487 89
imp 10761 21488
imp 21489 89
imp 21490 89
imp 21365 21491
imp 21492 89
imp 21493 89
imp 21354 21494
imp 21495 89
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
all 21503
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
imp 21343 21520
imp 21328 21521
imp 21313 21522
imp 21298 21523
imp 21282 21524
all 21525
= 6930 8078
imp 21527 89
all 21528
imp 21529 89
+ 3435 1
* 4446 5693
s 21532
= 21531 21533
imp 21534 89
all 21535
imp 21536 89
* 1 21533
+ 21538 1423
= 5100 21539
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
imp 21537 21544
imp 21545 89
* 4446 4501
s 21547
= 752 21548
imp 21549 89
all 21550
imp 21551 89
* 1 21548
+ 21553 127
= 5898 21554
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
imp 21552 21559
imp 21560 89
* 4446 5132
s 21562
= 184 21563
imp 21564 89
all 21565
imp 21566 89
* 1 21563
+ 21568 17
= 5321 21569
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
imp 21567 21574
imp 21575 89
* 4446 4591
s 21577
= 7 21578
imp 21579 89
all 21580
imp 21581 89
* 1 21578
+ 21583 5
= 4437 21584
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
imp 21582 21589
imp 21590 89
= 11265 4445
imp 21592 89
imp 11263 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
imp 11259 21598
imp 21599 89
imp 11255 21600
imp 21601 89
= 184 10356
imp 21603 89
all 21604
imp 21605 89
imp 21606 11321
all 21607
all 21608
s 9223
* 21610 5
s 21611
= 5058 21612
imp 21613 89
all 21614
imp 21615 89
* 1 21612
+ 21617 599
= 17 21618
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
imp 21616 21623
imp 21624 89
imp 21625 89
imp 21609 21626
imp 21627 89
imp 21628 89
imp 262 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
all 21635
imp 21636 89
* 21125 5038
s 21638
= 5124 21639
imp 21640 89
all 21641
imp 21642 89
* 1 21639
+ 21644 777
= 6702 21645
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
imp 21643 21650
imp 21651 89
* 21125 8078
s 21653
= 1410 21654
imp 21655 89
all 21656
imp 21657 89
* 1 21654
+ 21659 606
= 5658 21660
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
imp 21658 21665
imp 21666 89
* 21125 4982
s 21668
= 5058 21669
imp 21670 89
all 21671
imp 21672 89
* 1 21669
+ 21674 599
= 4987 21675
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
imp 21673 21680
imp 21681 89
* 21125 5093
s 21683
= 5174 21684
imp 21685 89
all 21686
imp 21687 89
* 1 21684
+ 21689 5172
= 4978 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 21688 21695
imp 21696 89
imp 21697 89
imp 21682 21698
imp 21699 89
imp 21700 89
imp 21667 21701
imp 21702 89
imp 21703 89
imp 21652 21704
imp 21705 89
imp 21706 89
imp 5123 21707
imp 21708 89
imp 21709 89
imp 5117 21710
imp 21711 89
imp 21712 89
imp 11348 21713
imp 21714 89
imp 21715 89
imp 11343 21716
imp 21717 89
imp 21718 89
imp 11339 21719
imp 21720 89
imp 21721 89
imp 21637 21722
imp 21723 89
imp 21724 89
imp 11304 21725
imp 21726 89
imp 21727 89
imp 11290 21728
imp 21729 89
imp 21730 89
imp 21602 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
imp 21591 21757
imp 21576 21758
imp 21561 21759
imp 21546 21760
imp 21530 21761
all 21762
all 21763
= 7725 5658
imp 21765 89
all 21766
imp 21767 89
* 5365 5100
s 21769
= 649 21770
imp 21771 89
all 21772
imp 21773 89
* 1 21770
+ 21775 142
= 5093 21776
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21774 21781
imp 21782 89
* 5365 5898
s 21784
= 752 21785
imp 21786 89
all 21787
imp 21788 89
* 1 21785
+ 21790 127
= 5693 21791
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
imp 21789 21796
imp 21797 89
* 5365 5321
s 21799
= 184 21800
imp 21801 89
all 21802
imp 21803 89
* 1 21800
+ 21805 17
= 4501 21806
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21804 21811
imp 21812 89
* 5365 4437
s 21814
= 7 21815
imp 21816 89
all 21817
imp 21818 89
* 1 21815
+ 21820 5
= 5132 21821
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 21819 21826
imp 21827 89
= 184 10911
imp 21829 89
all 21830
imp 21831 89
imp 21832 11851
all 21833
all 21834
s 9785
* 21836 5
s 21837
= 5058 21838
imp 21839 89
all 21840
imp 21841 89
* 1 21838
+ 21843 599
= 17 21844
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 21842 21849
imp 21850 89
imp 21851 89
imp 21835 21852
imp 21853 89
imp 21854 89
imp 262 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
all 21861
imp 21862 89
* 21373 6702
s 21864
= 5124 21865
imp 21866 89
all 21867
imp 21868 89
* 1 21865
+ 21870 777
= 6705 21871
imp 21872 89
all 21873
imp 21874 89
imp 21875 89
imp 21869 21876
imp 21877 89
* 21373 5658
s 21879
= 1410 21880
imp 21881 89
all 21882
imp 21883 89
* 1 21880
+ 21885 606
= 5038 21886
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
imp 21884 21891
imp 21892 89
* 21373 4987
s 21894
= 5058 21895
imp 21896 89
all 21897
imp 21898 89
* 1 21895
+ 21900 599
= 8078 21901
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
imp 21899 21906
imp 21907 89
* 21373 4978
s 21909
= 5174 21910
imp 21911 89
all 21912
imp 21913 89
* 1 21910
+ 21915 5172
= 4982 21916
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
imp 21914 21921
imp 21922 89
imp 21923 89
imp 21908 21924
imp 21925 89
imp 21926 89
imp 21893 21927
imp 21928 89
imp 21929 89
imp 21878 21930
imp 21931 89
imp 21932 89
imp 5123 21933
imp 21934 89
imp 21935 89
imp 5117 21936
imp 21937 89
imp 21938 89
imp 11878 21939
imp 21940 89
imp 21941 89
imp 11873 21942
imp 21943 89
imp 21944 89
imp 11869 21945
imp 21946 89
imp 21947 89
imp 21863 21948
imp 21949 89
imp 21950 89
imp 11834 21951
imp 21952 89
imp 21953 89
imp 11820 21954
imp 21955 89
imp 21956 89
imp 11806 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
imp 21828 21983
imp 21813 21984
imp 21798 21985
imp 21783 21986
imp 21768 21987
all 21988
all 21989
all 21990
* 650 5093
s 21992
= 649 21993
imp 21994 89
all 21995
imp 21996 89
* 1 21993
+ 21998 142
= 4978 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21997 22004
imp 22005 89
= 752 10697
imp 22007 89
all 22008
imp 22009 89
+ 10702 127
= 5100 22011
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
imp 22010 22016
imp 22017 89
= 184 9546
imp 22019 89
all 22020
imp 22021 89
+ 9551 17
= 5898 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
imp 22022 22028
imp 22029 89
= 7 8377
imp 22031 89
all 22032
imp 22033 89
+ 8382 5
= 5321 22035
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
imp 22034 22040
imp 22041 89
* 5125 6705
s 22043
= 5124 22044
imp 22045 89
all 22046
imp 22047 89
* 1 22044
+ 22049 777
= 6710 22050
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 22048 22055
imp 22056 89
= 1410 10807
imp 22058 89
all 22059
imp 22060 89
+ 10812 606
= 6702 22062
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 22061 22067
imp 22068 89
= 5058 9668
imp 22070 89
all 22071
imp 22072 89
+ 9673 599
= 5658 22074
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
imp 22073 22079
imp 22080 89
= 5174 8512
imp 22082 89
all 22083
imp 22084 89
+ 8517 5172
= 4987 22086
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
imp 22085 22091
imp 22092 89
imp 22093 89
imp 22081 22094
imp 22095 89
imp 22096 89
imp 22069 22097
imp 22098 89
imp 22099 89
imp 22057 22100
imp 22101 89
imp 22102 89
imp 5123 22103
imp 22104 89
imp 22105 89
imp 5117 22106
imp 22107 89
imp 22108 89
imp 12409 22109
imp 22110 89
imp 22111 89
imp 12404 22112
imp 22113 89
imp 22114 89
imp 12400 22115
imp 22116 89
imp 22117 89
imp 12396 22118
imp 22119 89
imp 22120 89
imp 12365 22121
imp 22122 89
imp 22123 89
imp 12351 22124
imp 22125 89
imp 22126 89
imp 12337 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
imp 22042 22153
imp 22030 22154
imp 22018 22155
imp 22006 22156
imp 12314 22157
all 22158
all 22159
all 22160
all 22161
spec 22162 1463 5791
spec 21991 599 22163
spec 21764 282 22164
spec 21526 142 22165
spec 21278 127 22166
mp 21020 22167 5791
mp 21016 22168 5791
mp 21001 22169 5791
mp 20986 22170 5791
mp 20971 22171 5791
+ 777 5100
+ 22173 5693
+ 22174 1532
+ 5898 1423
+ 22176 810
= 22175 22177
+ 810 5093
+ 22179 5100
+ 22180 1471
+ 5693 1532
+ 22182 1423
= 22181 22183
+ 1423 4978
+ 22185 5093
+ 22186 1434
+ 5100 1471
+ 22188 1532
= 22187 22189
+ 1532 4982
+ 22191 4978
+ 22192 1463
+ 5093 1434
+ 22194 1471
= 22193 22195
+ 1471 4987
+ 22197 4982
+ 22198 1425
+ 4978 1463
+ 22200 1434
= 22199 22201
+ 1434 8078
+ 22203 4987
+ 22204 4420
+ 4982 1425
+ 22206 1463
= 22205 22207
+ 1463 5658
+ 22209 8078
+ 22210 4425
+ 4987 4420
+ 22212 1425
= 22211 22213
+ 1425 5038
+ 22215 5658
+ 22216 4445
+ 8078 4425
+ 22218 4420
= 22217 22219
imp 1676 7251
imp 22221 89
imp 22222 89
imp 262 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
= 247 7846
imp 22232 89
all 22233
imp 22234 89
= 59 8467
imp 22236 89
all 22237
imp 22238 89
= 1 7846
imp 1122 22240
imp 22239 22241
all 22242
imp 22243 89
imp 22235 22244
imp 22245 89
+ 8467 1
= 22247 51
imp 22248 89
all 22249
imp 22250 89
imp 22251 16441
imp 7202 11321
all 22253
all 22254
imp 22255 7222
imp 22256 89
imp 22257 89
imp 262 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
all 22264
imp 22265 89
imp 22266 1267
imp 22267 89
imp 22268 89
all 22269
imp 22270 89
= 247 8467
imp 22272 89
all 22273
imp 22274 89
* 8467 1
= 22276 5
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
imp 1273 22281
imp 22275 22282
imp 22283 89
imp 22271 22284
imp 22285 89
imp 22286 89
imp 19508 22287
imp 22288 89
imp 22289 89
imp 22252 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22246 22295
imp 22246 89
imp 22297 12538
imp 22298 89
imp 22296 22299
imp 22300 89
imp 22301 89
imp 22231 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22251 12538
imp 12544 11321
all 22309
all 22310
imp 22311 12560
imp 22312 89
imp 22313 89
imp 262 22314
imp 22315 89
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
all 22320
imp 22321 89
imp 22322 1267
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 22284
imp 22328 89
imp 22329 89
imp 12540 22330
imp 22331 89
imp 22332 89
imp 22308 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22246 22338
imp 22297 12006
imp 22340 89
imp 22339 22341
imp 22342 89
imp 22343 89
imp 17572 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
imp 22251 12006
imp 12012 11321
all 22351
all 22352
imp 22353 12044
imp 22354 89
imp 22355 89
imp 262 22356
imp 22357 89
imp 22358 89
all 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 1267
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 22284
imp 22370 89
imp 22371 89
imp 12008 22372
imp 22373 89
imp 22374 89
imp 22350 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22246 22380
imp 22297 11492
imp 22382 89
imp 22381 22383
imp 22384 89
imp 22385 89
imp 17625 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
+ 4420 6702
+ 22392 5038
+ 22393 1
+ 5658 4445
+ 22395 4425
= 22394 22396
+ 1532 142
= 7725 20884
imp 22399 89
all 22400
imp 22401 89
+ 20889 4591
= 5693 22403
imp 22404 89
all 22405
imp 22406 89
imp 22407 89
imp 22402 22408
imp 22409 89
+ 1434 599
s 22411
+ 22412 1
= 22413 21200
imp 22414 89
all 22415
imp 22416 89
+ 21205 22411
= 5100 22418
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
imp 22417 22423
imp 22424 89
= 7 21200
imp 22426 89
all 22427
imp 22428 89
+ 21205 5
= 5100 22430
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
imp 22429 22435
imp 22436 89
= 20880 1
imp 22437 22438
imp 22425 22439
= 184 21447
imp 22441 89
all 22442
imp 22443 89
+ 21452 17
= 5093 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 22444 22450
imp 22451 89
= 7 21447
imp 22453 89
all 22454
imp 22455 89
+ 21452 5
= 5093 22457
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
imp 22456 22462
imp 22463 89
imp 22464 119
imp 22452 22465
all 22466
* 386 5093
s 22468
= 184 22469
imp 22470 89
all 22471
imp 22472 89
* 1 22469
+ 22474 17
= 4978 22475
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
imp 22473 22480
imp 22481 89
= 7 22469
imp 22483 89
all 22484
imp 22485 89
+ 22474 5
= 4978 22487
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
imp 22486 22492
imp 22493 89
imp 22494 119
imp 22482 22495
all 22496
all 22497
= 4982 549
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 547 22503
imp 22504 89
= 4982 704
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
imp 703 22510
imp 22511 89
imp 22512 119
imp 22505 22513
all 22514
all 22515
all 22516
spec 717 5898 5791
spec 22517 4501 22518
spec 22498 7625 22519
spec 22467 22398 22520
spec 22440 4445 22521
mp 20897 22522 5791
mp 22410 22523 5791
+ 2908 142
= 282 22525
= 777 16688
= 810 16690
+ 4425 606
= 1423 22529
+ 777 5038
+ 22531 5658
+ 22532 1532
+ 8078 1423
+ 22534 810
= 22533 22535
+ 810 6702
+ 22537 5038
+ 22538 1471
+ 17239 1423
= 22539 22540
+ 4445 777
= 1532 22542
+ 1801 1
= 599 22544
+ 22393 17779
= 22546 22396
imp 22545 22547
imp 22528 22548
imp 22530 22549
imp 22543 22550
imp 22541 22551
+ 1423 6705
+ 22553 6702
+ 22554 5
+ 5038 1471
+ 22556 1532
= 22555 22557
+ 4591 810
= 1471 22559
+ 1631 1
= 606 22561
+ 4425 6705
+ 22563 6702
+ 22564 8
+ 5038 4591
+ 22566 4445
= 22565 22567
imp 22562 22568
imp 22530 22569
imp 22543 22570
imp 22560 22571
imp 22558 22572
all 22573
+ 1532 6710
+ 22575 6705
+ 22576 5
+ 17231 1471
= 22577 22578
+ 4437 1423
= 1434 22580
= 1532 19022
+ 1793 1
= 17 22583
+ 4445 6710
+ 22585 6705
+ 22586 8
+ 6702 4437
+ 22588 4591
= 22587 22589
imp 22584 22590
imp 22582 22591
imp 22560 22592
imp 22581 22593
imp 22579 22594
all 22595
all 22596
+ 1471 7800
+ 22598 6710
+ 22599 5
+ 14681 1434
= 22600 22601
+ 5132 1532
= 1463 22603
+ 4437 127
= 1434 22605
= 1471 19234
+ 1532 127
+ 22608 1
= 17 22609
+ 4591 7800
+ 22611 6710
+ 22612 8
+ 6705 5132
+ 22614 4437
= 22613 22615
imp 22610 22616
imp 22607 22617
imp 22606 22618
imp 22604 22619
imp 22602 22620
all 22621
all 22622
all 22623
+ 1434 8421
+ 22625 7800
+ 22626 5
+ 6710 1425
+ 22628 1463
= 22627 22629
+ 5321 142
= 1425 22631
+ 5132 127
= 1463 22633
+ 4437 17
= 1434 22635
+ 4437 8421
+ 22637 7800
+ 22638 8
+ 6710 5321
+ 22640 5132
= 22639 22641
imp 3331 22642
imp 22636 22643
imp 22634 22644
imp 22632 22645
imp 22630 22646
all 22647
all 22648
all 22649
all 22650
+ 1463 6756
+ 22652 8421
+ 22653 5
+ 7800 4420
+ 22655 1425
= 22654 22656
+ 4501 142
= 4420 22658
+ 5321 127
= 1425 22660
= 1463 3327
+ 282 6756
+ 22663 8421
+ 22664 8
+ 7800 4501
+ 22666 5321
= 22665 22667
imp 3331 22668
imp 22662 22669
imp 22661 22670
imp 22659 22671
imp 22657 22672
all 22673
all 22674
all 22675
all 22676
all 22677
+ 1425 7846
+ 22679 6756
+ 22680 5
+ 14597 4420
= 22681 22682
+ 5898 142
= 4425 22684
= 4420 3325
= 1425 3327
+ 282 7846
+ 22688 6756
+ 22689 8
+ 8421 5898
+ 22691 599
= 22690 22692
imp 3331 22693
imp 22687 22694
imp 22686 22695
imp 22685 22696
imp 22683 22697
all 22698
all 22699
all 22700
all 22701
all 22702
all 22703
+ 4420 8467
+ 22705 7846
+ 22706 5
+ 6756 4445
+ 22708 4425
= 22707 22709
= 4445 3323
= 4425 3325
= 4420 3327
+ 282 8467
+ 22714 7846
+ 22715 8
+ 6756 606
+ 22717 599
= 22716 22718
imp 3331 22719
imp 22713 22720
imp 22712 22721
imp 22711 22722
imp 22710 22723
all 22724
all 22725
all 22726
all 22727
all 22728
all 22729
all 22730
+ 777 9052
+ 22732 8467
+ 22733 5
+ 14589 4445
= 22734 22735
= 4591 3323
= 4445 3325
+ 282 9052
+ 22739 8467
+ 22740 8
+ 7846 606
+ 22742 599
= 22741 22743
imp 3331 22744
imp 3328 22745
imp 22738 22746
imp 22737 22747
imp 22736 22748
all 22749
all 22750
all 22751
all 22752
all 22753
all 22754
all 22755
all 22756
+ 777 9623
+ 22758 9052
+ 22759 5
+ 8467 4437
+ 22761 810
= 22760 22762
= 4437 3323
+ 282 9623
+ 22765 9052
+ 22766 8
+ 8467 606
+ 22768 599
= 22767 22769
imp 3331 22770
imp 3328 22771
imp 3326 22772
imp 22764 22773
imp 22763 22774
all 22775
all 22776
all 22777
all 22778
all 22779
all 22780
all 22781
all 22782
all 22783
+ 777 10198
+ 22785 9623
+ 22786 5
+ 9052 1423
+ 22788 810
= 22787 22789
+ 282 10198
+ 22791 9623
+ 22792 8
+ 9052 606
+ 22794 599
= 22793 22795
imp 3331 22796
imp 3328 22797
imp 3326 22798
imp 3324 22799
imp 22790 22800
all 22801
all 22802
all 22803
all 22804
all 22805
all 22806
all 22807
all 22808
all 22809
all 22810
+ 777 10762
+ 22812 10198
+ 22813 5
= 22814 3321
+ 282 10762
+ 22816 10198
+ 22817 8
= 22818 3336
imp 3331 22819
imp 3328 22820
imp 3326 22821
imp 3324 22822
imp 22815 22823
all 22824
all 22825
all 22826
all 22827
all 22828
all 22829
all 22830
all 22831
all 22832
all 22833
all 22834
+ 777 11305
+ 22836 1471
+ 22837 5
= 22838 3321
+ 282 11305
+ 22840 1471
+ 22841 8
= 22842 3336
imp 3331 22843
imp 3328 22844
imp 3326 22845
imp 3324 22846
imp 22839 22847
all 22848
all 22849
all 22850
all 22851
all 22852
all 22853
all 22854
all 22855
all 22856
all 22857
all 22858
all 22859
spec 3355 5038 5791
spec 22860 5658 22861
spec 22835 8078 22862
spec 22811 1423 22863
spec 22784 810 22864
spec 22757 777 22865
spec 22731 4425 22866
spec 22704 4420 22867
spec 22678 1425 22868
spec 22651 606 22869
spec 22624 599 22870
spec 22597 282 22871
spec 22574 1532 22872
spec 22552 142 22873
imp 4500 939
all 22875
all 22876
imp 22877 4537
imp 22878 89
imp 22879 89
imp 262 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
imp 22251 4681
imp 4734 11321
all 22890
all 22891
imp 22892 4754
imp 22893 89
imp 22894 89
imp 262 22895
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
imp 22900 89
all 22901
imp 22902 89
imp 22903 1267
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 22908 22284
imp 22909 89
imp 22910 89
imp 4730 22911
imp 22912 89
imp 22913 89
imp 22889 22914
imp 22915 89
imp 22916 89
all 22917
imp 22918 89
imp 22246 22919
imp 22297 4783
imp 22921 89
imp 22920 22922
imp 22923 89
imp 22924 89
imp 22888 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
imp 22251 4580
imp 4632 11321
all 22932
all 22933
imp 22934 4652
imp 22935 89
imp 22936 89
imp 262 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22945 1267
imp 22946 89
imp 22947 89
all 22948
imp 22949 89
imp 22950 22284
imp 22951 89
imp 22952 89
imp 4628 22953
imp 22954 89
imp 22955 89
imp 22931 22956
imp 22957 89
imp 22958 89
all 22959
imp 22960 89
imp 22246 22961
imp 22297 4681
imp 22963 89
imp 22962 22964
imp 22965 89
imp 22966 89
imp 4626 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
imp 22251 4494
imp 4500 11321
all 22974
all 22975
imp 22976 4537
imp 22977 89
imp 22978 89
imp 262 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
imp 22987 1267
imp 22988 89
imp 22989 89
all 22990
imp 22991 89
imp 22992 22284
imp 22993 89
imp 22994 89
imp 4496 22995
imp 22996 89
imp 22997 89
imp 22973 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 22246 23003
imp 22297 4580
imp 23005 89
imp 23004 23006
imp 23007 89
imp 23008 89
imp 4473 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
* 7206 5898
s 23015
= 4901 23016
imp 23017 89
all 23018
imp 23019 89
* 1 23016
+ 23021 1471
= 5693 23022
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
imp 23020 23027
imp 23028 89
* 7206 5100
s 23030
= 5520 23031
imp 23032 89
all 23033
imp 23034 89
* 1 23031
+ 23036 1434
= 5093 23037
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
imp 23035 23042
imp 23043 89
* 7206 4978
s 23045
= 4810 23046
imp 23047 89
all 23048
imp 23049 89
* 1 23046
+ 23051 1463
= 4982 23052
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
imp 23050 23057
imp 23058 89
* 7206 4987
s 23060
= 4794 23061
imp 23062 89
all 23063
imp 23064 89
* 1 23061
+ 23066 1425
= 8078 23067
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 23065 23072
imp 23073 89
* 7297 8078
s 23075
= 18003 23076
imp 23077 89
all 23078
imp 23079 89
* 1 23076
+ 23081 4420
= 5658 23082
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 23080 23087
imp 23088 89
* 7297 4982
s 23090
= 4794 23091
imp 23092 89
all 23093
imp 23094 89
* 1 23091
+ 23096 1425
= 4987 23097
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 23095 23102
imp 23103 89
* 7297 5093
s 23105
= 4810 23106
imp 23107 89
all 23108
imp 23109 89
* 1 23106
+ 23111 1463
= 4978 23112
imp 23113 89
all 23114
imp 23115 89
imp 23116 89
imp 23110 23117
imp 23118 89
* 7297 5693
s 23120
= 5520 23121
imp 23122 89
all 23123
imp 23124 89
* 1 23121
+ 23126 1434
= 5100 23127
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
imp 23125 23132
imp 23133 89
= 59 9052
imp 23135 89
all 23136
imp 23137 89
= 1 8467
imp 1122 23139
imp 23138 23140
all 23141
imp 23142 89
imp 22275 23143
imp 23144 89
+ 9052 1
= 23146 51
imp 23147 89
all 23148
imp 23149 89
imp 23150 9829
imp 4595 11851
all 23152
all 23153
imp 23154 4615
imp 23155 89
imp 23156 89
imp 262 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 23165 1267
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
= 247 9052
imp 23171 89
all 23172
imp 23173 89
* 9052 1
= 23175 5
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
imp 1273 23180
imp 23174 23181
imp 23182 89
imp 23170 23183
imp 23184 89
imp 23185 89
imp 9831 23186
imp 23187 89
imp 23188 89
imp 23151 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23145 23194
imp 23145 89
imp 23196 4494
imp 23197 89
imp 23195 23198
imp 23199 89
imp 23200 89
imp 5869 23201
imp 23202 89
imp 23203 89
all 23204
imp 23205 89
imp 23150 4494
imp 4500 11851
all 23208
all 23209
imp 23210 4537
imp 23211 89
imp 23212 89
imp 262 23213
imp 23214 89
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
imp 23221 1267
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23226 23183
imp 23227 89
imp 23228 89
imp 4496 23229
imp 23230 89
imp 23231 89
imp 23207 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 23145 23237
imp 23196 4580
imp 23239 89
imp 23238 23240
imp 23241 89
imp 23242 89
imp 4473 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23150 1028
imp 1212 11851
all 23250
all 23251
imp 23252 1231
imp 23253 89
imp 23254 89
imp 262 23255
imp 23256 89
imp 23257 89
all 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
imp 23263 1267
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 23268 23183
imp 23269 89
imp 23270 89
imp 1251 23271
imp 23272 89
imp 23273 89
imp 23249 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23145 23279
imp 23196 1026
imp 23281 89
imp 23280 23282
imp 23283 89
imp 23284 89
imp 4626 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
+ 1 6702
+ 23291 5038
+ 23292 1471
= 23293 22540
imp 23290 23294
imp 23248 23295
imp 23206 23296
imp 23134 23297
imp 23119 23298
imp 23104 23299
imp 23089 23300
* 7388 5658
s 23302
= 18125 23303
imp 23304 89
all 23305
imp 23306 89
* 1 23303
+ 23308 4425
= 5038 23309
imp 23310 89
all 23311
imp 23312 89
imp 23313 89
imp 23307 23314
imp 23315 89
* 7388 4987
s 23317
= 18003 23318
imp 23319 89
all 23320
imp 23321 89
* 1 23318
+ 23323 4420
= 8078 23324
imp 23325 89
all 23326
imp 23327 89
imp 23328 89
imp 23322 23329
imp 23330 89
* 7388 4978
s 23332
= 4794 23333
imp 23334 89
all 23335
imp 23336 89
* 1 23333
+ 23338 1425
= 4982 23339
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
imp 23337 23344
imp 23345 89
* 7388 5100
s 23347
= 4810 23348
imp 23349 89
all 23350
imp 23351 89
* 1 23348
+ 23353 1463
= 5093 23354
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
imp 23352 23359
imp 23360 89
= 59 9623
imp 23362 89
all 23363
imp 23364 89
= 1 9052
imp 1122 23366
imp 23365 23367
all 23368
imp 23369 89
imp 23174 23370
imp 23371 89
+ 9623 1
= 23373 51
imp 23374 89
all 23375
imp 23376 89
imp 23377 10400
imp 4441 12382
all 23379
all 23380
imp 23381 4462
imp 23382 89
imp 23383 89
imp 262 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 23392 1267
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
= 247 9623
imp 23398 89
all 23399
imp 23400 89
* 9623 1
= 23402 5
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 1273 23407
imp 23401 23408
imp 23409 89
imp 23397 23410
imp 23411 89
imp 23412 89
imp 10402 23413
imp 23414 89
imp 23415 89
imp 23378 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23372 23421
imp 23372 89
imp 23423 9829
imp 23424 89
imp 23422 23425
imp 23426 89
imp 23427 89
imp 6170 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 23377 1135
imp 1762 12382
all 23435
all 23436
imp 23437 2084
imp 23438 89
imp 23439 89
imp 262 23440
imp 23441 89
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
all 23446
imp 23447 89
imp 23448 1267
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 23453 23410
imp 23454 89
imp 23455 89
imp 3252 23456
imp 23457 89
imp 23458 89
imp 23434 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 23372 23464
imp 23423 1028
imp 23466 89
imp 23465 23467
imp 23468 89
imp 23469 89
imp 5869 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 23377 1028
imp 1212 12382
all 23477
all 23478
imp 23479 1231
imp 23480 89
imp 23481 89
imp 262 23482
imp 23483 89
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23490 1267
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 23410
imp 23496 89
imp 23497 89
imp 1251 23498
imp 23499 89
imp 23500 89
imp 23476 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 23372 23506
imp 23423 1026
imp 23508 89
imp 23507 23509
imp 23510 89
imp 23511 89
imp 4473 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
+ 1 6705
+ 23518 6702
+ 23519 1434
+ 22556 5
= 23520 23521
imp 23517 23522
imp 23475 23523
imp 23433 23524
imp 23361 23525
imp 23346 23526
imp 23331 23527
imp 23316 23528
all 23529
* 8033 5038
s 23531
= 6930 23532
imp 23533 89
all 23534
imp 23535 89
* 1 23532
+ 23537 4445
= 6702 23538
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
imp 23536 23543
imp 23544 89
* 8033 8078
s 23546
= 18125 23547
imp 23548 89
all 23549
imp 23550 89
* 1 23547
+ 23552 4425
= 5658 23553
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
imp 23551 23558
imp 23559 89
* 8033 4982
s 23561
= 18003 23562
imp 23563 89
all 23564
imp 23565 89
* 1 23562
+ 23567 4420
= 4987 23568
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23566 23573
imp 23574 89
* 8033 5093
s 23576
= 4794 23577
imp 23578 89
all 23579
imp 23580 89
* 1 23577
+ 23582 1425
= 4978 23583
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
imp 23581 23588
imp 23589 89
imp 12012 939
all 23591
all 23592
imp 23593 12044
imp 23594 89
imp 23595 89
imp 262 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
= 59 10198
imp 23605 89
all 23606
imp 23607 89
= 1 9623
imp 1122 23609
imp 23608 23610
all 23611
imp 23612 89
imp 23401 23613
imp 23614 89
+ 10198 1
= 23616 51
imp 23617 89
all 23618
imp 23619 89
imp 23620 1415
imp 1571 12898
all 23622
all 23623
imp 23624 3369
imp 23625 89
imp 23626 89
imp 262 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
imp 23635 1267
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
= 247 10198
imp 23641 89
all 23642
imp 23643 89
* 10198 1
= 23645 5
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
imp 1273 23650
imp 23644 23651
imp 23652 89
imp 23640 23653
imp 23654 89
imp 23655 89
imp 3389 23656
imp 23657 89
imp 23658 89
imp 23621 23659
imp 23660 89
imp 23661 89
all 23662
imp 23663 89
imp 23615 23664
imp 23615 89
imp 23666 1135
imp 23667 89
imp 23665 23668
imp 23669 89
imp 23670 89
imp 23604 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 23620 1135
imp 1762 12898
all 23678
all 23679
imp 23680 2084
imp 23681 89
imp 23682 89
imp 262 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 1267
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 23653
imp 23697 89
imp 23698 89
imp 3252 23699
imp 23700 89
imp 23701 89
imp 23677 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
imp 23615 23707
imp 23666 1028
imp 23709 89
imp 23708 23710
imp 23711 89
imp 23712 89
imp 6170 23713
imp 23714 89
imp 23715 89
all 23716
imp 23717 89
imp 23620 1028
imp 1212 12898
all 23720
all 23721
imp 23722 1231
imp 23723 89
imp 23724 89
imp 262 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 23733 1267
imp 23734 89
imp 23735 89
all 23736
imp 23737 89
imp 23738 23653
imp 23739 89
imp 23740 89
imp 1251 23741
imp 23742 89
imp 23743 89
imp 23719 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23615 23749
imp 23666 1026
imp 23751 89
imp 23750 23752
imp 23753 89
imp 23754 89
imp 5869 23755
imp 23756 89
imp 23757 89
all 23758
imp 23759 89
+ 1 6710
+ 23761 6705
+ 23762 1463
+ 6702 17
+ 23764 5
= 23763 23765
imp 23760 23766
imp 23718 23767
imp 23676 23768
imp 23590 23769
imp 23575 23770
imp 23560 23771
imp 23545 23772
all 23773
all 23774
* 8642 6702
s 23776
= 7725 23777
imp 23778 89
all 23779
imp 23780 89
* 1 23777
+ 23782 4591
= 6705 23783
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 23781 23788
imp 23789 89
* 8642 5658
s 23791
= 6930 23792
imp 23793 89
all 23794
imp 23795 89
* 1 23792
+ 23797 4445
= 5038 23798
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
imp 23796 23803
imp 23804 89
* 8642 4987
s 23806
= 18125 23807
imp 23808 89
all 23809
imp 23810 89
* 1 23807
+ 23812 4425
= 8078 23813
imp 23814 89
all 23815
imp 23816 89
imp 23817 89
imp 23811 23818
imp 23819 89
* 8642 4978
s 23821
= 649 23822
imp 23823 89
all 23824
imp 23825 89
* 1 23822
+ 23827 142
= 4982 23828
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
imp 23826 23833
imp 23834 89
imp 16204 12560
imp 23836 89
imp 23837 89
imp 262 23838
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
= 59 10762
imp 23847 89
all 23848
imp 23849 89
= 1 10198
imp 1122 23851
imp 23850 23852
all 23853
imp 23854 89
imp 23644 23855
imp 23856 89
+ 10762 1
= 23858 51
imp 23859 89
all 23860
imp 23861 89
imp 23862 1415
imp 1571 13397
all 23864
all 23865
imp 23866 3369
imp 23867 89
imp 23868 89
imp 262 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 23877 1267
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
= 247 10762
imp 23883 89
all 23884
imp 23885 89
* 10762 1
= 23887 5
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
imp 1273 23892
imp 23886 23893
imp 23894 89
imp 23882 23895
imp 23896 89
imp 23897 89
imp 3389 23898
imp 23899 89
imp 23900 89
imp 23863 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23857 23906
imp 23857 89
imp 23908 1135
imp 23909 89
imp 23907 23910
imp 23911 89
imp 23912 89
imp 23846 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23862 1135
imp 1762 13397
all 23920
all 23921
imp 23922 2084
imp 23923 89
imp 23924 89
imp 262 23925
imp 23926 89
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 23933 1267
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 23938 23895
imp 23939 89
imp 23940 89
imp 3252 23941
imp 23942 89
imp 23943 89
imp 23919 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 23857 23949
imp 23908 1028
imp 23951 89
imp 23950 23952
imp 23953 89
imp 23954 89
imp 23604 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
imp 23862 1028
imp 1212 13397
all 23962
all 23963
imp 23964 1231
imp 23965 89
imp 23966 89
imp 262 23967
imp 23968 89
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
imp 23975 1267
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
imp 23980 23895
imp 23981 89
imp 23982 89
imp 1251 23983
imp 23984 89
imp 23985 89
imp 23961 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23857 23991
imp 23908 1026
imp 23993 89
imp 23992 23994
imp 23995 89
imp 23996 89
imp 6170 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
+ 1 7800
+ 24003 6710
+ 24004 127
+ 6705 17
+ 24006 5
= 24005 24007
imp 24002 24008
imp 23960 24009
imp 23918 24010
imp 23835 24011
imp 23820 24012
imp 23805 24013
imp 23790 24014
all 24015
all 24016
all 24017
* 9223 6705
s 24019
= 7022 24020
imp 24021 89
all 24022
imp 24023 89
* 1 24020
+ 24025 4437
= 6710 24026
imp 24027 89
all 24028
imp 24029 89
imp 24030 89
imp 24024 24031
imp 24032 89
* 9223 5038
s 24034
= 7725 24035
imp 24036 89
all 24037
imp 24038 89
* 1 24035
+ 24040 4591
= 6702 24041
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
imp 24039 24046
imp 24047 89
* 9223 8078
s 24049
= 1433 24050
imp 24051 89
all 24052
imp 24053 89
* 1 24050
+ 24055 282
= 5658 24056
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
imp 24054 24061
imp 24062 89
* 9223 4982
s 24064
= 649 24065
imp 24066 89
all 24067
imp 24068 89
* 1 24065
+ 24070 142
= 4987 24071
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 24069 24076
imp 24077 89
= 59 11305
imp 24079 89
all 24080
imp 24081 89
= 1 10762
imp 1122 24083
imp 24082 24084
all 24085
imp 24086 89
imp 23886 24087
imp 24088 89
+ 11305 1
= 24090 51
imp 24091 89
all 24092
imp 24093 89
imp 24094 1415
imp 1571 13896
all 24096
all 24097
imp 24098 3369
imp 24099 89
imp 24100 89
imp 262 24101
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
imp 24109 1267
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
= 247 11305
imp 24115 89
all 24116
imp 24117 89
* 11305 1
= 24119 5
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
imp 1273 24124
imp 24118 24125
imp 24126 89
imp 24114 24127
imp 24128 89
imp 24129 89
imp 3389 24130
imp 24131 89
imp 24132 89
imp 24095 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24089 24138
imp 24089 89
imp 24140 1135
imp 24141 89
imp 24139 24142
imp 24143 89
imp 24144 89
imp 7233 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
imp 24094 1135
imp 1762 13896
all 24152
all 24153
imp 24154 2084
imp 24155 89
imp 24156 89
imp 262 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 24165 1267
imp 24166 89
imp 24167 89
all 24168
imp 24169 89
imp 24170 24127
imp 24171 89
imp 24172 89
imp 3252 24173
imp 24174 89
imp 24175 89
imp 24151 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24089 24181
imp 24140 1028
imp 24183 89
imp 24182 24184
imp 24185 89
imp 24186 89
imp 23846 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
imp 24094 1028
imp 1212 13896
all 24194
all 24195
imp 24196 1231
imp 24197 89
imp 24198 89
imp 262 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
imp 24207 1267
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 24212 24127
imp 24213 89
imp 24214 89
imp 1251 24215
imp 24216 89
imp 24217 89
imp 24193 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
imp 24089 24223
imp 24140 1026
imp 24225 89
imp 24224 24226
imp 24227 89
imp 24228 89
imp 3380 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
+ 1 8421
+ 24235 7800
+ 24236 127
+ 6710 17
+ 24238 5
= 24237 24239
imp 24234 24240
imp 24192 24241
imp 24150 24242
imp 24078 24243
imp 24063 24244
imp 24048 24245
imp 24033 24246
all 24247
all 24248
all 24249
all 24250
* 9785 6710
s 24252
= 7039 24253
imp 24254 89
all 24255
imp 24256 89
* 1 24253
+ 24258 5132
= 7800 24259
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
imp 24257 24264
imp 24265 89
* 9785 6702
s 24267
= 5058 24268
imp 24269 89
all 24270
imp 24271 89
* 1 24268
+ 24273 599
= 6705 24274
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
imp 24272 24279
imp 24280 89
* 9785 5658
s 24282
= 1433 24283
imp 24284 89
all 24285
imp 24286 89
* 1 24283
+ 24288 282
= 5038 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
imp 24287 24294
imp 24295 89
* 9785 4987
s 24297
= 649 24298
imp 24299 89
all 24300
imp 24301 89
* 1 24298
+ 24303 142
= 8078 24304
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 24302 24309
imp 24310 89
= 59 11835
imp 24312 89
all 24313
imp 24314 89
= 1 11305
imp 1122 24316
imp 24315 24317
all 24318
imp 24319 89
imp 24118 24320
imp 24321 89
+ 11835 1
= 24323 51
imp 24324 89
all 24325
imp 24326 89
imp 24327 1415
imp 1571 14333
all 24329
all 24330
imp 24331 3369
imp 24332 89
imp 24333 89
imp 262 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24342 1267
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
= 247 11835
imp 24348 89
all 24349
imp 24350 89
* 11835 1
= 24352 5
imp 24353 89
all 24354
imp 24355 89
imp 24356 89
imp 1273 24357
imp 24351 24358
imp 24359 89
imp 24347 24360
imp 24361 89
imp 24362 89
imp 3389 24363
imp 24364 89
imp 24365 89
imp 24328 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
imp 24322 24371
imp 24322 89
imp 24373 1135
imp 24374 89
imp 24372 24375
imp 24376 89
imp 24377 89
imp 7324 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24327 1135
imp 1762 14333
all 24385
all 24386
imp 24387 2084
imp 24388 89
imp 24389 89
imp 262 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
imp 24398 1267
imp 24399 89
imp 24400 89
all 24401
imp 24402 89
imp 24403 24360
imp 24404 89
imp 24405 89
imp 3252 24406
imp 24407 89
imp 24408 89
imp 24384 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
imp 24322 24414
imp 24373 1028
imp 24416 89
imp 24415 24417
imp 24418 89
imp 24419 89
imp 17625 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 24327 1028
imp 1212 14333
all 24427
all 24428
imp 24429 1231
imp 24430 89
imp 24431 89
imp 262 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
imp 24440 1267
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
imp 24445 24360
imp 24446 89
imp 24447 89
imp 1251 24448
imp 24449 89
imp 24450 89
imp 24426 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24322 24456
imp 24373 1026
imp 24458 89
imp 24457 24459
imp 24460 89
imp 24461 89
imp 3380 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
+ 1 6756
+ 24468 8421
+ 24469 127
+ 7800 17
+ 24471 5
= 24470 24472
imp 24467 24473
imp 24425 24474
imp 24383 24475
imp 24311 24476
imp 24296 24477
imp 24281 24478
imp 24266 24479
all 24480
all 24481
all 24482
all 24483
all 24484
* 10356 7800
s 24486
= 1410 24487
imp 24488 89
all 24489
imp 24490 89
* 1 24487
+ 24492 606
= 8421 24493
imp 24494 89
all 24495
imp 24496 89
imp 24497 89
imp 24491 24498
imp 24499 89
* 10356 6705
s 24501
= 5058 24502
imp 24503 89
all 24504
imp 24505 89
* 1 24502
+ 24507 599
= 6710 24508
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
imp 24506 24513
imp 24514 89
* 10356 5038
s 24516
= 1433 24517
imp 24518 89
all 24519
imp 24520 89
* 1 24517
+ 24522 282
= 6702 24523
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
imp 24521 24528
imp 24529 89
* 10356 8078
s 24531
= 649 24532
imp 24533 89
all 24534
imp 24535 89
* 1 24532
+ 24537 142
= 5658 24538
imp 24539 89
all 24540
imp 24541 89
imp 24542 89
imp 24536 24543
imp 24544 89
= 59 12366
imp 24546 89
all 24547
imp 24548 89
= 1 11835
imp 1122 24550
imp 24549 24551
all 24552
imp 24553 89
imp 24351 24554
imp 24555 89
+ 12366 1
= 24557 51
imp 24558 89
all 24559
imp 24560 89
imp 24561 1415
imp 1571 14763
all 24563
all 24564
imp 24565 3369
imp 24566 89
imp 24567 89
imp 262 24568
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
imp 24576 1267
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
= 247 12366
imp 24582 89
all 24583
imp 24584 89
* 12366 1
= 24586 5
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
imp 1273 24591
imp 24585 24592
imp 24593 89
imp 24581 24594
imp 24595 89
imp 24596 89
imp 3389 24597
imp 24598 89
imp 24599 89
imp 24562 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 24556 24605
imp 24556 89
imp 24607 1135
imp 24608 89
imp 24606 24609
imp 24610 89
imp 24611 89
imp 17572 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24561 1135
imp 1762 14763
all 24619
all 24620
imp 24621 2084
imp 24622 89
imp 24623 89
imp 262 24624
imp 24625 89
imp 24626 89
all 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
imp 24632 1267
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 24594
imp 24638 89
imp 24639 89
imp 3252 24640
imp 24641 89
imp 24642 89
imp 24618 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24556 24648
imp 24607 1028
imp 24650 89
imp 24649 24651
imp 24652 89
imp 24653 89
imp 17625 24654
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
imp 24561 1028
imp 1212 14763
all 24661
all 24662
imp 24663 1231
imp 24664 89
imp 24665 89
imp 262 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 24674 1267
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
imp 24679 24594
imp 24680 89
imp 24681 89
imp 1251 24682
imp 24683 89
imp 24684 89
imp 24660 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
imp 24556 24690
imp 24607 1026
imp 24692 89
imp 24691 24693
imp 24694 89
imp 24695 89
imp 3380 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
+ 1 7846
+ 24702 6756
+ 24703 127
+ 8421 17
+ 24705 5
= 24704 24706
imp 24701 24707
imp 24659 24708
imp 24617 24709
imp 24545 24710
imp 24530 24711
imp 24515 24712
imp 24500 24713
all 24714
all 24715
all 24716
all 24717
all 24718
all 24719
= 6436 6710
imp 24721 89
all 24722
imp 24723 89
= 8270 6710
imp 24725 89
all 24726
imp 24727 89
= 6436 7206
imp 24729 89
all 24730
imp 24731 89
= 7101 7297
imp 24733 89
all 24734
imp 24735 89
= 8862 5
imp 24737 89
all 24738
imp 24739 89
= 7101 5
imp 24741 89
all 24742
imp 24743 89
imp 24740 24744
imp 24736 24745
= 7427 17
imp 24747 89
all 24748
imp 24749 89
= 7427 5
imp 24751 89
all 24752
imp 24753 89
imp 123 24754
imp 24750 24755
all 24756
spec 140 5321 5791
spec 24757 7625 24758
spec 24746 6705 24759
spec 117 5321 5791
mp 24732 24760 24761
mp 24728 24762 5791
mp 24724 5791 24763
spec 24720 1463 24764
spec 24485 1434 24765
spec 24251 1471 24766
spec 24018 1532 24767
spec 23775 1423 24768
spec 23530 810 24769
spec 23301 777 24770
mp 23074 24771 5791
mp 23059 24772 5791
mp 23044 24773 5791
mp 23029 24774 5791
mp 23014 24775 5791
mp 22972 24776 5791
mp 22930 24777 5791
mp 22536 22874 24778
imp 1470 7342
imp 24780 89
imp 24781 89
imp 262 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 24790 23285
imp 24791 89
imp 24792 89
all 24793
imp 24794 89
+ 1 777
= 1532 24796
imp 24795 24797
imp 23206 24798
imp 6170 23470
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
imp 1432 5461
imp 24805 89
imp 24806 89
imp 262 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 24815 23512
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
+ 1 810
= 5 24821
imp 24820 24822
imp 24804 24823
all 24824
= 59 7846
imp 24826 89
all 24827
imp 24828 89
= 1 6756
imp 1122 24830
imp 24829 24831
all 24832
imp 24833 89
imp 14906 24834
imp 24835 89
imp 10147 206
* 7846 5
+ 24838 1
= 24839 4420
imp 24840 89
imp 10156 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 10152 24846
imp 24847 89
imp 24837 24848
imp 24849 89
imp 23604 23713
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 1242 23755
imp 24856 89
imp 24857 89
all 24858
imp 24859 89
imp 24860 4179
imp 24855 24861
all 24862
all 24863
imp 24850 24864
imp 22246 24865
imp 10711 206
* 8467 5
+ 24868 1
= 24869 17
imp 24870 89
imp 10720 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
imp 10716 24876
imp 24877 89
imp 24867 24878
imp 24879 89
imp 3243 23955
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 1242 23997
imp 24886 89
imp 24887 89
all 24888
imp 24889 89
imp 24890 4179
imp 24885 24891
all 24892
all 24893
imp 24880 24894
imp 23145 24895
all 24896
spec 4217 8421 5791
spec 24897 1463 24898
spec 24866 606 24899
mp 24836 24900 5791
mp 20776 24901 5791
spec 24825 1423 24902
spec 24799 4425 24903
mp 23014 24904 5791
mp 22307 24905 5791
mp 22530 24779 24906
imp 22231 23285
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
= 1423 16729
imp 24912 24913
imp 23248 24914
imp 24790 23512
imp 24916 89
imp 24917 89
all 24918
imp 24919 89
= 5 24796
imp 24920 24921
imp 23475 24922
all 24923
= 24839 1425
imp 24925 89
imp 10156 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 10152 24931
imp 24932 89
imp 24837 24933
imp 24934 89
imp 23718 24861
all 24936
all 24937
imp 24935 24938
imp 22246 24939
spec 24897 1434 24898
spec 24940 599 24941
mp 24836 24942 5791
mp 20787 24943 5791
spec 24924 810 24944
spec 24915 4420 24945
mp 22972 24946 5791
mp 22349 24947 5791
mp 22528 24907 24948
imp 23150 4580
imp 4632 11851
all 24951
all 24952
imp 24953 4652
imp 24954 89
imp 24955 89
imp 262 24956
imp 24957 89
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
all 24962
imp 24963 89
imp 24964 1267
imp 24965 89
imp 24966 89
all 24967
imp 24968 89
imp 24969 23183
imp 24970 89
imp 24971 89
imp 4628 24972
imp 24973 89
imp 24974 89
imp 24950 24975
imp 24976 89
imp 24977 89
all 24978
imp 24979 89
imp 23145 24980
imp 23196 4681
imp 24982 89
imp 24981 24983
imp 24984 89
imp 24985 89
imp 4626 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 17572 23285
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
= 810 16250
imp 24996 24997
imp 24991 24998
imp 4473 23470
imp 25000 89
imp 25001 89
all 25002
imp 25003 89
imp 22231 23512
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
= 5 16729
imp 25009 25010
imp 25004 25011
all 25012
= 24839 1463
imp 25014 89
imp 10156 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 10152 25020
imp 25021 89
imp 24837 25022
imp 25023 89
imp 5869 23713
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25029 24861
all 25030
all 25031
imp 25024 25032
imp 22246 25033
spec 24897 1471 24898
spec 25034 282 25035
mp 24836 25036 5791
mp 20798 25037 5791
spec 25013 777 25038
spec 24999 1425 25039
mp 22930 25040 5791
mp 22391 25041 5791
mp 22527 24949 25042
= 649 282
imp 25044 89
all 25045
imp 25046 89
* 142 777
+ 25048 127
= 25049 8421
imp 25050 89
imp 25047 25051
imp 25052 89
* 142 606
+ 25054 17
= 25055 7800
imp 25056 89
imp 2576 25057
imp 25058 89
+ 3838 5
= 25060 10237
imp 25061 89
imp 598 25062
imp 25063 89
= 4278 282
imp 25065 89
all 25066
imp 25067 89
imp 25068 206
= 1625 3329
imp 25070 89
all 25071
imp 25072 89
imp 25073 1121
imp 25074 22545
imp 25069 25075
imp 25064 25076
imp 25059 25077
imp 25053 25078
= 1433 599
imp 25080 89
all 25081
imp 25082 89
* 282 810
+ 25084 142
= 25085 6756
imp 25086 89
imp 25083 25087
imp 25088 89
= 649 599
imp 25090 89
all 25091
imp 25092 89
* 282 777
+ 25094 127
= 25095 8421
imp 25096 89
imp 25093 25097
imp 25098 89
* 282 606
+ 25100 5
= 25101 10801
imp 25102 89
imp 770 25103
imp 25104 89
s 4283
+ 25106 1
= 25107 599
imp 25108 89
all 25109
imp 25110 89
imp 25111 206
= 1417 4283
imp 25113 89
all 25114
imp 25115 89
imp 25116 1121
imp 25117 22562
imp 25112 25118
imp 25105 25119
imp 25099 25120
imp 25089 25121
all 25122
= 5058 606
imp 25124 89
all 25125
imp 25126 89
* 599 1423
+ 25128 282
= 25129 7846
imp 25130 89
imp 25127 25131
imp 25132 89
* 599 810
+ 25134 17
= 25135 6756
imp 25136 89
imp 4276 25137
imp 25138 89
* 599 777
+ 25140 5
= 25141 11344
imp 25142 89
imp 1033 25143
imp 25144 89
s 3325
+ 25146 1
= 25147 606
imp 25148 89
all 25149
imp 25150 89
imp 25151 206
= 2797 3325
imp 25153 89
all 25154
imp 25155 89
imp 25156 1121
= 777 22583
imp 25157 25158
imp 25152 25159
imp 25145 25160
imp 25139 25161
imp 25133 25162
all 25163
all 25164
* 606 1532
+ 25166 127
= 25167 8467
imp 25168 89
imp 4310 25169
imp 25170 89
* 606 1423
+ 25172 17
= 25173 7846
imp 25174 89
imp 4319 25175
imp 25176 89
* 606 810
+ 25178 5
= 25179 11874
imp 25180 89
imp 1212 25181
imp 25182 89
+ 3320 1
= 810 25184
imp 4342 25185
imp 4336 25186
imp 25183 25187
imp 25177 25188
imp 25171 25189
all 25190
all 25191
all 25192
= 649 810
imp 25194 89
all 25195
imp 25196 89
* 777 1471
+ 25198 127
= 25199 9052
imp 25200 89
imp 25197 25201
imp 25202 89
= 752 810
imp 25204 89
all 25205
imp 25206 89
* 777 1532
+ 25208 17
= 25209 8467
imp 25210 89
imp 25207 25211
imp 25212 89
* 777 142
+ 25214 5
= 25215 12405
imp 25216 89
imp 1762 25217
imp 25218 89
= 4278 810
imp 25220 89
all 25221
imp 25222 89
imp 25223 206
+ 810 1
= 25225 3329
imp 25226 89
all 25227
imp 25228 89
imp 25229 1121
+ 1641 1
= 142 25231
imp 25230 25232
imp 25224 25233
imp 25219 25234
imp 25213 25235
imp 25203 25236
all 25237
all 25238
all 25239
all 25240
= 649 1423
imp 25242 89
all 25243
imp 25244 89
* 810 1434
+ 25246 127
= 25247 9623
imp 25248 89
imp 25245 25249
imp 25250 89
= 752 1423
imp 25252 89
all 25253
imp 25254 89
* 810 282
+ 25256 17
= 25257 9052
imp 25258 89
imp 25255 25259
imp 25260 89
* 810 142
+ 25262 5
= 25263 12921
imp 25264 89
imp 1571 25265
imp 25266 89
= 4278 1423
imp 25268 89
all 25269
imp 25270 89
imp 25271 206
+ 1423 1
= 25273 3329
imp 25274 89
all 25275
imp 25276 89
imp 25277 1121
+ 1434 282
+ 25279 1
= 142 25280
imp 25278 25281
imp 25272 25282
imp 25267 25283
imp 25261 25284
imp 25251 25285
all 25286
all 25287
all 25288
all 25289
all 25290
= 649 1532
imp 25292 89
all 25293
imp 25294 89
* 1423 599
+ 25296 127
= 25297 10198
imp 25298 89
imp 25295 25299
imp 25300 89
= 752 1532
imp 25302 89
all 25303
imp 25304 89
* 1423 282
+ 25306 17
= 25307 9623
imp 25308 89
imp 25305 25309
imp 25310 89
* 1423 142
+ 25312 5
= 25313 13420
imp 25314 89
imp 1536 25315
imp 25316 89
= 4278 1532
imp 25318 89
all 25319
imp 25320 89
imp 25321 206
+ 1532 1
= 25323 3329
imp 25324 89
all 25325
imp 25326 89
imp 25327 1121
imp 25328 4344
imp 25322 25329
imp 25317 25330
imp 25311 25331
imp 25301 25332
all 25333
all 25334
all 25335
all 25336
all 25337
all 25338
= 4311 10762
imp 25340 89
imp 4310 25341
imp 25342 89
= 4321 10198
imp 25344 89
imp 4319 25345
imp 25346 89
= 4327 13919
imp 25348 89
imp 1212 25349
imp 25350 89
imp 25351 4346
imp 25347 25352
imp 25343 25353
all 25354
all 25355
all 25356
all 25357
all 25358
all 25359
all 25360
= 4311 11305
imp 25362 89
imp 4310 25363
imp 25364 89
+ 11305 777
= 4327 25366
imp 25367 89
imp 1212 25368
imp 25369 89
imp 25370 4346
imp 4325 25371
imp 25365 25372
all 25373
all 25374
all 25375
all 25376
all 25377
all 25378
all 25379
all 25380
spec 4358 7800 5791
spec 25381 6710 25382
spec 25361 127 25383
spec 25339 606 25384
spec 25291 599 25385
spec 25241 282 25386
spec 25193 17 25387
spec 25165 5 25388
spec 25123 1 25389
spec 25079 142 25390
mp 9657 25391 5791
mp 9661 25392 5791
mp 9666 25393 5791
mp 5117 25394 5791
mp 5123 25395 5791
mp 22526 25043 25396
subst 22397 22398 4445 22524 25397
intro 25398
imp 23150 12538
imp 12544 11851
all 25401
all 25402
imp 25403 12560
imp 25404 89
imp 25405 89
imp 262 25406
imp 25407 89
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 25414 1267
imp 25415 89
imp 25416 89
all 25417
imp 25418 89
imp 25419 23183
imp 25420 89
imp 25421 89
imp 12540 25422
imp 25423 89
imp 25424 89
imp 25400 25425
imp 25426 89
imp 25427 89
all 25428
imp 25429 89
imp 23145 25430
imp 23196 12006
imp 25432 89
imp 25431 25433
imp 25434 89
imp 25435 89
imp 967 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
= 7022 20866
imp 25442 89
all 25443
imp 25444 89
+ 20871 4437
= 5093 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25445 25451
imp 25452 89
= 7039 21185
imp 25454 89
all 25455
imp 25456 89
+ 21190 5132
= 4978 25458
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
imp 25457 25463
imp 25464 89
= 7 21185
imp 25466 89
all 25467
imp 25468 89
+ 21190 5
= 4978 25470
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
imp 25469 25475
imp 25476 89
= 4437 1
imp 25477 25478
imp 25465 25479
= 184 21432
imp 25481 89
all 25482
imp 25483 89
+ 21437 17
= 4982 25485
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
imp 25484 25490
imp 25491 89
= 7 21432
imp 25493 89
all 25494
imp 25495 89
+ 21437 5
= 4982 25497
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 25496 25502
imp 25503 89
imp 25504 119
imp 25492 25505
all 25506
* 386 4982
s 25508
= 184 25509
imp 25510 89
all 25511
imp 25512 89
* 1 25509
+ 25514 17
= 4987 25515
imp 25516 89
all 25517
imp 25518 89
imp 25519 89
imp 25513 25520
imp 25521 89
= 7 25509
imp 25523 89
all 25524
imp 25525 89
+ 25514 5
= 4987 25527
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
imp 25526 25532
imp 25533 89
imp 25534 119
imp 25522 25535
all 25536
all 25537
= 8078 549
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
imp 547 25543
imp 25544 89
= 8078 704
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 703 25550
imp 25551 89
imp 25552 119
imp 25545 25553
all 25554
all 25555
all 25556
spec 717 5100 5791
spec 25557 5693 25558
spec 25538 7625 25559
spec 25507 4591 25560
spec 25480 282 25561
mp 25453 25562 5791
mp 20879 25563 5791
subst 25441 4591 282 25564 5791
mp 22391 25399 25565
intro 25566
imp 23150 16441
imp 7202 11851
all 25569
all 25570
imp 25571 7222
imp 25572 89
imp 25573 89
imp 262 25574
imp 25575 89
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
all 25580
imp 25581 89
imp 25582 1267
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
imp 25587 23183
imp 25588 89
imp 25589 89
imp 19508 25590
imp 25591 89
imp 25592 89
imp 25568 25593
imp 25594 89
imp 25595 89
all 25596
imp 25597 89
imp 23145 25598
imp 23196 12538
imp 25600 89
imp 25599 25601
imp 25602 89
imp 25603 89
imp 967 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
= 7039 20851
imp 25610 89
all 25611
imp 25612 89
+ 20856 5132
= 4982 25614
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
imp 25613 25619
imp 25620 89
= 7626 21170
imp 25622 89
all 25623
imp 25624 89
+ 21175 5321
= 4987 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 25625 25631
imp 25632 89
= 7 21170
imp 25634 89
all 25635
imp 25636 89
+ 21175 5
= 4987 25638
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 25637 25643
imp 25644 89
= 5132 1
imp 25645 25646
imp 25633 25647
= 184 21417
imp 25649 89
all 25650
imp 25651 89
+ 21422 17
= 8078 25653
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
imp 25652 25658
imp 25659 89
= 7 21417
imp 25661 89
all 25662
imp 25663 89
+ 21422 5
= 8078 25665
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
imp 25664 25670
imp 25671 89
imp 25672 119
imp 25660 25673
all 25674
* 386 8078
s 25676
= 184 25677
imp 25678 89
all 25679
imp 25680 89
* 1 25677
+ 25682 17
= 5658 25683
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
imp 25681 25688
imp 25689 89
= 7 25677
imp 25691 89
all 25692
imp 25693 89
+ 25682 5
= 5658 25695
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
imp 25694 25700
imp 25701 89
imp 25702 119
imp 25690 25703
all 25704
all 25705
= 5038 549
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
imp 547 25711
imp 25712 89
= 5038 704
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
imp 703 25718
imp 25719 89
imp 25720 119
imp 25713 25721
all 25722
all 25723
all 25724
spec 717 4978 5791
spec 25725 5093 25726
spec 25706 7625 25727
spec 25675 4437 25728
spec 25648 599 25729
mp 25621 25730 5791
mp 20864 25731 5791
subst 25609 4437 599 25732 5791
mp 22349 25567 25733
intro 25734
imp 23150 16514
imp 1026 16514
imp 7293 11851
all 25738
all 25739
imp 25740 7313
imp 25741 89
imp 25742 89
imp 262 25743
imp 25744 89
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25751 1267
imp 25752 89
imp 25753 89
all 25754
imp 25755 89
imp 25756 23183
imp 25757 89
imp 25758 89
imp 25737 25759
imp 25760 89
imp 25761 89
imp 25736 25762
imp 25763 89
imp 25764 89
all 25765
imp 25766 89
imp 23145 25767
imp 23196 16441
imp 25769 89
imp 25768 25770
imp 25771 89
imp 25772 89
imp 967 25773
imp 25774 89
imp 25775 89
all 25776
imp 25777 89
= 7626 20836
imp 25779 89
all 25780
imp 25781 89
+ 20841 5321
= 8078 25783
imp 25784 89
all 25785
imp 25786 89
imp 25787 89
imp 25782 25788
imp 25789 89
= 8270 21155
imp 25791 89
all 25792
imp 25793 89
+ 21160 4501
= 5658 25795
imp 25796 89
all 25797
imp 25798 89
imp 25799 89
imp 25794 25800
imp 25801 89
= 7 21155
imp 25803 89
all 25804
imp 25805 89
+ 21160 5
= 5658 25807
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 25806 25812
imp 25813 89
= 5321 1
imp 25814 25815
imp 25802 25816
= 184 21402
imp 25818 89
all 25819
imp 25820 89
+ 21407 17
= 5038 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25821 25827
imp 25828 89
= 7 21402
imp 25830 89
all 25831
imp 25832 89
+ 21407 5
= 5038 25834
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
imp 25833 25839
imp 25840 89
imp 25841 119
imp 25829 25842
all 25843
* 386 5038
s 25845
= 184 25846
imp 25847 89
all 25848
imp 25849 89
* 1 25846
+ 25851 17
= 6702 25852
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
imp 25850 25857
imp 25858 89
= 7 25846
imp 25860 89
all 25861
imp 25862 89
+ 25851 5
= 6702 25864
imp 25865 89
all 25866
imp 25867 89
imp 25868 89
imp 25863 25869
imp 25870 89
imp 25871 119
imp 25859 25872
all 25873
all 25874
= 6705 549
imp 25876 89
all 25877
imp 25878 89
imp 25879 89
imp 547 25880
imp 25881 89
= 6705 704
imp 25883 89
all 25884
imp 25885 89
imp 25886 89
imp 703 25887
imp 25888 89
imp 25889 119
imp 25882 25890
all 25891
all 25892
all 25893
spec 717 4987 5791
spec 25894 4982 25895
spec 25875 7625 25896
spec 25844 5132 25897
spec 25817 606 25898
mp 25790 25899 5791
mp 20849 25900 5791
subst 25778 5132 606 25901 5791
mp 22307 25735 25902
intro 25903
mp 20897 5791 5791
intro 25905
intro 25906
mp 20899 5791 25907
intro 25908
dne 25909
mp 20897 25904 25910
intro 25911
mp 20879 5791 5791
intro 25913
intro 25914
mp 20899 5791 25915
intro 25916
dne 25917
mp 20879 25912 25918
intro 25919
mp 20900 5791 5791
intro 25921
intro 25922
mp 20902 5791 25923
intro 25924
dne 25925
mp 20900 25920 25926
intro 25927
mp 20864 5791 5791
intro 25929
intro 25930
mp 20902 5791 25931
intro 25932
dne 25933
mp 20864 25928 25934
intro 25935
mp 20903 5791 5791
intro 25937
intro 25938
mp 20905 5791 25939
intro 25940
dne 25941
mp 20903 25936 25942
intro 25943
mp 20849 5791 5791
intro 25945
intro 25946
mp 20905 5791 25947
intro 25948
dne 25949
mp 20849 25944 25950
intro 25951
mp 20906 5791 5791
intro 25953
intro 25954
mp 20908 5791 25955
intro 25956
dne 25957
mp 20906 25952 25958
intro 25959
mp 5123 5791 5791
intro 25961
intro 25962
mp 20908 5791 25963
intro 25964
dne 25965
mp 5123 25960 25966
intro 25967
mp 20909 5791 5791
intro 25969
intro 25970
mp 20911 5791 25971
intro 25972
dne 25973
mp 20909 25968 25974
intro 25975
mp 5117 5791 5791
intro 25977
intro 25978
mp 20911 5791 25979
intro 25980
dne 25981
mp 5117 25976 25982
intro 25983
mp 20912 5791 5791
intro 25985
intro 25986
mp 20914 5791 25987
intro 25988
dne 25989
mp 20912 25984 25990
intro 25991
mp 9666 5791 5791
intro 25993
intro 25994
mp 20914 5791 25995
intro 25996
dne 25997
mp 9666 25992 25998
intro 25999
mp 20915 5791 5791
intro 26001
intro 26002
mp 20917 5791 26003
intro 26004
dne 26005
mp 20915 26000 26006
intro 26007
mp 9661 5791 5791
intro 26009
intro 26010
mp 20917 5791 26011
intro 26012
dne 26013
mp 9661 26008 26014
intro 26015
mp 20918 5791 5791
intro 26017
intro 26018
mp 20920 5791 26019
intro 26020
dne 26021
mp 20918 26016 26022
intro 26023
mp 9657 5791 5791
intro 26025
intro 26026
mp 20920 5791 26027
intro 26028
dne 26029
mp 9657 26024 26030
intro 26031
mp 20921 5791 5791
intro 26033
intro 26034
mp 20923 5791 26035
intro 26036
dne 26037
mp 20921 26032 26038
intro 26039
mp 20833 5791 5791
intro 26041
intro 26042
mp 20923 5791 26043
intro 26044
dne 26045
mp 20833 26040 26046
intro 26047
mp 20924 5791 5791
intro 26049
intro 26050
mp 20926 5791 26051
intro 26052
dne 26053
mp 20924 26048 26054
intro 26055
mp 20798 5791 5791
intro 26057
intro 26058
mp 20926 5791 26059
intro 26060
dne 26061
mp 20798 26056 26062
intro 26063
mp 20927 5791 5791
intro 26065
intro 26066
mp 20929 5791 26067
intro 26068
dne 26069
mp 20927 26064 26070
intro 26071
mp 20787 5791 5791
intro 26073
intro 26074
mp 20929 5791 26075
intro 26076
dne 26077
mp 20787 26072 26078
intro 26079
mp 20930 5791 5791
intro 26081
intro 26082
mp 20932 5791 26083
intro 26084
dne 26085
mp 20930 26080 26086
intro 26087
mp 20776 5791 5791
intro 26089
intro 26090
mp 20932 5791 26091
intro 26092
dne 26093
mp 20776 26088 26094
intro 26095
mp 20933 26096 5791
mp 22220 5791 26097
intro 26098
gen 26099
mp 20935 5791 26100
intro 26101
dne 26102
mp 22214 5791 26103
intro 26104
gen 26105
mp 20938 5791 26106
intro 26107
dne 26108
mp 22208 5791 26109
intro 26110
gen 26111
mp 20941 5791 26112
intro 26113
dne 26114
mp 22202 5791 26115
intro 26116
gen 26117
mp 20944 5791 26118
intro 26119
dne 26120
mp 22196 5791 26121
intro 26122
gen 26123
mp 20947 5791 26124
intro 26125
dne 26126
mp 22190 5791 26127
intro 26128
gen 26129
mp 20950 5791 26130
intro 26131
dne 26132
mp 22184 5791 26133
intro 26134
gen 26135
mp 20953 5791 26136
intro 26137
dne 26138
mp 22178 5791 26139
intro 26140
gen 26141
mp 20956 22172 26142
intro 26143
dne 26144
mp 20765 5791 26145
intro 26146
gen 26147
mp 20758 20759 26148
intro 26149
dne 26150
mp 20714 5791 26151
intro 26152
gen 26153
mp 20707 20708 26154
intro 26155
dne 26156
mp 20663 5791 26157
intro 26158
gen 26159
mp 20647 20657 26160
intro 26161
dne 26162
mp 20603 5791 26163
intro 26164
gen 26165
mp 20565 20597 26166
intro 26167
dne 26168
mp 20548 5791 26169
intro 26170
gen 26171
mp 20510 20542 26172
intro 26173
dne 26174
mp 20493 5791 26175
intro 26176
gen 26177
mp 20455 20487 26178
intro 26179
dne 26180
mp 20438 5791 26181
intro 26182
gen 26183
mp 20400 20432 26184
intro 26185
dne 26186
intro 26187
intro 26188
intro 26189
intro 26190
intro 26191
intro 26192
intro 26193
gen 26194
gen 26195
gen 26196
gen 26197
gen 26198
gen 26199
gen 26200
intro 26201
intro 26202
gen 26203
mp 19418 20383 26204
mp 17696 19340 26205
intro 26206
intro 26207
intro 26208
intro 26209
intro 26210
intro 26211
intro 26212
intro 26213
intro 26214
intro 26215
intro 26216
intro 26217
intro 26218
gen 26219
gen 26220
gen 26221
gen 26222
gen 26223
gen 26224
gen 26225
gen 26226
gen 26227
gen 26228
gen 26229
gen 26230
gen 26231
gen 26232
gen 26233
gen 26234
mp 5290 17494 26235
intro 26236
imp 4379 1028
imp 1265 4382
imp 26239 89
imp 26240 89
all 26241
imp 26242 89
imp 4388 1097
imp 1090 26244
imp 26245 89
imp 26243 26246
imp 26247 89
imp 26248 89
imp 26238 26249
imp 26250 89
imp 26251 89
imp 1250 26252
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
imp 1249 26257
imp 26258 1291
imp 26259 89
imp 2060 4382
imp 26261 89
imp 26262 89
all 26263
imp 26264 89
imp 4388 2068
imp 2030 26266
imp 26267 89
imp 26265 26268
imp 26269 89
imp 26270 89
imp 4380 26271
imp 26272 89
imp 26273 89
imp 3161 26274
imp 26275 89
imp 26276 89
all 26277
imp 26278 89
imp 3250 26279
imp 26280 3524
imp 26281 89
imp 26282 206
spec 4410 17 5791
spec 26283 5 26284
= 649 249
imp 26286 89
all 26287
imp 26288 89
+ 254 142
= 17 26290
imp 26291 89
all 26292
imp 26293 89
imp 26294 89
imp 26289 26295
imp 26296 89
imp 26297 89
imp 942 26298
imp 26299 89
imp 26300 89
imp 262 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
imp 26306 89
all 26307
imp 26308 89
imp 1328 119
imp 26309 26310
all 26311
spec 1407 0 5791
spec 26312 1 26313
spec 26311 51 26314
mp 1328 26315 5791
mp 953 26316 5791
subst 3277 1 51 26317 5791
mp 26260 26285 26318
intro 26319
mp 1293 5791 5791
intro 26321
intro 26322
mp 4412 5791 26323
intro 26324
dne 26325
mp 1293 26320 26326
intro 26327
mp 1328 5791 5791
intro 26329
intro 26330
mp 4412 5791 26331
intro 26332
dne 26333
mp 1328 26328 26334
intro 26335
mp 4413 26336 5791
mp 1026 5791 26337
intro 26338
gen 26339
mp 4415 5791 26340
intro 26341
dne 26342
intro 26343
gen 26344
gen 26345
mp 4419 26237 26346
intro 26347
mp 1200 5791 5791
intro 26349
intro 26350
mp 4407 5791 26351
intro 26352
dne 26353
mp 1199 26354 5791
mp 206 5791 26355
intro 26356
imp 1079 4382
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 26362 26246
imp 26363 89
imp 26364 89
imp 4380 26365
imp 26366 89
imp 26367 89
imp 1027 26368
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
imp 26373 206
spec 4404 5 5791
spec 26374 1 26375
mp 4406 5791 5791
intro 26377
intro 26378
mp 4407 5791 26379
intro 26380
dne 26381
mp 1129 26382 5791
mp 4402 26376 26383
mp 206 5791 26384
intro 26385
mp 1199 26357 26386
intro 26387
dne 26388
intro 26389
gen 26390
gen 26391
mp 4411 26348 26392
intro 26393
= 8 51
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
imp 2731 89
spec 3540 1 5791
spec 3539 51 26401
spec 125 1 5791
spec 124 51 26403
spec 4370 1 5791
mp 2731 26405 5791
mp 1121 26404 26406
mp 26398 5791 26407
intro 26408
mp 26400 26402 26409
mp 4404 5791 26410
intro 26411
spec 4377 1 5791
spec 4376 51 26413
mp 26398 26414 5791
mp 4404 5791 26415
intro 26416
mp 26399 26412 26417
intro 26418
dne 26419
gen 26420
mp 4405 26394 26421
intro 26422
imp 3157 2120
imp 2318 2280
all 26425
imp 3033 1081
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 1091 2883
imp 2783 26432
imp 26433 89
imp 26431 26434
imp 26435 89
imp 26436 89
imp 1029 26437
imp 26438 89
imp 26439 89
imp 3019 26440
imp 26441 89
imp 26442 3019
all 26443
all 26444
spec 2213 127 5791
spec 26445 17 26446
spec 26426 5 26447
spec 26424 1 26448
mp 1108 26449 5791
mp 1025 26450 5791
mp 1026 5791 26451
intro 26452
gen 26453
mp 1110 5791 26454
intro 26455
dne 26456
intro 26457
gen 26458
intro 26459
gen 26460
gen 26461
mp 4378 26423 26462
intro 26463
spec 4368 1 5791
spec 4367 51 26465
mp 2731 26466 5791
spec 97 1 5791
mp 97 26467 26468
intro 26469
gen 26470
mp 4371 26464 26471
intro 26472
imp 367 2592
imp 136 26474
spec 229 5 5791
spec 26475 1 26476
imp 207 136
imp 1182 26478
spec 3550 5 5791
spec 26479 1 26480
mp 1845 26481 5791
mp 207 26482 5791
mp 123 26477 26483
spec 3550 1 5791
spec 3549 5 26485
mp 371 26486 5791
mp 1273 26487 5791
mp 219 26484 26488
mp 119 5791 26489
intro 26490
subst 1123 5 0 5791 17882
subst 119 0 5 26492 5791
intro 26493
= 48 17
imp 26495 89
all 26496
imp 26497 89
spec 4364 5 5791
subst 503 1 0 5791 5791
mp 26498 26499 26500
mp 1026 26494 26501
subst 4088 1 5 26502 16663
mp 119 5791 26503
intro 26504
mp 207 26491 26505
intro 26506
dne 26507
mp 119 5791 26508
intro 26509
subst 4088 1 0 5791 16663
subst 2592 0 1 26511 5791
intro 26512
spec 4364 1 5791
subst 371 5 0 5791 5791
mp 4363 26514 26515
mp 206 26513 26516
mp 119 5791 26517
intro 26518
mp 1273 26510 26519
intro 26520
dne 26521
intro 26522
intro 26523
gen 26524
gen 26525
mp 4369 26473 26526
intro 26527
spec 49 1 5791
* 0 5
= 1 26530
refl 48
law 26532
subst 26531 48 5 5791 26533
subst 2592 48 0 26529 26534
mp 1026 5791 26535
intro 26536
gen 26537
mp 4362 5791 26538
intro 26539
dne 26540
intro 26541
gen 26542
mp 4365 26528 26543
intro 26544
+ 4311 4321
= 4327 26546
= 142 1617
imp 4335 26548
+ 1617 51
= 142 26550
imp 4341 26551
imp 26552 89
imp 26549 26553
imp 26554 89
imp 4341 89
+ 2908 1
= 2908 26557
= 25225 5
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
= 7 810
imp 26564 89
all 26565
imp 26566 89
imp 26563 26567
spec 646 606 5791
spec 26568 2895 26569
mp 26556 26570 5791
mp 4335 5791 26571
subst 4088 1 0 26572 16663
= 2908 1
+ 1617 0
+ 2908 0
= 1 26576
= 26576 1
+ 16715 0
add0 16715
law 26580
= 26576 17889
refl 26575
law 26583
subst 26582 1617 16715 16732 26584
subst 26578 26579 16715 26581 26585
subst 26577 26575 16715 26586 26584
subst 26574 16715 26575 26587 16732
subst 26558 0 1 26573 26588
subst 20115 1617 4343 26589 26572
mp 4344 5791 26590
intro 26591
+ 2908 51
= 26593 26557
mp 4341 5791 5791
subst 4088 1 51 26595 16663
refl 26550
law 26597
subst 26594 51 1 26596 26598
subst 20115 26550 4343 26599 26595
mp 4344 5791 26600
intro 26601
mp 26556 26592 26602
intro 26603
dne 26604
intro 26605
mp 26552 5791 5791
intro 26607
intro 26608
mp 26554 5791 26609
intro 26610
dne 26611
mp 26552 26606 26612
intro 26613
mp 26549 5791 5791
intro 26615
intro 26616
mp 26554 5791 26617
intro 26618
dne 26619
mp 26549 26614 26620
intro 26621
* 777 282
+ 26623 1
+ 3596 142
* 777 599
+ 26626 127
+ 26625 26627
= 26624 26628
= 1433 810
imp 26630 89
all 26631
imp 26632 89
= 25107 810
imp 26634 89
all 26635
imp 26636 89
= 282 2908
imp 26637 26638
= 25225 4283
imp 26640 89
all 26641
imp 26642 89
= 282 26593
imp 26643 26644
imp 26645 89
imp 26639 26646
imp 26647 89
imp 25197 26648
imp 26633 26649
imp 26567 26650
imp 26629 26651
* 810 5
+ 26653 1
+ 4095 282
* 810 606
+ 26656 142
+ 26655 26657
= 26654 26658
= 7 1423
imp 26660 89
all 26661
imp 26662 89
= 5058 1423
imp 26664 89
all 26665
imp 26666 89
= 1433 1423
imp 26668 89
all 26669
imp 26670 89
= 1619 1423
imp 26672 89
all 26673
imp 26674 89
= 5 1801
imp 26675 26676
= 25273 1617
imp 26678 89
all 26679
imp 26680 89
+ 1801 51
= 5 26682
imp 26681 26683
imp 26684 89
imp 26677 26685
imp 26686 89
imp 26671 26687
imp 26667 26688
imp 26663 26689
imp 26659 26690
all 26691
* 1423 5
+ 26693 1
+ 3587 599
* 1423 777
+ 26696 17
+ 26695 26697
= 26694 26698
= 7 1532
imp 26700 89
all 26701
imp 26702 89
= 1410 1532
imp 26704 89
all 26705
imp 26706 89
+ 606 127
s 26708
+ 26709 1
= 26710 1532
imp 26711 89
all 26712
imp 26713 89
= 5 1631
imp 26714 26715
= 25323 26708
imp 26717 89
all 26718
imp 26719 89
+ 1631 51
= 5 26721
imp 26720 26722
imp 26723 89
imp 26716 26724
imp 26725 89
imp 25305 26726
imp 26707 26727
imp 26703 26728
imp 26699 26729
all 26730
all 26731
* 1532 5
+ 26733 1
* 1532 1423
+ 26735 127
* 1532 810
+ 26737 17
+ 26736 26738
= 26734 26739
= 7 1471
imp 26741 89
all 26742
imp 26743 89
= 649 1471
imp 26745 89
all 26746
imp 26747 89
= 752 1471
imp 26749 89
all 26750
imp 26751 89
= 4278 1471
imp 26753 89
all 26754
imp 26755 89
= 5 1793
imp 26756 26757
= 17779 3329
imp 26759 89
all 26760
imp 26761 89
+ 1793 51
= 5 26763
imp 26762 26764
imp 26765 89
imp 26758 26766
imp 26767 89
imp 26752 26768
imp 26748 26769
imp 26744 26770
imp 26740 26771
all 26772
all 26773
all 26774
* 1471 5
+ 26776 1
* 1471 1532
+ 26778 127
* 1471 142
+ 26780 17
+ 26779 26781
= 26777 26782
= 7 1434
imp 26784 89
all 26785
imp 26786 89
= 649 1434
imp 26788 89
all 26789
imp 26790 89
= 752 1434
imp 26792 89
all 26793
imp 26794 89
= 4278 1434
imp 26796 89
all 26797
imp 26798 89
= 5 22398
imp 26799 26800
= 5313 3329
imp 26802 89
all 26803
imp 26804 89
+ 22398 51
= 5 26806
imp 26805 26807
imp 26808 89
imp 26801 26809
imp 26810 89
imp 26795 26811
imp 26791 26812
imp 26787 26813
imp 26783 26814
all 26815
all 26816
all 26817
all 26818
* 1434 5
+ 26820 1
* 1434 282
+ 26822 127
* 1434 142
+ 26824 17
+ 26823 26825
= 26821 26826
= 649 1463
imp 26828 89
all 26829
imp 26830 89
= 752 1463
imp 26832 89
all 26833
imp 26834 89
= 4278 1463
imp 26836 89
all 26837
imp 26838 89
imp 26839 4284
= 19287 3329
imp 26841 89
all 26842
imp 26843 89
imp 26844 4291
imp 26845 89
imp 26840 26846
imp 26847 89
imp 26835 26848
imp 26831 26849
imp 19344 26850
imp 26827 26851
all 26852
all 26853
all 26854
all 26855
all 26856
spec 4305 606 5791
spec 26857 599 26858
spec 26819 282 26859
spec 26775 127 26860
spec 26732 17 26861
spec 26692 142 26862
spec 26652 5 26863
mp 26547 26864 5791
mp 1212 26865 5791
mp 4310 26866 5791
mp 4319 26867 5791
mp 26555 26622 26868
intro 26869
+ 26623 17
= 26871 1
= 1793 1
+ 4311 777
+ 26625 810
+ 26625 1
= 26875 26876
= 1 26627
refl 4321
law 26879
subst 26878 4321 777 5791 26880
refl 26874
law 26882
subst 26877 777 4321 26881 26883
= 1793 24821
= 1 26625
refl 4311
law 26887
subst 26886 4311 810 5791 26888
refl 1631
law 26890
subst 26885 810 4311 26889 26891
subst 26873 26874 26546 26884 26892
subst 26872 1631 26546 26893 5791
mp 26547 26870 26894
intro 26895
mp 4328 5791 5791
intro 26897
intro 26898
mp 4330 5791 26899
intro 26900
dne 26901
mp 4328 26896 26902
intro 26903
mp 1212 5791 5791
intro 26905
intro 26906
mp 4330 5791 26907
intro 26908
dne 26909
mp 1212 26904 26910
intro 26911
mp 4331 26912 5791
intro 26913
mp 4322 5791 5791
intro 26915
intro 26916
mp 4324 5791 26917
intro 26918
dne 26919
mp 4322 26914 26920
intro 26921
mp 4319 5791 5791
intro 26923
intro 26924
mp 4324 5791 26925
intro 26926
dne 26927
mp 4319 26922 26928
intro 26929
mp 4325 26930 5791
intro 26931
mp 4312 5791 5791
intro 26933
intro 26934
mp 4314 5791 26935
intro 26936
dne 26937
mp 4312 26932 26938
intro 26939
mp 4310 5791 5791
intro 26941
intro 26942
mp 4314 5791 26943
intro 26944
dne 26945
mp 4310 26940 26946
intro 26947
mp 4315 26948 5791
intro 26949
intro 26950
intro 26951
intro 26952
intro 26953
gen 26954
gen 26955
gen 26956
gen 26957
gen 26958
gen 26959
gen 26960
gen 26961
gen 26962
gen 26963
mp 4359 26545 26964
intro 26965
= 4283 0
imp 5005 26967
= 319 606
imp 26969 89
all 26970
imp 26971 89
= 7 777
imp 26973 89
all 26974
imp 26975 89
* 606 1617
+ 26977 1
+ 4103 142
+ 4320 127
+ 26979 26980
= 26978 26981
imp 26982 89
imp 26976 26983
imp 26984 89
imp 26985 89
all 26986
imp 26987 89
imp 26972 26988
imp 26989 89
imp 26968 26990
imp 26991 89
* 606 17
+ 26993 1
= 26994 26981
imp 26995 89
imp 26976 26996
imp 26997 89
imp 26998 89
all 26999
imp 27000 89
imp 26972 27001
imp 27002 89
imp 15568 27003
imp 27004 89
imp 4980 1028
= 319 777
imp 27007 89
all 27008
imp 27009 89
* 777 127
+ 27011 1
+ 3596 282
+ 26626 142
+ 27013 27014
= 27012 27015
imp 27016 89
imp 26567 27017
imp 27018 89
imp 27019 89
all 27020
imp 27021 89
imp 27010 27022
imp 27023 89
imp 27006 27024
imp 27025 89
imp 4980 206
* 777 5
+ 27028 1
= 27029 27015
imp 27030 89
imp 26567 27031
imp 27032 89
imp 27033 89
all 27034
imp 27035 89
imp 27010 27036
imp 27037 89
imp 27027 27038
imp 27039 89
imp 27040 2592
imp 27026 27041
imp 5503 1026
= 319 810
imp 27044 89
all 27045
imp 27046 89
* 810 17
+ 27048 1
+ 4095 599
+ 26656 282
+ 27050 27051
= 27049 27052
imp 27053 89
imp 26663 27054
imp 27055 89
imp 27056 89
all 27057
imp 27058 89
imp 27047 27059
imp 27060 89
imp 27043 27061
imp 27062 89
imp 5503 206
= 26654 27052
imp 27065 89
imp 26663 27066
imp 27067 89
imp 27068 89
all 27069
imp 27070 89
imp 27047 27071
imp 27072 89
imp 27064 27073
imp 27074 89
imp 27075 119
imp 27063 27076
all 27077
+ 3587 606
+ 26696 599
+ 27079 27080
= 2546 27081
imp 27082 89
imp 2545 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
imp 580 27088
imp 27089 89
imp 1029 27090
imp 27091 89
= 4188 27081
imp 27093 89
imp 2545 27094
imp 27095 89
imp 27096 89
all 27097
imp 27098 89
imp 580 27099
imp 27100 89
imp 4187 27101
imp 27102 89
imp 27103 119
imp 27092 27104
all 27105
all 27106
spec 4234 4263 5791
spec 27107 599 27108
spec 27078 5 27109
spec 27042 4283 27110
imp 4264 89
imp 4268 27112
imp 27113 89
imp 26998 27026
imp 27033 27063
all 27116
= 2353 27052
imp 27118 89
imp 510 27119
imp 27120 89
imp 27121 27092
all 27122
all 27123
spec 2561 4263 5791
spec 27124 599 27125
spec 27117 5 27126
spec 27115 1 27127
mp 4268 5791 5791
mp 4264 27129 5791
intro 27130
mp 27114 27128 27131
mp 27005 27111 27132
* 599 4283
+ 27134 2895
= 27135 4263
imp 27136 89
imp 4282 27137
imp 27138 89
= 1617 0
imp 4980 27140
* 777 2908
+ 27142 1
= 27143 27015
imp 27144 89
imp 26567 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 27010 27150
imp 27151 89
imp 27141 27152
imp 27153 89
imp 26985 27154
spec 27117 4283 27126
spec 27155 2895 27156
mp 4282 5791 5791
+ 26977 3329
= 27159 1
* 282 599
+ 3838 27161
+ 127 27162
+ 17 27163
= 1 26981
= 26981 1
+ 127 27161
+ 17 3838
+ 27167 27168
* 599 606
+ 142 27170
+ 127 25100
+ 27171 27172
= 27173 1
+ 17 27162
+ 127 27175
+ 142 128
+ 127 143
= 27177 27178
+ 282 8
+ 5 1625
= 27180 27181
all 27182
spec 34 127 5791
spec 27183 17 27184
spec 27179 27162 27185
+ 27161 27168
+ 127 27187
+ 27170 27172
+ 142 27189
= 27190 143
= 27189 1
+ 27161 3838
+ 17 27193
+ 27170 25100
+ 127 27195
= 27196 128
+ 27170 1
+ 1 27170
= 27198 27199
spec 15 27161 5791
spec 27200 3838 27201
refl 27194
law 27203
subst 27197 27193 27162 27202 27204
+ 27170 128
+ 127 27198
= 27206 27207
* 606 777
+ 27209 8
+ 27209 1
+ 5 27211
= 27210 27212
all 27213
spec 34 27161 5791
spec 27214 17 27215
spec 27208 3838 27216
subst 27192 27194 27175 27205 27217
refl 27188
law 27219
subst 27191 27187 27175 27218 27220
+ 27171 1
+ 142 27198
= 27222 27223
+ 562 1
= 27225 27180
all 27226
spec 23 127 5791
spec 27227 27161 27228
spec 27224 27168 27229
subst 27174 27188 27176 27221 27230
subst 27174 27176 27164 27186 27231
+ 27167 4262
+ 27171 26980
= 27234 27222
= 26980 1
+ 3838 17
+ 25100 1
+ 1 25100
= 27238 27239
spec 15 3838 5791
spec 27240 17 27241
= 26980 3878
* 1 606
= 2841 27244
spec 66 599 5791
spec 27245 142 27246
refl 4262
law 27248
subst 27243 4261 3838 27247 27249
subst 27236 27237 27168 27242 27250
refl 27233
law 27252
subst 27235 4262 27168 27251 27253
+ 1 26980
= 26981 27255
= 26979 1
+ 27161 127
spec 27200 127 27201
+ 1 142
= 26979 27260
spec 27245 282 27246
refl 4260
law 27263
subst 27261 2938 27161 27262 27264
subst 27257 27258 27167 27259 27265
refl 4263
law 27267
subst 27256 4260 27167 27266 27268
subst 27166 27233 27169 27254 27269
subst 27166 27169 27164 27232 27270
subst 27165 4263 27164 27271 27268
+ 17 127
+ 27162 27273
+ 25100 27170
+ 127 142
+ 27275 27276
= 27277 1
+ 17 27167
+ 3838 27279
+ 127 27171
+ 25100 27281
= 27282 1
+ 3838 27167
+ 17 27284
+ 25100 27171
+ 127 27286
= 27287 128
+ 25100 143
+ 142 27238
= 27289 27290
+ 25140 8
+ 25140 1
+ 5 27293
= 27292 27294
all 27295
spec 34 3838 5791
spec 27296 127 27297
spec 27291 27161 27298
refl 27285
law 27300
subst 27288 27284 27163 27299 27301
+ 25100 128
+ 127 27238
= 27303 27304
spec 27296 17 27297
spec 27305 27167 27306
subst 27283 27285 27164 27302 27307
+ 27161 27273
+ 3838 27309
+ 27170 27276
+ 25100 27311
= 27312 27238
= 27311 1
+ 17 27258
+ 27170 142
+ 127 27316
= 27317 128
refl 27315
law 27319
subst 27318 27258 27167 27259 27320
spec 27208 127 27216
subst 27314 27315 27279 27321 27322
refl 27310
law 27324
subst 27313 27309 27279 27323 27325
+ 27275 1
+ 25100 27198
= 27327 27328
+ 25141 1
= 27330 27292
all 27331
spec 23 3838 5791
spec 27332 27161 27333
spec 27329 27273 27334
subst 27278 27310 27280 27326 27335
subst 27278 27280 27164 27308 27336
+ 27162 2895
+ 27275 3329
= 27339 27327
= 143 27260
spec 15 127 5791
spec 27341 17 27342
refl 27338
law 27344
subst 27340 2895 27273 27343 27345
+ 1 3329
= 27159 27347
= 26977 1
+ 142 282
* 599 27350
* 606 16715
= 27352 1
+ 4261 2938
+ 4320 4103
= 27355 1
+ 3838 2938
+ 25100 4103
= 27358 27238
refl 27357
law 27360
subst 27359 2938 27161 27262 27361
+ 1 4103
= 27355 27363
refl 27354
law 27365
subst 27364 4261 3838 27247 27366
subst 27356 27357 27162 27362 27367
* 606 1625
+ 4320 2841
= 27369 27370
* 777 8
* 777 1
+ 27028 27373
= 27372 27374
all 27375
spec 74 599 5791
spec 27376 142 27377
spec 27371 282 27378
subst 27353 27354 27162 27368 27379
= 26977 2841
= 1417 16250
spec 15 282 5791
spec 27382 142 27383
refl 27134
law 27385
subst 27381 4283 27350 27384 27386
subst 27349 27351 27162 27380 27387
refl 27135
law 27389
subst 27348 27134 27162 27388 27390
subst 27160 27338 27274 27346 27391
subst 27160 27274 27164 27337 27392
subst 27160 27164 4263 27272 27393
mp 27136 27158 27394
intro 27395
mp 27139 27157 27396
mp 26992 27133 27397
intro 27398
mp 4285 5791 27399
= 17 26550
= 26550 0
imp 4980 27402
* 777 26593
+ 27404 1
= 27405 27015
imp 27406 89
imp 26567 27407
imp 27408 89
imp 27409 89
all 27410
imp 27411 89
imp 27010 27412
imp 27413 89
imp 27403 27414
imp 27415 89
imp 5503 1135
+ 25262 1
= 27418 27052
imp 27419 89
imp 26663 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
imp 27047 27425
imp 27426 89
imp 27417 27427
imp 27428 89
imp 27075 19602
imp 27429 27430
imp 4783 1026
= 319 1423
imp 27433 89
all 27434
imp 27435 89
* 1423 17
+ 27437 1
= 27438 27081
imp 27439 89
imp 26703 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
imp 27436 27445
imp 27446 89
imp 27432 27447
imp 27448 89
imp 4783 206
= 26694 27081
imp 27451 89
imp 26703 27452
imp 27453 89
imp 27454 89
all 27455
imp 27456 89
imp 27436 27457
imp 27458 89
imp 27450 27459
imp 27460 89
imp 27461 119
imp 27449 27462
all 27463
+ 26735 777
+ 26737 606
+ 27465 27466
= 2546 27467
imp 27468 89
imp 2545 27469
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
imp 580 27474
imp 27475 89
imp 1029 27476
imp 27477 89
= 4188 27467
imp 27479 89
imp 2545 27480
imp 27481 89
imp 27482 89
all 27483
imp 27484 89
imp 580 27485
imp 27486 89
imp 4187 27487
imp 27488 89
imp 27489 119
imp 27478 27490
all 27491
all 27492
spec 4234 26981 5791
spec 27493 606 27494
spec 27464 17 27495
spec 27431 26550 27496
+ 26993 5
= 27498 26981
imp 27499 89
imp 1212 27500
imp 27501 89
imp 27019 27429
imp 27068 27449
all 27504
= 2353 27081
imp 27506 89
imp 510 27507
imp 27508 89
imp 27509 27478
all 27510
all 27511
spec 2561 26981 5791
spec 27512 606 27513
spec 27505 17 27514
spec 27503 5 27515
mp 27499 26905 5791
intro 27517
mp 27502 27516 27518
mp 27026 27497 27519
* 606 26550
+ 27521 1
= 27522 26981
imp 27523 89
imp 26976 27524
imp 27525 89
= 26593 0
imp 5503 27527
* 810 26682
+ 27529 1
= 27530 27052
imp 27531 89
imp 26663 27532
imp 27533 89
imp 27534 89
all 27535
imp 27536 89
imp 27047 27537
imp 27538 89
imp 27528 27539
imp 27540 89
imp 27409 27541
spec 27505 26550 27514
spec 27542 1 27543
+ 5 777
s 27545
+ 27546 1
+ 777 777
= 27547 27548
imp 27549 89
all 27550
imp 27551 89
s 18
+ 27553 1
+ 810 5
= 27554 27555
imp 27556 89
all 27557
imp 27558 89
imp 27559 1762
spec 4244 1 5791
spec 4243 606 27561
spec 27560 606 27562
+ 810 810
= 7 27564
imp 27565 89
all 27566
imp 27567 89
= 4283 1
= 4337 24796
spec 15 606 5791
spec 27570 1 27571
= 1 16702
refl 2797
law 27574
subst 27573 2797 3329 5791 27575
subst 27569 2797 16729 27572 27576
= 143 777
imp 27578 89
all 27579
imp 27580 89
= 1433 777
imp 27582 89
all 27583
imp 27584 89
= 5058 810
imp 27586 89
all 27587
imp 27588 89
= 1625 5
imp 27590 89
all 27591
imp 27592 89
= 1619 27555
imp 27594 89
all 27595
imp 27596 89
imp 27593 27597
imp 27589 27598
= 1410 1423
imp 27600 89
all 27601
imp 27602 89
+ 606 17
s 27604
+ 27605 1
+ 1423 5
= 27606 27607
imp 27608 89
all 27609
imp 27610 89
imp 123 27611
imp 27603 27612
all 27613
= 5124 127
imp 27615 89
all 27616
imp 27617 89
+ 777 17
s 27619
+ 27620 1
= 27621 150
imp 27622 89
all 27623
imp 27624 89
imp 123 27625
imp 27618 27626
all 27627
all 27628
spec 4256 142 5791
spec 27629 606 27630
spec 27614 127 27631
spec 27599 606 27632
mp 27585 27633 5791
= 143 648
imp 27635 89
all 27636
imp 27637 89
= 1625 650
imp 27639 89
all 27640
imp 27641 89
= 1433 5
imp 27643 89
all 27644
imp 27645 89
imp 27646 27593
imp 27642 27647
= 1417 17
imp 27649 89
all 27650
imp 27651 89
= 1417 5
imp 27653 89
all 27654
imp 27655 89
imp 123 27656
imp 27652 27657
all 27658
spec 140 127 5791
spec 27659 386 27660
spec 27648 606 27661
spec 117 127 5791
mp 27638 27662 27663
mp 4310 27664 5791
mp 27581 27634 27665
subst 27568 3329 16729 27577 27666
mp 27552 27563 27667
mp 26976 5791 27668
+ 27404 5
= 27670 1
+ 26977 2797
+ 27142 16702
= 27673 1
+ 27142 4283
= 27675 1
+ 142 27275
+ 127 27677
= 1 27015
= 27015 1
+ 282 27209
+ 142 25140
+ 27681 27682
= 27683 1
+ 127 27275
+ 142 27685
+ 282 143
+ 142 1625
= 27687 27688
+ 599 8
+ 5 1417
= 27690 27691
all 27692
spec 34 142 5791
spec 27693 127 27694
spec 27689 27275 27695
+ 27209 27682
+ 282 27697
= 27698 1625
= 27697 1
+ 27209 25140
+ 142 27701
= 27702 143
+ 1 27209
= 27211 27704
spec 15 27170 5791
spec 27705 25100 27706
refl 27196
law 27708
subst 27703 27195 27275 27707 27709
+ 27209 143
+ 142 27211
= 27711 27712
* 777 810
+ 27714 8
+ 27714 1
+ 5 27716
= 27715 27717
all 27718
spec 34 27170 5791
spec 27719 127 27720
spec 27713 25100 27721
subst 27700 27196 27685 27710 27722
refl 27190
law 27724
subst 27699 27189 27685 27723 27725
+ 27681 1
+ 282 27211
= 27727 27728
+ 599 5
+ 27730 1
= 27731 27690
all 27732
spec 23 142 5791
spec 27733 27170 27734
spec 27729 27172 27735
subst 27684 27190 27686 27726 27736
subst 27684 27686 27678 27696 27737
+ 27681 27014
= 27739 27727
= 27014 1
+ 25100 127
+ 1 25140
= 27293 27743
spec 15 25100 5791
spec 27744 127 27745
= 27014 27260
* 1 777
= 27373 27748
spec 66 606 5791
spec 27749 282 27750
refl 26980
law 27752
subst 27747 4320 25100 27751 27753
subst 27741 27742 27172 27746 27754
refl 27234
law 27756
subst 27740 26980 27172 27755 27757
+ 1 27014
= 27015 27759
= 27013 1
spec 27705 142 27706
= 27013 6633
spec 27749 599 27750
refl 26979
law 27765
subst 27763 4103 27170 27764 27766
subst 27761 27316 27171 27762 27767
refl 26981
law 27769
subst 27760 26979 27171 27768 27770
subst 27680 27234 27173 27758 27771
subst 27680 27173 27678 27738 27772
subst 27679 26981 27678 27773 27770
+ 25140 27209
+ 27775 27350
= 27776 1
+ 142 27681
+ 25140 27778
= 27779 1
+ 25140 27681
+ 142 27781
= 27782 143
+ 25140 1625
+ 282 27293
= 27784 27785
+ 25178 8
+ 25178 1
+ 5 27788
= 27787 27789
all 27790
spec 34 25100 5791
spec 27791 142 27792
spec 27786 27170 27793
refl 27287
law 27795
subst 27783 27286 27677 27794 27796
+ 25140 143
+ 142 27293
= 27798 27799
spec 27791 127 27792
spec 27800 27171 27801
subst 27780 27287 27678 27797 27802
+ 27209 27350
+ 25140 27804
= 27805 27293
= 27804 1
+ 27209 282
+ 142 27808
= 27809 143
refl 27317
law 27811
subst 27810 27316 27171 27762 27812
spec 27713 142 27721
subst 27807 27317 27281 27813 27814
refl 27312
law 27816
subst 27806 27311 27281 27815 27817
+ 27775 1
+ 25140 27211
= 27819 27820
+ 25179 1
= 27822 27787
all 27823
spec 23 25100 5791
spec 27824 27170 27825
spec 27821 27276 27826
subst 27777 27312 27282 27818 27827
subst 27777 27282 27678 27803 27828
+ 27775 4283
= 27830 27819
= 1625 6633
spec 15 142 5791
spec 27832 127 27833
refl 27339
law 27835
subst 27831 3329 27276 27834 27836
+ 1 4283
= 27675 27838
= 27142 1
* 777 16717
= 27841 1
+ 26626 3596
= 27843 1
+ 25140 3596
= 27845 27293
refl 27358
law 27847
subst 27846 4103 27170 27764 27848
+ 1 3596
= 27843 27850
refl 27355
law 27852
subst 27851 4320 25100 27751 27853
subst 27844 27358 27275 27849 27854
* 777 1417
+ 26626 27373
= 27856 27857
* 810 8
* 810 1
+ 26653 27860
= 27859 27861
all 27862
spec 74 606 5791
spec 27863 282 27864
spec 27858 599 27865
subst 27842 27355 27275 27855 27866
= 27142 27373
refl 26977
law 27869
subst 27868 1617 16715 16732 27870
subst 27840 27352 27275 27867 27871
refl 27159
law 27873
subst 27839 26977 27275 27872 27874
subst 27676 27339 27277 27837 27875
subst 27676 27277 27678 27829 27876
subst 27676 27678 26981 27774 27877
= 27673 27143
refl 27672
law 27880
subst 27879 2797 3329 5791 27881
subst 27674 27159 26981 27878 27882
+ 27170 606
+ 25100 27884
+ 1 27885
= 1 27673
+ 27275 16729
+ 27775 27545
= 27889 1
+ 1 27884
+ 25100 27891
spec 27791 1 27792
spec 27295 27884 27893
+ 27170 16729
+ 25100 27895
+ 27209 27545
+ 25140 27897
= 27898 27293
spec 27719 1 27720
spec 27213 606 27900
refl 27896
law 27902
subst 27899 27895 27891 27901 27903
spec 27821 16729 27826
subst 27890 27896 27892 27904 27905
subst 27890 27892 27886 27894 27906
+ 27275 2797
+ 27775 16702
= 27909 27819
refl 27908
law 27911
subst 27910 2797 16729 27572 27912
+ 1 16702
= 27673 27914
subst 27915 26977 27275 27872 27881
subst 27674 27908 27888 27913 27916
subst 27674 27888 27886 27907 27917
subst 27887 27672 27886 27918 27881
+ 27885 1
+ 27209 777
+ 25140 27921
+ 27922 5
= 27923 1
+ 27884 1
+ 25100 27925
+ 27921 5
+ 25140 27927
= 27928 27293
= 27927 1
+ 27170 2797
+ 27209 16702
= 27932 27211
refl 27931
law 27934
subst 27933 2797 16729 27572 27935
+ 27921 1
+ 27209 4337
= 27937 27938
+ 27714 5
+ 27940 1
= 27941 27715
all 27942
spec 23 27170 5791
spec 27943 606 27944
spec 27939 1 27945
subst 27930 27931 27895 27936 27946
subst 27930 27895 27891 27901 27947
refl 27926
law 27949
subst 27929 27925 27891 27948 27950
+ 27922 1
+ 25140 27937
= 27952 27953
spec 27824 27884 27825
spec 27954 1 27955
subst 27924 27926 27892 27951 27956
subst 27924 27892 27886 27894 27957
= 27670 13
= 27404 1
+ 51 16715
* 606 27961
+ 51 16717
* 777 27963
= 27964 1
+ 606 27275
+ 777 27775
= 27967 1
+ 606 27170
+ 25100 27969
+ 777 27209
+ 25140 27971
= 27972 27293
spec 27570 27170 27571
refl 27970
law 27975
subst 27973 27969 27884 27974 27976
+ 777 27293
+ 25140 4337
= 27978 27979
+ 810 8
+ 5 25225
= 27981 27982
all 27983
spec 34 606 5791
spec 27984 25100 27985
spec 27980 27170 27986
subst 27968 27970 27885 27977 27987
* 606 51
+ 27989 27352
* 777 51
+ 27991 27841
= 27992 1
+ 606 27352
+ 777 27841
= 27995 4337
refl 27994
law 27997
subst 27996 27352 27275 27867 27998
+ 1 27841
= 27992 28000
spec 53 606 5791
refl 27990
law 28003
subst 28001 27989 606 28002 28004
subst 27993 27994 27966 27999 28005
* 777 319
+ 27991 27373
= 28007 28008
spec 27863 51 27864
spec 28009 16715 28010
subst 27965 27990 27966 28006 28011
subst 27965 27966 27885 27988 28012
= 27404 27373
= 26593 1
+ 16715 51
+ 16717 51
= 28017 1
+ 51 599
+ 282 28019
+ 599 319
+ 51 1417
= 28021 28022
+ 5 2797
= 16722 28024
all 28025
spec 34 282 5791
spec 28026 51 28027
spec 28023 599 28028
+ 599 51
+ 282 28030
+ 606 51
+ 599 28032
= 28033 1417
spec 16730 51 16731
refl 28031
law 28036
subst 28034 28030 28019 28035 28037
spec 16719 51 16726
subst 28018 28031 28020 28038 28039
subst 28018 28020 27961 28029 28040
= 26593 3950
subst 28042 1617 16715 16732 26598
subst 28015 28016 27961 28041 28043
refl 27521
law 28045
subst 28014 26550 27961 28044 28046
subst 27960 27962 27885 28013 28047
refl 27522
law 28049
subst 27959 27521 27885 28048 28050
subst 27671 27920 27886 27958 28051
subst 27671 27886 27672 27919 28052
subst 27671 27672 26981 27883 28053
mp 27523 27669 28054
intro 28055
mp 27526 27544 28056
mp 27416 27520 28057
mp 27401 5791 28058
intro 28059
gen 28060
mp 4288 5791 28061
intro 28062
dne 28063
intro 28064
mp 4292 27400 28065
intro 28066
intro 28067
intro 28068
intro 28069
intro 28070
gen 28071
gen 28072
gen 28073
gen 28074
gen 28075
gen 28076
gen 28077
mp 4306 26966 28078
intro 28079
+ 648 17
+ 28081 1
= 28082 150
imp 28083 89
all 28084
imp 28085 89
= 4247 28081
imp 28087 89
all 28088
imp 28089 89
s 1530
+ 28091 1
+ 650 127
= 28092 28093
imp 28094 89
all 28095
imp 28096 89
+ 28093 1
= 28098 5
imp 28099 89
all 28100
imp 28101 89
= 28092 5
imp 28103 89
all 28104
imp 28105 89
imp 28102 28106
imp 28097 28107
+ 1950 1
= 28109 17
imp 28110 89
all 28111
imp 28112 89
= 28109 5
imp 28114 89
all 28115
imp 28116 89
imp 123 28117
imp 28113 28118
all 28119
+ 386 5
spec 140 4236 5791
spec 28120 28121 28122
spec 28108 25 28123
= 4236 28121
= 4246 1
imp 28126 28106
spec 125 4236 5791
spec 28127 28121 28128
= 1 28081
s 143
= 649 28131
spec 11 127 5791
spec 28132 5 28133
refl 28121
law 28135
subst 28130 28121 4236 28134 28136
mp 28125 28129 28137
mp 28090 28124 28138
= 1433 142
imp 28140 89
all 28141
imp 28142 89
+ 142 5
= 28098 28144
imp 28145 89
all 28146
imp 28147 89
imp 136 28148
imp 28143 28149
= 5058 282
imp 28151 89
all 28152
imp 28153 89
+ 876 17
+ 28155 1
= 28156 562
imp 28157 89
all 28158
imp 28159 89
imp 123 28160
imp 28154 28161
all 28162
= 1410 127
imp 28164 89
all 28165
imp 28166 89
+ 1409 17
+ 28168 1
= 28169 150
imp 28170 89
all 28171
imp 28172 89
imp 123 28173
imp 28167 28174
all 28175
all 28176
spec 159 386 5791
spec 28177 17 28178
spec 28163 5 28179
spec 28150 1 28180
mp 1008 28181 5791
mp 123 28182 5791
mp 28086 28139 28183
intro 28184
intro 28185
gen 28186
gen 28187
gen 28188
gen 28189
mp 4257 28080 28190
intro 28191
+ 28121 1
= 28193 18
imp 28194 89
all 28195
imp 28196 89
+ 648 5
+ 28198 1
= 28199 150
imp 28200 89
all 28201
imp 28202 89
imp 28203 1008
+ 650 5
+ 28205 1
= 28206 18
imp 28207 89
all 28208
imp 28209 89
= 1433 17
imp 28211 89
all 28212
imp 28213 89
imp 28210 28214
all 28215
spec 181 183 5791
spec 28216 5 28217
spec 28204 1 28218
= 28193 4236
imp 28220 89
all 28221
imp 28222 89
= 28082 4246
imp 28224 89
all 28225
imp 28226 89
= 4247 5
imp 28228 89
all 28229
imp 28230 89
= 28082 5
imp 28232 89
all 28233
imp 28234 89
imp 28231 28235
imp 28227 28236
= 28098 17
imp 28238 89
all 28239
imp 28240 89
imp 123 28102
imp 28241 28242
all 28243
s 25
spec 140 184 5791
spec 28244 28245 28246
spec 28237 8 28247
= 184 28245
= 28121 1
imp 28250 28235
spec 125 184 5791
spec 28251 28245 28252
s 128
= 752 28254
spec 11 17 5791
spec 28255 1 28256
mp 28249 28253 28257
mp 28223 28248 28258
mp 4241 28259 5791
mp 28197 28219 28260
intro 28261
gen 28262
gen 28263
gen 28264
mp 4245 28192 28265
intro 28266
mp 2554 5791 5791
intro 28268
intro 28269
mp 2556 5791 28270
intro 28271
dne 28272
imp 16200 89
= 2 127
imp 28275 89
all 28276
imp 28277 89
imp 15891 332
imp 112 28279
spec 225 0 5791
spec 28280 17 28281
spec 112 17 5791
mp 28278 28282 28283
refl 0
law 28285
subst 206 0 17 5791 28286
mp 1028 5791 28287
intro 28288
mp 28274 28284 28289
mp 580 28273 28290
= 162 282
imp 28292 89
imp 2586 28293
imp 28294 89
imp 28295 89
all 28296
imp 28297 89
imp 447 28298
imp 28299 89
imp 1136 28300
mp 28299 5791 5791
intro 28302
intro 28303
mp 28301 5791 28304
intro 28305
dne 28306
imp 16647 89
= 2 142
imp 28309 89
all 28310
imp 28311 89
spec 28280 127 28281
spec 112 127 5791
mp 28312 28313 28314
subst 206 0 127 5791 28286
mp 1135 5791 28316
intro 28317
mp 28308 28315 28318
mp 447 28307 28319
= 127 17
imp 28321 202
+ 2577 5
= 28323 282
imp 28324 89
imp 598 28325
imp 28326 89
= 752 599
imp 28328 89
all 28329
imp 28330 89
+ 2898 17
= 28332 599
imp 28333 89
imp 28331 28334
imp 28335 89
= 7 599
imp 28337 89
all 28338
imp 28339 89
+ 1946 1
= 28341 599
imp 28342 89
imp 28340 28343
imp 28344 89
= 142 127
imp 28346 2593
imp 28347 89
imp 28345 28348
imp 28336 28349
= 4260 606
imp 28351 89
imp 4272 28352
imp 28353 89
= 4259 606
imp 28355 89
imp 4268 28356
imp 28357 89
= 282 5
imp 19602 89
imp 28359 28360
imp 28361 89
imp 28358 28362
imp 28354 28363
all 28364
+ 4103 17
= 28366 777
imp 28367 89
imp 4319 28368
imp 28369 89
* 606 5
+ 28371 1
= 28372 777
imp 28373 89
imp 26976 28374
imp 28375 89
= 599 5
imp 28377 2593
imp 28378 89
imp 28376 28379
imp 28370 28380
all 28381
all 28382
+ 27011 17
= 28384 810
imp 28385 89
imp 25207 28386
imp 28387 89
= 27029 810
imp 28389 89
imp 26567 28390
imp 28391 89
imp 28392 2595
imp 28388 28393
all 28394
all 28395
all 28396
= 2578 1423
imp 28398 89
imp 2576 28399
imp 28400 89
= 2587 1423
imp 28402 89
imp 2586 28403
imp 28404 89
imp 28405 2595
imp 28401 28406
all 28407
all 28408
all 28409
all 28410
spec 2602 282 5791
spec 28411 142 28412
spec 28397 127 28413
spec 28383 5 28414
spec 28365 17 28415
spec 28350 1 28416
mp 28327 28417 5791
mp 28295 28418 5791
mp 28321 5791 5791
intro 28420
intro 28421
mp 28322 28419 28422
intro 28423
dne 28424
intro 28425
mp 28292 5791 5791
intro 28427
intro 28428
mp 28294 5791 28429
intro 28430
dne 28431
mp 28292 28426 28432
intro 28433
mp 2586 5791 5791
intro 28435
intro 28436
mp 28294 5791 28437
intro 28438
dne 28439
mp 2586 28434 28440
intro 28441
mp 28295 28442 5791
mp 28321 5791 28443
intro 28444
gen 28445
mp 28297 28320 28446
intro 28447
dne 28448
intro 28449
mp 2547 5791 5791
intro 28451
intro 28452
mp 2549 5791 28453
intro 28454
dne 28455
mp 2547 28450 28456
intro 28457
mp 2545 5791 5791
intro 28459
intro 28460
mp 2549 5791 28461
intro 28462
dne 28463
mp 2545 28458 28464
intro 28465
mp 2550 28466 5791
mp 37 5791 28467
intro 28468
gen 28469
mp 2552 28291 28470
intro 28471
dne 28472
mp 119 5791 28473
intro 28474
mp 4187 5791 5791
intro 28476
intro 28477
mp 4228 5791 28478
intro 28479
dne 28480
mp 1028 28481 5791
subst 4088 1 0 28482 16663
mp 1029 5791 5791
intro 28484
intro 28485
mp 2556 5791 28486
intro 28487
dne 28488
mp 1028 28489 5791
subst 2592 0 1 28483 28490
mp 119 5791 28491
intro 28492
mp 1091 28475 28493
intro 28494
dne 28495
intro 28496
intro 28497
gen 28498
gen 28499
gen 28500
gen 28501
mp 4235 28267 28502
intro 28503
imp 2795 3244
= 319 599
imp 28506 89
all 28507
imp 28508 89
+ 2263 5
= 28510 282
imp 28511 89
all 28512
imp 28513 89
imp 28514 89
imp 28340 28515
imp 28516 89
imp 28509 28517
imp 28518 89
imp 28505 28519
imp 28520 89
imp 28521 89
all 28522
imp 1026 3381
= 2386 599
imp 28525 89
all 28526
imp 28527 89
imp 28528 89
imp 466 28529
imp 28530 89
imp 328 28531
imp 28532 89
imp 28524 28533
imp 28534 89
imp 28535 89
all 28536
imp 28537 89
spec 2401 127 5791
spec 28538 142 28539
+ 5 127
= 17 28541
* 1471 1423
= 184 28543
imp 28544 89
all 28545
imp 28546 89
imp 28547 939
all 28548
all 28549
s 26696
* 28551 5
s 28552
= 752 28553
imp 28554 89
all 28555
imp 28556 89
* 1 28553
+ 28558 127
= 17 28559
imp 28560 89
all 28561
imp 28562 89
imp 28563 89
imp 28557 28564
imp 28565 89
imp 28566 89
imp 28550 28567
imp 28568 89
imp 28569 89
imp 262 28570
imp 28571 89
imp 28572 89
all 28573
imp 28574 89
imp 28575 89
all 28576
imp 28577 89
= 247 777
imp 28579 89
all 28580
imp 28581 89
= 59 810
imp 28583 89
all 28584
imp 28585 89
= 1 777
imp 1122 28587
imp 28586 28588
all 28589
imp 28590 89
imp 28582 28591
imp 28592 89
= 25225 51
imp 28594 89
all 28595
imp 28596 89
imp 28597 1028
* 5 1463
s 28599
+ 28600 1
= 28601 288
imp 28602 89
all 28603
imp 28604 89
+ 293 28599
= 142 28606
imp 28607 89
all 28608
imp 28609 89
imp 28610 89
imp 28605 28611
imp 28612 89
imp 281 28613
imp 1212 28614
all 28615
all 28616
imp 28617 1231
imp 28618 89
imp 28619 89
imp 262 28620
imp 28621 89
imp 28622 89
all 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28628 1267
imp 28629 89
imp 28630 89
all 28631
imp 28632 89
= 247 810
imp 28634 89
all 28635
imp 28636 89
= 27860 5
imp 28638 89
all 28639
imp 28640 89
imp 28641 89
imp 1273 28642
imp 28637 28643
imp 28644 89
imp 28633 28645
imp 28646 89
imp 28647 89
imp 1251 28648
imp 28649 89
imp 28650 89
imp 28598 28651
imp 28652 89
imp 28653 89
all 28654
imp 28655 89
imp 28593 28656
imp 28593 89
imp 28658 1026
imp 28659 89
imp 28657 28660
imp 28661 89
imp 28662 89
imp 28578 28663
imp 28664 89
imp 28665 89
all 28666
imp 28667 89
imp 28668 89
all 28669
* 1434 1532
= 184 28671
imp 28672 89
all 28673
imp 28674 89
imp 28675 939
all 28676
all 28677
s 26737
* 28679 5
s 28680
= 752 28681
imp 28682 89
all 28683
imp 28684 89
* 1 28681
+ 28686 127
= 17 28687
imp 28688 89
all 28689
imp 28690 89
imp 28691 89
imp 28685 28692
imp 28693 89
imp 28694 89
imp 28678 28695
imp 28696 89
imp 28697 89
imp 262 28698
imp 28699 89
imp 28700 89
all 28701
imp 28702 89
imp 28703 89
all 28704
imp 28705 89
imp 28706 1294
imp 28707 89
imp 28708 89
all 28709
imp 28710 89
imp 28711 89
all 28712
imp 28713 89
spec 1303 1946 5791
spec 28714 282 28715
+ 17 142
= 127 28717
imp 28597 1415
imp 1571 28614
all 28720
all 28721
imp 28722 3369
imp 28723 89
imp 28724 89
imp 262 28725
imp 28726 89
imp 28727 89
all 28728
imp 28729 89
imp 28730 89
all 28731
imp 28732 89
imp 28733 1267
imp 28734 89
imp 28735 89
all 28736
imp 28737 89
imp 28738 28645
imp 28739 89
imp 28740 89
imp 3389 28741
imp 28742 89
imp 28743 89
imp 28719 28744
imp 28745 89
imp 28746 89
all 28747
imp 28748 89
imp 28593 28749
imp 28658 1135
imp 28751 89
imp 28750 28752
imp 28753 89
imp 28754 89
imp 3380 28755
imp 28756 89
imp 28757 89
all 28758
imp 28759 89
= 59 1423
imp 28761 89
all 28762
imp 28763 89
= 1 810
imp 1122 28765
imp 28764 28766
all 28767
imp 28768 89
imp 28637 28769
imp 28770 89
= 25273 51
imp 28772 89
all 28773
imp 28774 89
imp 28775 1135
* 5 1425
s 28777
+ 28778 1
= 28779 288
imp 28780 89
all 28781
imp 28782 89
+ 293 28777
= 142 28784
imp 28785 89
all 28786
imp 28787 89
imp 28788 89
imp 28783 28789
imp 28790 89
imp 281 28791
imp 1762 28792
all 28793
all 28794
imp 28795 2084
imp 28796 89
imp 28797 89
imp 262 28798
imp 28799 89
imp 28800 89
all 28801
imp 28802 89
imp 28803 89
all 28804
imp 28805 89
imp 28806 1267
imp 28807 89
imp 28808 89
all 28809
imp 28810 89
= 247 1423
imp 28812 89
all 28813
imp 28814 89
* 1423 1
= 28816 5
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
imp 1273 28821
imp 28815 28822
imp 28823 89
imp 28811 28824
imp 28825 89
imp 28826 89
imp 3252 28827
imp 28828 89
imp 28829 89
imp 28776 28830
imp 28831 89
imp 28832 89
all 28833
imp 28834 89
imp 28771 28835
imp 28771 89
imp 28837 1028
imp 28838 89
imp 28836 28839
imp 28840 89
imp 28841 89
imp 28706 28842
imp 28843 89
imp 28844 89
all 28845
imp 28846 89
imp 28775 1028
imp 1212 28792
all 28849
all 28850
imp 28851 1231
imp 28852 89
imp 28853 89
imp 262 28854
imp 28855 89
imp 28856 89
all 28857
imp 28858 89
imp 28859 89
all 28860
imp 28861 89
imp 28862 1267
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 28867 28824
imp 28868 89
imp 28869 89
imp 1251 28870
imp 28871 89
imp 28872 89
imp 28848 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
imp 28771 28878
imp 28837 1026
imp 28880 89
imp 28879 28881
imp 28882 89
imp 28883 89
imp 17625 28884
imp 28885 89
imp 28886 89
all 28887
imp 28888 89
= 5 6633
imp 28889 28890
imp 28847 28891
* 1463 1471
= 184 28893
imp 28894 89
all 28895
imp 28896 89
imp 28897 939
all 28898
all 28899
s 28543
* 28901 5
s 28902
= 752 28903
imp 28904 89
all 28905
imp 28906 89
* 1 28903
+ 28908 127
= 17 28909
imp 28910 89
all 28911
imp 28912 89
imp 28913 89
imp 28907 28914
imp 28915 89
imp 28916 89
imp 28900 28917
imp 28918 89
imp 28919 89
imp 262 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
imp 28925 89
all 28926
imp 28927 89
= 59 1532
imp 28929 89
all 28930
imp 28931 89
= 1 1423
imp 1122 28933
imp 28932 28934
all 28935
imp 28936 89
imp 28815 28937
imp 28938 89
= 25323 51
imp 28940 89
all 28941
imp 28942 89
imp 28943 1135
* 5 4420
s 28945
+ 28946 1
= 28947 288
imp 28948 89
all 28949
imp 28950 89
+ 293 28945
= 142 28952
imp 28953 89
all 28954
imp 28955 89
imp 28956 89
imp 28951 28957
imp 28958 89
imp 281 28959
imp 1762 28960
all 28961
all 28962
imp 28963 2084
imp 28964 89
imp 28965 89
imp 262 28966
imp 28967 89
imp 28968 89
all 28969
imp 28970 89
imp 28971 89
all 28972
imp 28973 89
imp 28974 1267
imp 28975 89
imp 28976 89
all 28977
imp 28978 89
= 247 1532
imp 28980 89
all 28981
imp 28982 89
* 1532 1
= 28984 5
imp 28985 89
all 28986
imp 28987 89
imp 28988 89
imp 1273 28989
imp 28983 28990
imp 28991 89
imp 28979 28992
imp 28993 89
imp 28994 89
imp 3252 28995
imp 28996 89
imp 28997 89
imp 28944 28998
imp 28999 89
imp 29000 89
all 29001
imp 29002 89
imp 28939 29003
imp 28939 89
imp 29005 1028
imp 29006 89
imp 29004 29007
imp 29008 89
imp 29009 89
imp 28928 29010
imp 29011 89
imp 29012 89
all 29013
imp 29014 89
imp 28943 1028
imp 1212 28960
all 29017
all 29018
imp 29019 1231
imp 29020 89
imp 29021 89
imp 262 29022
imp 29023 89
imp 29024 89
all 29025
imp 29026 89
imp 29027 89
all 29028
imp 29029 89
imp 29030 1267
imp 29031 89
imp 29032 89
all 29033
imp 29034 89
imp 29035 28992
imp 29036 89
imp 29037 89
imp 1251 29038
imp 29039 89
imp 29040 89
imp 29016 29041
imp 29042 89
imp 29043 89
all 29044
imp 29045 89
imp 28939 29046
imp 29005 1026
imp 29048 89
imp 29047 29049
imp 29050 89
imp 29051 89
imp 17572 29052
imp 29053 89
imp 29054 89
all 29055
imp 29056 89
= 5 16250
imp 29057 29058
imp 29015 29059
all 29060
* 1425 777
= 184 29062
imp 29063 89
all 29064
imp 29065 89
imp 29066 939
all 29067
all 29068
* 1434 599
s 29070
* 29071 5
s 29072
= 752 29073
imp 29074 89
all 29075
imp 29076 89
* 1 29073
+ 29078 127
= 17 29079
imp 29080 89
all 29081
imp 29082 89
imp 29083 89
imp 29077 29084
imp 29085 89
imp 29086 89
imp 29069 29087
imp 29088 89
imp 29089 89
imp 262 29090
imp 29091 89
imp 29092 89
all 29093
imp 29094 89
imp 29095 89
all 29096
imp 29097 89
= 59 1471
imp 29099 89
all 29100
imp 29101 89
= 1 1532
imp 1122 29103
imp 29102 29104
all 29105
imp 29106 89
imp 28983 29107
imp 29108 89
= 17779 51
imp 29110 89
all 29111
imp 29112 89
imp 29113 1135
* 5 4425
s 29115
+ 29116 1
= 29117 288
imp 29118 89
all 29119
imp 29120 89
+ 293 29115
= 142 29122
imp 29123 89
all 29124
imp 29125 89
imp 29126 89
imp 29121 29127
imp 29128 89
imp 281 29129
imp 1762 29130
all 29131
all 29132
imp 29133 2084
imp 29134 89
imp 29135 89
imp 262 29136
imp 29137 89
imp 29138 89
all 29139
imp 29140 89
imp 29141 89
all 29142
imp 29143 89
imp 29144 1267
imp 29145 89
imp 29146 89
all 29147
imp 29148 89
= 247 1471
imp 29150 89
all 29151
imp 29152 89
* 1471 1
= 29154 5
imp 29155 89
all 29156
imp 29157 89
imp 29158 89
imp 1273 29159
imp 29153 29160
imp 29161 89
imp 29149 29162
imp 29163 89
imp 29164 89
imp 3252 29165
imp 29166 89
imp 29167 89
imp 29114 29168
imp 29169 89
imp 29170 89
all 29171
imp 29172 89
imp 29109 29173
imp 29109 89
imp 29175 1028
imp 29176 89
imp 29174 29177
imp 29178 89
imp 29179 89
imp 29098 29180
imp 29181 89
imp 29182 89
all 29183
imp 29184 89
imp 29113 1028
imp 1212 29130
all 29187
all 29188
imp 29189 1231
imp 29190 89
imp 29191 89
imp 262 29192
imp 29193 89
imp 29194 89
all 29195
imp 29196 89
imp 29197 89
all 29198
imp 29199 89
imp 29200 1267
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
imp 29205 29162
imp 29206 89
imp 29207 89
imp 1251 29208
imp 29209 89
imp 29210 89
imp 29186 29211
imp 29212 89
imp 29213 89
all 29214
imp 29215 89
imp 29109 29216
imp 29175 1026
imp 29218 89
imp 29217 29219
imp 29220 89
imp 29221 89
imp 1242 29222
imp 29223 89
imp 29224 89
all 29225
imp 29226 89
imp 29227 4179
imp 29185 29228
all 29229
all 29230
spec 4185 599 5791
mp 2794 29232 5791
spec 29231 142 29233
spec 29061 1 29234
spec 28892 17 29235
mp 28668 29236 5791
mp 28760 29237 5791
+ 28543 606
= 184 29239
imp 29240 89
all 29241
imp 29242 89
imp 29243 939
all 29244
all 29245
+ 26696 282
s 29247
* 29248 5
s 29249
= 752 29250
imp 29251 89
all 29252
imp 29253 89
* 1 29250
+ 29255 127
= 17 29256
imp 29257 89
all 29258
imp 29259 89
imp 29260 89
imp 29254 29261
imp 29262 89
imp 29263 89
imp 29246 29264
imp 29265 89
imp 29266 89
imp 262 29267
imp 29268 89
imp 29269 89
all 29270
imp 29271 89
imp 29272 89
all 29273
imp 29274 89
imp 28597 2795
imp 1536 28614
all 29277
all 29278
imp 29279 6570
imp 29280 89
imp 29281 89
imp 262 29282
imp 29283 89
imp 29284 89
all 29285
imp 29286 89
imp 29287 89
all 29288
imp 29289 89
imp 29290 1267
imp 29291 89
imp 29292 89
all 29293
imp 29294 89
imp 29295 28645
imp 29296 89
imp 29297 89
imp 18020 29298
imp 29299 89
imp 29300 89
imp 29276 29301
imp 29302 89
imp 29303 89
all 29304
imp 29305 89
imp 28593 29306
imp 28658 1415
imp 29308 89
imp 29307 29309
imp 29310 89
imp 29311 89
imp 29275 29312
imp 29313 89
imp 29314 89
all 29315
imp 29316 89
+ 28671 777
= 184 29318
imp 29319 89
all 29320
imp 29321 89
imp 29322 939
all 29323
all 29324
+ 26737 599
s 29326
* 29327 5
s 29328
= 752 29329
imp 29330 89
all 29331
imp 29332 89
* 1 29329
+ 29334 127
= 17 29335
imp 29336 89
all 29337
imp 29338 89
imp 29339 89
imp 29333 29340
imp 29341 89
imp 29342 89
imp 29325 29343
imp 29344 89
imp 29345 89
imp 262 29346
imp 29347 89
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
all 29352
imp 29353 89
imp 28775 5005
imp 7111 28792
all 29356
all 29357
imp 29358 7146
imp 29359 89
imp 29360 89
imp 262 29361
imp 29362 89
imp 29363 89
all 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
imp 29369 1267
imp 29370 89
imp 29371 89
all 29372
imp 29373 89
imp 29374 28824
imp 29375 89
imp 29376 89
imp 7107 29377
imp 29378 89
imp 29379 89
imp 29355 29380
imp 29381 89
imp 29382 89
all 29383
imp 29384 89
imp 28771 29385
imp 28837 2795
imp 29387 89
imp 29386 29388
imp 29389 89
imp 29390 89
imp 29354 29391
imp 29392 89
imp 29393 89
all 29394
imp 29395 89
imp 28706 28884
imp 29397 89
imp 29398 89
all 29399
imp 29400 89
imp 29401 20235
imp 29396 29402
+ 28893 810
= 184 29404
imp 29405 89
all 29406
imp 29407 89
imp 29408 939
all 29409
all 29410
s 29239
* 29412 5
s 29413
= 752 29414
imp 29415 89
all 29416
imp 29417 89
* 1 29414
+ 29419 127
= 17 29420
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
imp 29418 29425
imp 29426 89
imp 29427 89
imp 29411 29428
imp 29429 89
imp 29430 89
imp 262 29431
imp 29432 89
imp 29433 89
all 29434
imp 29435 89
imp 29436 89
all 29437
imp 29438 89
imp 29439 29010
imp 29440 89
imp 29441 89
all 29442
imp 29443 89
imp 28928 29052
imp 29445 89
imp 29446 89
all 29447
imp 29448 89
imp 29449 119
imp 29444 29450
all 29451
* 1425 1434
+ 29453 777
= 184 29454
imp 29455 89
all 29456
imp 29457 89
imp 29458 939
all 29459
all 29460
+ 28671 599
s 29462
* 29463 5
s 29464
= 752 29465
imp 29466 89
all 29467
imp 29468 89
* 1 29465
+ 29470 127
= 17 29471
imp 29472 89
all 29473
imp 29474 89
imp 29475 89
imp 29469 29476
imp 29477 89
imp 29478 89
imp 29461 29479
imp 29480 89
imp 29481 89
imp 262 29482
imp 29483 89
imp 29484 89
all 29485
imp 29486 89
imp 29487 89
all 29488
imp 29489 89
imp 29490 29180
imp 29491 89
imp 29492 89
all 29493
imp 29494 89
= 184 29453
imp 29496 89
all 29497
imp 29498 89
imp 29499 939
all 29500
all 29501
s 28671
* 29503 5
s 29504
= 752 29505
imp 29506 89
all 29507
imp 29508 89
* 1 29505
+ 29510 127
= 17 29511
imp 29512 89
all 29513
imp 29514 89
imp 29515 89
imp 29509 29516
imp 29517 89
imp 29518 89
imp 29502 29519
imp 29520 89
imp 29521 89
imp 262 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
imp 29530 29222
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 29535 119
imp 29495 29536
all 29537
all 29538
imp 26976 29539
* 4420 810
+ 29541 777
= 184 29542
imp 29543 89
all 29544
imp 29545 89
imp 29546 939
all 29547
all 29548
* 1463 606
+ 29550 599
s 29551
* 29552 5
s 29553
= 752 29554
imp 29555 89
all 29556
imp 29557 89
* 1 29554
+ 29559 127
= 17 29560
imp 29561 89
all 29562
imp 29563 89
imp 29564 89
imp 29558 29565
imp 29566 89
imp 29567 89
imp 29549 29568
imp 29569 89
imp 29570 89
imp 262 29571
imp 29572 89
imp 29573 89
all 29574
imp 29575 89
imp 29576 89
all 29577
imp 29578 89
= 59 1434
imp 29580 89
all 29581
imp 29582 89
= 1 1471
imp 1122 29584
imp 29583 29585
all 29586
imp 29587 89
imp 29153 29588
imp 29589 89
= 5313 51
imp 29591 89
all 29592
imp 29593 89
imp 29594 1135
* 5 4445
s 29596
+ 29597 1
= 29598 288
imp 29599 89
all 29600
imp 29601 89
+ 293 29596
= 142 29603
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
imp 29602 29608
imp 29609 89
imp 281 29610
imp 1762 29611
all 29612
all 29613
imp 29614 2084
imp 29615 89
imp 29616 89
imp 262 29617
imp 29618 89
imp 29619 89
all 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 29625 1267
imp 29626 89
imp 29627 89
all 29628
imp 29629 89
= 247 1434
imp 29631 89
all 29632
imp 29633 89
* 1434 1
= 29635 5
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
imp 1273 29640
imp 29634 29641
imp 29642 89
imp 29630 29643
imp 29644 89
imp 29645 89
imp 3252 29646
imp 29647 89
imp 29648 89
imp 29595 29649
imp 29650 89
imp 29651 89
all 29652
imp 29653 89
imp 29590 29654
imp 29590 89
imp 29656 1028
imp 29657 89
imp 29655 29658
imp 29659 89
imp 29660 89
imp 29579 29661
imp 29662 89
imp 29663 89
all 29664
imp 29665 89
= 184 29541
imp 29667 89
all 29668
imp 29669 89
imp 29670 939
all 29671
all 29672
s 29550
* 29674 5
s 29675
= 752 29676
imp 29677 89
all 29678
imp 29679 89
* 1 29676
+ 29681 127
= 17 29682
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
imp 29680 29687
imp 29688 89
imp 29689 89
imp 29673 29690
imp 29691 89
imp 29692 89
imp 262 29693
imp 29694 89
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
all 29699
imp 29700 89
imp 29594 1028
imp 1212 29611
all 29703
all 29704
imp 29705 1231
imp 29706 89
imp 29707 89
imp 262 29708
imp 29709 89
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
all 29714
imp 29715 89
imp 29716 1267
imp 29717 89
imp 29718 89
all 29719
imp 29720 89
imp 29721 29643
imp 29722 89
imp 29723 89
imp 1251 29724
imp 29725 89
imp 29726 89
imp 29702 29727
imp 29728 89
imp 29729 89
all 29730
imp 29731 89
imp 29590 29732
imp 29656 1026
imp 29734 89
imp 29733 29735
imp 29736 89
imp 29737 89
imp 29701 29738
imp 29739 89
imp 29740 89
all 29741
imp 29742 89
imp 29743 119
imp 29666 29744
all 29745
all 29746
imp 26567 29747
all 29748
spec 3720 599 5791
spec 29749 142 29750
spec 29540 5 29751
+ 2841 17
= 29753 599
imp 29754 89
all 29755
imp 29756 89
imp 29757 89
imp 1033 29758
= 5 282
imp 5005 29760
imp 29759 89
imp 26972 29762
imp 29763 89
imp 29761 29764
mp 29763 5791 5791
intro 29766
intro 29767
mp 29765 5791 29768
intro 29769
dne 29770
= 319 246
imp 29772 89
all 29773
imp 29774 89
imp 4087 332
imp 29775 29776
imp 123 332
imp 328 29778
all 29779
spec 140 51 5791
spec 29780 246 29781
spec 29777 599 29782
spec 117 51 5791
mp 29775 29783 29784
mp 2783 5791 5791
intro 29786
intro 29787
mp 2793 5791 29788
intro 29789
dne 29790
mp 2783 29785 29791
mp 26972 29771 29792
mp 1033 5791 5791
intro 29794
intro 29795
mp 29759 29793 29796
intro 29797
dne 29798
mp 1033 29752 29799
spec 29452 127 29800
spec 29403 1 29801
imp 967 29391
imp 29803 89
imp 29804 89
all 29805
imp 29806 89
+ 4261 5
= 1 4321
imp 29765 89
imp 5005 1415
+ 4320 1
= 29812 599
imp 29813 89
imp 26976 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 26972 29819
imp 29820 89
imp 29811 29821
imp 29822 89
imp 4980 2795
+ 26626 1
= 29825 606
imp 29826 89
imp 26567 29827
imp 29828 89
imp 29829 89
all 29830
imp 29831 89
imp 27010 29832
imp 29833 89
imp 29824 29834
imp 29835 89
imp 4980 3067
+ 27373 5
= 29838 606
imp 29839 89
all 29840
imp 29841 89
imp 29842 89
imp 26976 29843
imp 29844 89
imp 27010 29845
imp 29846 89
imp 29837 29847
imp 29848 89
imp 29849 29813
imp 29836 29850
= 27049 777
imp 29852 89
imp 26663 29853
imp 29854 89
imp 29855 89
all 29856
imp 29857 89
imp 27047 29858
imp 29859 89
imp 27043 29860
imp 29861 89
imp 5503 2788
+ 27860 5
= 29864 777
imp 29865 89
all 29866
imp 29867 89
imp 29868 89
imp 26567 29869
imp 29870 89
imp 27047 29871
imp 29872 89
imp 29863 29873
imp 29874 89
= 27029 606
imp 29875 29876
imp 29862 29877
all 29878
= 2546 810
imp 29880 89
imp 2545 29881
imp 29882 89
imp 29883 89
all 29884
imp 29885 89
imp 580 29886
imp 29887 89
imp 1029 29888
imp 29889 89
imp 1028 28587
= 2368 810
imp 29892 89
all 29893
imp 29894 89
imp 29895 89
imp 510 29896
imp 29897 89
imp 580 29898
imp 29899 89
imp 29891 29900
imp 29901 89
= 2353 777
imp 29902 29903
imp 29890 29904
all 29905
all 29906
spec 2615 282 5791
spec 29907 599 29908
spec 29879 142 29909
spec 29851 5 29910
mp 29823 29911 5791
mp 29810 29912 5791
refl 29808
law 29914
subst 29809 29808 282 29913 29915
subst 29807 282 29808 29916 5791
mp 29317 29802 29917
mp 28668 29918 5791
subst 20235 1 28717 29238 29919
mp 28718 5791 29920
intro 29921
gen 29922
mp 28670 28716 29923
intro 29924
dne 29925
mp 28542 5791 29926
intro 29927
gen 29928
mp 28523 28540 29929
intro 29930
dne 29931
intro 29932
intro 29933
gen 29934
gen 29935
intro 29936
intro 29937
gen 29938
gen 29939
gen 29940
mp 4218 28504 29941
intro 29942
* 810 1575
= 184 29944
imp 29945 89
all 29946
imp 29947 89
imp 29948 939
all 29949
all 29950
* 606 876
s 29952
* 29953 5
s 29954
= 752 29955
imp 29956 89
all 29957
imp 29958 89
* 1 29955
+ 29960 127
= 17 29961
imp 29962 89
all 29963
imp 29964 89
imp 29965 89
imp 29959 29966
imp 29967 89
imp 29968 89
imp 29951 29969
imp 29970 89
imp 29971 89
imp 262 29972
imp 29973 89
imp 29974 89
all 29975
imp 29976 89
imp 29977 89
all 29978
imp 29979 89
imp 29980 3492
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
= 184 1575
imp 29986 89
all 29987
imp 29988 89
imp 29989 939
all 29990
all 29991
s 876
* 29993 5
s 29994
= 752 29995
imp 29996 89
all 29997
imp 29998 89
* 1 29995
+ 30000 127
= 17 30001
imp 30002 89
all 30003
imp 30004 89
imp 30005 89
imp 29999 30006
imp 30007 89
imp 30008 89
imp 29992 30009
imp 30010 89
imp 30011 89
imp 262 30012
imp 30013 89
imp 30014 89
all 30015
imp 30016 89
imp 30017 89
all 30018
imp 30019 89
imp 30020 4173
imp 30021 89
imp 30022 89
all 30023
imp 30024 89
+ 1 183
= 5 30026
imp 30025 30027
imp 29985 30028
all 30029
all 30030
imp 4183 30031
all 30032
* 777 0
= 184 30034
imp 30035 89
all 30036
imp 30037 89
imp 30038 939
all 30039
all 30040
* 599 0
s 30042
* 30043 5
s 30044
= 752 30045
imp 30046 89
all 30047
imp 30048 89
* 1 30045
+ 30050 127
= 17 30051
imp 30052 89
all 30053
imp 30054 89
imp 30055 89
imp 30049 30056
imp 30057 89
imp 30058 89
imp 30041 30059
imp 30060 89
imp 30061 89
imp 262 30062
imp 30063 89
imp 30064 89
all 30065
imp 30066 89
imp 30067 89
all 30068
imp 30069 89
imp 30070 3278
imp 30071 89
imp 30072 89
all 30073
imp 30074 89
imp 1328 3305
imp 30076 89
imp 30077 89
all 30078
imp 30079 89
= 5 17889
imp 30080 30081
imp 30075 30082
all 30083
all 30084
ind 4183
+ 5 0
= 1 30087
add0 1
law 30089
refl 17889
law 30091
subst 30088 17889 1 30090 30092
imp 1328 3278
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 1328 3429
imp 30099 89
imp 30100 89
all 30101
imp 30102 89
imp 1328 4173
imp 30104 89
imp 30105 89
all 30106
imp 30107 89
imp 30108 2592
imp 30103 30109
imp 1328 3648
imp 30111 89
imp 30112 89
all 30113
imp 30114 89
imp 1328 3708
imp 30116 89
imp 30117 89
all 30118
imp 30119 89
imp 30120 119
imp 30115 30121
all 30122
imp 30080 119
imp 30098 30124
all 30125
all 30126
spec 3315 0 5791
spec 30127 17 30128
spec 30123 5 30129
spec 30110 1 30130
imp 967 3429
imp 30132 89
imp 30133 89
all 30134
imp 30135 89
* 17 0
mul0 17
law 30138
subst 30136 30137 0 30139 5791
mp 30098 30131 30140
mp 30080 30141 5791
subst 2592 1 17889 30093 30142
intro 30143
intro 30144
gen 30145
gen 30146
mp 30085 30086 30147
imp 3713 89
all 30149
= 184 26735
imp 30151 89
all 30152
imp 30153 89
imp 30154 939
all 30155
all 30156
s 4095
* 30158 5
s 30159
= 752 30160
imp 30161 89
all 30162
imp 30163 89
* 1 30160
+ 30165 127
= 17 30166
imp 30167 89
all 30168
imp 30169 89
imp 30170 89
imp 30164 30171
imp 30172 89
imp 30173 89
imp 30157 30174
imp 30175 89
imp 30176 89
imp 262 30177
imp 30178 89
imp 30179 89
all 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 30185 1294
imp 30186 89
imp 30187 89
all 30188
imp 30189 89
imp 30190 89
all 30191
imp 30192 89
spec 1303 436 5791
spec 30193 127 30194
+ 5 386
= 17 30196
= 4337 51
imp 30198 89
all 30199
imp 30200 89
imp 30201 1028
* 5 1434
s 30203
+ 30204 1
= 30205 288
imp 30206 89
all 30207
imp 30208 89
+ 293 30203
= 142 30210
imp 30211 89
all 30212
imp 30213 89
imp 30214 89
imp 30209 30215
imp 30216 89
imp 281 30217
imp 1212 30218
all 30219
all 30220
imp 30221 1231
imp 30222 89
imp 30223 89
imp 262 30224
imp 30225 89
imp 30226 89
all 30227
imp 30228 89
imp 30229 89
all 30230
imp 30231 89
imp 30232 1267
imp 30233 89
imp 30234 89
all 30235
imp 30236 89
= 27373 5
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
imp 1273 30242
imp 28582 30243
imp 30244 89
imp 30237 30245
imp 30246 89
imp 30247 89
imp 1251 30248
imp 30249 89
imp 30250 89
imp 30202 30251
imp 30252 89
imp 30253 89
all 30254
imp 30255 89
imp 2794 30256
imp 2794 89
imp 30258 1026
imp 30259 89
imp 30257 30260
imp 30261 89
imp 30262 89
imp 3380 30263
imp 30264 89
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
all 30269
spec 20655 142 20656
+ 17 648
= 127 30272
imp 30201 1026
= 876 0
imp 30275 1026
imp 1033 30218
all 30277
all 30278
imp 30279 1068
imp 30280 89
imp 30281 89
imp 262 30282
imp 30283 89
imp 30284 89
all 30285
imp 30286 89
imp 30287 89
all 30288
imp 30289 89
= 64 1409
imp 30291 89
imp 30290 30292
imp 30293 89
imp 30294 89
all 30295
imp 30296 89
imp 30275 89
imp 30298 30242
imp 28582 30299
imp 30300 89
imp 30297 30301
imp 30302 89
imp 30303 89
imp 30276 30304
imp 30305 89
imp 30306 89
imp 30274 30307
imp 30308 89
imp 30309 89
all 30310
imp 30311 89
imp 2794 30312
imp 30258 206
imp 30314 89
imp 30313 30315
imp 30316 89
imp 30317 89
all 30318
= 1409 0
imp 30320 1026
= 64 1575
imp 30322 89
imp 1166 30323
imp 30324 89
imp 30325 89
all 30326
imp 30327 89
imp 30320 89
imp 30329 1183
imp 1177 30330
imp 30331 89
imp 30328 30332
imp 30333 89
imp 30334 89
imp 30321 30335
imp 30336 89
imp 30337 89
imp 1134 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
imp 1129 30343
imp 30344 1201
imp 30345 89
imp 30346 89
all 30347
imp 30348 89
spec 1207 648 5791
spec 30349 282 30350
+ 127 650
= 142 30352
+ 25 51
+ 13 51
+ 142 876
= 30355 30356
+ 5 282
imp 28597 1135
imp 1762 28614
all 30360
all 30361
imp 30362 2084
imp 30363 89
imp 30364 89
imp 262 30365
imp 30366 89
imp 30367 89
all 30368
imp 30369 89
imp 30370 89
all 30371
imp 30372 89
imp 30373 1267
imp 30374 89
imp 30375 89
all 30376
imp 30377 89
imp 30378 28645
imp 30379 89
imp 30380 89
imp 3252 30381
imp 30382 89
imp 30383 89
imp 30359 30384
imp 30385 89
imp 30386 89
all 30387
imp 30388 89
imp 28593 30389
imp 28658 1028
imp 30391 89
imp 30390 30392
imp 30393 89
imp 30394 89
imp 17625 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
= 184 26778
imp 30401 89
all 30402
imp 30403 89
imp 30404 939
all 30405
all 30406
s 3587
* 30408 5
s 30409
= 752 30410
imp 30411 89
all 30412
imp 30413 89
* 1 30410
+ 30415 127
= 17 30416
imp 30417 89
all 30418
imp 30419 89
imp 30420 89
imp 30414 30421
imp 30422 89
imp 30423 89
imp 30407 30424
imp 30425 89
imp 30426 89
imp 262 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
imp 30432 89
all 30433
imp 30434 89
imp 30435 28755
imp 30436 89
imp 30437 89
all 30438
imp 30439 89
* 1434 1471
= 184 30441
imp 30442 89
all 30443
imp 30444 89
imp 30445 939
all 30446
all 30447
s 26735
* 30449 5
s 30450
= 752 30451
imp 30452 89
all 30453
imp 30454 89
* 1 30451
+ 30456 127
= 17 30457
imp 30458 89
all 30459
imp 30460 89
imp 30461 89
imp 30455 30462
imp 30463 89
imp 30464 89
imp 30448 30465
imp 30466 89
imp 30467 89
imp 262 30468
imp 30469 89
imp 30470 89
all 30471
imp 30472 89
imp 30473 89
all 30474
imp 30475 89
imp 28775 2795
imp 1536 28792
all 30478
all 30479
imp 30480 6570
imp 30481 89
imp 30482 89
imp 262 30483
imp 30484 89
imp 30485 89
all 30486
imp 30487 89
imp 30488 89
all 30489
imp 30490 89
imp 30491 1267
imp 30492 89
imp 30493 89
all 30494
imp 30495 89
imp 30496 28824
imp 30497 89
imp 30498 89
imp 18020 30499
imp 30500 89
imp 30501 89
imp 30477 30502
imp 30503 89
imp 30504 89
all 30505
imp 30506 89
imp 28771 30507
imp 28837 1415
imp 30509 89
imp 30508 30510
imp 30511 89
imp 30512 89
imp 30476 30513
imp 30514 89
imp 30515 89
all 30516
imp 30517 89
imp 17572 28884
imp 30519 89
imp 30520 89
all 30521
imp 30522 89
= 127 16250
imp 30523 30524
imp 30518 30525
* 1463 1434
= 184 30527
imp 30528 89
all 30529
imp 30530 89
imp 30531 939
all 30532
all 30533
s 26778
* 30535 5
s 30536
= 752 30537
imp 30538 89
all 30539
imp 30540 89
* 1 30537
+ 30542 127
= 17 30543
imp 30544 89
all 30545
imp 30546 89
imp 30547 89
imp 30541 30548
imp 30549 89
imp 30550 89
imp 30534 30551
imp 30552 89
imp 30553 89
imp 262 30554
imp 30555 89
imp 30556 89
all 30557
imp 30558 89
imp 30559 89
all 30560
imp 30561 89
imp 30562 29010
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
imp 22231 29052
imp 30568 89
imp 30569 89
all 30570
imp 30571 89
imp 30572 25010
imp 30567 30573
all 30574
spec 30575 17 5791
spec 30526 5 30576
mp 30440 30577 5791
mp 30400 30578 5791
subst 1243 17 30358 30579 16235
+ 17 599
+ 30581 5
+ 30582 51
+ 1 876
= 30583 30584
= 184 1677
imp 30586 89
all 30587
imp 30588 89
imp 30589 939
all 30590
all 30591
s 1540
* 30593 5
s 30594
= 752 30595
imp 30596 89
all 30597
imp 30598 89
* 1 30595
+ 30600 127
= 17 30601
imp 30602 89
all 30603
imp 30604 89
imp 30605 89
imp 30599 30606
imp 30607 89
imp 30608 89
imp 30592 30609
imp 30610 89
imp 30611 89
imp 262 30612
imp 30613 89
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 29312
imp 30621 89
imp 30622 89
all 30623
imp 30624 89
imp 28775 1415
imp 1571 28792
all 30627
all 30628
imp 30629 3369
imp 30630 89
imp 30631 89
imp 262 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
all 30638
imp 30639 89
imp 30640 1267
imp 30641 89
imp 30642 89
all 30643
imp 30644 89
imp 30645 28824
imp 30646 89
imp 30647 89
imp 3389 30648
imp 30649 89
imp 30650 89
imp 30626 30651
imp 30652 89
imp 30653 89
all 30654
imp 30655 89
imp 28771 30656
imp 28837 1135
imp 30658 89
imp 30657 30659
imp 30660 89
imp 30661 89
imp 17572 30662
imp 30663 89
imp 30664 89
all 30665
imp 30666 89
= 184 1472
imp 30668 89
all 30669
imp 30670 89
imp 30671 939
all 30672
all 30673
s 3435
* 30675 5
s 30676
= 752 30677
imp 30678 89
all 30679
imp 30680 89
* 1 30677
+ 30682 127
= 17 30683
imp 30684 89
all 30685
imp 30686 89
imp 30687 89
imp 30681 30688
imp 30689 89
imp 30690 89
imp 30674 30691
imp 30692 89
imp 30693 89
imp 262 30694
imp 30695 89
imp 30696 89
all 30697
imp 30698 89
imp 30699 89
all 30700
imp 30701 89
imp 30702 29391
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
imp 28597 1026
imp 1033 28614
all 30709
all 30710
imp 30711 1068
imp 30712 89
imp 30713 89
imp 262 30714
imp 30715 89
imp 30716 89
all 30717
imp 30718 89
imp 30719 89
all 30720
imp 30721 89
imp 30722 30323
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
imp 30329 28642
imp 28637 30728
imp 30729 89
imp 30727 30730
imp 30731 89
imp 30732 89
imp 30321 30733
imp 30734 89
imp 30735 89
imp 30708 30736
imp 30737 89
imp 30738 89
all 30739
imp 30740 89
imp 28593 30741
imp 28658 206
imp 30743 89
imp 30742 30744
imp 30745 89
= 142 25
imp 30746 30747
imp 30707 30748
imp 30667 30749
imp 28943 2795
imp 1536 28960
all 30752
all 30753
imp 30754 6570
imp 30755 89
imp 30756 89
imp 262 30757
imp 30758 89
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
all 30763
imp 30764 89
imp 30765 1267
imp 30766 89
imp 30767 89
all 30768
imp 30769 89
imp 30770 28992
imp 30771 89
imp 30772 89
imp 18020 30773
imp 30774 89
imp 30775 89
imp 30751 30776
imp 30777 89
imp 30778 89
all 30779
imp 30780 89
imp 28939 30781
imp 29005 1415
imp 30783 89
imp 30782 30784
imp 30785 89
imp 30786 89
imp 22231 30787
imp 30788 89
imp 30789 89
all 30790
imp 30791 89
= 184 1435
imp 30793 89
all 30794
imp 30795 89
imp 30796 939
all 30797
all 30798
s 1677
* 30800 5
s 30801
= 752 30802
imp 30803 89
all 30804
imp 30805 89
* 1 30802
+ 30807 127
= 17 30808
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
imp 30806 30813
imp 30814 89
imp 30815 89
imp 30799 30816
imp 30817 89
imp 30818 89
imp 262 30819
imp 30820 89
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
all 30825
imp 30826 89
imp 30827 29010
imp 30828 89
imp 30829 89
all 30830
imp 30831 89
imp 28775 1026
= 1575 0
imp 30834 1026
imp 1033 28792
all 30836
all 30837
imp 30838 1068
imp 30839 89
imp 30840 89
imp 262 30841
imp 30842 89
imp 30843 89
all 30844
imp 30845 89
imp 30846 89
all 30847
imp 30848 89
= 64 1540
imp 30850 89
imp 30849 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 30834 89
imp 30857 28821
imp 28815 30858
imp 30859 89
imp 30856 30860
imp 30861 89
imp 30862 89
imp 30835 30863
imp 30864 89
imp 30865 89
imp 30833 30866
imp 30867 89
imp 30868 89
all 30869
imp 30870 89
imp 28771 30871
imp 28837 206
imp 30873 89
imp 30872 30874
imp 30875 89
= 5 128
imp 30876 30877
imp 30832 30878
imp 30792 30879
all 30880
imp 29113 1415
imp 1571 29130
all 30883
all 30884
imp 30885 3369
imp 30886 89
imp 30887 89
imp 262 30888
imp 30889 89
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
all 30894
imp 30895 89
imp 30896 1267
imp 30897 89
imp 30898 89
all 30899
imp 30900 89
imp 30901 29162
imp 30902 89
imp 30903 89
imp 3389 30904
imp 30905 89
imp 30906 89
imp 30882 30907
imp 30908 89
imp 30909 89
all 30910
imp 30911 89
imp 29109 30912
imp 29175 1135
imp 30914 89
imp 30913 30915
imp 30916 89
imp 30917 89
imp 24790 30918
imp 30919 89
imp 30920 89
all 30921
imp 30922 89
= 184 4738
imp 30924 89
all 30925
imp 30926 89
imp 30927 939
all 30928
all 30929
s 1472
* 30931 5
s 30932
= 752 30933
imp 30934 89
all 30935
imp 30936 89
* 1 30933
+ 30938 127
= 17 30939
imp 30940 89
all 30941
imp 30942 89
imp 30943 89
imp 30937 30944
imp 30945 89
imp 30946 89
imp 30930 30947
imp 30948 89
imp 30949 89
imp 262 30950
imp 30951 89
imp 30952 89
all 30953
imp 30954 89
imp 30955 89
all 30956
imp 30957 89
imp 30958 29180
imp 30959 89
imp 30960 89
all 30961
imp 30962 89
imp 28943 1026
= 1540 0
imp 30965 1026
imp 1033 28960
all 30967
all 30968
imp 30969 1068
imp 30970 89
imp 30971 89
imp 262 30972
imp 30973 89
imp 30974 89
all 30975
imp 30976 89
imp 30977 89
all 30978
imp 30979 89
= 64 3435
imp 30981 89
imp 30980 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
imp 30965 89
imp 30988 28989
imp 28983 30989
imp 30990 89
imp 30987 30991
imp 30992 89
imp 30993 89
imp 30966 30994
imp 30995 89
imp 30996 89
imp 30964 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 28939 31002
imp 29005 206
imp 31004 89
imp 31003 31005
imp 31006 89
imp 31007 3527
imp 30963 31008
imp 30923 31009
all 31010
all 31011
imp 24815 3429
imp 31013 89
imp 31014 89
all 31015
imp 31016 89
= 184 4636
imp 31018 89
all 31019
imp 31020 89
imp 31021 939
all 31022
all 31023
* 5125 5
s 31025
= 752 31026
imp 31027 89
all 31028
imp 31029 89
* 1 31026
+ 31031 127
= 17 31032
imp 31033 89
all 31034
imp 31035 89
imp 31036 89
imp 31030 31037
imp 31038 89
imp 31039 89
imp 31024 31040
imp 31041 89
imp 31042 89
imp 262 31043
imp 31044 89
imp 31045 89
all 31046
imp 31047 89
imp 31048 89
all 31049
imp 31050 89
imp 31051 3492
imp 31052 89
imp 31053 89
all 31054
imp 31055 89
= 3435 0
imp 31057 1026
= 64 1677
imp 31059 89
imp 2060 31060
imp 31061 89
imp 31062 89
all 31063
imp 31064 89
imp 31057 89
imp 31066 2068
imp 2030 31067
imp 31068 89
imp 31065 31069
imp 31070 89
imp 31071 89
imp 31058 31072
imp 31073 89
imp 31074 89
imp 3161 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 3250 31080
imp 31081 3524
imp 31082 89
imp 31083 3527
imp 31056 31084
imp 31017 31085
all 31086
all 31087
all 31088
spec 3534 282 5791
spec 31089 599 31090
spec 31012 5 31091
spec 30881 127 31092
spec 30750 1 31093
mp 30400 31094 5791
mp 30625 31095 5791
mp 30317 31096 5791
subst 3244 127 8 31097 16651
= 30583 1
+ 1 30358
+ 51 31100
+ 8 650
+ 18 876
= 1 31103
= 31103 1
+ 51 282
+ 13 31106
+ 5 17
+ 31108 28019
= 31109 1
+ 51 30358
+ 1 31111
+ 5 319
+ 51 8
= 31113 31114
spec 34 1 5791
spec 33 51 31116
spec 31115 30358 31117
+ 5 31106
+ 1 31119
+ 17 28019
+ 5 31121
= 31122 8
+ 17 319
+ 51 25
= 31124 31125
+ 127 8
+ 5 128
= 31127 31128
all 31129
spec 34 5 5791
spec 31130 51 31131
spec 31126 282 31132
refl 31120
law 31134
subst 31123 31119 31111 31133 31135
+ 31108 1
= 31137 31
spec 23 1 5791
spec 22 5 31139
spec 31138 31106 31140
subst 31110 31120 31112 31136 31141
subst 31110 31112 31101 31118 31142
+ 13 650
+ 31108 876
= 31145 31137
= 876 1
+ 282 51
spec 27382 51 27383
= 1 28030
= 28030 1
+ 282 0
s 31152
+ 599 0
s 31154
= 31155 208
add0 282
law 31157
refl 31153
law 31159
subst 31156 31152 282 31158 31160
addS 282 0
law 31162
subst 31151 31153 650 31161 31163
refl 31148
law 31165
subst 31150 31148 650 31164 31166
subst 31147 31148 31106 31149 31167
refl 31144
law 31169
subst 31146 650 31106 31168 31170
= 31103 30584
= 25 42
spec 15 5 5791
spec 31173 1 31174
refl 31102
law 31176
subst 31172 8 13 31175 31177
subst 31105 31144 31107 31171 31178
subst 31105 31107 31101 31143 31179
subst 31104 31102 31101 31180 31177
+ 31100 51
+ 5 30581
+ 31183 51
= 31184 1
+ 30358 51
+ 1 31186
+ 30581 51
+ 5 31188
= 31189 8
= 31188 1
+ 5 31148
+ 17 28030
= 31193 25
refl 31192
law 31195
subst 31194 31148 31106 31149 31196
+ 30581 1
+ 17 1417
= 31198 31199
= 174 31127
all 31201
spec 23 5 5791
spec 31202 282 31203
spec 31200 51 31204
subst 31191 31192 31119 31197 31205
subst 31191 31119 31111 31133 31206
refl 31187
law 31208
subst 31190 31186 31111 31207 31209
+ 31183 1
+ 5 31198
= 31211 31212
spec 22 30358 31139
spec 31213 51 31214
subst 31185 31187 31112 31210 31215
subst 31185 31112 31101 31118 31216
= 30583 3950
+ 30358 1
= 30582 1
+ 5 6633
spec 31130 1 31131
spec 32 282 31222
+ 17 27730
= 31224 25
spec 27382 1 27383
refl 27181
law 31227
subst 31225 1625 6633 31226 31228
spec 31200 1 31204
subst 31220 27181 31221 31229 31230
subst 31220 31221 31100 31223 31231
+ 31219 51
refl 31233
law 31234
subst 31218 31219 31100 31232 31235
subst 31099 31182 31101 31217 31236
subst 31099 31101 31102 31181 31237
subst 30585 8 127 31098 31238
subst 30357 30358 17 30580 31239
* 1471 1677
= 184 31241
imp 31242 89
all 31243
imp 31244 89
imp 31245 939
all 31246
all 31247
s 3960
* 31249 5
s 31250
= 752 31251
imp 31252 89
all 31253
imp 31254 89
* 1 31251
+ 31256 127
= 17 31257
imp 31258 89
all 31259
imp 31260 89
imp 31261 89
imp 31255 31262
imp 31263 89
imp 31264 89
imp 31248 31265
imp 31266 89
imp 31267 89
imp 262 31268
imp 31269 89
imp 31270 89
all 31271
imp 31272 89
imp 31273 89
all 31274
imp 31275 89
imp 28597 5005
imp 7111 28614
all 31278
all 31279
imp 31280 7146
imp 31281 89
imp 31282 89
imp 262 31283
imp 31284 89
imp 31285 89
all 31286
imp 31287 89
imp 31288 89
all 31289
imp 31290 89
imp 31291 1267
imp 31292 89
imp 31293 89
all 31294
imp 31295 89
imp 31296 28645
imp 31297 89
imp 31298 89
imp 7107 31299
imp 31300 89
imp 31301 89
imp 31277 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 28593 31307
imp 28658 2795
imp 31309 89
imp 31308 31310
imp 31311 89
imp 31312 89
imp 31276 31313
imp 31314 89
imp 31315 89
all 31316
imp 31317 89
* 1434 1472
= 184 31319
imp 31320 89
all 31321
imp 31322 89
imp 31323 939
all 31324
all 31325
* 1532 3435
s 31327
* 31328 5
s 31329
= 752 31330
imp 31331 89
all 31332
imp 31333 89
* 1 31330
+ 31335 127
= 17 31336
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 31334 31341
imp 31342 89
imp 31343 89
imp 31326 31344
imp 31345 89
imp 31346 89
imp 262 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
imp 31352 89
all 31353
imp 31354 89
imp 28775 4980
imp 1673 28792
all 31357
all 31358
imp 31359 7251
imp 31360 89
imp 31361 89
imp 262 31362
imp 31363 89
imp 31364 89
all 31365
imp 31366 89
imp 31367 89
all 31368
imp 31369 89
imp 31370 1267
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
imp 31375 28824
imp 31376 89
imp 31377 89
imp 7235 31378
imp 31379 89
imp 31380 89
imp 31356 31381
imp 31382 89
imp 31383 89
all 31384
imp 31385 89
imp 28771 31386
imp 28837 5005
imp 31388 89
imp 31387 31389
imp 31390 89
imp 31391 89
imp 31355 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
+ 128 51
= 282 31398
imp 30746 31399
imp 30518 31400
imp 31397 31401
* 1463 1435
= 184 31403
imp 31404 89
all 31405
imp 31406 89
imp 31407 939
all 31408
all 31409
s 31241
* 31411 5
s 31412
= 752 31413
imp 31414 89
all 31415
imp 31416 89
* 1 31413
+ 31418 127
= 17 31419
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
imp 31417 31424
imp 31425 89
imp 31426 89
imp 31410 31427
imp 31428 89
imp 31429 89
imp 262 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
imp 28943 5503
imp 1467 28960
all 31440
all 31441
imp 31442 7342
imp 31443 89
imp 31444 89
imp 262 31445
imp 31446 89
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
all 31451
imp 31452 89
imp 31453 1267
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 28992
imp 31459 89
imp 31460 89
imp 7326 31461
imp 31462 89
imp 31463 89
imp 31439 31464
imp 31465 89
imp 31466 89
all 31467
imp 31468 89
imp 28939 31469
imp 29005 4980
imp 31471 89
imp 31470 31472
imp 31473 89
imp 31474 89
imp 31438 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
= 599 4073
imp 30876 31481
imp 30567 31482
imp 31480 31483
all 31484
* 1425 4738
= 184 31486
imp 31487 89
all 31488
imp 31489 89
imp 31490 939
all 31491
all 31492
s 31319
* 31494 5
s 31495
= 752 31496
imp 31497 89
all 31498
imp 31499 89
* 1 31496
+ 31501 127
= 17 31502
imp 31503 89
all 31504
imp 31505 89
imp 31506 89
imp 31500 31507
imp 31508 89
imp 31509 89
imp 31493 31510
imp 31511 89
imp 31512 89
imp 262 31513
imp 31514 89
imp 31515 89
all 31516
imp 31517 89
imp 31518 89
all 31519
imp 31520 89
imp 31521 30918
imp 31522 89
imp 31523 89
all 31524
imp 31525 89
* 1425 1463
= 184 31527
imp 31528 89
all 31529
imp 31530 89
imp 31531 939
all 31532
all 31533
s 30441
* 31535 5
s 31536
= 752 31537
imp 31538 89
all 31539
imp 31540 89
* 1 31537
+ 31542 127
= 17 31543
imp 31544 89
all 31545
imp 31546 89
imp 31547 89
imp 31541 31548
imp 31549 89
imp 31550 89
imp 31534 31551
imp 31552 89
imp 31553 89
imp 262 31554
imp 31555 89
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
all 31560
imp 31561 89
imp 31562 29180
imp 31563 89
imp 31564 89
all 31565
imp 31566 89
imp 31007 4074
imp 31567 31568
imp 31526 31569
all 31570
all 31571
* 4420 1540
= 184 31573
imp 31574 89
all 31575
imp 31576 89
imp 31577 939
all 31578
all 31579
* 1463 1409
s 31581
* 31582 5
s 31583
= 752 31584
imp 31585 89
all 31586
imp 31587 89
* 1 31584
+ 31589 127
= 17 31590
imp 31591 89
all 31592
imp 31593 89
imp 31594 89
imp 31588 31595
imp 31596 89
imp 31597 89
imp 31580 31598
imp 31599 89
imp 31600 89
imp 262 31601
imp 31602 89
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
imp 29594 1415
imp 1571 29611
all 31611
all 31612
imp 31613 3369
imp 31614 89
imp 31615 89
imp 262 31616
imp 31617 89
imp 31618 89
all 31619
imp 31620 89
imp 31621 89
all 31622
imp 31623 89
imp 31624 1267
imp 31625 89
imp 31626 89
all 31627
imp 31628 89
imp 31629 29643
imp 31630 89
imp 31631 89
imp 3389 31632
imp 31633 89
imp 31634 89
imp 31610 31635
imp 31636 89
imp 31637 89
all 31638
imp 31639 89
imp 29590 31640
imp 29656 1135
imp 31642 89
imp 31641 31643
imp 31644 89
imp 31645 89
imp 31609 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
imp 29701 29661
imp 31652 89
imp 31653 89
all 31654
imp 31655 89
imp 29113 1026
imp 1033 29130
all 31658
all 31659
imp 31660 1068
imp 31661 89
imp 31662 89
imp 262 31663
imp 31664 89
imp 31665 89
all 31666
imp 31667 89
imp 31668 89
all 31669
imp 31670 89
imp 31671 4047
imp 31672 89
imp 31673 89
all 31674
imp 31675 89
imp 4053 29159
imp 29153 31677
imp 31678 89
imp 31676 31679
imp 31680 89
imp 31681 89
imp 4045 31682
imp 31683 89
imp 31684 89
imp 31657 31685
imp 31686 89
imp 31687 89
all 31688
imp 31689 89
imp 29109 31690
imp 29175 206
imp 31692 89
imp 31691 31693
imp 31694 89
imp 31695 4074
imp 31656 31696
imp 31651 31697
all 31698
all 31699
all 31700
imp 28593 31701
spec 4082 599 5791
spec 31702 282 31703
mp 2794 31704 5791
spec 31572 142 31705
spec 31485 17 31706
spec 31402 1 31707
mp 31318 31708 5791
mp 30440 31709 5791
mp 30317 31710 5791
subst 20115 30354 30352 31240 31711
mp 30353 5791 31712
intro 31713
gen 31714
mp 30319 30351 31715
intro 31716
dne 31717
mp 30273 5791 31718
intro 31719
gen 31720
mp 30270 30271 31721
intro 31722
dne 31723
mp 30197 5791 31724
intro 31725
gen 31726
mp 30150 30195 31727
intro 31728
dne 31729
intro 31730
intro 31731
gen 31732
gen 31733
intro 31734
gen 31735
mp 30033 30148 31736
intro 31737
gen 31738
mp 4186 29943 31739
intro 31740
= 282 208
imp 31742 89
all 31743
= 319 282
imp 31745 89
all 31746
imp 31747 89
spec 425 142 5791
spec 29777 142 29782
mp 29775 31750 29784
mp 2030 5791 5791
intro 31752
intro 31753
mp 3386 5791 31754
intro 31755
dne 31756
mp 2030 31751 31757
mp 31748 31749 31758
+ 18 51
= 127 31760
+ 26778 606
= 184 31762
imp 31763 89
all 31764
imp 31765 89
imp 31766 939
all 31767
all 31768
+ 3587 282
s 31770
* 31771 5
s 31772
= 752 31773
imp 31774 89
all 31775
imp 31776 89
* 1 31773
+ 31778 127
= 17 31779
imp 31780 89
all 31781
imp 31782 89
imp 31783 89
imp 31777 31784
imp 31785 89
imp 31786 89
imp 31769 31787
imp 31788 89
imp 31789 89
imp 262 31790
imp 31791 89
imp 31792 89
all 31793
imp 31794 89
imp 31795 89
all 31796
imp 31797 89
imp 31798 28663
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 31803 89
all 31804
+ 30441 777
= 184 31806
imp 31807 89
all 31808
imp 31809 89
imp 31810 939
all 31811
all 31812
+ 26735 599
s 31814
* 31815 5
s 31816
= 752 31817
imp 31818 89
all 31819
imp 31820 89
* 1 31817
+ 31822 127
= 17 31823
imp 31824 89
all 31825
imp 31826 89
imp 31827 89
imp 31821 31828
imp 31829 89
imp 31830 89
imp 31813 31831
imp 31832 89
imp 31833 89
imp 262 31834
imp 31835 89
imp 31836 89
all 31837
imp 31838 89
imp 31839 89
all 31840
imp 31841 89
imp 31842 1294
imp 31843 89
imp 31844 89
all 31845
imp 31846 89
imp 31847 89
all 31848
imp 31849 89
+ 2898 1
spec 1303 31851 5791
spec 31850 282 31852
+ 2895 51
= 142 31854
= 3968 0
imp 31856 1026
= 64 29944
imp 31858 89
imp 30722 31859
imp 31860 89
imp 31861 89
all 31862
imp 31863 89
imp 31856 89
imp 31865 28642
imp 28637 31866
imp 31867 89
imp 31864 31868
imp 31869 89
imp 31870 89
imp 31857 31871
imp 31872 89
imp 31873 89
imp 30708 31874
imp 31875 89
imp 31876 89
all 31877
imp 31878 89
imp 28593 31879
imp 31880 30744
imp 31881 89
imp 31882 89
all 31883
= 29944 0
imp 31885 1026
= 64 3960
imp 31887 89
imp 1166 31888
imp 31889 89
imp 31890 89
all 31891
imp 31892 89
imp 31885 89
imp 31894 1183
imp 1177 31895
imp 31896 89
imp 31893 31897
imp 31898 89
imp 31899 89
imp 31886 31900
imp 31901 89
imp 31902 89
imp 1134 31903
imp 31904 89
imp 31905 89
all 31906
imp 31907 89
imp 1129 31908
imp 31909 1201
imp 31910 89
imp 31911 89
all 31912
imp 31913 89
* 599 650
spec 1207 31915 5791
spec 31914 599 31916
+ 3329 51
= 282 31918
= 13 4290
imp 30476 29391
imp 31921 89
imp 31922 89
all 31923
imp 31924 89
imp 31842 28842
imp 31926 89
imp 31927 89
all 31928
imp 31929 89
+ 30527 810
= 184 31931
imp 31932 89
all 31933
imp 31934 89
imp 31935 939
all 31936
all 31937
s 31762
* 31939 5
s 31940
= 752 31941
imp 31942 89
all 31943
imp 31944 89
* 1 31941
+ 31946 127
= 17 31947
imp 31948 89
all 31949
imp 31950 89
imp 31951 89
imp 31945 31952
imp 31953 89
imp 31954 89
imp 31938 31955
imp 31956 89
imp 31957 89
imp 262 31958
imp 31959 89
imp 31960 89
all 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
imp 28943 1415
imp 1571 28960
all 31968
all 31969
imp 31970 3369
imp 31971 89
imp 31972 89
imp 262 31973
imp 31974 89
imp 31975 89
all 31976
imp 31977 89
imp 31978 89
all 31979
imp 31980 89
imp 31981 1267
imp 31982 89
imp 31983 89
all 31984
imp 31985 89
imp 31986 28992
imp 31987 89
imp 31988 89
imp 3389 31989
imp 31990 89
imp 31991 89
imp 31967 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
imp 28939 31997
imp 29005 1135
imp 31999 89
imp 31998 32000
imp 32001 89
imp 32002 89
imp 31966 32003
imp 32004 89
imp 32005 89
all 32006
imp 32007 89
imp 30562 29052
imp 32009 89
imp 32010 89
all 32011
imp 32012 89
imp 32013 2592
imp 32008 32014
+ 31527 1423
= 184 32016
imp 32017 89
all 32018
imp 32019 89
imp 32020 939
all 32021
all 32022
s 31806
* 32024 5
s 32025
= 752 32026
imp 32027 89
all 32028
imp 32029 89
* 1 32026
+ 32031 127
= 17 32032
imp 32033 89
all 32034
imp 32035 89
imp 32036 89
imp 32030 32037
imp 32038 89
imp 32039 89
imp 32023 32040
imp 32041 89
imp 32042 89
imp 262 32043
imp 32044 89
imp 32045 89
all 32046
imp 32047 89
imp 32048 89
all 32049
imp 32050 89
imp 32051 29180
imp 32052 89
imp 32053 89
all 32054
imp 32055 89
imp 31562 29222
imp 32057 89
imp 32058 89
all 32059
imp 32060 89
imp 32061 119
imp 32056 32062
all 32063
* 4420 1425
+ 32065 777
= 184 32066
imp 32067 89
all 32068
imp 32069 89
imp 32070 939
all 32071
all 32072
+ 30527 599
s 32074
* 32075 5
s 32076
= 752 32077
imp 32078 89
all 32079
imp 32080 89
* 1 32077
+ 32082 127
= 17 32083
imp 32084 89
all 32085
imp 32086 89
imp 32087 89
imp 32081 32088
imp 32089 89
imp 32090 89
imp 32073 32091
imp 32092 89
imp 32093 89
imp 262 32094
imp 32095 89
imp 32096 89
all 32097
imp 32098 89
imp 32099 89
all 32100
imp 32101 89
imp 32102 29661
imp 32103 89
imp 32104 89
all 32105
imp 32106 89
= 184 32065
imp 32108 89
all 32109
imp 32110 89
imp 32111 939
all 32112
all 32113
s 30527
* 32115 5
s 32116
= 752 32117
imp 32118 89
all 32119
imp 32120 89
* 1 32117
+ 32122 127
= 17 32123
imp 32124 89
all 32125
imp 32126 89
imp 32127 89
imp 32121 32128
imp 32129 89
imp 32130 89
imp 32114 32131
imp 32132 89
imp 32133 89
imp 262 32134
imp 32135 89
imp 32136 89
all 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 32142 29738
imp 32143 89
imp 32144 89
all 32145
imp 32146 89
imp 32147 119
imp 32107 32148
all 32149
all 32150
imp 26567 32151
* 4425 810
+ 32153 777
= 184 32154
imp 32155 89
all 32156
imp 32157 89
imp 32158 939
all 32159
all 32160
* 1425 606
+ 32162 599
s 32163
* 32164 5
s 32165
= 752 32166
imp 32167 89
all 32168
imp 32169 89
* 1 32166
+ 32171 127
= 17 32172
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
imp 32170 32177
imp 32178 89
imp 32179 89
imp 32161 32180
imp 32181 89
imp 32182 89
imp 262 32183
imp 32184 89
imp 32185 89
all 32186
imp 32187 89
imp 32188 89
all 32189
imp 32190 89
= 59 1463
imp 32192 89
all 32193
imp 32194 89
= 1 1434
imp 1122 32196
imp 32195 32197
all 32198
imp 32199 89
imp 29634 32200
imp 32201 89
= 19287 51
imp 32203 89
all 32204
imp 32205 89
imp 32206 1135
* 5 4591
s 32208
+ 32209 1
= 32210 288
imp 32211 89
all 32212
imp 32213 89
+ 293 32208
= 142 32215
imp 32216 89
all 32217
imp 32218 89
imp 32219 89
imp 32214 32220
imp 32221 89
imp 281 32222
imp 1762 32223
all 32224
all 32225
imp 32226 2084
imp 32227 89
imp 32228 89
imp 262 32229
imp 32230 89
imp 32231 89
all 32232
imp 32233 89
imp 32234 89
all 32235
imp 32236 89
imp 32237 1267
imp 32238 89
imp 32239 89
all 32240
imp 32241 89
= 247 1463
imp 32243 89
all 32244
imp 32245 89
* 1463 1
= 32247 5
imp 32248 89
all 32249
imp 32250 89
imp 32251 89
imp 1273 32252
imp 32246 32253
imp 32254 89
imp 32242 32255
imp 32256 89
imp 32257 89
imp 3252 32258
imp 32259 89
imp 32260 89
imp 32207 32261
imp 32262 89
imp 32263 89
all 32264
imp 32265 89
imp 32202 32266
imp 32202 89
imp 32268 1028
imp 32269 89
imp 32267 32270
imp 32271 89
imp 32272 89
imp 32191 32273
imp 32274 89
imp 32275 89
all 32276
imp 32277 89
= 184 32153
imp 32279 89
all 32280
imp 32281 89
imp 32282 939
all 32283
all 32284
s 32162
* 32286 5
s 32287
= 752 32288
imp 32289 89
all 32290
imp 32291 89
* 1 32288
+ 32293 127
= 17 32294
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
imp 32292 32299
imp 32300 89
imp 32301 89
imp 32285 32302
imp 32303 89
imp 32304 89
imp 262 32305
imp 32306 89
imp 32307 89
all 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
imp 32206 1028
imp 1212 32223
all 32315
all 32316
imp 32317 1231
imp 32318 89
imp 32319 89
imp 262 32320
imp 32321 89
imp 32322 89
all 32323
imp 32324 89
imp 32325 89
all 32326
imp 32327 89
imp 32328 1267
imp 32329 89
imp 32330 89
all 32331
imp 32332 89
imp 32333 32255
imp 32334 89
imp 32335 89
imp 1251 32336
imp 32337 89
imp 32338 89
imp 32314 32339
imp 32340 89
imp 32341 89
all 32342
imp 32343 89
imp 32202 32344
imp 32268 1026
imp 32346 89
imp 32345 32347
imp 32348 89
imp 32349 89
imp 32313 32350
imp 32351 89
imp 32352 89
all 32353
imp 32354 89
imp 32355 119
imp 32278 32356
all 32357
all 32358
imp 26663 32359
all 32360
spec 3720 606 5791
spec 32361 599 32362
spec 32152 17 32363
= 649 5
imp 32365 89
all 32366
imp 32367 89
refl 606
law 32369
subst 28587 606 183 5791 32370
spec 107 183 5791
subst 32368 183 606 32371 32372
mp 4319 32364 32373
spec 32064 5 32374
spec 32015 142 32375
mp 31930 32376 5791
mp 31925 32377 5791
subst 1123 5 142 32378 17882
= 1625 4290
+ 127 51
imp 30320 1415
imp 28733 30323
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 32387 30730
imp 32388 89
imp 32389 89
imp 32382 32390
imp 32391 89
imp 32392 89
imp 28719 32393
imp 32394 89
imp 32395 89
all 32396
imp 32397 89
imp 31885 1028
imp 28862 31888
imp 32400 89
imp 32401 89
all 32402
imp 32403 89
imp 31894 28821
imp 28815 32405
imp 32406 89
imp 32404 32407
imp 32408 89
imp 32409 89
imp 32399 32410
imp 32411 89
imp 32412 89
imp 28848 32413
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
imp 30871 3951
imp 32418 32419
= 3960 0
imp 32421 1028
= 64 31327
imp 32423 89
imp 29030 32424
imp 32425 89
imp 32426 89
all 32427
imp 32428 89
imp 32421 89
imp 32430 28989
imp 28983 32431
imp 32432 89
imp 32429 32433
imp 32434 89
imp 32435 89
imp 32422 32436
imp 32437 89
imp 32438 89
imp 29016 32439
imp 32440 89
imp 32441 89
all 32442
imp 32443 89
imp 31002 3951
imp 32444 32445
all 32446
* 1532 127
= 32448 0
imp 32449 1028
= 64 26780
imp 32451 89
imp 29200 32452
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
imp 32449 89
imp 32458 29159
imp 29153 32459
imp 32460 89
imp 32457 32461
imp 32462 89
imp 32463 89
imp 32450 32464
imp 32465 89
imp 32466 89
imp 29186 32467
imp 32468 89
imp 32469 89
all 32470
imp 32471 89
imp 31671 1168
imp 32473 89
imp 32474 89
all 32475
imp 32476 89
imp 1178 29159
imp 29153 32478
imp 32479 89
imp 32477 32480
imp 32481 89
imp 32482 89
imp 1136 32483
imp 32484 89
imp 32485 89
imp 31657 32486
imp 32487 89
imp 32488 89
all 32489
imp 32490 89
imp 32491 3951
imp 32472 32492
all 32493
all 32494
imp 207 32495
imp 28637 32496
spec 3958 606 5791
spec 32497 876 32498
mp 28582 5791 5791
intro 32500
intro 32501
mp 28592 5791 32502
intro 32503
dne 32504
mp 28582 32499 32505
= 0 876
= 319 1409
imp 32508 89
all 32509
imp 32510 89
spec 15892 876 15893
spec 323 599 5791
mp 32511 32512 32513
= 1 1409
refl 876
law 32516
subst 32515 876 0 5791 32517
mp 32507 32514 32518
intro 32519
mp 30298 32506 32520
spec 32447 1 32521
spec 32420 127 32522
mp 31880 5791 5791
intro 32524
intro 32525
mp 31881 5791 32526
intro 32527
dne 32528
mp 28593 32529 5791
mp 31879 32523 32530
imp 28593 32398
imp 32532 28752
mp 32532 5791 5791
intro 32534
intro 32535
mp 32533 5791 32536
intro 32537
dne 32538
mp 28593 32539 5791
mp 32398 32531 32540
subst 4088 1 32381 32541 16663
+ 142 51
+ 282 32543
= 32544 1
+ 51 27276
= 1 4290
= 4290 1
+ 27276 51
+ 27350 51
= 32550 1
+ 51 142
+ 127 32552
+ 142 319
+ 51 143
= 32554 32555
spec 27183 51 27184
spec 32556 142 32557
+ 127 32543
+ 142 31148
= 32560 143
spec 27832 51 27833
refl 32559
law 32563
subst 32561 32543 32552 32562 32564
+ 27350 1
= 32566 27688
spec 27227 142 27228
spec 32567 51 32568
subst 32551 32559 32553 32565 32569
subst 32551 32553 32546 32558 32570
= 4290 3950
refl 31918
law 32573
subst 32572 3329 27276 27834 32574
subst 32548 32549 32546 32571 32575
subst 32547 31918 32546 32576 32574
+ 51 127
+ 142 32578
+ 282 32552
= 32580 1
+ 51 3329
+ 51 4283
= 32583 319
refl 32582
law 32585
subst 32584 3329 27276 27834 32586
+ 282 319
+ 51 1625
= 32588 32589
spec 27693 51 27694
spec 32590 127 32591
subst 32581 32582 32546 32587 32592
= 32544 1625
spec 27341 51 27342
+ 142 32381
refl 32596
law 32597
subst 32594 32381 32578 32595 32598
subst 32545 32579 32546 32593 32599
subst 32545 32546 31918 32577 32600
subst 32380 32381 1 32542 32601
subst 31920 142 5 32379 32602
+ 3596 127
s 32604
= 32605 0
imp 32606 1026
+ 4095 142
s 32608
= 64 32609
imp 32610 89
imp 30722 32611
imp 32612 89
imp 32613 89
all 32614
imp 32615 89
imp 32606 89
imp 32617 28642
imp 28637 32618
imp 32619 89
imp 32616 32620
imp 32621 89
imp 32622 89
imp 32607 32623
imp 32624 89
imp 32625 89
imp 30708 32626
imp 32627 89
imp 32628 89
all 32629
imp 32630 89
imp 28593 32631
imp 32632 30744
imp 32633 89
= 184 32024
imp 32635 89
all 32636
imp 32637 89
imp 32638 939
all 32639
all 32640
s 31815
* 32642 5
s 32643
= 752 32644
imp 32645 89
all 32646
imp 32647 89
* 1 32644
+ 32649 127
= 17 32650
imp 32651 89
all 32652
imp 32653 89
imp 32654 89
imp 32648 32655
imp 32656 89
imp 32657 89
imp 32641 32658
imp 32659 89
imp 32660 89
imp 262 32661
imp 32662 89
imp 32663 89
all 32664
imp 32665 89
imp 32666 89
all 32667
imp 32668 89
imp 32669 31392
imp 32670 89
imp 32671 89
all 32672
imp 32673 89
s 31931
= 184 32675
imp 32676 89
all 32677
imp 32678 89
imp 32679 939
all 32680
all 32681
s 31939
* 32683 5
s 32684
= 752 32685
imp 32686 89
all 32687
imp 32688 89
* 1 32685
+ 32690 127
= 17 32691
imp 32692 89
all 32693
imp 32694 89
imp 32695 89
imp 32689 32696
imp 32697 89
imp 32698 89
imp 32682 32699
imp 32700 89
imp 32701 89
imp 262 32702
imp 32703 89
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
all 32708
imp 32709 89
imp 32710 31475
imp 32711 89
imp 32712 89
all 32713
imp 32714 89
= 32609 0
imp 32716 1026
= 64 31771
imp 32718 89
imp 30849 32719
imp 32720 89
imp 32721 89
all 32722
imp 32723 89
imp 32716 89
imp 32725 28821
imp 28815 32726
imp 32727 89
imp 32724 32728
imp 32729 89
imp 32730 89
imp 32717 32731
imp 32732 89
imp 32733 89
imp 30833 32734
imp 32735 89
imp 32736 89
all 32737
imp 32738 89
imp 28771 32739
imp 32740 30874
imp 32741 89
= 599 25
imp 32742 32743
imp 32715 32744
imp 32008 32745
imp 29113 2795
imp 1536 29130
all 32748
all 32749
imp 32750 6570
imp 32751 89
imp 32752 89
imp 262 32753
imp 32754 89
imp 32755 89
all 32756
imp 32757 89
imp 32758 89
all 32759
imp 32760 89
imp 32761 1267
imp 32762 89
imp 32763 89
all 32764
imp 32765 89
imp 32766 29162
imp 32767 89
imp 32768 89
imp 18020 32769
imp 32770 89
imp 32771 89
imp 32747 32772
imp 32773 89
imp 32774 89
all 32775
imp 32776 89
imp 29109 32777
imp 29175 1415
imp 32779 89
imp 32778 32780
imp 32781 89
imp 32782 89
imp 32051 32783
imp 32784 89
imp 32785 89
all 32786
imp 32787 89
s 32016
= 184 32789
imp 32790 89
all 32791
imp 32792 89
imp 32793 939
all 32794
all 32795
s 32024
* 32797 5
s 32798
= 752 32799
imp 32800 89
all 32801
imp 32802 89
* 1 32799
+ 32804 127
= 17 32805
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
imp 32803 32810
imp 32811 89
imp 32812 89
imp 32796 32813
imp 32814 89
imp 32815 89
imp 262 32816
imp 32817 89
imp 32818 89
all 32819
imp 32820 89
imp 32821 89
all 32822
imp 32823 89
imp 32824 29180
imp 32825 89
imp 32826 89
all 32827
imp 32828 89
= 31771 0
imp 32830 1026
= 64 31815
imp 32832 89
imp 30980 32833
imp 32834 89
imp 32835 89
all 32836
imp 32837 89
imp 32830 89
imp 32839 28989
imp 28983 32840
imp 32841 89
imp 32838 32842
imp 32843 89
imp 32844 89
imp 32831 32845
imp 32846 89
imp 32847 89
imp 30964 32848
imp 32849 89
imp 32850 89
all 32851
imp 32852 89
imp 28939 32853
imp 32854 31005
imp 32855 89
imp 32856 30877
imp 32829 32857
imp 32788 32858
all 32859
+ 32065 1532
= 184 32861
imp 32862 89
all 32863
imp 32864 89
imp 32865 939
all 32866
all 32867
* 32675 5
s 32869
= 752 32870
imp 32871 89
all 32872
imp 32873 89
* 1 32870
+ 32875 127
= 17 32876
imp 32877 89
all 32878
imp 32879 89
imp 32880 89
imp 32874 32881
imp 32882 89
imp 32883 89
imp 32868 32884
imp 32885 89
imp 32886 89
imp 262 32887
imp 32888 89
imp 32889 89
all 32890
imp 32891 89
imp 32892 89
all 32893
imp 32894 89
imp 32895 31646
imp 32896 89
imp 32897 89
all 32898
imp 32899 89
s 32861
= 184 32901
imp 32902 89
all 32903
imp 32904 89
imp 32905 939
all 32906
all 32907
s 32675
* 32909 5
s 32910
= 752 32911
imp 32912 89
all 32913
imp 32914 89
* 1 32911
+ 32916 127
= 17 32917
imp 32918 89
all 32919
imp 32920 89
imp 32921 89
imp 32915 32922
imp 32923 89
imp 32924 89
imp 32908 32925
imp 32926 89
imp 32927 89
imp 262 32928
imp 32929 89
imp 32930 89
all 32931
imp 32932 89
imp 32933 89
all 32934
imp 32935 89
imp 32936 29661
imp 32937 89
imp 32938 89
all 32939
imp 32940 89
= 31815 0
imp 32942 1026
= 64 31939
imp 32944 89
imp 31671 32945
imp 32946 89
imp 32947 89
all 32948
imp 32949 89
imp 32942 89
imp 32951 29159
imp 29153 32952
imp 32953 89
imp 32950 32954
imp 32955 89
imp 32956 89
imp 32943 32957
imp 32958 89
imp 32959 89
imp 31657 32960
imp 32961 89
imp 32962 89
all 32963
imp 32964 89
imp 29109 32965
imp 32966 31693
imp 32967 89
imp 32968 3527
imp 32941 32969
imp 32900 32970
all 32971
all 32972
* 4425 4420
+ 32974 1471
= 184 32975
imp 32976 89
all 32977
imp 32978 89
imp 32979 939
all 32980
all 32981
* 32789 5
s 32983
= 752 32984
imp 32985 89
all 32986
imp 32987 89
* 1 32984
+ 32989 127
= 17 32990
imp 32991 89
all 32992
imp 32993 89
imp 32994 89
imp 32988 32995
imp 32996 89
imp 32997 89
imp 32982 32998
imp 32999 89
imp 33000 89
imp 262 33001
imp 33002 89
imp 33003 89
all 33004
imp 33005 89
imp 33006 89
all 33007
imp 33008 89
imp 33009 3429
imp 33010 89
imp 33011 89
all 33012
imp 33013 89
s 32975
= 184 33015
imp 33016 89
all 33017
imp 33018 89
imp 33019 939
all 33020
all 33021
s 32789
* 33023 5
s 33024
= 752 33025
imp 33026 89
all 33027
imp 33028 89
* 1 33025
+ 33030 127
= 17 33031
imp 33032 89
all 33033
imp 33034 89
imp 33035 89
imp 33029 33036
imp 33037 89
imp 33038 89
imp 33022 33039
imp 33040 89
imp 33041 89
imp 262 33042
imp 33043 89
imp 33044 89
all 33045
imp 33046 89
imp 33047 89
all 33048
imp 33049 89
imp 33050 3492
imp 33051 89
imp 33052 89
all 33053
imp 33054 89
= 31939 0
imp 33056 1026
= 64 32024
imp 33058 89
imp 2060 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
imp 33056 89
imp 33065 2068
imp 2030 33066
imp 33067 89
imp 33064 33068
imp 33069 89
imp 33070 89
imp 33057 33071
imp 33072 89
imp 33073 89
imp 3161 33074
imp 33075 89
imp 33076 89
all 33077
imp 33078 89
imp 3250 33079
imp 33080 3524
imp 33081 89
imp 33082 3527
imp 33055 33083
imp 33014 33084
all 33085
all 33086
all 33087
spec 3534 28366 5791
spec 33088 606 33089
spec 32973 5 33090
spec 32860 282 33091
spec 32746 1 33092
mp 31930 33093 5791
imp 967 31475
imp 33095 89
imp 33096 89
all 33097
imp 33098 89
s 28366
= 1 32605
+ 27244 127
s 33102
* 1 1409
= 33103 33104
* 386 606
+ 33106 127
s 33107
= 33108 1
* 17 599
+ 33110 599
+ 17 33111
+ 51 33112
* 183 876
* 386 1409
= 1 33115
= 33115 1
+ 51 17
* 33118 28019
+ 51 606
* 32578 33120
= 33121 1
+ 17 33110
+ 28019 33123
+ 127 5091
+ 33120 33125
= 33126 1
+ 599 33123
+ 51 33128
+ 606 33125
+ 51 33130
= 33131 319
= 33130 1
+ 599 33110
+ 17 33134
+ 606 5091
+ 127 33136
= 33137 128
spec 16730 33110 16731
refl 33135
law 33140
subst 33138 33134 33111 33139 33141
+ 606 128
+ 127 2797
= 33143 33144
spec 16684 17 16685
spec 33145 33110 33146
subst 33133 33135 33112 33142 33147
refl 33129
law 33149
subst 33132 33128 33112 33148 33150
+ 33120 1
+ 51 2797
= 33152 33153
+ 51 5
+ 33155 1
= 33156 31114
all 33157
spec 23 51 5791
spec 33158 599 33159
spec 33154 33123 33160
subst 33127 33129 33113 33151 33161
* 51 28019
* 17 28019
+ 33163 33164
* 51 33120
* 127 33120
+ 33166 33167
= 33168 1
+ 28019 33164
+ 33120 33167
= 33171 33152
= 33167 1
* 17 51
+ 33174 33110
* 127 51
+ 33176 5091
+ 1 5091
= 33177 33178
spec 53 17 5791
refl 33175
law 33181
subst 33179 33174 17 33180 33182
* 127 319
+ 33176 341
= 33184 33185
* 142 8
+ 2483 1092
= 33187 33188
all 33189
spec 74 17 5791
spec 33190 51 33191
spec 33186 599 33192
subst 33173 33175 33123 33183 33193
refl 33170
law 33195
subst 33172 33164 33123 33194 33196
+ 1 33167
= 33168 33198
= 33166 1
* 51 51
* 51 599
+ 33201 33202
+ 33201 4795
= 33204 1
+ 51 33202
+ 51 4795
= 33207 319
spec 56 599 5791
refl 33206
law 33210
subst 33208 33202 599 33209 33211
+ 1 4795
= 33204 33213
spec 56 51 5791
refl 33203
law 33216
subst 33214 33201 51 33215 33217
subst 33205 33206 28019 33212 33218
* 51 319
+ 33201 55
= 33220 33221
* 51 8
+ 248 55
= 33223 33224
all 33225
spec 74 51 5791
spec 33226 51 33227
spec 33222 599 33228
subst 33200 33203 28019 33219 33229
refl 33165
law 33231
subst 33199 33163 28019 33230 33232
subst 33169 33170 33124 33197 33233
* 32578 1
+ 55 341
= 33235 33236
* 33155 1
+ 55 59
= 33238 33239
all 33240
spec 80 51 5791
spec 33241 17 33242
spec 33237 28019 33243
subst 33122 33165 33124 33234 33244
subst 33122 33124 33113 33162 33245
* 33118 876
* 32578 1409
= 33248 33235
= 1409 1
= 1 28032
= 28032 1
+ 606 0
s 33253
= 33254 208
add0 599
law 33256
refl 31155
law 33258
subst 33255 31154 599 33257 33259
addS 599 0
law 33261
subst 33252 31155 876 33260 33262
refl 28030
law 33264
subst 33251 28030 876 33263 33265
subst 33250 28030 28019 28035 33266
refl 33247
law 33268
subst 33249 876 28019 33267 33269
= 33115 33104
= 386 1
+ 17 51
= 128 3878
spec 15 17 5791
spec 33274 51 33275
= 1 32381
= 32381 1
+ 17 0
s 33279
+ 127 0
s 33281
= 33282 208
add0 17
law 33284
refl 33280
law 33286
subst 33283 33279 17 33285 33287
addS 17 0
law 33289
subst 33278 33280 183 33288 33290
refl 33273
law 33292
subst 33277 33273 183 33291 33293
subst 33272 33273 33118 33276 33294
refl 33114
law 33296
subst 33271 183 33118 33295 33297
subst 33117 33247 33119 33270 33298
subst 33117 33119 33113 33246 33299
subst 33116 33114 33113 33300 33297
+ 33112 51
+ 5091 606
+ 127 33303
+ 33304 51
= 33305 1
+ 51 33111
+ 17 33307
+ 127 319
+ 51 128
= 33309 33310
+ 142 8
+ 5 143
= 33312 33313
all 33314
spec 34 17 5791
spec 33315 51 33316
spec 33311 33111 33317
+ 33111 51
+ 17 33319
+ 33303 51
+ 127 33321
= 33322 128
= 33321 1
+ 33110 28019
+ 5091 319
+ 5091 1
+ 51 33327
= 33326 33328
+ 25048 8
+ 25048 1
+ 5 33331
= 33330 33332
all 33333
spec 34 33110 5791
spec 33334 51 33335
spec 33329 599 33336
+ 33110 28030
+ 5091 28032
= 33339 33327
refl 33338
law 33341
subst 33340 28030 28019 28035 33342
+ 33303 1
+ 5091 2797
= 33344 33345
+ 25048 5
+ 33347 1
= 33348 33330
all 33349
spec 23 33110 5791
spec 33350 599 33351
spec 33346 51 33352
subst 33324 33338 33325 33343 33353
subst 33324 33325 33307 33337 33354
refl 33320
law 33356
subst 33323 33319 33307 33355 33357
+ 33304 1
+ 127 33344
= 33359 33360
+ 28144 1
= 33362 33312
all 33363
spec 23 17 5791
spec 33364 33111 33365
spec 33361 51 33366
subst 33306 33320 33308 33358 33367
subst 33306 33308 33113 33318 33368
s 33112
= 1 33305
+ 33112 0
s 33372
+ 33304 0
s 33374
= 33375 208
add0 33112
law 33377
refl 33373
law 33379
subst 33376 33372 33112 33378 33380
addS 33112 0
law 33382
subst 33306 33373 33370 33381 33383
refl 33302
law 33385
subst 33371 33302 33370 33384 33386
= 33108 208
+ 600 17
= 33107 1
+ 33111 17
+ 33303 127
= 33392 1
+ 33110 30581
+ 5091 128
+ 127 33327
= 33395 33396
spec 33334 17 33335
spec 33397 599 33398
+ 599 17
+ 33110 33400
+ 5091 26708
= 33402 33327
spec 16730 17 16731
refl 33401
law 33405
subst 33403 33400 30581 33404 33406
spec 33346 17 33352
subst 33393 33401 33394 33407 33408
subst 33393 33394 33112 33399 33409
= 33107 3878
= 33106 1
* 33118 599
* 32578 606
= 33414 1
+ 33202 33110
+ 4795 5091
= 33417 33178
refl 33416
law 33419
subst 33418 33202 599 33209 33420
spec 33237 599 33243
subst 33415 33416 33134 33421 33422
subst 33415 33134 33111 33139 33423
= 33106 27244
refl 600
law 33426
subst 33425 183 33118 33295 33427
subst 33412 33413 33111 33424 33428
refl 33389
law 33430
subst 33411 600 33111 33429 33431
subst 33390 33391 33112 33410 33432
s 33389
refl 33434
law 33435
subst 33388 33389 33112 33433 33436
subst 33109 33370 33302 33387 33437
subst 33109 33302 33113 33369 33438
subst 33109 33113 33114 33301 33439
subst 33105 183 606 32371 33440
refl 33100
law 33442
subst 33101 33100 29952 33441 33443
subst 33099 29952 33100 33444 5791
mp 32674 33094 33445
subst 28883 29952 33100 33444 5791
mp 32634 33446 33447
subst 19890 8 31918 32603 33448
mp 31919 5791 33449
intro 33450
gen 33451
mp 31884 31917 33452
intro 33453
dne 33454
mp 31855 5791 33455
intro 33456
gen 33457
mp 31805 31853 33458
intro 33459
dne 33460
mp 31761 5791 33461
intro 33462
gen 33463
mp 31744 31759 33464
intro 33465
dne 33466
intro 33467
intro 33468
intro 33469
gen 33470
gen 33471
gen 33472
intro 33473
gen 33474
gen 33475
mp 4083 31741 33476
intro 33477
imp 3894 1152
all 33479
all 33480
= 5058 3899
imp 33482 89
all 33483
imp 33484 89
+ 3904 599
= 17 33486
imp 33487 89
all 33488
imp 33489 89
imp 33490 89
imp 33485 33491
imp 33492 89
imp 33493 89
imp 33481 33494
imp 33495 89
imp 33496 89
imp 262 33497
imp 33498 89
imp 33499 89
all 33500
imp 33501 89
imp 33502 89
all 33503
imp 33504 89
imp 3894 1049
all 33506
all 33507
= 1410 3899
imp 33509 89
all 33510
imp 33511 89
+ 3904 606
= 17 33513
imp 33514 89
all 33515
imp 33516 89
imp 33517 89
imp 33512 33518
imp 33519 89
imp 33520 89
imp 33508 33521
imp 33522 89
imp 33523 89
imp 262 33524
imp 33525 89
imp 33526 89
all 33527
imp 33528 89
imp 33529 89
all 33530
imp 33531 89
imp 2250 2977
imp 33533 89
imp 33534 89
all 33535
imp 33536 89
imp 2946 2307
imp 2261 33538
imp 33539 89
imp 33537 33540
imp 33541 89
imp 33542 89
imp 2975 33543
imp 33544 89
imp 33545 89
imp 2219 33546
imp 33547 89
imp 33548 89
all 33549
imp 33550 89
= 17 3950
imp 2330 33552
imp 33551 33553
imp 33532 33554
imp 3894 2046
all 33556
all 33557
= 5124 3899
imp 33559 89
all 33560
imp 33561 89
+ 3904 777
= 17 33563
imp 33564 89
all 33565
imp 33566 89
imp 33567 89
imp 33562 33568
imp 33569 89
imp 33570 89
imp 33558 33571
imp 33572 89
imp 33573 89
imp 262 33574
imp 33575 89
imp 33576 89
all 33577
imp 33578 89
imp 33579 89
all 33580
imp 33581 89
= 2938 0
imp 33583 1028
= 64 4103
imp 33585 89
imp 2873 33586
imp 33587 89
imp 33588 89
all 33589
imp 33590 89
imp 33583 89
imp 33592 2883
imp 2783 33593
imp 33594 89
imp 33591 33595
imp 33596 89
imp 33597 89
imp 33584 33598
imp 33599 89
imp 33600 89
imp 2858 33601
imp 33602 89
imp 33603 89
all 33604
imp 33605 89
imp 3877 3951
imp 33606 33607
imp 33582 33608
all 33609
imp 3894 2236
all 33611
all 33612
= 1433 3899
imp 33614 89
all 33615
imp 33616 89
+ 3904 282
= 17 33618
imp 33619 89
all 33620
imp 33621 89
imp 33622 89
imp 33617 33623
imp 33624 89
imp 33625 89
imp 33613 33626
imp 33627 89
imp 33628 89
imp 262 33629
imp 33630 89
imp 33631 89
all 33632
imp 33633 89
imp 33634 89
all 33635
imp 33636 89
= 5098 0
imp 33638 1028
= 64 25054
imp 33640 89
imp 30232 33641
imp 33642 89
imp 33643 89
all 33644
imp 33645 89
imp 33638 89
imp 33647 30242
imp 28582 33648
imp 33649 89
imp 33646 33650
imp 33651 89
imp 33652 89
imp 33639 33653
imp 33654 89
imp 33655 89
imp 30202 33656
imp 33657 89
imp 33658 89
all 33659
imp 33660 89
imp 30290 15584
imp 33662 89
imp 33663 89
all 33664
imp 33665 89
imp 15590 30242
imp 28582 33667
imp 33668 89
imp 33666 33669
imp 33670 89
imp 33671 89
imp 15568 33672
imp 33673 89
imp 33674 89
imp 30274 33675
imp 33676 89
imp 33677 89
all 33678
imp 33679 89
imp 33680 3951
imp 33661 33681
imp 33637 33682
all 33683
all 33684
imp 2862 3824
imp 33686 89
imp 33687 89
imp 262 33688
imp 33689 89
imp 33690 89
all 33691
imp 33692 89
imp 33693 89
all 33694
imp 33695 89
= 5091 0
imp 33697 1028
= 64 25048
imp 33699 89
imp 28628 33700
imp 33701 89
imp 33702 89
all 33703
imp 33704 89
imp 33697 89
imp 33706 28642
imp 28637 33707
imp 33708 89
imp 33705 33709
imp 33710 89
imp 33711 89
imp 33698 33712
imp 33713 89
imp 33714 89
imp 28598 33715
imp 33716 89
imp 33717 89
all 33718
imp 33719 89
imp 30722 16543
imp 33721 89
imp 33722 89
all 33723
imp 33724 89
imp 16549 28642
imp 28637 33726
imp 33727 89
imp 33725 33728
imp 33729 89
imp 33730 89
imp 16541 33731
imp 33732 89
imp 33733 89
imp 30708 33734
imp 33735 89
imp 33736 89
all 33737
imp 33738 89
imp 33739 3879
imp 33720 33740
imp 33696 33741
all 33742
all 33743
all 33744
imp 1178 33745
imp 2030 33746
imp 30221 3824
imp 33748 89
imp 33749 89
imp 262 33750
imp 33751 89
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
all 33756
imp 33757 89
imp 28862 3840
imp 33759 89
imp 33760 89
all 33761
imp 33762 89
imp 3846 28821
imp 28815 33764
imp 33765 89
imp 33763 33766
imp 33767 89
imp 33768 89
imp 3837 33769
imp 33770 89
imp 33771 89
imp 28848 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 30849 2999
imp 33778 89
imp 33779 89
all 33780
imp 33781 89
imp 2796 28821
imp 28815 33783
imp 33784 89
imp 33782 33785
imp 33786 89
imp 33787 89
imp 3861 33788
imp 33789 89
imp 33790 89
imp 30833 33791
imp 33792 89
imp 33793 89
all 33794
imp 33795 89
imp 33796 3879
imp 33777 33797
imp 33758 33798
all 33799
all 33800
all 33801
imp 1273 33802
imp 2261 33803
all 33804
spec 3889 127 5791
spec 33805 17 33806
spec 33747 51 33807
mp 1090 33808 5791
mp 1091 33809 5791
spec 33685 127 33810
spec 33610 5 33811
spec 33555 1 33812
spec 3924 127 5791
mp 33505 33813 33814
mp 3949 33815 5791
mp 3177 33816 5791
intro 33817
intro 33818
gen 33819
gen 33820
intro 33821
intro 33822
gen 33823
gen 33824
mp 3959 33478 33825
intro 33826
imp 3894 1866
all 33828
all 33829
imp 33830 3913
imp 33831 89
imp 33832 89
imp 262 33833
imp 33834 89
imp 33835 89
all 33836
imp 33837 89
imp 33838 89
all 33839
imp 33840 89
spec 56 1 5791
* 127 142
s 33843
+ 33844 1
= 33845 3899
imp 33846 89
all 33847
imp 33848 89
+ 3904 33843
= 17 33850
imp 33851 89
all 33852
imp 33853 89
imp 33854 89
imp 33849 33855
imp 33856 89
imp 33857 89
imp 33830 33858
imp 33859 89
imp 33860 89
imp 262 33861
imp 33862 89
imp 33863 89
all 33864
imp 33865 89
imp 33866 89
all 33867
imp 33868 89
imp 1880 33869
spec 917 1 5791
spec 916 0 33871
spec 33870 51 33872
spec 317 1 5791
mp 317 33873 33874
subst 33841 55 1 33842 33875
gen 33876
mp 3925 33827 33877
intro 33878
+ 5 142
= 17 33880
imp 30201 1135
= 3838 0
imp 33883 1135
imp 1762 30218
all 33885
all 33886
imp 33887 2084
imp 33888 89
imp 33889 89
imp 262 33890
imp 33891 89
imp 33892 89
all 33893
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
= 64 25100
imp 33899 89
imp 33898 33900
imp 33901 89
imp 33902 89
all 33903
imp 33904 89
imp 33883 89
imp 33906 30242
imp 28582 33907
imp 33908 89
imp 33905 33909
imp 33910 89
imp 33911 89
imp 33884 33912
imp 33913 89
imp 33914 89
imp 33882 33915
imp 33916 89
imp 33917 89
all 33918
imp 33919 89
= 25100 0
imp 33921 1026
= 64 25140
imp 33923 89
imp 30722 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 33921 89
imp 33930 28642
imp 28637 33931
imp 33932 89
imp 33929 33933
imp 33934 89
imp 33935 89
imp 33922 33936
imp 33937 89
imp 33938 89
imp 30708 33939
imp 33940 89
imp 33941 89
all 33942
imp 33943 89
+ 17 282
= 1 33945
imp 33944 33946
= 33880 0
imp 2801 33948
imp 3836 33948
+ 606 1423
= 184 33951
imp 33952 89
all 33953
imp 33954 89
imp 33955 2819
all 33956
all 33957
+ 282 777
s 33959
* 33960 5
s 33961
= 752 33962
imp 33963 89
all 33964
imp 33965 89
* 1 33962
+ 33967 127
= 17 33968
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
imp 33966 33973
imp 33974 89
imp 33975 89
imp 33958 33976
imp 33977 89
imp 33978 89
imp 262 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
all 33985
imp 33986 89
imp 33987 3840
imp 33988 89
imp 33989 89
all 33990
imp 33991 89
imp 33992 3849
imp 33993 89
imp 33994 89
imp 33950 33995
imp 33996 89
imp 33997 89
imp 33949 33998
imp 33999 89
= 33945 0
imp 30201 34001
imp 33883 34001
+ 777 1532
= 184 34004
imp 34005 89
all 34006
imp 34007 89
imp 34008 30218
all 34009
all 34010
+ 599 810
s 34012
* 34013 5
s 34014
= 752 34015
imp 34016 89
all 34017
imp 34018 89
* 1 34015
+ 34020 127
= 17 34021
imp 34022 89
all 34023
imp 34024 89
imp 34025 89
imp 34019 34026
imp 34027 89
imp 34028 89
imp 34011 34029
imp 34030 89
imp 34031 89
imp 262 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
imp 34037 89
all 34038
imp 34039 89
imp 34040 33900
imp 34041 89
imp 34042 89
all 34043
imp 34044 89
imp 34045 33909
imp 34046 89
imp 34047 89
imp 34003 34048
imp 34049 89
imp 34050 89
imp 34002 34051
imp 34052 89
= 25140 0
imp 34054 1026
= 64 25178
imp 34056 89
imp 30849 34057
imp 34058 89
imp 34059 89
all 34060
imp 34061 89
imp 34054 89
imp 34063 28821
imp 28815 34064
imp 34065 89
imp 34062 34066
imp 34067 89
imp 34068 89
imp 34055 34069
imp 34070 89
imp 34071 89
imp 30833 34072
imp 34073 89
imp 34074 89
all 34075
imp 34076 89
+ 127 599
= 1 34078
imp 34077 34079
all 34080
imp 34053 34081
= 25178 0
imp 34083 1026
* 777 1423
= 64 34085
imp 34086 89
imp 30980 34087
imp 34088 89
imp 34089 89
all 34090
imp 34091 89
imp 34083 89
imp 34093 28989
imp 28983 34094
imp 34095 89
imp 34092 34096
imp 34097 89
imp 34098 89
imp 34084 34099
imp 34100 89
imp 34101 89
imp 30964 34102
imp 34103 89
imp 34104 89
all 34105
imp 34106 89
imp 34107 1123
all 34108
imp 33941 34109
all 34110
imp 30849 1081
imp 34112 89
imp 34113 89
all 34114
imp 34115 89
imp 1091 28821
imp 28815 34117
imp 34118 89
imp 34116 34119
imp 34120 89
imp 34121 89
imp 1029 34122
imp 34123 89
imp 34124 89
imp 30833 34125
imp 34126 89
imp 31671 2297
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
imp 2262 29159
imp 29153 34133
imp 34134 89
imp 34132 34135
imp 34136 89
imp 34137 89
imp 2281 34138
imp 34139 89
imp 34140 89
imp 31657 34141
imp 34142 89
imp 34143 89
all 34144
imp 34145 89
imp 34146 1123
all 34147
imp 34127 34148
all 34149
all 34150
spec 2336 599 5791
spec 34151 884 34152
spec 34111 33880 34153
spec 34082 1 34154
= 5058 1767
imp 34156 89
all 34157
imp 34158 89
+ 1772 599
= 17 34160
imp 34161 89
all 34162
imp 34163 89
imp 34164 89
imp 34159 34165
imp 34166 89
imp 34167 89
imp 2239 34168
imp 34169 89
imp 34170 89
imp 262 34171
imp 34172 89
imp 34173 89
all 34174
imp 34175 89
imp 34176 89
all 34177
imp 34178 89
imp 5005 1028
= 2136 606
imp 34181 89
imp 30232 34182
imp 34183 89
imp 34184 89
all 34185
imp 34186 89
= 27373 17
imp 34188 89
all 34189
imp 34190 89
imp 34191 89
imp 15590 34192
imp 28582 34193
imp 34194 89
imp 34187 34195
imp 34196 89
imp 34197 89
imp 34180 34198
imp 34199 89
imp 34200 89
imp 30202 34201
imp 34202 89
* 1 599
= 34204 0
imp 34205 34001
= 2136 845
imp 34207 89
imp 34040 34208
imp 34209 89
imp 34210 89
all 34211
imp 34212 89
imp 34205 89
imp 34214 34192
imp 28582 34215
imp 34216 89
imp 34213 34217
imp 34218 89
imp 34219 89
imp 34206 34220
imp 34221 89
imp 34222 89
imp 34002 34223
imp 34224 89
imp 4011 34225
imp 34203 34226
imp 15590 34227
imp 28582 34228
imp 4980 1135
= 1895 777
imp 34231 89
imp 30373 34232
imp 34233 89
imp 34234 89
all 34235
imp 34236 89
= 27860 127
imp 34238 89
all 34239
imp 34240 89
imp 34241 89
imp 16549 34242
imp 28637 34243
imp 34244 89
imp 34237 34245
imp 34246 89
imp 34247 89
imp 34230 34248
imp 34249 89
imp 34250 89
imp 30359 34251
imp 34252 89
imp 770 30218
all 34254
all 34255
imp 34256 864
imp 34257 89
imp 34258 89
imp 262 34259
imp 34260 89
imp 34261 89
all 34262
imp 34263 89
imp 34264 89
all 34265
imp 34266 89
imp 28597 3741
= 27244 0
imp 34269 3741
imp 3750 28614
all 34271
all 34272
imp 34273 3771
imp 34274 89
imp 34275 89
imp 262 34276
imp 34277 89
imp 34278 89
all 34279
imp 34280 89
imp 34281 89
all 34282
imp 34283 89
= 1895 1137
imp 34285 89
imp 34284 34286
imp 34287 89
imp 34288 89
all 34289
imp 34290 89
imp 34269 89
imp 34292 34242
imp 28637 34293
imp 34294 89
imp 34291 34295
imp 34296 89
imp 34297 89
imp 34270 34298
imp 34299 89
imp 34300 89
imp 34268 34301
imp 34302 89
imp 34267 34303
imp 34253 34304
imp 16549 34305
imp 28637 34306
all 34307
imp 5503 89
imp 5503 1415
= 1895 810
imp 34311 89
imp 30640 34312
imp 34313 89
imp 34314 89
all 34315
imp 34316 89
= 28816 127
imp 34318 89
all 34319
imp 34320 89
imp 34321 89
imp 34309 34322
imp 28815 34323
imp 34324 89
imp 34317 34325
imp 34326 89
imp 34327 89
imp 34310 34328
imp 34329 89
imp 34330 89
imp 30626 34331
imp 34332 89
imp 770 28614
all 34334
all 34335
imp 34336 864
imp 34337 89
imp 34338 89
imp 262 34339
imp 34340 89
imp 34341 89
all 34342
imp 34343 89
imp 34344 89
all 34345
imp 34346 89
= 28144 0
imp 28775 34348
= 27748 0
imp 34350 34348
+ 1423 606
= 184 34352
imp 34353 89
all 34354
imp 34355 89
imp 34356 28792
all 34357
all 34358
+ 777 282
s 34360
* 34361 5
s 34362
= 752 34363
imp 34364 89
all 34365
imp 34366 89
* 1 34363
+ 34368 127
= 17 34369
imp 34370 89
all 34371
imp 34372 89
imp 34373 89
imp 34367 34374
imp 34375 89
imp 34376 89
imp 34359 34377
imp 34378 89
imp 34379 89
imp 262 34380
imp 34381 89
imp 34382 89
all 34383
imp 34384 89
imp 34385 89
all 34386
imp 34387 89
= 1895 1034
imp 34389 89
imp 34388 34390
imp 34391 89
imp 34392 89
all 34393
imp 34394 89
imp 34350 89
imp 34396 34322
imp 28815 34397
imp 34398 89
imp 34395 34399
imp 34400 89
imp 34401 89
imp 34351 34402
imp 34403 89
imp 34404 89
imp 34349 34405
imp 34406 89
imp 34347 34407
imp 34333 34408
imp 34309 34409
imp 28815 34410
all 34411
all 34412
imp 4783 89
imp 4783 1135
= 1895 1423
imp 34416 89
imp 28974 34417
imp 34418 89
imp 34419 89
all 34420
imp 34421 89
= 28984 127
imp 34423 89
all 34424
imp 34425 89
imp 34426 89
imp 34414 34427
imp 28983 34428
imp 34429 89
imp 34422 34430
imp 34431 89
imp 34432 89
imp 34415 34433
imp 34434 89
imp 34435 89
imp 28944 34436
imp 34437 89
imp 770 28792
all 34439
all 34440
imp 34441 864
imp 34442 89
imp 34443 89
imp 262 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
imp 28943 3741
* 1 810
= 34454 0
imp 34455 3741
imp 3750 28960
all 34457
all 34458
imp 34459 3771
imp 34460 89
imp 34461 89
imp 262 34462
imp 34463 89
imp 34464 89
all 34465
imp 34466 89
imp 34467 89
all 34468
imp 34469 89
= 1895 2031
imp 34471 89
imp 34470 34472
imp 34473 89
imp 34474 89
all 34475
imp 34476 89
imp 34455 89
imp 34478 34427
imp 28983 34479
imp 34480 89
imp 34477 34481
imp 34482 89
imp 34483 89
imp 34456 34484
imp 34485 89
imp 34486 89
imp 34453 34487
imp 34488 89
imp 34452 34489
imp 34438 34490
imp 34414 34491
imp 28983 34492
all 34493
all 34494
all 34495
imp 29144 2252
imp 34497 89
imp 34498 89
all 34499
imp 34500 89
= 29154 127
imp 34502 89
all 34503
imp 34504 89
imp 34505 89
imp 2262 34506
imp 29153 34507
imp 34508 89
imp 34501 34509
imp 34510 89
imp 34511 89
imp 2220 34512
imp 34513 89
imp 34514 89
imp 29114 34515
imp 34516 89
imp 770 28960
all 34518
all 34519
imp 34520 864
imp 34521 89
imp 34522 89
imp 262 34523
imp 34524 89
imp 34525 89
all 34526
imp 34527 89
imp 34528 89
all 34529
imp 34530 89
imp 29113 3741
imp 3750 29130
all 34533
all 34534
imp 34535 3771
imp 34536 89
imp 34537 89
imp 262 34538
imp 34539 89
imp 34540 89
all 34541
imp 34542 89
imp 34543 89
all 34544
imp 34545 89
imp 34546 3784
imp 34547 89
imp 34548 89
all 34549
imp 34550 89
imp 3790 34506
imp 29153 34552
imp 34553 89
imp 34551 34554
imp 34555 89
imp 34556 89
imp 3745 34557
imp 34558 89
imp 34559 89
imp 34532 34560
imp 34561 89
imp 34531 34562
imp 34517 34563
imp 2262 34564
imp 29153 34565
all 34566
all 34567
all 34568
all 34569
spec 3810 599 5791
spec 34570 282 34571
spec 34496 5 34572
spec 34413 1 34573
spec 34308 142 34574
spec 34229 127 34575
mp 2783 34576 5791
mp 2796 34577 5791
mp 3874 34578 5791
mp 34179 34579 5791
mp 34000 34155 34580
spec 33947 17 34581
mp 33920 34582 5791
mp 33881 5791 34583
intro 34584
gen 34585
mp 3876 5791 34586
intro 34587
dne 34588
intro 34589
intro 34590
intro 34591
gen 34592
gen 34593
gen 34594
intro 34595
intro 34596
gen 34597
gen 34598
gen 34599
mp 3890 33879 34600
intro 34601
= 148 0
imp 2801 34603
= 283 0
imp 34605 34603
+ 1423 777
= 184 34607
imp 34608 89
all 34609
imp 34610 89
imp 34611 2819
all 34612
all 34613
s 1938
* 34615 5
s 34616
= 752 34617
imp 34618 89
all 34619
imp 34620 89
* 1 34617
+ 34622 127
= 17 34623
imp 34624 89
all 34625
imp 34626 89
imp 34627 89
imp 34621 34628
imp 34629 89
imp 34630 89
imp 34614 34631
imp 34632 89
imp 34633 89
imp 262 34634
imp 34635 89
imp 34636 89
all 34637
imp 34638 89
imp 34639 89
all 34640
imp 34641 89
= 3743 33110
imp 34643 89
imp 34642 34644
imp 34645 89
imp 34646 89
all 34647
imp 34648 89
imp 34605 89
= 2841 142
imp 34651 89
all 34652
imp 34653 89
imp 34654 89
imp 34650 34655
imp 2783 34656
imp 34657 89
imp 34649 34658
imp 34659 89
imp 34660 89
imp 34606 34661
imp 34662 89
imp 34663 89
imp 34604 34664
imp 34665 89
= 247 51
imp 34667 89
all 34668
imp 34669 89
spec 196 51 5791
= 4337 5
imp 34672 89
all 34673
imp 34674 89
imp 34675 4087
imp 28582 34676
imp 123 4087
imp 1120 34678
all 34679
spec 140 246 5791
spec 34680 599 34681
spec 34677 51 34682
mp 2783 34683 5791
mp 2801 34684 5791
mp 34670 34671 34685
intro 34686
dne 34687
intro 34688
mp 34604 5791 34689
= 0 283
= 319 33110
imp 34692 89
all 34693
imp 34694 89
spec 15892 283 15893
= 319 163
imp 34697 89
all 34698
imp 34699 89
imp 332 34700
imp 580 34701
spec 339 5 5791
spec 34702 282 34703
imp 2284 1392
imp 34705 89
imp 34706 89
imp 262 34707
imp 34708 89
imp 34709 89
all 34710
imp 34711 89
imp 34712 89
all 34713
imp 34714 89
imp 2873 332
imp 34267 332
all 34717
spec 3725 599 5791
mp 2783 29785 5791
mp 26972 34719 34720
spec 34718 17 34721
spec 34716 5 34722
mp 34715 34723 5791
mp 328 34704 34724
= 0 282
imp 34726 89
= 2 599
imp 34728 89
all 34729
imp 34730 89
spec 28280 282 28281
spec 112 282 5791
mp 34731 34732 34733
subst 206 0 282 5791 28286
mp 2795 5791 34735
intro 34736
mp 34727 34734 34737
mp 28509 34725 34738
mp 34695 34696 34739
= 1 33110
refl 283
law 34742
subst 34741 283 0 5791 34743
mp 34691 34740 34744
intro 34745
mp 34605 34746 5791
intro 34747
dne 34748
intro 34749
mp 34606 5791 34750
= 33845 3757
imp 34752 89
all 34753
imp 34754 89
+ 3762 33843
= 17 34756
imp 34757 89
all 34758
imp 34759 89
imp 34760 89
imp 34755 34761
imp 34762 89
imp 34763 89
imp 3753 34764
imp 34765 89
imp 34766 89
imp 262 34767
imp 34768 89
imp 34769 89
all 34770
imp 34771 89
imp 34772 89
all 34773
imp 34774 89
* 64 127
= 34776 283
imp 34777 89
imp 34775 34778
imp 34779 89
spec 34647 64 5791
s 2577
+ 34782 1
= 34783 34617
imp 34784 89
all 34785
imp 34786 89
+ 34622 2577
= 17 34788
imp 34789 89
all 34790
imp 34791 89
imp 34792 89
imp 34787 34793
imp 34794 89
imp 34795 89
imp 34614 34796
imp 34797 89
imp 34798 89
imp 262 34799
imp 34800 89
imp 34801 89
all 34802
imp 34803 89
imp 34804 89
all 34805
imp 34806 89
imp 2873 34807
+ 1532 599
= 184 34809
imp 34810 89
all 34811
imp 34812 89
imp 34813 30218
all 34814
all 34815
+ 810 142
s 34817
* 34818 5
s 34819
= 1948 34820
imp 34821 89
all 34822
imp 34823 89
* 1 34820
+ 34825 1946
= 17 34826
imp 34827 89
all 34828
imp 34829 89
imp 34830 89
imp 34824 34831
imp 34832 89
imp 34833 89
imp 34816 34834
imp 34835 89
imp 34836 89
imp 262 34837
imp 34838 89
imp 34839 89
all 34840
imp 34841 89
imp 34842 89
all 34843
imp 34844 89
imp 34267 34845
all 34846
+ 1471 599
= 184 34848
imp 34849 89
all 34850
imp 34851 89
imp 34852 28614
all 34853
all 34854
+ 1423 142
s 34856
* 34857 5
s 34858
= 1948 34859
imp 34860 89
all 34861
imp 34862 89
* 1 34859
+ 34864 1946
= 17 34865
imp 34866 89
all 34867
imp 34868 89
imp 34869 89
imp 34863 34870
imp 34871 89
imp 34872 89
imp 34855 34873
imp 34874 89
imp 34875 89
imp 262 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 34881 89
all 34882
imp 34883 89
imp 34347 34884
all 34885
all 34886
imp 4011 34887
imp 1942 28792
all 34889
all 34890
imp 34891 1966
imp 34892 89
imp 34893 89
imp 262 34894
imp 34895 89
imp 34896 89
all 34897
imp 34898 89
imp 34899 89
all 34900
imp 34901 89
imp 34452 34902
all 34903
all 34904
imp 34267 34905
all 34906
spec 1983 599 5791
spec 34907 142 34908
spec 34888 1 34909
mp 2250 34910 5791
spec 34847 17 34911
spec 34808 5 34912
mp 34715 34913 5791
mp 34775 5791 34914
* 5 17
* 34916 142
= 34917 1
* 5 1895
* 5 142
* 17 34920
= 34921 70
refl 34919
law 34923
subst 34922 1895 282 5791 34924
* 5 127
* 1 34926
= 1 34921
= 34921 1
* 34916 1
* 5 70
= 34930 34931
spec 86 1 5791
spec 85 5 34933
spec 34932 127 34934
* 59 127
* 69 142
= 34937 3743
= 70 2136
spec 66 5 5791
spec 34939 1 34940
refl 34936
law 34942
subst 34938 59 64 34941 34943
= 1 34937
* 163 1
* 127 59
= 34946 34947
all 34948
spec 86 5 5791
spec 34949 1 34950
spec 84 127 34951
subst 34945 34936 34919 34952 34943
subst 34929 34936 34776 34944 34953
subst 34929 34776 34927 34935 34954
subst 34928 34919 34927 34955 34924
subst 34918 34927 34919 34956 34935
subst 34918 34919 283 34925 34957
mp 34777 34915 34958
intro 34959
mp 34780 34781 34960
intro 34961
mp 34649 5791 34962
imp 2795 1415
= 3743 599
imp 34965 89
imp 4011 34966
imp 34967 89
imp 34968 89
all 34969
imp 34970 89
imp 2796 34655
imp 2783 34972
imp 34973 89
imp 34971 34974
imp 34975 89
imp 34976 89
imp 34964 34977
imp 34978 89
imp 34979 89
imp 3997 34980
imp 34981 89
imp 30201 2795
imp 5005 2795
imp 1536 30218
all 34985
all 34986
imp 34987 6570
imp 34988 89
imp 34989 89
imp 262 34990
imp 34991 89
imp 34992 89
all 34993
imp 34994 89
imp 34995 89
all 34996
imp 34997 89
imp 34998 15584
imp 34999 89
imp 35000 89
all 35001
imp 35002 89
imp 35003 33669
imp 35004 89
imp 35005 89
imp 34984 35006
imp 35007 89
imp 35008 89
imp 34983 35009
imp 35010 89
imp 35011 33668
imp 33736 33727
all 35013
imp 34127 34118
all 35015
all 35016
spec 2176 599 5791
spec 35017 282 35018
spec 35014 142 35019
spec 35012 127 35020
mp 34982 35021 5791
mp 2783 35022 5791
mp 2796 35023 5791
intro 35024
intro 35025
mp 34657 34963 35026
intro 35027
mp 34660 34751 35028
intro 35029
mp 34663 34690 35030
intro 35031
intro 35032
mp 2251 5791 5791
intro 35034
intro 35035
mp 2253 5791 35036
intro 35037
dne 35038
mp 2251 35033 35039
intro 35040
mp 2250 5791 5791
intro 35042
intro 35043
mp 2253 5791 35044
intro 35045
dne 35046
mp 2250 35041 35047
intro 35048
mp 2254 35049 5791
mp 34666 5791 35050
intro 35051
gen 35052
mp 2256 5791 35053
intro 35054
dne 35055
intro 35056
mp 2270 5791 5791
intro 35058
intro 35059
mp 2272 5791 35060
intro 35061
dne 35062
mp 2270 35057 35063
intro 35064
mp 2257 5791 5791
intro 35066
intro 35067
mp 2272 5791 35068
intro 35069
dne 35070
mp 2257 35065 35071
intro 35072
mp 2273 5791 5791
intro 35074
intro 35075
mp 2275 5791 35076
intro 35077
dne 35078
mp 2273 35073 35079
intro 35080
mp 2220 5791 5791
intro 35082
intro 35083
mp 2275 5791 35084
intro 35085
dne 35086
mp 2220 35081 35087
intro 35088
mp 2276 5791 5791
intro 35090
intro 35091
mp 2278 5791 35092
intro 35093
dne 35094
mp 2276 35089 35095
intro 35096
mp 2219 5791 5791
intro 35098
intro 35099
mp 2278 5791 35100
intro 35101
dne 35102
mp 2219 35097 35103
intro 35104
mp 2279 35105 5791
intro 35106
intro 35107
intro 35108
intro 35109
gen 35110
gen 35111
gen 35112
gen 35113
gen 35114
gen 35115
mp 3811 34602 35116
intro 35117
imp 1894 332
all 35119
imp 3723 35120
all 35121
imp 1880 332
all 35123
ind 3723
imp 266 860
all 35126
all 35127
imp 35128 1317
imp 35129 89
imp 35130 89
imp 262 35131
imp 35132 89
imp 35133 89
all 35134
imp 35135 89
imp 35136 89
all 35137
imp 35138 89
imp 35139 1121
spec 1882 5 5791
spec 35140 1 35141
mp 1880 35142 5791
subst 4088 1 51 35143 16663
spec 107 51 5791
subst 332 51 1 35144 35145
intro 35146
gen 35147
mp 35124 35125 35148
= 184 1409
imp 35150 89
all 35151
imp 35152 89
imp 35153 1152
all 35154
all 35155
s 650
* 35157 5
s 35158
= 752 35159
imp 35160 89
all 35161
imp 35162 89
* 1 35159
+ 35164 127
= 17 35165
imp 35166 89
all 35167
imp 35168 89
imp 35169 89
imp 35163 35170
imp 35171 89
imp 35172 89
imp 35156 35173
imp 35174 89
imp 35175 89
imp 262 35176
imp 35177 89
imp 35178 89
all 35179
imp 35180 89
imp 35181 89
all 35182
imp 35183 89
= 5 3743
imp 35185 89
imp 1265 35186
imp 35187 89
imp 35188 89
all 35189
imp 35190 89
imp 35184 35191
imp 880 1049
all 35193
all 35194
imp 35195 1343
imp 35196 89
imp 35197 89
imp 262 35198
imp 35199 89
imp 35200 89
all 35201
imp 35202 89
imp 35203 89
all 35204
imp 35205 89
* 1 282
= 5 35207
imp 35208 89
imp 2060 35209
imp 35210 89
imp 35211 89
all 35212
imp 35213 89
imp 35206 35214
all 35215
spec 1905 17 5791
spec 35216 5 35217
spec 35192 1 35218
mp 1894 35219 5791
mp 1896 5791 5791
intro 35221
intro 35222
mp 1898 5791 35223
intro 35224
dne 35225
subst 1123 5 1895 35226 17882
spec 339 1 5791
spec 338 127 35228
imp 1265 332
spec 35230 1 5791
mp 1166 5791 5791
intro 35232
intro 35233
mp 1898 5791 35234
intro 35235
dne 35236
mp 1166 35231 35237
mp 332 35229 35238
mp 447 35239 5791
subst 332 1895 5 35227 35240
mp 328 5791 35241
intro 35242
gen 35243
mp 1901 35220 35244
intro 35245
dne 35246
intro 35247
gen 35248
intro 35249
gen 35250
mp 35122 35149 35251
intro 35252
gen 35253
mp 3726 35118 35254
intro 35255
s 6
+ 35257 1
= 35258 127
imp 35259 89
all 35260
imp 35261 89
+ 3587 1575
= 184 35263
imp 35264 89
all 35265
imp 35266 89
imp 35267 939
all 35268
all 35269
+ 3596 876
s 35271
* 35272 5
s 35273
= 752 35274
imp 35275 89
all 35276
imp 35277 89
* 1 35274
+ 35279 127
= 17 35280
imp 35281 89
all 35282
imp 35283 89
imp 35284 89
imp 35278 35285
imp 35286 89
imp 35287 89
imp 35270 35288
imp 35289 89
imp 35290 89
imp 262 35291
imp 35292 89
imp 35293 89
all 35294
imp 35295 89
imp 35296 89
all 35297
imp 35298 89
imp 35299 3648
imp 35300 89
imp 35301 89
all 35302
imp 35303 89
imp 35304 3714
all 35305
all 35306
imp 35262 35307
imp 3718 35308
all 35309
+ 4095 0
= 184 35311
imp 35312 89
all 35313
imp 35314 89
imp 35315 939
all 35316
all 35317
+ 4103 0
s 35319
* 35320 5
s 35321
= 752 35322
imp 35323 89
all 35324
imp 35325 89
* 1 35322
+ 35327 127
= 17 35328
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
imp 35326 35333
imp 35334 89
imp 35335 89
imp 35318 35336
imp 35337 89
imp 35338 89
imp 262 35339
imp 35340 89
imp 35341 89
all 35342
imp 35343 89
imp 35344 89
all 35345
imp 35346 89
imp 35347 3492
imp 35348 89
imp 35349 89
all 35350
imp 35351 89
imp 4131 4173
imp 35353 89
imp 35354 89
all 35355
imp 35356 89
imp 35357 119
imp 35352 35358
all 35359
all 35360
imp 328 35361
ind 3718
imp 3688 4033
imp 35364 89
imp 35365 89
all 35366
imp 35367 89
imp 3713 2592
imp 35368 35369
imp 33898 1267
imp 35371 89
imp 35372 89
all 35373
imp 35374 89
imp 35375 30245
imp 35376 89
imp 35377 89
imp 3252 35378
imp 35379 89
imp 35380 89
imp 33882 35381
imp 35382 89
imp 35383 89
all 35384
imp 35385 89
imp 2794 35386
imp 30258 1028
imp 35388 89
imp 35387 35389
imp 35390 89
imp 35391 89
imp 30185 35392
imp 35393 89
imp 35394 89
all 35395
imp 35396 89
imp 30185 30263
imp 35398 89
imp 35399 89
all 35400
imp 35401 89
imp 35402 119
imp 35397 35403
all 35404
imp 30435 3278
imp 35406 89
imp 35407 89
all 35408
imp 35409 89
imp 30435 3305
imp 35411 89
imp 35412 89
all 35413
imp 35414 89
imp 35415 119
imp 35410 35416
all 35417
all 35418
spec 3315 436 5791
spec 35419 127 35420
spec 35405 5 35421
spec 35370 1 35422
imp 967 4033
imp 35424 89
imp 35425 89
all 35426
imp 35427 89
+ 436 0
+ 2577 0
= 35430 1
= 1 2577
= 1092 3743
spec 66 127 5791
spec 35433 17 35434
refl 436
law 35436
subst 35432 436 2705 35435 35437
+ 2705 0
add0 2705
law 35440
= 35430 17889
refl 35429
law 35443
subst 35442 436 2705 35435 35444
subst 35431 35439 2705 35441 35445
subst 35431 2705 436 35438 35446
subst 35428 35429 436 35447 5791
mp 4136 35423 35448
mp 35357 35449 5791
intro 35450
intro 35451
gen 35452
gen 35453
intro 35454
mp 35362 35363 35455
+ 26735 810
= 184 35457
imp 35458 89
all 35459
imp 35460 89
imp 35461 939
all 35462
all 35463
+ 4095 606
s 35465
* 35466 5
s 35467
= 752 35468
imp 35469 89
all 35470
imp 35471 89
* 1 35468
+ 35473 127
= 17 35474
imp 35475 89
all 35476
imp 35477 89
imp 35478 89
imp 35472 35479
imp 35480 89
imp 35481 89
imp 35464 35482
imp 35483 89
imp 35484 89
imp 262 35485
imp 35486 89
imp 35487 89
all 35488
imp 35489 89
imp 35490 89
all 35491
imp 35492 89
imp 35493 30263
imp 35494 89
imp 35495 89
all 35496
imp 35497 89
imp 35498 89
all 35499
+ 26778 1423
= 184 35501
imp 35502 89
all 35503
imp 35504 89
imp 35505 939
all 35506
all 35507
s 3588
* 35509 5
s 35510
= 752 35511
imp 35512 89
all 35513
imp 35514 89
* 1 35511
+ 35516 127
= 17 35517
imp 35518 89
all 35519
imp 35520 89
imp 35521 89
imp 35515 35522
imp 35523 89
imp 35524 89
imp 35508 35525
imp 35526 89
imp 35527 89
imp 262 35528
imp 35529 89
imp 35530 89
all 35531
imp 35532 89
imp 35533 89
all 35534
imp 35535 89
imp 35536 1294
imp 35537 89
imp 35538 89
all 35539
imp 35540 89
imp 35541 89
all 35542
imp 35543 89
spec 1303 2578 5791
spec 35544 142 35545
+ 4103 650
= 35547 0
imp 35548 1026
= 64 35271
imp 35550 89
imp 30290 35551
imp 35552 89
imp 35553 89
all 35554
imp 35555 89
imp 35548 89
imp 35557 30242
imp 28582 35558
imp 35559 89
imp 35556 35560
imp 35561 89
imp 35562 89
imp 35549 35563
imp 35564 89
imp 35565 89
imp 30274 35566
imp 35567 89
imp 35568 89
all 35569
imp 35570 89
imp 2794 35571
imp 35572 30315
imp 35573 89
imp 35574 89
all 35575
= 35271 0
imp 35577 1026
+ 4095 1409
= 64 35579
imp 35580 89
imp 1166 35581
imp 35582 89
imp 35583 89
all 35584
imp 35585 89
imp 35577 89
imp 35587 1183
imp 1177 35588
imp 35589 89
imp 35586 35590
imp 35591 89
imp 35592 89
imp 35578 35593
imp 35594 89
imp 35595 89
imp 1134 35596
imp 35597 89
imp 35598 89
all 35599
imp 35600 89
imp 1129 35601
imp 35602 1201
imp 35603 89
imp 35604 89
all 35605
imp 35606 89
+ 2898 386
spec 1207 35608 5791
spec 35607 282 35609
= 13 127
imp 35536 30395
imp 35612 89
imp 35613 89
all 35614
imp 35615 89
+ 30441 1532
= 184 35617
imp 35618 89
all 35619
imp 35620 89
imp 35621 939
all 35622
all 35623
s 35457
* 35625 5
s 35626
= 752 35627
imp 35628 89
all 35629
imp 35630 89
* 1 35627
+ 35632 127
= 17 35633
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
imp 35631 35638
imp 35639 89
imp 35640 89
imp 35624 35641
imp 35642 89
imp 35643 89
imp 262 35644
imp 35645 89
imp 35646 89
all 35647
imp 35648 89
imp 35649 89
all 35650
imp 35651 89
imp 35652 30662
imp 35653 89
imp 35654 89
all 35655
imp 35656 89
imp 30476 28884
imp 35658 89
imp 35659 89
all 35660
imp 35661 89
imp 35662 2592
imp 35657 35663
+ 30527 1471
= 184 35665
imp 35666 89
all 35667
imp 35668 89
imp 35669 939
all 35670
all 35671
s 35501
* 35673 5
s 35674
= 752 35675
imp 35676 89
all 35677
imp 35678 89
* 1 35675
+ 35680 127
= 17 35681
imp 35682 89
all 35683
imp 35684 89
imp 35685 89
imp 35679 35686
imp 35687 89
imp 35688 89
imp 35672 35689
imp 35690 89
imp 35691 89
imp 262 35692
imp 35693 89
imp 35694 89
all 35695
imp 35696 89
imp 35697 89
all 35698
imp 35699 89
imp 35700 29010
imp 35701 89
imp 35702 89
all 35703
imp 35704 89
imp 32013 119
imp 35705 35706
all 35707
= 1433 606
imp 35709 89
all 35710
imp 35711 89
= 1433 650
imp 35713 89
all 35714
imp 35715 89
= 5058 876
imp 35717 89
all 35718
imp 35719 89
= 5058 5
imp 35721 89
all 35722
imp 35723 89
imp 35724 35724
imp 35720 35725
= 1410 17
imp 35727 89
all 35728
imp 35729 89
= 1410 5
imp 35731 89
all 35732
imp 35733 89
imp 123 35734
imp 35730 35735
all 35736
spec 140 648 5791
spec 35737 648 35738
spec 35726 599 35739
spec 107 648 5791
mp 35716 35740 35741
+ 35157 1
= 35743 606
imp 35744 89
all 35745
imp 35746 89
= 1433 35157
imp 35748 89
all 35749
imp 35750 89
= 5058 29993
imp 35752 89
all 35753
imp 35754 89
+ 29993 1
= 35756 5
imp 35757 89
all 35758
imp 35759 89
imp 35760 35724
imp 35755 35761
spec 35737 887 35738
spec 35762 599 35763
spec 117 648 5791
mp 35751 35764 35765
mp 35747 35766 5791
mp 35712 35742 35767
mp 35712 5791 35768
spec 35708 5 35769
spec 35664 17 35770
mp 35616 35771 5791
mp 30440 35772 5791
subst 1123 5 17 35773 17882
= 128 127
imp 30722 35581
imp 35776 89
imp 35777 89
all 35778
imp 35779 89
imp 35587 28642
imp 28637 35781
imp 35782 89
imp 35780 35783
imp 35784 89
imp 35785 89
imp 35578 35786
imp 35787 89
imp 35788 89
imp 30708 35789
imp 35790 89
imp 35791 89
all 35792
imp 35793 89
imp 28593 35794
imp 35795 30744
imp 35796 89
imp 35797 206
= 319 650
imp 35799 89
all 35800
imp 35801 89
+ 4095 17
= 35803 0
imp 35804 1026
+ 3587 127
= 64 35806
imp 35807 89
imp 30849 35808
imp 35809 89
imp 35810 89
all 35811
imp 35812 89
imp 35804 89
imp 35814 28821
imp 28815 35815
imp 35816 89
imp 35813 35817
imp 35818 89
imp 35819 89
imp 35805 35820
imp 35821 89
imp 35822 89
imp 30833 35823
imp 35824 89
imp 35825 89
all 35826
imp 35827 89
imp 28771 35828
imp 35829 30874
imp 35830 89
imp 35831 206
all 35832
imp 26976 35833
imp 332 35834
* 1423 127
+ 35836 17
= 35837 0
imp 35838 1026
* 1532 142
+ 35840 127
= 64 35841
imp 35842 89
imp 30980 35843
imp 35844 89
imp 35845 89
all 35846
imp 35847 89
imp 35838 89
imp 35849 28989
imp 28983 35850
imp 35851 89
imp 35848 35852
imp 35853 89
imp 35854 89
imp 35839 35855
imp 35856 89
imp 35857 89
imp 30964 35858
imp 35859 89
imp 35860 89
all 35861
imp 35862 89
imp 28939 35863
imp 35864 31005
imp 35865 89
imp 35866 206
all 35867
imp 26567 35868
imp 332 35869
all 35870
spec 3585 599 5791
spec 35871 282 35872
spec 35835 648 35873
spec 323 142 5791
mp 35802 35874 35875
mp 35747 35876 5791
spec 35798 1 35877
mp 35574 35878 5791
subst 4088 1 0 35879 16663
subst 35775 0 1 35880 33285
subst 35611 17 5 35774 35881
+ 4103 282
s 35883
= 35884 0
imp 35885 1026
= 64 3598
imp 35887 89
imp 30290 35888
imp 35889 89
imp 35890 89
all 35891
imp 35892 89
imp 35885 89
imp 35894 30242
imp 28582 35895
imp 35896 89
imp 35893 35897
imp 35898 89
imp 35899 89
imp 35886 35900
imp 35901 89
imp 35902 89
imp 30274 35903
imp 35904 89
imp 35905 89
all 35906
imp 35907 89
imp 2794 35908
imp 35909 30315
imp 35910 89
= 184 35673
imp 35912 89
all 35913
imp 35914 89
imp 35915 939
all 35916
all 35917
s 35509
* 35919 5
s 35920
= 752 35921
imp 35922 89
all 35923
imp 35924 89
* 1 35921
+ 35926 127
= 17 35927
imp 35928 89
all 35929
imp 35930 89
imp 35931 89
imp 35925 35932
imp 35933 89
imp 35934 89
imp 35918 35935
imp 35936 89
imp 35937 89
imp 262 35938
imp 35939 89
imp 35940 89
all 35941
imp 35942 89
imp 35943 89
all 35944
imp 35945 89
imp 35946 29312
imp 35947 89
imp 35948 89
all 35949
imp 35950 89
s 35617
= 184 35952
imp 35953 89
all 35954
imp 35955 89
imp 35956 939
all 35957
all 35958
s 35625
* 35960 5
s 35961
= 752 35962
imp 35963 89
all 35964
imp 35965 89
* 1 35962
+ 35967 127
= 17 35968
imp 35969 89
all 35970
imp 35971 89
imp 35972 89
imp 35966 35973
imp 35974 89
imp 35975 89
imp 35959 35976
imp 35977 89
imp 35978 89
imp 262 35979
imp 35980 89
imp 35981 89
all 35982
imp 35983 89
imp 35984 89
all 35985
imp 35986 89
imp 35987 29391
imp 35988 89
imp 35989 89
all 35990
imp 35991 89
= 3598 0
imp 35993 1026
= 64 35466
imp 35995 89
imp 30722 35996
imp 35997 89
imp 35998 89
all 35999
imp 36000 89
imp 35993 89
imp 36002 28642
imp 28637 36003
imp 36004 89
imp 36001 36005
imp 36006 89
imp 36007 89
imp 35994 36008
imp 36009 89
imp 36010 89
imp 30708 36011
imp 36012 89
imp 36013 89
all 36014
imp 36015 89
imp 28593 36016
imp 36017 30744
imp 36018 89
imp 36019 30747
imp 35992 36020
imp 35657 36021
imp 35700 30787
imp 36023 89
imp 36024 89
all 36025
imp 36026 89
s 35665
= 184 36028
imp 36029 89
all 36030
imp 36031 89
imp 36032 939
all 36033
all 36034
s 35673
* 36036 5
s 36037
= 752 36038
imp 36039 89
all 36040
imp 36041 89
* 1 36038
+ 36043 127
= 17 36044
imp 36045 89
all 36046
imp 36047 89
imp 36048 89
imp 36042 36049
imp 36050 89
imp 36051 89
imp 36035 36052
imp 36053 89
imp 36054 89
imp 262 36055
imp 36056 89
imp 36057 89
all 36058
imp 36059 89
imp 36060 89
all 36061
imp 36062 89
imp 36063 29010
imp 36064 89
imp 36065 89
all 36066
imp 36067 89
= 35466 0
imp 36069 1026
= 64 35509
imp 36071 89
imp 30849 36072
imp 36073 89
imp 36074 89
all 36075
imp 36076 89
imp 36069 89
imp 36078 28821
imp 28815 36079
imp 36080 89
imp 36077 36081
imp 36082 89
imp 36083 89
imp 36070 36084
imp 36085 89
imp 36086 89
imp 30833 36087
imp 36088 89
imp 36089 89
all 36090
imp 36091 89
imp 28771 36092
imp 36093 30874
imp 36094 89
imp 36095 30877
imp 36068 36096
imp 36027 36097
all 36098
+ 31527 1434
= 184 36100
imp 36101 89
all 36102
imp 36103 89
imp 36104 939
all 36105
all 36106
* 35952 5
s 36108
= 752 36109
imp 36110 89
all 36111
imp 36112 89
* 1 36109
+ 36114 127
= 17 36115
imp 36116 89
all 36117
imp 36118 89
imp 36119 89
imp 36113 36120
imp 36121 89
imp 36122 89
imp 36107 36123
imp 36124 89
imp 36125 89
imp 262 36126
imp 36127 89
imp 36128 89
all 36129
imp 36130 89
imp 36131 89
all 36132
imp 36133 89
imp 36134 30918
imp 36135 89
imp 36136 89
all 36137
imp 36138 89
s 36100
= 184 36140
imp 36141 89
all 36142
imp 36143 89
imp 36144 939
all 36145
all 36146
s 35952
* 36148 5
s 36149
= 752 36150
imp 36151 89
all 36152
imp 36153 89
* 1 36150
+ 36155 127
= 17 36156
imp 36157 89
all 36158
imp 36159 89
imp 36160 89
imp 36154 36161
imp 36162 89
imp 36163 89
imp 36147 36164
imp 36165 89
imp 36166 89
imp 262 36167
imp 36168 89
imp 36169 89
all 36170
imp 36171 89
imp 36172 89
all 36173
imp 36174 89
imp 36175 29180
imp 36176 89
imp 36177 89
all 36178
imp 36179 89
= 35509 0
imp 36181 1026
= 64 35625
imp 36183 89
imp 30980 36184
imp 36185 89
imp 36186 89
all 36187
imp 36188 89
imp 36181 89
imp 36190 28989
imp 28983 36191
imp 36192 89
imp 36189 36193
imp 36194 89
imp 36195 89
imp 36182 36196
imp 36197 89
imp 36198 89
imp 30964 36199
imp 36200 89
imp 36201 89
all 36202
imp 36203 89
imp 28939 36204
imp 36205 31005
imp 36206 89
imp 36207 3527
imp 36180 36208
imp 36139 36209
all 36210
all 36211
+ 32065 1463
= 184 36213
imp 36214 89
all 36215
imp 36216 89
imp 36217 939
all 36218
all 36219
* 36028 5
s 36221
= 752 36222
imp 36223 89
all 36224
imp 36225 89
* 1 36222
+ 36227 127
= 17 36228
imp 36229 89
all 36230
imp 36231 89
imp 36232 89
imp 36226 36233
imp 36234 89
imp 36235 89
imp 36220 36236
imp 36237 89
imp 36238 89
imp 262 36239
imp 36240 89
imp 36241 89
all 36242
imp 36243 89
imp 36244 89
all 36245
imp 36246 89
imp 36247 3429
imp 36248 89
imp 36249 89
all 36250
imp 36251 89
s 36213
= 184 36253
imp 36254 89
all 36255
imp 36256 89
imp 36257 939
all 36258
all 36259
s 36028
* 36261 5
s 36262
= 752 36263
imp 36264 89
all 36265
imp 36266 89
* 1 36263
+ 36268 127
= 17 36269
imp 36270 89
all 36271
imp 36272 89
imp 36273 89
imp 36267 36274
imp 36275 89
imp 36276 89
imp 36260 36277
imp 36278 89
imp 36279 89
imp 262 36280
imp 36281 89
imp 36282 89
all 36283
imp 36284 89
imp 36285 89
all 36286
imp 36287 89
imp 36288 3492
imp 36289 89
imp 36290 89
all 36291
imp 36292 89
= 35625 0
imp 36294 1026
= 64 35673
imp 36296 89
imp 2060 36297
imp 36298 89
imp 36299 89
all 36300
imp 36301 89
imp 36294 89
imp 36303 2068
imp 2030 36304
imp 36305 89
imp 36302 36306
imp 36307 89
imp 36308 89
imp 36295 36309
imp 36310 89
imp 36311 89
imp 3161 36312
imp 36313 89
imp 36314 89
all 36315
imp 36316 89
imp 3250 36317
imp 36318 3524
imp 36319 89
imp 36320 3527
imp 36293 36321
imp 36252 36322
all 36323
all 36324
all 36325
+ 2938 142
spec 3534 36327 5791
spec 36326 599 36328
spec 36212 5 36329
spec 36099 127 36330
spec 36022 1 36331
mp 35616 36332 5791
+ 2938 648
s 36327
= 35547 1
+ 142 27161
+ 51 36337
= 1 35884
= 35884 1
+ 36337 51
+ 282 27170
+ 36342 51
= 36343 1
+ 51 27161
+ 142 36345
spec 32590 27161 32591
+ 27161 51
+ 142 36348
+ 27170 51
+ 282 36350
= 36351 1625
spec 27200 51 27201
refl 36349
law 36354
subst 36352 36348 36345 36353 36355
+ 36342 1
+ 282 27198
= 36357 36358
spec 27733 27161 27734
spec 36359 51 36360
subst 36344 36349 36346 36356 36361
subst 36344 36346 36338 36347 36362
s 36337
= 1 36343
+ 36337 0
s 36366
+ 36342 0
s 36368
= 36369 208
add0 36337
law 36371
refl 36367
law 36373
subst 36370 36366 36337 36372 36374
addS 36337 0
law 36376
subst 36344 36367 36364 36375 36377
refl 36341
law 36379
subst 36365 36341 36364 36378 36380
= 35884 208
= 35883 1
+ 27161 142
spec 27200 142 27201
= 35883 6633
refl 36327
law 36387
subst 36386 2938 27161 27262 36388
subst 36383 36384 36337 36385 36389
refl 36335
law 36391
subst 36382 36327 36337 36390 36392
subst 36340 36364 36341 36381 36393
subst 36340 36341 36338 36363 36394
subst 36339 36335 36338 36395 36392
+ 27161 32552
+ 27170 31106
= 36398 1
+ 51 36384
+ 27170 282
+ 51 36401
= 36402 319
refl 36400
law 36404
subst 36403 36384 36337 36385 36405
+ 27170 319
+ 51 27198
= 36407 36408
spec 27214 51 27215
spec 36409 142 36410
subst 36399 36400 36338 36406 36411
+ 27161 648
+ 27170 650
= 36414 27198
= 650 1
= 1 31148
= 31148 1
+ 142 0
s 36419
= 31153 208
add0 142
law 36422
refl 36420
law 36424
subst 36421 36419 142 36423 36425
addS 142 0
law 36427
subst 36418 36420 648 36426 36428
refl 32543
law 36430
subst 36417 32543 648 36429 36431
subst 36416 32543 32552 32562 36432
refl 36413
law 36434
subst 36415 648 32552 36433 36435
+ 1 650
= 35547 36437
refl 36334
law 36439
subst 36438 2938 27161 27262 36440
subst 36336 36413 36397 36436 36441
subst 36336 36397 36338 36412 36442
subst 36336 36338 36335 36396 36443
subst 29807 36334 36335 36444 5791
mp 35951 36333 36445
subst 28662 36334 36335 36444 5791
mp 35911 36446 36447
subst 20235 8 17 35882 36448
mp 28321 5791 36449
intro 36450
gen 36451
mp 35576 35610 36452
intro 36453
dne 36454
mp 37 5791 36455
intro 36456
gen 36457
mp 35500 35546 36458
intro 36459
dne 36460
intro 36461
intro 36462
gen 36463
gen 36464
intro 36465
intro 36466
gen 36467
mp 35310 35456 36468
gen 36469
gen 36470
mp 3721 35256 36471
intro 36472
= 341 532
imp 36474 89
all 36475
imp 36476 89
imp 36477 89
= 59 2578
imp 36479 89
all 36480
imp 36481 89
imp 36482 89
= 3554 0
imp 36484 1026
= 64 36327
imp 36486 89
imp 1166 36487
imp 36488 89
imp 36489 89
all 36490
imp 36491 89
imp 36484 89
imp 36493 1183
imp 1177 36494
imp 36495 89
imp 36492 36496
imp 36497 89
imp 36498 89
imp 36485 36499
imp 36500 89
imp 36501 89
imp 1134 36502
imp 36503 89
imp 36504 89
all 36505
imp 36506 89
imp 1129 36507
imp 36508 1201
imp 36509 89
imp 36510 206
all 36511
imp 36483 36512
spec 3546 2353 5791
spec 36513 17 36514
spec 196 1 5791
imp 722 201
imp 2634 36517
= 752 5
imp 36519 89
all 36520
imp 36521 89
imp 123 36522
imp 3107 36523
all 36524
spec 140 208 5791
spec 36525 17 36526
spec 36518 1 36527
mp 510 36528 5791
imp 207 722
imp 1096 36530
spec 3550 17 5791
spec 36531 1 36532
= 341 436
imp 36534 89
all 36535
imp 36536 89
= 1092 2577
imp 36538 89
all 36539
imp 36540 89
= 1092 28323
imp 36542 89
all 36543
imp 36544 89
imp 36545 1096
imp 36541 36546
= 2063 18
imp 36548 89
all 36549
imp 36550 89
imp 36551 2067
imp 2147 36552
all 36553
spec 2432 17 5791
spec 36554 69 36555
spec 36547 1 36556
= 69 69
spec 36535 5 5791
refl 69
law 36560
mp 36558 36559 36561
intro 36562
mp 36537 36557 36563
mp 36477 36564 5791
mp 1182 36533 36565
spec 15892 1 15893
mp 332 36567 5791
mp 15890 36568 26511
intro 36569
mp 207 36566 36570
mp 136 36529 36571
mp 195 36516 36572
intro 36573
mp 36478 36515 36574
intro 36575
intro 36576
gen 36577
gen 36578
gen 36579
mp 3586 36473 36580
intro 36581
all 4190
imp 36583 89
= 128 163
imp 36585 89
all 36586
imp 36587 89
= 143 161
imp 36589 89
all 36590
imp 36591 89
= 162 5
imp 36593 89
all 36594
imp 36595 89
imp 36596 722
imp 36592 36597
= 1625 17
imp 36599 89
all 36600
imp 36601 89
imp 123 27593
imp 36602 36603
all 36604
spec 140 17 5791
spec 36605 70 36606
spec 36598 5 36607
= 143 2483
imp 36609 89
all 36610
imp 36611 89
imp 332 36612
spec 362 17 5791
spec 36613 1 36614
spec 28280 1 28281
spec 112 1 5791
mp 112 36616 36617
subst 206 0 1 5791 28286
mp 206 5791 36619
intro 36620
mp 15891 36618 36621
mp 332 36615 36622
mp 36588 36608 36623
= 163 1
imp 36625 36596
spec 125 70 5791
spec 36626 5 36627
mp 1842 36628 5791
mp 36584 36624 36629
intro 36630
= 163 341
refl 70
law 36633
subst 36632 1 0 5791 36634
subst 36625 30137 0 30139 36635
= 1 163
subst 36637 70 5 5791 36634
subst 2592 70 0 36636 36638
mp 1026 5791 36639
intro 36640
mp 207 36631 36641
mp 132 5791 36642
intro 36643
gen 36644
mp 1844 5791 36645
intro 36646
dne 36647
intro 36648
intro 36649
gen 36650
gen 36651
mp 3551 36582 36652
intro 36653
mp 1202 5791 26351
intro 36655
dne 36656
mp 1199 36657 5791
mp 206 5791 36658
intro 36659
imp 3221 206
= 70 127
imp 36662 89
all 36663
imp 36664 89
imp 36665 89
imp 2060 1081
imp 36667 89
imp 36668 89
all 36669
imp 36670 89
imp 1091 2068
imp 2030 36672
imp 36673 89
imp 36671 36674
imp 36675 89
imp 36676 89
imp 1029 36677
imp 36678 89
imp 36679 89
imp 3161 36680
imp 36681 89
imp 36682 89
all 36683
imp 36684 89
imp 36685 206
all 36686
imp 1183 36687
spec 3540 5 5791
spec 36688 17 36689
mp 36666 36690 5791
spec 36661 1 36691
mp 1198 5791 5791
intro 36693
intro 36694
mp 1202 5791 36695
intro 36696
dne 36697
mp 1129 36698 5791
mp 1197 36692 36699
mp 206 5791 36700
intro 36701
mp 1199 36660 36702
intro 36703
dne 36704
intro 36705
gen 36706
intro 36707
gen 36708
gen 36709
mp 3547 36654 36710
intro 36711
imp 1025 2185
imp 1028 2185
imp 266 1049
all 36715
all 36716
imp 36717 1317
imp 36718 89
imp 36719 89
imp 262 36720
imp 36721 89
imp 36722 89
all 36723
imp 36724 89
imp 36725 89
all 36726
imp 36727 89
= 1895 127
imp 36729 89
imp 36728 36730
imp 36731 89
imp 36732 89
all 36733
imp 36734 89
imp 2509 89
imp 1091 36736
imp 1090 36737
imp 36738 89
imp 36735 36739
imp 36740 89
imp 36741 89
imp 36714 36742
imp 36743 89
imp 36744 89
imp 36713 36745
imp 36746 89
imp 2119 2185
imp 1135 2185
imp 266 2046
all 36750
all 36751
imp 36752 1317
imp 36753 89
imp 36754 89
imp 262 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
imp 36760 89
all 36761
imp 36762 89
imp 36763 1168
imp 36764 89
imp 36765 89
all 36766
imp 36767 89
imp 36768 3149
imp 36769 89
imp 36770 89
imp 36749 36771
imp 36772 89
imp 36773 89
imp 36748 36774
imp 36775 89
imp 36776 1028
imp 2159 36777
= 1895 599
imp 36779 89
imp 4011 36780
imp 36781 89
imp 36782 89
all 36783
imp 36784 89
= 2841 127
imp 36786 89
all 36787
imp 36788 89
imp 36789 89
imp 2796 36790
imp 2783 36791
imp 36792 89
imp 36785 36793
imp 36794 89
imp 36795 89
imp 34964 36796
imp 36797 89
imp 36798 89
imp 3997 36799
imp 36800 89
= 142 5
imp 3874 36802
imp 36801 36803
all 36804
all 36805
imp 5005 1135
= 1895 606
imp 36808 89
imp 33898 36809
imp 36810 89
imp 36811 89
all 36812
imp 36813 89
= 27373 127
imp 36815 89
all 36816
imp 36817 89
imp 36818 89
imp 15590 36819
imp 28582 36820
imp 36821 89
imp 36814 36822
imp 36823 89
imp 36824 89
imp 36807 36825
imp 36826 89
imp 36827 89
imp 33882 36828
imp 36829 89
imp 33677 2319
imp 36830 36831
all 36832
all 36833
all 36834
imp 30373 2252
imp 36836 89
imp 36837 89
all 36838
imp 36839 89
imp 2262 34242
imp 28637 36841
imp 36842 89
imp 36840 36843
imp 36844 89
imp 36845 89
imp 2220 36846
imp 36847 89
imp 36848 89
imp 30359 36849
imp 36850 89
imp 30722 2297
imp 36852 89
imp 36853 89
all 36854
imp 36855 89
imp 2262 28642
imp 28637 36857
imp 36858 89
imp 36856 36859
imp 36860 89
imp 36861 89
imp 2281 36862
imp 36863 89
imp 36864 89
imp 30708 36865
imp 36866 89
imp 36867 2319
imp 36851 36868
all 36869
all 36870
all 36871
all 36872
spec 2326 127 5791
spec 36873 17 36874
spec 36835 5 36875
spec 36806 1 36876
spec 2322 0 36877
spec 36778 17 36878
mp 1108 36879 5791
intro 28286
mp 36713 5791 36881
mp 36714 5791 36881
imp 266 1152
all 36884
all 36885
imp 36886 306
imp 36887 89
imp 36888 89
imp 262 36889
imp 36890 89
imp 36891 89
all 36892
imp 36893 89
imp 36894 89
all 36895
imp 36896 89
* 51 17
= 36898 17
imp 36899 89
imp 36897 36900
imp 36901 89
spec 36733 51 5791
spec 317 127 5791
mp 36897 5791 36904
spec 56 17 5791
mp 36899 36905 36906
intro 36907
mp 36902 36903 36908
intro 36909
mp 36735 5791 36910
intro 5791
intro 36912
mp 36738 36911 36913
intro 36914
mp 36741 36883 36915
intro 36916
mp 36744 36882 36917
intro 36918
mp 36747 36880 36919
mp 1026 5791 36920
intro 36921
gen 36922
mp 1110 5791 36923
intro 36924
dne 36925
intro 36926
gen 36927
intro 36928
gen 36929
gen 36930
mp 3541 36712 36931
intro 36932
= 17 150
imp 30620 4033
imp 36935 89
imp 36936 89
all 36937
= 127 148
= 1 1530
spec 27832 17 27833
refl 148
law 36942
subst 36940 148 28717 36941 36943
imp 2801 2795
imp 1028 2795
imp 1536 2819
all 36947
all 36948
imp 36949 6570
imp 36950 89
imp 36951 89
imp 262 36952
imp 36953 89
imp 36954 89
all 36955
imp 36956 89
imp 36957 89
all 36958
imp 36959 89
imp 36960 1081
imp 36961 89
imp 36962 89
all 36963
imp 36964 89
imp 36965 26434
imp 36966 89
imp 36967 89
imp 36946 36968
imp 36969 89
imp 36970 89
imp 36945 36971
imp 36972 89
imp 36973 89
all 36974
imp 36975 89
imp 3073 36976
imp 3075 1415
imp 36978 89
imp 36977 36979
imp 36980 89
imp 30320 1135
imp 2833 30323
imp 36983 89
imp 36984 89
all 36985
imp 36986 89
imp 30329 2883
imp 2783 36988
imp 36989 89
imp 36987 36990
imp 36991 89
imp 36992 89
imp 36982 36993
imp 36994 89
imp 36995 89
imp 2802 36996
imp 36997 89
imp 36998 89
all 36999
imp 37000 89
imp 3073 37001
imp 37002 3077
imp 37003 89
* 1409 17
= 37005 0
imp 37006 1415
* 1575 127
= 64 37008
imp 37009 89
imp 4011 37010
imp 37011 89
imp 37012 89
all 37013
imp 37014 89
imp 37006 89
imp 37016 2883
imp 2783 37017
imp 37018 89
imp 37015 37019
imp 37020 89
imp 37021 89
imp 37007 37022
imp 37023 89
imp 37024 89
imp 3997 37025
imp 37026 89
imp 37027 89
all 37028
imp 37029 89
imp 3073 37030
imp 37031 4030
imp 37032 89
= 37008 0
imp 37034 2795
* 1540 142
= 64 37036
imp 37037 89
imp 34998 37038
imp 37039 89
imp 37040 89
all 37041
imp 37042 89
imp 37034 89
imp 37044 30242
imp 28582 37045
imp 37046 89
imp 37043 37047
imp 37048 89
imp 37049 89
imp 37035 37050
imp 37051 89
imp 37052 89
imp 34983 37053
imp 37054 89
imp 37055 89
all 37056
imp 37057 89
imp 2794 37058
imp 30258 1415
imp 37060 89
imp 37059 37061
imp 37062 89
imp 30201 1415
imp 30834 1415
imp 1571 30218
all 37066
all 37067
imp 37068 3369
imp 37069 89
imp 37070 89
imp 262 37071
imp 37072 89
imp 37073 89
all 37074
imp 37075 89
imp 37076 89
all 37077
imp 37078 89
imp 37079 30851
imp 37080 89
imp 37081 89
all 37082
imp 37083 89
imp 30857 30242
imp 28582 37085
imp 37086 89
imp 37084 37087
imp 37088 89
imp 37089 89
imp 37065 37090
imp 37091 89
imp 37092 89
imp 37064 37093
imp 37094 89
imp 37095 89
all 37096
imp 37097 89
imp 2794 37098
imp 30258 1135
imp 37100 89
imp 37099 37101
imp 37102 89
imp 30290 1168
imp 37104 89
imp 37105 89
all 37106
imp 37107 89
imp 1178 30242
imp 28582 37109
imp 37110 89
imp 37108 37111
imp 37112 89
imp 37113 89
imp 1136 37114
imp 37115 89
imp 37116 89
imp 30274 37117
imp 37118 89
imp 37119 89
all 37120
imp 37121 89
imp 2794 37122
imp 37123 30315
imp 37124 89
= 142 128
imp 37125 37126
imp 37103 37127
imp 37063 37128
= 37036 0
imp 37130 5005
* 3435 282
= 64 37132
imp 37133 89
imp 31291 37134
imp 37135 89
imp 37136 89
all 37137
imp 37138 89
imp 37130 89
imp 37140 28642
imp 28637 37141
imp 37142 89
imp 37139 37143
imp 37144 89
imp 37145 89
imp 37131 37146
imp 37147 89
imp 37148 89
imp 31277 37149
imp 37150 89
imp 37151 89
all 37152
imp 37153 89
imp 28593 37154
imp 37155 31310
imp 37156 89
imp 30965 1028
imp 28628 30982
imp 37159 89
imp 37160 89
all 37161
imp 37162 89
imp 30988 28642
imp 28637 37164
imp 37165 89
imp 37163 37166
imp 37167 89
imp 37168 89
imp 37158 37169
imp 37170 89
imp 37171 89
imp 28598 37172
imp 37173 89
imp 37174 89
all 37175
imp 37176 89
imp 28593 37177
imp 37178 28660
imp 37179 89
imp 36867 89
all 37181
imp 37182 89
imp 28593 37183
imp 37184 30744
imp 37185 89
imp 37186 15356
imp 37180 37187
imp 37157 37188
all 37189
= 37132 0
imp 37191 1135
* 1677 599
= 64 37193
imp 37194 89
imp 28806 37195
imp 37196 89
imp 37197 89
all 37198
imp 37199 89
imp 37191 89
imp 37201 28821
imp 28815 37202
imp 37203 89
imp 37200 37204
imp 37205 89
imp 37206 89
imp 37192 37207
imp 37208 89
imp 37209 89
imp 28776 37210
imp 37211 89
imp 37212 89
all 37213
imp 37214 89
imp 28771 37215
imp 37216 28839
imp 37217 89
imp 31057 1028
imp 28862 31060
imp 37220 89
imp 37221 89
all 37222
imp 37223 89
imp 31066 28821
imp 28815 37225
imp 37226 89
imp 37224 37227
imp 37228 89
imp 37229 89
imp 37219 37230
imp 37231 89
imp 37232 89
imp 28848 37233
imp 37234 89
imp 37235 89
all 37236
imp 37237 89
imp 28771 37238
imp 37239 28881
imp 37240 89
imp 28771 33796
imp 37242 30874
imp 37243 89
imp 37244 3050
imp 37241 37245
imp 37218 37246
all 37247
all 37248
* 1677 142
= 37250 0
imp 37251 1135
= 64 5560
imp 37253 89
imp 28974 37254
imp 37255 89
imp 37256 89
all 37257
imp 37258 89
imp 37251 89
imp 37260 28989
imp 28983 37261
imp 37262 89
imp 37259 37263
imp 37264 89
imp 37265 89
imp 37252 37266
imp 37267 89
imp 37268 89
imp 28944 37269
imp 37270 89
imp 37271 89
all 37272
imp 37273 89
imp 28939 37274
imp 37275 29007
imp 37276 89
= 1677 0
imp 37278 1028
= 64 1472
imp 37280 89
imp 29030 37281
imp 37282 89
imp 37283 89
all 37284
imp 37285 89
imp 37278 89
imp 37287 28989
imp 28983 37288
imp 37289 89
imp 37286 37290
imp 37291 89
imp 37292 89
imp 37279 37293
imp 37294 89
imp 37295 89
imp 29016 37296
imp 37297 89
imp 37298 89
all 37299
imp 37300 89
imp 28939 37301
imp 37302 29049
imp 37303 89
imp 30980 2297
imp 37305 89
imp 37306 89
all 37307
imp 37308 89
imp 2262 28989
imp 28983 37310
imp 37311 89
imp 37309 37312
imp 37313 89
imp 37314 89
imp 2281 37315
imp 37316 89
imp 37317 89
imp 30964 37318
imp 37319 89
imp 37320 89
all 37321
imp 37322 89
imp 28939 37323
imp 37324 31005
imp 37325 89
imp 37326 3050
imp 37304 37327
imp 37277 37328
all 37329
all 37330
all 37331
imp 207 37332
imp 30329 37333
imp 29144 2977
imp 37335 89
imp 37336 89
all 37337
imp 37338 89
imp 2946 29159
imp 29153 37340
imp 37341 89
imp 37339 37342
imp 37343 89
imp 37344 89
imp 2975 37345
imp 37346 89
imp 37347 89
imp 29114 37348
imp 37349 89
imp 37350 89
all 37351
imp 37352 89
imp 29109 37353
imp 37354 29177
imp 37355 89
imp 29200 2999
imp 37357 89
imp 37358 89
all 37359
imp 37360 89
imp 2796 29159
imp 29153 37362
imp 37363 89
imp 37361 37364
imp 37365 89
imp 37366 89
imp 2997 37367
imp 37368 89
imp 37369 89
imp 29186 37370
imp 37371 89
imp 37372 89
all 37373
imp 37374 89
imp 29109 37375
imp 37376 29219
imp 37377 89
imp 29109 34146
imp 37379 31693
imp 37380 89
imp 37381 3050
imp 37378 37382
imp 37356 37383
all 37384
all 37385
all 37386
imp 207 37387
imp 1273 37388
all 37389
spec 3099 282 5791
spec 37390 876 37391
spec 37334 5 37392
mp 30298 37393 32520
= 0 5
spec 15892 5 15893
= 649 1542
imp 37397 89
all 37398
imp 37399 89
+ 1547 142
= 17 37401
imp 37402 89
all 37403
imp 37404 89
imp 37405 89
imp 37400 37406
imp 37407 89
imp 37408 89
imp 1539 37409
imp 37410 89
imp 37411 89
imp 262 37412
imp 37413 89
imp 37414 89
all 37415
imp 37416 89
imp 37417 89
all 37418
imp 37419 89
imp 17572 332
spec 3102 599 5791
spec 37421 5 37422
mp 37420 37423 5791
mp 328 37396 37424
mp 37395 37425 26492
intro 37426
mp 1273 37394 37427
spec 37249 127 37428
spec 37190 17 37429
spec 37129 142 37430
imp 34998 1267
imp 37432 89
imp 37433 89
all 37434
imp 37435 89
imp 37436 30245
imp 37437 89
imp 37438 89
imp 18020 37439
imp 37440 89
imp 37441 89
imp 34983 37442
imp 37443 89
imp 37444 89
all 37445
imp 37446 89
imp 2794 37447
imp 37448 37061
imp 37449 89
s 37036
+ 37451 1
= 37452 30595
imp 37453 89
all 37454
imp 37455 89
+ 30600 37036
= 17 37457
imp 37458 89
all 37459
imp 37460 89
imp 37461 89
imp 37456 37462
imp 37463 89
imp 37464 89
imp 30592 37465
imp 37466 89
imp 37467 89
imp 262 37468
imp 37469 89
imp 37470 89
all 37471
imp 37472 89
imp 37473 89
all 37474
imp 37475 89
= 649 30677
imp 37477 89
all 37478
imp 37479 89
+ 30682 142
= 17 37481
imp 37482 89
all 37483
imp 37484 89
imp 37485 89
imp 37480 37486
imp 37487 89
imp 37488 89
imp 30674 37489
imp 37490 89
imp 37491 89
imp 262 37492
imp 37493 89
imp 37494 89
all 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
imp 30702 119
imp 37500 37501
= 649 30802
imp 37503 89
all 37504
imp 37505 89
+ 30807 142
= 17 37507
imp 37508 89
all 37509
imp 37510 89
imp 37511 89
imp 37506 37512
imp 37513 89
imp 37514 89
imp 30799 37515
imp 37516 89
imp 37517 89
imp 262 37518
imp 37519 89
imp 37520 89
all 37521
imp 37522 89
imp 37523 89
all 37524
imp 37525 89
imp 30827 119
imp 37526 37527
all 37528
spec 1407 876 5791
spec 37529 1 37530
spec 37502 1216 37531
mp 30620 37532 5791
* 3435 127
s 37534
+ 37535 1
= 37536 30677
imp 37537 89
all 37538
imp 37539 89
+ 30682 37534
= 17 37541
imp 37542 89
all 37543
imp 37544 89
imp 37545 89
imp 37540 37546
imp 37547 89
imp 37548 89
imp 30674 37549
imp 37550 89
imp 37551 89
imp 262 37552
imp 37553 89
imp 37554 89
all 37555
imp 37556 89
imp 37557 89
all 37558
imp 37559 89
imp 17572 37560
spec 999 599 5791
spec 37561 5 37562
mp 37420 37563 5791
mp 37476 37533 37564
subst 37450 1 1216 37565 5791
mp 37033 37431 37566
mp 37004 37567 5791
mp 36981 37568 5791
subst 20235 28717 148 36944 37569
intro 37570
mp 4032 5791 5791
intro 37572
intro 37573
mp 36935 5791 37574
intro 37575
dne 37576
mp 4032 37571 37577
intro 37578
mp 30620 5791 5791
intro 37580
intro 37581
mp 36935 5791 37582
intro 37583
dne 37584
mp 30620 37579 37585
intro 37586
mp 36936 37587 5791
mp 36939 5791 37588
intro 37589
gen 37590
mp 36938 5791 37591
intro 37592
dne 37593
intro 37594
mp 3428 5791 5791
intro 37596
intro 37597
mp 3430 5791 37598
intro 37599
dne 37600
mp 3428 37595 37601
intro 37602
mp 3380 5791 5791
intro 37604
intro 37605
mp 3430 5791 37606
intro 37607
dne 37608
mp 3380 37603 37609
intro 37610
mp 3431 37611 5791
mp 36934 5791 37612
intro 37613
gen 37614
mp 3433 5791 37615
intro 37616
dne 37617
intro 37618
intro 37619
intro 37620
gen 37621
gen 37622
gen 37623
gen 37624
gen 37625
mp 3535 36933 37626
intro 37627
+ 3334 3329
+ 3336 3329
= 37629 37630
+ 599 1463
+ 37632 1434
+ 37633 18
+ 37634 1
+ 1471 777
+ 37636 606
+ 37637 1
= 37635 37638
= 37634 37637
imp 37639 37640
+ 606 1425
+ 37642 1463
+ 37643 2895
+ 37644 1
= 37645 8
= 37644 5
imp 37646 37647
all 37648
spec 40 3334 5791
spec 37649 3336 37650
spec 37641 3329 37651
+ 37634 4283
= 37653 1
+ 810 1463
+ 37655 1434
+ 37656 17
= 37657 1
+ 17779 1423
+ 37637 4283
= 37659 37660
refl 1423
law 37662
subst 29103 1423 3323 5791 37663
+ 1471 34360
+ 37665 1
= 37666 37660
refl 810
law 37668
subst 28933 810 3325 5791 37669
+ 37665 3323
= 37671 1
+ 606 1532
+ 599 37673
+ 142 37674
+ 127 37675
= 1 37660
= 37660 1
+ 37674 27276
+ 777 1471
+ 606 37680
+ 37681 27350
= 37682 1
+ 142 37673
+ 127 37684
+ 599 37685
+ 282 37680
+ 142 37687
+ 606 37688
= 37689 1
+ 599 37684
+ 127 37691
+ 606 37687
+ 142 37693
= 37694 143
+ 606 1625
+ 282 2797
= 37696 37697
spec 16684 142 16685
spec 37698 37673 37699
refl 37692
law 37701
subst 37695 37691 37675 37700 37702
+ 606 143
+ 142 2797
= 37704 37705
spec 16684 127 16685
spec 37706 37684 37707
subst 37690 37692 37676 37703 37708
+ 37673 27276
+ 599 37710
+ 37680 27350
+ 606 37712
= 37713 2797
= 37712 1
+ 142 1532
+ 127 37716
+ 606 37717
+ 282 1471
+ 142 37719
+ 777 37720
= 37721 1
+ 606 37716
+ 127 37723
+ 777 37719
+ 142 37725
= 37726 143
+ 777 1625
+ 282 4337
= 37728 37729
spec 27984 142 27985
spec 37730 1532 37731
refl 37724
law 37733
subst 37727 37723 37684 37732 37734
+ 777 143
+ 142 4337
= 37736 37737
spec 27984 127 27985
spec 37738 37716 37739
subst 37722 37724 37685 37735 37740
+ 1532 27276
+ 606 37742
+ 1471 27350
+ 777 37744
= 37745 4337
= 37744 1
+ 127 22398
+ 142 20880
= 37749 143
+ 1 1471
= 17779 37751
spec 15 1532 5791
spec 37752 142 37753
refl 37748
law 37755
subst 37750 22398 37716 37754 37756
+ 1471 143
+ 142 17779
= 37758 37759
+ 1434 8
+ 5 5313
= 37761 37762
all 37763
spec 34 1532 5791
spec 37764 127 37765
spec 37760 142 37766
subst 37747 37748 37717 37757 37767
refl 37743
law 37769
subst 37746 37742 37717 37768 37770
+ 37680 1
+ 777 17779
= 37772 37773
+ 27555 1
= 37775 27981
all 37776
spec 23 606 5791
spec 37777 1532 37778
spec 37774 27276 37779
subst 37715 37743 37718 37771 37780
subst 37715 37718 37685 37741 37781
refl 37711
law 37783
subst 37714 37710 37685 37782 37784
+ 37681 1
+ 606 37772
= 37786 37787
spec 16705 37673 16706
spec 37788 27276 37789
subst 37683 37711 37686 37785 37790
subst 37683 37686 37676 37709 37791
+ 37674 3329
+ 37681 4283
= 37794 37786
refl 37793
law 37796
subst 37795 3329 27276 27834 37797
= 37660 27838
= 37637 1
+ 37673 599
+ 37680 606
= 37802 1
+ 599 1532
+ 606 37804
+ 777 2797
+ 606 4337
= 37806 37807
spec 27984 599 27985
spec 37808 1532 37809
+ 606 34809
+ 1471 606
+ 777 37812
= 37813 4337
spec 37752 599 37753
refl 37811
law 37816
subst 37814 34809 37804 37815 37817
spec 37774 599 37779
subst 37803 37811 37805 37818 37819
subst 37803 37805 37674 37810 37820
= 37637 16729
spec 37752 606 37753
refl 3336
law 37824
subst 37822 3335 37673 37823 37825
subst 37800 37801 37674 37821 37826
refl 37630
law 37828
subst 37799 3336 37674 37827 37829
subst 37678 37793 37679 37798 37830
subst 37678 37679 37676 37792 37831
subst 37677 37630 37676 37832 37829
+ 37684 34078
+ 142 606
+ 37687 37835
= 37836 1
+ 127 37674
+ 142 37838
spec 27689 37674 27695
+ 37673 34078
+ 142 37841
+ 37680 37835
+ 282 37843
= 37844 1625
= 37843 1
+ 127 37804
+ 606 37847
+ 606 1471
+ 142 37849
+ 777 37850
= 37851 1
+ 127 37805
+ 777 37849
+ 142 37854
= 37855 143
refl 37853
law 37857
subst 37856 37805 37674 37810 37858
spec 37738 37804 37739
subst 37852 37853 37838 37859 37860
+ 1532 34078
+ 606 37862
+ 1471 37835
+ 777 37864
= 37865 4337
= 37864 1
+ 127 34809
+ 142 37812
= 37869 143
refl 37868
law 37871
subst 37870 34809 37804 37815 37872
spec 37760 599 37766
subst 37867 37868 37847 37873 37874
refl 37863
law 37876
subst 37866 37862 37847 37875 37877
spec 37774 34078 37779
subst 37846 37863 37848 37878 37879
subst 37846 37848 37838 37861 37880
refl 37842
law 37882
subst 37845 37841 37838 37881 37883
+ 37687 1
+ 282 37772
= 37885 37886
spec 27733 37673 27734
spec 37887 34078 37888
subst 37837 37842 37839 37884 37889
subst 37837 37839 37676 37840 37890
+ 37684 3325
+ 37687 3323
= 37893 37885
spec 16730 127 16731
refl 37892
law 37896
subst 37894 3325 34078 37895 37897
+ 1 3323
= 37671 37899
+ 1532 3323
= 37665 1
+ 1532 37835
+ 1471 33959
= 37904 1
+ 142 3335
+ 282 37636
= 37907 1625
refl 37906
law 37909
subst 37908 3335 37673 37823 37910
+ 1471 1625
+ 282 17779
= 37912 37913
spec 37764 142 37765
spec 37914 606 37915
subst 37905 37906 37684 37911 37916
= 37665 17779
spec 27570 142 27571
refl 37901
law 37920
subst 37918 3323 37835 37919 37921
subst 37902 37903 37684 37917 37922
+ 37901 3325
refl 37924
law 37925
subst 37900 37901 37684 37923 37926
subst 37672 37892 37834 37898 37927
subst 37672 37834 37676 37891 37928
subst 37672 37676 37630 37833 37929
subst 37667 3325 810 37670 37930
subst 37661 3323 1423 37664 37931
subst 37658 3321 37630 37932 5791
+ 18068 17
= 37653 37934
refl 777
law 37936
subst 28765 777 3327 5791 37937
+ 1417 1463
+ 37939 1434
+ 37940 17
= 37653 37941
subst 1243 17 3330 5791 16235
+ 282 19284
+ 142 37944
+ 127 37945
+ 5 37946
+ 1 37947
+ 282 3330
+ 37949 1434
+ 37950 1471
+ 37951 5
+ 4283 5
+ 599 37953
+ 37954 1463
+ 37955 1434
+ 37956 17
= 1 37957
= 37957 1
+ 1 37946
+ 37960 5
+ 599 19274
+ 282 37962
+ 142 37963
+ 5 37964
+ 37965 17
= 37966 1
+ 37946 5
+ 1 37968
+ 37964 17
+ 5 37970
= 37971 8
= 37970 1
+ 5 37945
+ 127 37974
+ 142 25
+ 17 143
= 37976 37977
spec 27183 5 27184
spec 37978 37945 37979
+ 37945 5
+ 127 37981
+ 37963 17
+ 142 37983
= 37984 143
= 37983 1
+ 5 37944
+ 142 37987
+ 282 25
+ 17 1625
= 37989 37990
spec 27693 5 27694
spec 37991 37944 37992
+ 37944 5
+ 142 37994
+ 37962 17
+ 282 37996
= 37997 1625
= 37996 1
+ 5 19284
+ 282 38000
+ 599 25
= 38002 31199
spec 28026 5 28027
spec 38003 19284 38004
+ 19284 5
+ 282 38006
+ 19274 17
+ 599 38008
= 38009 1417
= 38008 1
+ 5 1434
+ 1471 38012
+ 1434 25
+ 17 5313
= 38014 38015
+ 5 19287
= 19292 38017
all 38018
spec 34 1471 5791
spec 38019 5 38020
spec 38016 1434 38021
+ 1434 5
+ 1471 38023
+ 1434 18438
= 38025 5313
spec 19300 5 19301
refl 38024
law 38028
subst 38026 38023 38012 38027 38029
spec 19289 5 19296
subst 38011 38024 38013 38030 38031
subst 38011 38013 38000 38022 38032
refl 38007
law 38034
subst 38010 38006 38000 38033 38035
+ 37962 1
+ 599 19286
= 38037 38038
spec 16724 19284 16725
spec 38039 5 38040
subst 37999 38007 38001 38036 38041
subst 37999 38001 37987 38005 38042
refl 37995
law 38044
subst 37998 37994 37987 38043 38045
+ 37963 1
+ 282 38037
= 38047 38048
spec 27733 37944 27734
spec 38049 5 38050
subst 37986 37995 37988 38046 38051
subst 37986 37988 37974 37993 38052
refl 37982
law 38054
subst 37985 37981 37974 38053 38055
+ 37964 1
+ 142 38047
= 38057 38058
spec 27227 37945 27228
spec 38059 5 38060
subst 37973 37982 37975 38056 38061
subst 37973 37975 37947 37980 38062
refl 37969
law 38064
subst 37972 37968 37947 38063 38065
+ 37965 1
+ 5 38057
= 38067 38068
spec 22 37946 31139
spec 38069 5 38070
subst 37967 37969 37948 38066 38071
= 37957 42
= 37956 1
+ 142 3332
+ 127 38075
+ 1 38076
+ 38077 1471
+ 282 37632
+ 142 38079
+ 5 38080
+ 38081 1434
= 38082 1
+ 38076 1471
+ 1 38084
+ 38080 1434
+ 5 38086
= 38087 8
= 38086 1
+ 38075 1471
+ 127 38090
+ 38079 1434
+ 142 38092
= 38093 143
= 38092 1
+ 142 3333
+ 282 37633
= 38097 1625
= 37633 1
+ 282 11419
+ 599 1633
= 38101 1417
refl 38100
law 38103
subst 38102 11419 19284 19302 38104
+ 37632 1
+ 599 19287
= 38106 38107
spec 16724 1434 16725
spec 38108 1471 38109
subst 38099 38100 37944 38105 38110
refl 38096
law 38112
subst 38098 3333 37944 38111 38113
+ 38079 1
+ 282 38106
= 38115 38116
spec 27733 3332 27734
spec 38117 1471 38118
subst 38095 38096 37945 38114 38119
refl 38091
law 38121
subst 38094 38090 37945 38120 38122
+ 38080 1
+ 142 38115
= 38124 38125
spec 27227 38075 27228
spec 38126 1471 38127
subst 38089 38091 37946 38123 38128
refl 38085
law 38130
subst 38088 38084 37946 38129 38131
+ 38081 1
+ 5 38124
= 38133 38134
spec 22 38076 31139
spec 38135 1471 38136
subst 38083 38085 37960 38132 38137
= 37956 17770
= 37955 1
+ 127 27350
+ 1 38141
+ 38142 1434
+ 142 16715
+ 5 38144
+ 38145 1463
= 38146 1
+ 38141 1434
+ 1 38148
+ 38144 1463
+ 5 38150
= 38151 8
= 38150 1
+ 27350 1434
+ 127 38154
+ 16715 1463
+ 142 38156
= 38157 143
+ 16715 1
+ 282 1417
= 38159 38160
spec 27733 282 27734
spec 38161 1434 38162
refl 38155
law 38164
subst 38158 38154 38075 38163 38165
+ 38144 1
+ 142 38159
= 38167 38168
spec 27227 27350 27228
spec 38169 1434 38170
subst 38153 38155 38076 38166 38171
refl 38149
law 38173
subst 38152 38148 38076 38172 38174
+ 38145 1
+ 5 38167
= 38176 38177
spec 22 38141 31139
spec 38178 1434 38179
subst 38147 38149 38077 38175 38180
= 37955 18067
= 37954 1
+ 1 27276
+ 282 38184
+ 5 27350
+ 599 38186
= 38187 1
+ 282 27276
+ 1 38189
+ 599 27350
+ 5 38191
= 38192 8
= 38191 1
+ 127 4283
+ 142 1617
= 38196 143
refl 38195
law 38198
subst 38197 4283 27350 27384 38199
+ 599 143
+ 142 1417
= 38201 38202
spec 28026 127 28027
spec 38203 142 38204
subst 38194 38195 38141 38200 38205
refl 38190
law 38207
subst 38193 38189 38141 38206 38208
spec 28026 1 28027
spec 27692 27276 38210
subst 38188 38190 38142 38209 38211
= 37954 1417
= 37953 1
+ 27276 1
+ 27350 5
= 38216 1
+ 127 27260
spec 27183 1 27184
spec 33314 142 38219
+ 142 562
= 38221 143
spec 27832 1 27833
refl 27178
law 38224
subst 38222 143 27260 38223 38225
spec 32567 1 32568
subst 38217 27178 38218 38226 38227
subst 38217 38218 38184 38220 38228
= 37953 13
refl 3330
law 38231
subst 38230 3329 27276 27834 38232
subst 38214 38215 38184 38229 38233
refl 37949
law 38235
subst 38213 3330 38184 38234 38236
subst 38183 38185 38142 38212 38237
refl 37950
law 38239
subst 38182 37949 38142 38238 38240
subst 38140 38143 38077 38181 38241
refl 37951
law 38243
subst 38139 37950 38077 38242 38244
subst 38074 38078 37960 38138 38245
refl 37952
law 38247
subst 38073 37951 37960 38246 38248
subst 37959 37961 37948 38072 38249
subst 37958 37952 37948 38250 38248
+ 1 37987
+ 38252 27276
+ 17 37962
+ 5 38254
+ 38255 27350
= 38256 1
+ 37987 27276
+ 1 38258
+ 38254 27350
+ 5 38260
= 38261 8
= 38260 1
+ 37944 27276
+ 5 38264
+ 37962 27350
+ 17 38266
= 38267 25
= 38266 1
+ 142 19284
+ 127 38270
+ 282 38271
+ 282 19274
+ 142 38273
+ 599 38274
= 38275 1
+ 282 38270
+ 127 38277
+ 599 38273
+ 142 38279
= 38280 143
+ 599 1625
= 38282 38160
spec 28026 142 28027
spec 38283 19284 38284
refl 38278
law 38286
subst 38281 38277 37945 38285 38287
spec 38203 38270 38204
subst 38276 38278 37946 38288 38289
+ 19284 27276
+ 282 38291
+ 19274 27350
+ 599 38293
= 38294 1417
= 38293 1
+ 142 1434
+ 127 38297
+ 1471 38298
+ 282 1463
+ 142 38300
+ 1434 38301
= 38302 1
+ 1471 38297
+ 127 38304
+ 1434 38300
+ 142 38306
= 38307 143
+ 1434 1625
+ 282 5313
= 38309 38310
spec 38019 142 38020
spec 38311 1434 38312
refl 38305
law 38314
subst 38308 38304 38270 38313 38315
+ 1434 143
+ 142 5313
= 38317 38318
spec 38019 127 38020
spec 38319 38297 38320
subst 38303 38305 38271 38316 38321
+ 1434 27276
+ 1471 38323
+ 1463 27350
+ 1434 38325
= 38326 5313
= 38325 1
+ 127 18256
+ 1463 282
+ 142 38330
= 38331 143
spec 19300 142 19301
refl 38329
law 38334
subst 38332 18256 38297 38333 38335
+ 1463 143
+ 142 19287
= 38337 38338
+ 1425 8
+ 1425 1
+ 5 38341
= 38340 38342
all 38343
spec 34 1434 5791
spec 38344 127 38345
spec 38339 142 38346
subst 38328 38329 38298 38336 38347
refl 38324
law 38349
subst 38327 38323 38298 38348 38350
spec 19289 27276 19296
subst 38296 38324 38299 38351 38352
subst 38296 38299 38271 38322 38353
refl 38292
law 38355
subst 38295 38291 38271 38354 38356
spec 38039 27276 38040
subst 38269 38292 38272 38357 38358
subst 38269 38272 37946 38290 38359
refl 38265
law 38361
subst 38268 38264 37946 38360 38362
+ 38254 1
+ 17 38037
= 38364 38365
spec 31202 37944 31203
spec 38366 27276 38367
subst 38263 38265 37947 38363 38368
refl 38259
law 38370
subst 38262 38258 37947 38369 38371
+ 38255 1
+ 5 38364
= 38373 38374
spec 22 37987 31139
spec 38375 27276 38376
subst 38257 38259 37948 38372 38377
+ 38252 3329
+ 38255 4283
= 38380 38373
refl 38379
law 38382
subst 38381 3329 27276 27834 38383
= 37653 27838
= 37634 1
+ 37944 13
+ 37962 31108
= 38388 1
+ 1 38000
+ 282 38390
+ 17 19274
+ 5 38392
+ 599 38393
= 38394 1
+ 1 38001
+ 599 38392
+ 5 38397
= 38398 8
refl 38396
law 38400
subst 38399 38001 37987 38005 38401
spec 27692 38000 38210
subst 38395 38396 38252 38402 38403
+ 19284 13
+ 282 38405
+ 19274 31108
+ 599 38407
= 38408 1417
= 38407 1
+ 1 38012
+ 1471 38411
+ 17 1463
+ 5 38413
+ 1434 38414
= 38415 1
+ 1 38013
+ 1434 38413
+ 5 38418
= 38419 8
refl 38417
law 38421
subst 38420 38013 38000 38022 38422
spec 38019 1 38020
spec 37763 38012 38424
subst 38416 38417 38390 38423 38425
+ 1434 13
+ 1471 38427
+ 1463 31108
+ 1434 38429
= 38430 5313
= 38429 1
+ 1 38023
+ 5 18438
= 38434 8
refl 38433
law 38436
subst 38435 38023 38012 38027 38437
spec 38344 1 38345
spec 38018 5 38439
subst 38432 38433 38411 38438 38440
refl 38428
law 38442
subst 38431 38427 38411 38441 38443
spec 19289 13 19296
subst 38410 38428 38412 38444 38445
subst 38410 38412 38390 38426 38446
refl 38406
law 38448
subst 38409 38405 38390 38447 38449
spec 38039 13 38040
subst 38389 38406 38391 38450 38451
subst 38389 38391 38252 38404 38452
+ 37944 8
+ 37962 18
= 38455 38037
refl 38454
law 38457
subst 38456 8 13 31175 38458
+ 1 18
= 37634 38460
refl 3334
law 38462
subst 38461 3333 37944 38111 38463
subst 38386 38454 38387 38459 38464
subst 38386 38387 38252 38453 38465
refl 37629
law 38467
subst 38385 3334 38252 38466 38468
subst 37654 38379 38253 38384 38469
subst 37654 38253 37948 38378 38470
subst 37654 37948 37952 38251 38471
subst 37942 3330 17 37943 38472
subst 37935 3327 777 37938 38473
subst 37654 3319 37630 37933 38474
mp 37631 37652 38475
intro 38476
intro 38477
intro 38478
intro 38479
intro 38480
gen 38481
gen 38482
gen 38483
gen 38484
gen 38485
gen 38486
gen 38487
gen 38488
gen 38489
gen 38490
gen 38491
gen 38492
gen 38493
gen 38494
mp 3356 37628 38495
intro 38496
imp 3380 3492
imp 38498 89
imp 38499 89
all 38500
imp 26442 89
all 38502
imp 38503 89
imp 3073 38504
imp 38505 3087
imp 38506 89
imp 38507 20235
imp 36981 38508
imp 30232 1168
imp 38510 89
imp 38511 89
all 38512
imp 38513 89
imp 38514 37111
imp 38515 89
imp 38516 89
imp 2121 38517
imp 38518 89
imp 38519 89
imp 30202 38520
imp 38521 89
imp 38522 89
all 38523
imp 38524 89
imp 2794 38525
imp 38526 30260
imp 38527 89
imp 37125 119
imp 38528 38529
all 38530
spec 3231 1 5791
spec 3230 142 38532
spec 38531 127 38533
spec 38509 17 38534
imp 36960 1267
imp 38536 89
imp 38537 89
all 38538
imp 38539 89
imp 38540 3633
imp 38541 89
imp 38542 89
imp 18020 38543
imp 38544 89
imp 38545 89
imp 36945 38546
imp 38547 89
imp 38548 89
all 38549
imp 38550 89
imp 3073 38551
imp 38552 36979
imp 38553 89
imp 17625 2592
imp 1567 38555
= 649 7132
imp 38557 89
all 38558
imp 38559 89
+ 7137 142
= 17 38561
imp 38562 89
all 38563
imp 38564 89
imp 38565 89
imp 38560 38566
imp 38567 89
imp 38568 89
imp 17561 38569
imp 38570 89
imp 38571 89
imp 262 38572
imp 38573 89
imp 38574 89
all 38575
imp 38576 89
imp 38577 89
all 38578
imp 38579 89
imp 17572 119
imp 38580 38581
all 38582
spec 1407 282 5791
spec 38583 5 38584
spec 38556 1 38585
mp 1602 38586 5791
mp 3380 38587 5791
subst 38554 5 1 38588 5791
mp 3428 38535 38589
mp 3491 38590 5791
intro 38591
mp 3491 5791 5791
intro 38593
intro 38594
mp 38498 5791 38595
intro 38596
dne 38597
mp 3491 38592 38598
intro 38599
mp 38498 5791 37606
intro 38601
dne 38602
mp 3380 38600 38603
intro 38604
mp 38499 38605 5791
mp 28321 5791 38606
intro 38607
gen 38608
mp 38501 5791 38609
intro 38610
dne 38611
intro 38612
mp 3277 5791 5791
intro 38614
intro 38615
mp 3279 5791 38616
intro 38617
dne 38618
mp 3277 38613 38619
intro 38620
mp 3243 5791 5791
intro 38622
intro 38623
mp 3279 5791 38624
intro 38625
dne 38626
mp 3243 38621 38627
intro 38628
mp 3280 38629 5791
mp 37 5791 38630
intro 38631
gen 38632
mp 3282 5791 38633
intro 38634
dne 38635
intro 38636
intro 38637
gen 38638
gen 38639
gen 38640
gen 38641
mp 3316 38497 38642
intro 38643
mp 3223 5791 5791
intro 38645
intro 38646
mp 3225 5791 38647
intro 38648
dne 38649
mp 1289 38650 5791
subst 4088 1 0 38651 16663
mp 1290 5791 5791
intro 38653
intro 38654
mp 3204 5791 38655
intro 38656
dne 38657
mp 1289 38658 5791
subst 2592 0 1 38652 38659
mp 119 5791 38660
intro 38661
imp 2095 2999
imp 38663 89
imp 38664 89
all 38665
imp 38666 89
imp 2796 2068
imp 2030 38668
imp 38669 89
imp 38667 38670
imp 38671 89
imp 38672 89
imp 2803 38673
imp 38674 89
imp 38675 89
imp 3251 38676
imp 38677 89
imp 38678 89
all 38679
imp 38680 89
imp 2060 2999
imp 38682 89
imp 38683 89
all 38684
imp 38685 89
imp 38686 38670
imp 38687 89
imp 38688 89
imp 3861 38689
imp 38690 89
imp 38691 89
imp 3161 38692
imp 38693 89
imp 38694 89
all 38695
imp 38696 89
imp 38697 2592
imp 38681 38698
imp 4151 15584
imp 38700 89
imp 38701 89
all 38702
imp 38703 89
imp 15590 2307
imp 2261 38705
imp 38706 89
imp 38704 38707
imp 38708 89
imp 38709 89
imp 34180 38710
imp 38711 89
imp 38712 89
imp 4137 38713
imp 38714 89
imp 38715 89
all 38716
imp 38717 89
imp 2295 15584
imp 38719 89
imp 38720 89
all 38721
imp 38722 89
imp 38723 38707
imp 38724 89
imp 38725 89
imp 15568 38726
imp 38727 89
imp 38728 89
imp 2280 38729
imp 38730 89
imp 38731 89
all 38732
imp 38733 89
imp 38734 119
imp 38718 38735
all 38736
imp 2873 1168
imp 38738 89
imp 38739 89
all 38740
imp 38741 89
imp 1178 2883
imp 2783 38743
imp 38744 89
imp 38742 38745
imp 38746 89
imp 38747 89
imp 2121 38748
imp 38749 89
imp 38750 89
imp 2858 38751
imp 38752 89
imp 38753 89
all 38754
imp 38755 89
imp 3033 1168
imp 38757 89
imp 38758 89
all 38759
imp 38760 89
imp 38761 38745
imp 38762 89
imp 38763 89
imp 1136 38764
imp 38765 89
imp 38766 89
imp 3019 38767
imp 38768 89
imp 38769 89
all 38770
imp 38771 89
imp 38772 119
imp 38756 38773
all 38774
all 38775
spec 3182 17 5791
spec 38776 127 38777
spec 38737 5 38778
spec 38699 1 38779
mp 3203 5791 5791
intro 38781
intro 38782
mp 3204 5791 38783
intro 38784
dne 38785
mp 1249 38786 5791
mp 3202 38780 38787
mp 3222 5791 5791
intro 38789
intro 38790
mp 3225 5791 38791
intro 38792
dne 38793
mp 1249 38794 5791
mp 3221 38788 38795
mp 119 5791 38796
intro 38797
mp 1289 38662 38798
intro 38799
dne 38800
intro 38801
intro 38802
gen 38803
gen 38804
gen 38805
gen 38806
mp 3232 38644 38807
intro 38808
imp 4151 2297
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
imp 38814 2310
imp 38815 89
imp 38816 89
imp 2859 38817
imp 38818 89
imp 38819 89
imp 4137 38820
imp 38821 89
imp 38822 89
all 38823
= 2136 282
imp 38825 89
imp 2250 38826
imp 38827 89
imp 38828 89
all 38829
imp 38830 89
= 2263 17
imp 38832 89
all 38833
imp 38834 89
imp 38835 89
imp 2262 38836
imp 2261 38837
imp 38838 89
imp 38831 38839
imp 38840 89
imp 38841 89
imp 2220 38842
imp 38843 89
imp 38844 89
imp 2219 38845
imp 38846 89
imp 2833 2999
imp 38848 89
imp 38849 89
all 38850
imp 38851 89
imp 38852 3007
imp 38853 89
imp 38854 89
imp 2803 38855
imp 38856 89
imp 38857 89
imp 2802 38858
imp 38859 89
imp 38860 28346
imp 36801 38861
= 3743 606
imp 38863 89
imp 34998 38864
imp 38865 89
imp 38866 89
all 38867
imp 38868 89
= 27373 142
imp 38870 89
all 38871
imp 38872 89
imp 38873 89
imp 15590 38874
imp 28582 38875
imp 38876 89
imp 38869 38877
imp 38878 89
imp 38879 89
imp 34984 38880
imp 38881 89
imp 38882 89
imp 34983 38883
imp 38884 89
imp 33677 28359
imp 38885 38886
all 38887
imp 4980 5005
imp 31291 34232
imp 38890 89
imp 38891 89
all 38892
imp 38893 89
imp 38894 34245
imp 38895 89
imp 38896 89
imp 38889 38897
imp 38898 89
imp 38899 89
imp 31277 38900
imp 38901 89
imp 33736 28377
imp 38902 38903
all 38904
all 38905
imp 28806 34312
imp 38907 89
imp 38908 89
all 38909
imp 38910 89
imp 38911 34325
imp 38912 89
imp 38913 89
imp 27417 38914
imp 38915 89
imp 38916 89
imp 28776 38917
imp 38918 89
= 64 810
imp 38920 89
imp 30849 38921
imp 38922 89
imp 38923 89
all 38924
imp 38925 89
imp 34309 28821
imp 28815 38927
imp 38928 89
imp 38926 38929
imp 38930 89
imp 38931 89
imp 27043 38932
imp 38933 89
imp 38934 89
imp 30833 38935
imp 38936 89
imp 38937 2319
imp 38919 38938
all 38939
all 38940
all 38941
imp 28974 2252
imp 38943 89
imp 38944 89
all 38945
imp 38946 89
imp 2262 34427
imp 28983 38948
imp 38949 89
imp 38947 38950
imp 38951 89
imp 38952 89
imp 2220 38953
imp 38954 89
imp 38955 89
imp 28944 38956
imp 38957 89
imp 37320 2319
imp 38958 38959
all 38960
all 38961
all 38962
all 38963
spec 2326 282 5791
spec 38964 142 38965
spec 38942 127 38966
spec 38906 5 38967
spec 38888 17 38968
spec 38862 1 38969
mp 38847 38970 5791
mp 38822 38971 5791
mp 28321 5791 38972
intro 38973
gen 38974
mp 38824 5791 38975
intro 38976
dne 38977
mp 37 5791 38978
intro 38979
gen 38980
mp 3159 5791 38981
intro 38982
dne 38983
intro 38984
intro 38985
gen 38986
gen 38987
gen 38988
gen 38989
mp 3183 38809 38990
intro 38991
imp 3243 89
all 38993
spec 1003 127 5791
imp 1242 89
all 38996
spec 1003 17 5791
= 0 142
imp 38999 89
= 2 282
imp 39001 89
all 39002
imp 39003 89
spec 28280 142 28281
spec 112 142 5791
mp 39004 39005 39006
spec 37421 17 37422
mp 1567 39008 5791
mp 580 16201 39009
mp 16200 39010 16236
intro 39011
= 82 0
subst 3381 142 0 5791 16247
* 69 0
= 39015 1
* 64 0
mul0 64
law 39018
* 1 0
= 39015 39020
* 59 0
refl 39022
law 39023
subst 39021 59 64 34941 39024
subst 39016 39017 0 39019 39025
subst 39013 0 142 39014 39026
* 69 282
= 1 39028
= 5124 606
imp 39030 89
all 39031
imp 39032 89
imp 39033 2795
= 2797 777
imp 39035 89
all 39036
imp 39037 89
+ 1423 127
= 39039 1532
imp 4734 939
all 39041
all 39042
= 1433 4740
imp 39044 89
all 39045
imp 39046 89
+ 4745 282
= 17 39048
imp 39049 89
all 39050
imp 39051 89
imp 39052 89
imp 39047 39053
imp 39054 89
imp 39055 89
imp 39043 39056
imp 39057 89
imp 39058 89
imp 262 39059
imp 39060 89
imp 39061 89
all 39062
imp 39063 89
imp 39064 89
all 39065
imp 39066 89
= 649 1437
imp 39068 89
all 39069
imp 39070 89
+ 1442 142
= 17 39072
imp 39073 89
all 39074
imp 39075 89
imp 39076 89
imp 39071 39077
imp 39078 89
imp 39079 89
imp 1432 39080
imp 39081 89
imp 39082 89
imp 262 39083
imp 39084 89
imp 39085 89
all 39086
imp 39087 89
imp 39088 89
all 39089
imp 39090 89
* 59 810
= 39092 17
imp 39093 89
imp 1242 39094
imp 39095 89
imp 39096 89
imp 39091 39097
imp 39098 89
imp 39099 89
imp 39067 39100
imp 39101 89
imp 39102 89
imp 39040 39103
imp 39104 89
imp 39105 89
all 39106
imp 39107 89
imp 39108 89
all 39109
imp 39110 89
imp 39111 89
all 39112
imp 39113 89
imp 39114 89
all 39115
imp 39116 89
imp 39038 39117
imp 39118 89
imp 39034 39119
imp 39120 89
= 1949 606
= 5058 7132
imp 39123 89
all 39124
imp 39125 89
+ 7137 599
= 17 39127
imp 39128 89
all 39129
imp 39130 89
imp 39131 89
imp 39126 39132
imp 39133 89
imp 39134 89
imp 17561 39135
imp 39136 89
imp 39137 89
imp 262 39138
imp 39139 89
imp 39140 89
all 39141
imp 39142 89
imp 39143 89
all 39144
imp 39145 89
* 70 282
= 39147 127
imp 3243 39148
imp 1567 39149
imp 39146 39150
imp 39122 39151
imp 39121 39152
= 21283 777
imp 39154 89
all 39155
imp 39156 89
imp 39157 5005
= 4337 810
imp 39159 89
all 39160
imp 39161 89
= 22608 1471
imp 4632 939
all 39164
all 39165
= 1433 4638
imp 39167 89
all 39168
imp 39169 89
+ 4643 282
= 17 39171
imp 39172 89
all 39173
imp 39174 89
imp 39175 89
imp 39170 39176
imp 39177 89
imp 39178 89
imp 39166 39179
imp 39180 89
imp 39181 89
imp 262 39182
imp 39183 89
imp 39184 89
all 39185
imp 39186 89
imp 39187 89
all 39188
imp 39189 89
= 649 4740
imp 39191 89
all 39192
imp 39193 89
+ 4745 142
= 17 39195
imp 39196 89
all 39197
imp 39198 89
imp 39199 89
imp 39194 39200
imp 39201 89
imp 39202 89
imp 39043 39203
imp 39204 89
imp 39205 89
imp 262 39206
imp 39207 89
imp 39208 89
all 39209
imp 39210 89
imp 39211 89
all 39212
imp 39213 89
* 59 1423
= 39215 17
imp 39216 89
imp 1242 39217
imp 39218 89
imp 39219 89
imp 39214 39220
imp 39221 89
imp 39222 89
imp 39190 39223
imp 39224 89
imp 39225 89
imp 39163 39226
imp 39227 89
imp 39228 89
all 39229
imp 39230 89
imp 39231 89
all 39232
imp 39233 89
imp 39234 89
all 39235
imp 39236 89
imp 39237 89
all 39238
imp 39239 89
imp 39162 39240
imp 39241 89
imp 39158 39242
imp 39243 89
= 3754 777
= 1410 1679
imp 39246 89
all 39247
imp 39248 89
+ 1684 606
= 17 39250
imp 39251 89
all 39252
imp 39253 89
imp 39254 89
imp 39249 39255
imp 39256 89
imp 39257 89
imp 1676 39258
imp 39259 89
imp 39260 89
imp 262 39261
imp 39262 89
imp 39263 89
all 39264
imp 39265 89
imp 39266 89
all 39267
imp 39268 89
* 59 599
= 39270 142
imp 3380 39271
imp 38580 39272
imp 39269 39273
imp 39245 39274
imp 39244 39275
all 39276
= 21531 810
imp 39278 89
all 39279
imp 39280 89
imp 39281 4980
= 25225 1423
imp 39283 89
all 39284
imp 39285 89
= 18070 1434
= 1433 4523
imp 39288 89
all 39289
imp 39290 89
+ 4528 282
= 17 39292
imp 39293 89
all 39294
imp 39295 89
imp 39296 89
imp 39291 39297
imp 39298 89
imp 39299 89
imp 22877 39300
imp 39301 89
imp 39302 89
imp 262 39303
imp 39304 89
imp 39305 89
all 39306
imp 39307 89
imp 39308 89
all 39309
imp 39310 89
= 649 4638
imp 39312 89
all 39313
imp 39314 89
+ 4643 142
= 17 39316
imp 39317 89
all 39318
imp 39319 89
imp 39320 89
imp 39315 39321
imp 39322 89
imp 39323 89
imp 39166 39324
imp 39325 89
imp 39326 89
imp 262 39327
imp 39328 89
imp 39329 89
all 39330
imp 39331 89
imp 39332 89
all 39333
imp 39334 89
* 59 1532
= 39336 17
imp 39337 89
imp 1242 39338
imp 39339 89
imp 39340 89
imp 39335 39341
imp 39342 89
imp 39343 89
imp 39311 39344
imp 39345 89
imp 39346 89
imp 39287 39347
imp 39348 89
imp 39349 89
all 39350
imp 39351 89
imp 39352 89
all 39353
imp 39354 89
imp 39355 89
all 39356
imp 39357 89
imp 39358 89
all 39359
imp 39360 89
imp 39286 39361
imp 39362 89
imp 39282 39363
imp 39364 89
= 1938 810
= 1433 1474
imp 39367 89
all 39368
imp 39369 89
+ 1479 282
= 17 39371
imp 39372 89
all 39373
imp 39374 89
imp 39375 89
imp 39370 39376
imp 39377 89
imp 39378 89
imp 1470 39379
imp 39380 89
imp 39381 89
imp 262 39382
imp 39383 89
imp 39384 89
all 39385
imp 39386 89
imp 39387 89
all 39388
imp 39389 89
imp 17625 1706
imp 1704 39391
imp 39390 39392
imp 39366 39393
imp 39365 39394
all 39395
all 39396
= 5590 1423
imp 39398 89
all 39399
imp 39400 89
imp 39401 5503
= 25273 1532
imp 39403 89
all 39404
imp 39405 89
+ 1434 127
= 39407 1463
= 1433 4601
imp 39409 89
all 39410
imp 39411 89
+ 4606 282
= 17 39413
imp 39414 89
all 39415
imp 39416 89
imp 39417 89
imp 39412 39418
imp 39419 89
imp 39420 89
imp 4598 39421
imp 39422 89
imp 39423 89
imp 262 39424
imp 39425 89
imp 39426 89
all 39427
imp 39428 89
imp 39429 89
all 39430
imp 39431 89
= 649 4523
imp 39433 89
all 39434
imp 39435 89
+ 4528 142
= 17 39437
imp 39438 89
all 39439
imp 39440 89
imp 39441 89
imp 39436 39442
imp 39443 89
imp 39444 89
imp 22877 39445
imp 39446 89
imp 39447 89
imp 262 39448
imp 39449 89
imp 39450 89
all 39451
imp 39452 89
imp 39453 89
all 39454
imp 39455 89
* 59 1471
= 39457 17
imp 39458 89
imp 1242 39459
imp 39460 89
imp 39461 89
imp 39456 39462
imp 39463 89
imp 39464 89
imp 39432 39465
imp 39466 89
imp 39467 89
imp 39408 39468
imp 39469 89
imp 39470 89
all 39471
imp 39472 89
imp 39473 89
all 39474
imp 39475 89
imp 39476 89
all 39477
imp 39478 89
imp 39479 89
all 39480
imp 39481 89
imp 39406 39482
imp 39483 89
imp 39402 39484
imp 39485 89
imp 1242 1501
imp 1499 39487
imp 1462 39488
imp 1424 39489
imp 39486 39490
all 39491
all 39492
all 39493
= 4901 1532
imp 39495 89
all 39496
imp 39497 89
imp 39498 1415
= 25323 1471
imp 39500 89
all 39501
imp 39502 89
+ 1463 127
= 39504 1425
= 1433 4448
imp 39506 89
all 39507
imp 39508 89
+ 4453 282
= 17 39510
imp 39511 89
all 39512
imp 39513 89
imp 39514 89
imp 39509 39515
imp 39516 89
imp 39517 89
imp 4444 39518
imp 39519 89
imp 39520 89
imp 262 39521
imp 39522 89
imp 39523 89
all 39524
imp 39525 89
imp 39526 89
all 39527
imp 39528 89
= 649 4601
imp 39530 89
all 39531
imp 39532 89
+ 4606 142
= 17 39534
imp 39535 89
all 39536
imp 39537 89
imp 39538 89
imp 39533 39539
imp 39540 89
imp 39541 89
imp 4598 39542
imp 39543 89
imp 39544 89
imp 262 39545
imp 39546 89
imp 39547 89
all 39548
imp 39549 89
imp 39550 89
all 39551
imp 39552 89
imp 39553 1505
imp 39554 89
imp 39555 89
imp 39529 39556
imp 39557 89
imp 39558 89
imp 39505 39559
imp 39560 89
imp 39561 89
all 39562
imp 39563 89
imp 39564 89
all 39565
imp 39566 89
imp 39567 89
all 39568
imp 39569 89
imp 39570 89
all 39571
imp 39572 89
imp 39503 39573
imp 39574 89
imp 39499 39575
imp 39576 89
imp 39091 1605
imp 39067 39578
imp 39040 39579
imp 39577 39580
all 39581
all 39582
all 39583
all 39584
= 5520 599
imp 39586 89
all 39587
imp 39588 89
imp 39589 1415
= 1417 1434
imp 39591 89
all 39592
imp 39593 89
= 1422 4420
= 1433 5367
imp 39596 89
all 39597
imp 39598 89
+ 5372 282
= 17 39600
imp 39601 89
all 39602
imp 39603 89
imp 39604 89
imp 39599 39605
imp 39606 89
imp 39607 89
imp 5364 39608
imp 39609 89
imp 39610 89
imp 262 39611
imp 39612 89
imp 39613 89
all 39614
imp 39615 89
imp 39616 89
all 39617
imp 39618 89
imp 39619 1508
imp 39620 89
imp 39621 89
imp 39595 39622
imp 39623 89
imp 39624 89
all 39625
imp 39626 89
imp 39627 89
all 39628
imp 39629 89
imp 39630 89
all 39631
imp 39632 89
imp 39633 89
all 39634
imp 39635 89
imp 39594 39636
imp 39637 89
imp 39590 39638
imp 39639 89
= 1530 1471
imp 39190 1606
imp 39641 39642
imp 39640 39643
all 39644
all 39645
all 39646
all 39647
all 39648
spec 1615 599 5791
spec 39649 282 39650
spec 39585 142 39651
spec 39494 127 39652
spec 39397 17 39653
spec 39277 5 39654
spec 39153 1 39655
mp 1529 39656 5791
mp 1531 39657 5791
mp 1567 39658 5791
mp 1602 39659 5791
mp 1242 39660 5791
refl 1603
law 39662
subst 39029 1603 17 39661 39663
subst 19602 1603 0 39027 39664
mp 1028 39012 39665
intro 39666
subst 206 0 142 5791 28286
mp 1415 39667 39668
intro 39669
mp 39000 39007 39670
mp 31748 5791 39671
intro 39672
gen 39673
mp 38997 38998 39674
intro 39675
dne 39676
mp 447 5791 39677
intro 39678
gen 39679
mp 38994 38995 39680
intro 39681
dne 39682
mp 580 5791 39683
intro 39684
gen 39685
mp 38994 38995 39686
intro 39687
dne 39688
mp 328 5791 39689
intro 39690
gen 39691
mp 461 5791 39692
intro 39693
dne 39694
intro 39695
intro 39696
gen 39697
gen 39698
gen 39699
mp 3141 38992 39700
intro 39701
imp 1354 332
all 39703
imp 3102 39704
all 39705
imp 1328 332
all 39707
ind 3102
spec 1329 1 5791
mp 1328 39710 5791
subst 4088 1 51 39711 16663
spec 323 0 5791
subst 332 51 1 39712 39713
intro 39714
gen 39715
mp 39708 39709 39716
imp 35153 939
all 39718
all 39719
imp 39720 35173
imp 39721 89
imp 39722 89
imp 262 39723
imp 39724 89
imp 39725 89
all 39726
imp 39727 89
imp 39728 89
all 39729
imp 39730 89
= 5 391
imp 39732 89
imp 1242 39733
imp 39734 89
imp 39735 89
all 39736
imp 39737 89
imp 39731 39738
spec 1378 5 5791
spec 39739 1 39740
mp 1354 39741 5791
subst 1123 5 1369 5791 17882
= 319 386
imp 39744 89
all 39745
imp 39746 89
= 319 648
imp 39748 89
all 39749
imp 39750 89
= 319 655
imp 39752 89
all 39753
imp 39754 89
imp 332 39755
imp 39751 39756
spec 339 183 5791
spec 39757 1 39758
spec 323 17 5791
mp 39747 39759 39760
imp 1242 332
spec 39762 1 5791
mp 1368 39763 5791
mp 332 39761 39764
subst 332 1369 5 39743 39765
intro 39766
mp 1370 5791 5791
intro 39768
intro 39769
mp 1372 5791 39770
intro 39771
dne 39772
mp 1370 39767 39773
intro 39774
mp 1368 5791 5791
intro 39776
intro 39777
mp 1372 5791 39778
intro 39779
dne 39780
mp 1368 39775 39781
intro 39782
mp 1373 39783 5791
mp 328 5791 39784
intro 39785
gen 39786
mp 1375 39742 39787
intro 39788
dne 39789
intro 39790
gen 39791
intro 39792
gen 39793
mp 39706 39717 39794
mp 3103 39702 39795
intro 39796
= 1 18
= 13 0
mp 3081 5791 5791
intro 39800
intro 39801
mp 3083 5791 39802
intro 39803
dne 39804
mp 3075 39805 5791
subst 1123 5 0 39806 17882
= 2 0
mp 3086 5791 5791
intro 39809
intro 39810
mp 3088 5791 39811
intro 39812
dne 39813
mp 3075 39814 5791
subst 4088 1 0 39815 16663
add0 0
law 39817
subst 39808 0 1 39816 39818
subst 39799 0 5 39807 39819
refl 8
law 39821
subst 39798 8 0 39820 39822
mp 3076 5791 5791
intro 39824
intro 39825
mp 3078 5791 39826
intro 39827
dne 39828
mp 3075 39829 5791
subst 19602 0 8 39823 39830
mp 3050 5791 39831
intro 39832
imp 33583 1415
imp 37079 33586
imp 39835 89
imp 39836 89
all 39837
imp 39838 89
imp 33592 30242
imp 28582 39840
imp 39841 89
imp 39839 39842
imp 39843 89
imp 39844 89
imp 39834 39845
imp 39846 89
imp 39847 89
imp 37064 39848
imp 39849 89
imp 39850 89
all 39851
imp 39852 89
imp 33898 15584
imp 39854 89
imp 39855 89
all 39856
imp 39857 89
imp 39858 33669
imp 39859 89
imp 39860 89
imp 36807 39861
imp 39862 89
imp 39863 89
imp 33882 39864
imp 39865 89
imp 39866 89
all 39867
imp 39868 89
imp 30290 2999
imp 39870 89
imp 39871 89
all 39872
imp 39873 89
imp 2796 30242
imp 28582 39875
imp 39876 89
imp 39874 39877
imp 39878 89
imp 39879 89
imp 3861 39880
imp 39881 89
imp 39882 89
imp 30274 39883
imp 39884 89
imp 39885 89
all 39886
imp 39887 89
= 127 25
imp 39888 39889
imp 39869 39890
imp 39853 39891
= 4103 0
imp 39893 2795
= 64 3596
imp 39895 89
imp 29290 39896
imp 39897 89
imp 39898 89
all 39899
imp 39900 89
imp 39893 89
imp 39902 28642
imp 28637 39903
imp 39904 89
imp 39901 39905
imp 39906 89
imp 39907 89
imp 39894 39908
imp 39909 89
imp 39910 89
imp 29276 39911
imp 39912 89
imp 39913 89
all 39914
imp 39915 89
imp 28628 16543
imp 39917 89
imp 39918 89
all 39919
imp 39920 89
imp 39921 33728
imp 39922 89
imp 39923 89
imp 27006 39924
imp 39925 89
imp 39926 89
imp 28598 39927
imp 39928 89
imp 39929 89
all 39930
imp 39931 89
imp 30722 15584
imp 39933 89
imp 39934 89
all 39935
imp 39936 89
imp 15590 28642
imp 28637 39938
imp 39939 89
imp 39937 39940
imp 39941 89
imp 39942 89
imp 15568 39943
imp 39944 89
imp 39945 89
imp 30708 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
= 142 8
imp 39951 39952
imp 39932 39953
imp 39916 39954
all 39955
= 3596 0
imp 39957 1135
= 64 4095
imp 39959 89
imp 28806 39960
imp 39961 89
imp 39962 89
all 39963
imp 39964 89
imp 39957 89
imp 39966 28821
imp 28815 39967
imp 39968 89
imp 39965 39969
imp 39970 89
imp 39971 89
imp 39958 39972
imp 39973 89
imp 39974 89
imp 28776 39975
imp 39976 89
imp 39977 89
all 39978
imp 39979 89
imp 5503 1028
imp 28862 38921
imp 39982 89
imp 39983 89
all 39984
imp 39985 89
imp 39986 38929
imp 39987 89
imp 39988 89
imp 39981 39989
imp 39990 89
imp 39991 89
imp 28848 39992
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
imp 30849 16543
imp 39998 89
imp 39999 89
all 40000
imp 40001 89
imp 16549 28821
imp 28815 40003
imp 40004 89
imp 40002 40005
imp 40006 89
imp 40007 89
imp 16541 40008
imp 40009 89
imp 40010 89
imp 30833 40011
imp 40012 89
imp 40013 89
all 40014
imp 40015 89
imp 40016 3050
imp 39997 40017
imp 39980 40018
all 40019
all 40020
= 25262 0
imp 40022 1135
= 64 25306
imp 40024 89
imp 28974 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 40022 89
imp 40031 28989
imp 28983 40032
imp 40033 89
imp 40030 40034
imp 40035 89
imp 40036 89
imp 40023 40037
imp 40038 89
imp 40039 89
imp 28944 40040
imp 40041 89
imp 40042 89
all 40043
imp 40044 89
imp 4783 1028
= 64 1423
imp 40047 89
imp 29030 40048
imp 40049 89
imp 40050 89
all 40051
imp 40052 89
imp 34414 28989
imp 28983 40054
imp 40055 89
imp 40053 40056
imp 40057 89
imp 40058 89
imp 40046 40059
imp 40060 89
imp 40061 89
imp 29016 40062
imp 40063 89
imp 40064 89
all 40065
imp 40066 89
imp 37323 3050
imp 40067 40068
imp 40045 40069
all 40070
all 40071
all 40072
imp 207 40073
imp 2796 40074
imp 2794 40075
imp 34146 3050
imp 37375 40077
imp 37353 40078
all 40079
all 40080
all 40081
imp 207 40082
imp 1273 40083
imp 28593 40084
all 40085
spec 3061 282 5791
spec 40086 142 40087
spec 40076 127 40088
mp 3073 40089 5791
mp 2262 40090 5791
mp 1178 40091 5791
spec 40021 17 40092
spec 39956 5 40093
spec 39892 1 40094
mp 3074 5791 5791
intro 40096
intro 40097
mp 3078 5791 40098
intro 40099
dne 40100
mp 3073 40101 5791
mp 2996 40095 40102
mp 3080 5791 5791
intro 40104
intro 40105
mp 3083 5791 40106
intro 40107
dne 40108
mp 3073 40109 5791
mp 3018 40103 40110
mp 3085 5791 5791
intro 40112
intro 40113
mp 3088 5791 40114
intro 40115
dne 40116
mp 3073 40117 5791
mp 3049 40111 40118
mp 3050 5791 40119
intro 40120
mp 3075 39833 40121
intro 40122
dne 40123
intro 40124
intro 40125
intro 40126
gen 40127
gen 40128
gen 40129
intro 40130
intro 40131
gen 40132
gen 40133
gen 40134
mp 3100 39797 40135
intro 40136
= 127 18
imp 30232 2999
imp 40139 89
imp 40140 89
all 40141
imp 40142 89
imp 40143 39877
imp 40144 89
imp 40145 89
imp 2997 40146
imp 40147 89
imp 40148 89
imp 30202 40149
imp 40150 89
imp 40151 89
all 40152
= 142 2895
imp 39957 1026
imp 30849 39960
imp 40156 89
imp 40157 89
all 40158
imp 40159 89
imp 40160 39969
imp 40161 89
imp 40162 89
imp 40155 40163
imp 40164 89
imp 40165 89
imp 30833 40166
imp 40167 89
imp 40168 89
all 40169
imp 40170 89
= 1 3329
imp 40171 40172
imp 30201 2896
imp 33583 2896
imp 2904 30218
all 40176
all 40177
imp 40178 2925
imp 40179 89
imp 40180 89
imp 262 40181
imp 40182 89
imp 40183 89
all 40184
imp 40185 89
imp 40186 89
all 40187
imp 40188 89
= 2937 4103
imp 40190 89
imp 40189 40191
imp 40192 89
imp 40193 89
all 40194
imp 40195 89
= 27373 69
imp 40197 89
all 40198
imp 40199 89
imp 40200 89
imp 33592 40201
imp 28582 40202
imp 40203 89
imp 40196 40204
imp 40205 89
imp 40206 89
imp 40175 40207
imp 40208 89
imp 40209 89
imp 40174 40210
imp 40211 89
= 3329 0
imp 28597 40213
imp 39893 40213
imp 1797 28614
all 40216
all 40217
imp 40218 1818
imp 40219 89
imp 40220 89
imp 262 40221
imp 40222 89
imp 40223 89
all 40224
imp 40225 89
imp 40226 89
all 40227
imp 40228 89
imp 40229 39896
imp 40230 89
imp 40231 89
all 40232
imp 40233 89
imp 40234 39905
imp 40235 89
imp 40236 89
imp 40215 40237
imp 40238 89
imp 40239 89
imp 40214 40240
imp 40241 89
= 4095 0
imp 40243 1026
= 64 3587
imp 40245 89
imp 30980 40246
imp 40247 89
imp 40248 89
all 40249
imp 40250 89
imp 40243 89
imp 40252 28989
imp 28983 40253
imp 40254 89
imp 40251 40255
imp 40256 89
imp 40257 89
imp 40244 40258
imp 40259 89
imp 40260 89
imp 30964 40261
imp 40262 89
imp 40263 89
all 40264
imp 40265 89
= 1 4283
imp 40266 40267
all 40268
imp 40242 40269
= 3587 0
imp 40271 1026
= 64 26735
imp 40273 89
imp 31671 40274
imp 40275 89
imp 40276 89
all 40277
imp 40278 89
imp 40271 89
imp 40280 29159
imp 29153 40281
imp 40282 89
imp 40279 40283
imp 40284 89
imp 40285 89
imp 40272 40286
imp 40287 89
imp 40288 89
imp 31657 40289
imp 40290 89
imp 40291 89
all 40292
imp 40293 89
imp 40294 1123
all 40295
imp 40168 40296
all 40297
imp 30980 1081
imp 40299 89
imp 40300 89
all 40301
imp 40302 89
imp 1091 28989
imp 28983 40304
imp 40305 89
imp 40303 40306
imp 40307 89
imp 40308 89
imp 1029 40309
imp 40310 89
imp 40311 89
imp 30964 40312
imp 40313 89
imp 29594 1026
imp 1033 29611
all 40316
all 40317
imp 40318 1068
imp 40319 89
imp 40320 89
imp 262 40321
imp 40322 89
imp 40323 89
all 40324
imp 40325 89
imp 40326 89
all 40327
imp 40328 89
imp 40329 2297
imp 40330 89
imp 40331 89
all 40332
imp 40333 89
imp 2262 29640
imp 29634 40335
imp 40336 89
imp 40334 40337
imp 40338 89
imp 40339 89
imp 2281 40340
imp 40341 89
imp 40342 89
imp 40315 40343
imp 40344 89
imp 40345 89
all 40346
imp 40347 89
imp 40348 1123
all 40349
imp 40314 40350
all 40351
all 40352
spec 2336 606 5791
spec 40353 2938 40354
spec 40298 2895 40355
spec 40270 59 40356
imp 33898 34182
imp 40358 89
imp 40359 89
all 40360
imp 40361 89
imp 40362 34195
imp 40363 89
imp 40364 89
imp 36807 40365
imp 40366 89
imp 40367 89
imp 33882 40368
imp 40369 89
imp 4980 1415
imp 28733 34232
imp 40372 89
imp 40373 89
all 40374
imp 40375 89
imp 40376 34245
imp 40377 89
imp 40378 89
imp 40371 40379
imp 40380 89
imp 40381 89
imp 28719 40382
imp 40383 89
imp 30373 15584
imp 40385 89
imp 40386 89
all 40387
imp 40388 89
imp 40389 39940
imp 40390 89
imp 40391 89
imp 36807 40392
imp 40393 89
imp 40394 89
imp 30359 40395
imp 40396 89
* 1 163
= 40398 3596
imp 40399 89
imp 40229 40400
imp 40401 89
imp 40402 89
all 40403
imp 40404 89
= 27860 163
imp 40406 89
all 40407
imp 40408 89
imp 40409 89
imp 39902 40410
imp 28637 40411
imp 40412 89
imp 40405 40413
imp 40414 89
imp 40415 89
imp 40215 40416
imp 40417 89
imp 40418 89
imp 40214 40419
imp 40420 89
imp 40397 40421
imp 40384 40422
imp 15590 40423
imp 16549 40424
imp 28771 40425
imp 5503 2795
= 2136 810
imp 40428 89
imp 30491 40429
imp 40430 89
imp 40431 89
all 40432
imp 40433 89
= 28816 17
imp 40435 89
all 40436
imp 40437 89
imp 40438 89
imp 34309 40439
imp 28815 40440
imp 40441 89
imp 40434 40442
imp 40443 89
imp 40444 89
imp 40427 40445
imp 40446 89
imp 40447 89
imp 30477 40448
imp 40449 89
imp 30640 16543
imp 40451 89
imp 40452 89
all 40453
imp 40454 89
imp 40455 40005
imp 40456 89
imp 40457 89
imp 40371 40458
imp 40459 89
imp 40460 89
imp 30626 40461
imp 40462 89
imp 28775 26967
imp 39957 26967
= 184 3320
imp 40466 89
all 40467
imp 40468 89
imp 40469 28792
all 40470
all 40471
s 1631
* 40473 5
s 40474
= 752 40475
imp 40476 89
all 40477
imp 40478 89
* 1 40475
+ 40480 127
= 17 40481
imp 40482 89
all 40483
imp 40484 89
imp 40485 89
imp 40479 40486
imp 40487 89
imp 40488 89
imp 40472 40489
imp 40490 89
imp 40491 89
imp 262 40492
imp 40493 89
imp 40494 89
all 40495
imp 40496 89
imp 40497 89
all 40498
imp 40499 89
= 2937 4095
imp 40501 89
imp 40500 40502
imp 40503 89
imp 40504 89
all 40505
imp 40506 89
= 28816 69
imp 40508 89
all 40509
imp 40510 89
imp 40511 89
imp 39966 40512
imp 28815 40513
imp 40514 89
imp 40507 40515
imp 40516 89
imp 40517 89
imp 40465 40518
imp 40519 89
imp 40520 89
imp 40464 40521
imp 40522 89
imp 40463 40523
imp 40450 40524
imp 16549 40525
imp 34309 40526
imp 28939 40527
all 40528
imp 28943 5005
imp 4783 5005
imp 7111 28960
all 40532
all 40533
imp 40534 7146
imp 40535 89
imp 40536 89
imp 262 40537
imp 40538 89
imp 40539 89
all 40540
imp 40541 89
imp 40542 89
all 40543
imp 40544 89
= 2136 1423
imp 40546 89
imp 40545 40547
imp 40548 89
imp 40549 89
all 40550
imp 40551 89
= 28984 17
imp 40553 89
all 40554
imp 40555 89
imp 40556 89
imp 34414 40557
imp 28983 40558
imp 40559 89
imp 40552 40560
imp 40561 89
imp 40562 89
imp 40531 40563
imp 40564 89
imp 40565 89
imp 40530 40566
imp 40567 89
imp 29030 38921
imp 40569 89
imp 40570 89
all 40571
imp 40572 89
imp 34309 28989
imp 28983 40574
imp 40575 89
imp 40573 40576
imp 40577 89
imp 40578 89
imp 39981 40579
imp 40580 89
imp 40581 89
imp 29016 40582
imp 40583 89
= 33400 0
imp 28943 40585
imp 40243 40585
= 184 37636
imp 40588 89
all 40589
imp 40590 89
imp 40591 28960
all 40592
all 40593
+ 1423 599
s 40595
* 40596 5
s 40597
= 752 40598
imp 40599 89
all 40600
imp 40601 89
* 1 40598
+ 40603 127
= 17 40604
imp 40605 89
all 40606
imp 40607 89
imp 40608 89
imp 40602 40609
imp 40610 89
imp 40611 89
imp 40594 40612
imp 40613 89
imp 40614 89
imp 262 40615
imp 40616 89
imp 40617 89
all 40618
imp 40619 89
imp 40620 89
all 40621
imp 40622 89
= 2937 3587
imp 40624 89
imp 40623 40625
imp 40626 89
imp 40627 89
all 40628
imp 40629 89
= 28984 69
imp 40631 89
all 40632
imp 40633 89
imp 40634 89
imp 40252 40635
imp 28983 40636
imp 40637 89
imp 40630 40638
imp 40639 89
imp 40640 89
imp 40587 40641
imp 40642 89
imp 40643 89
imp 40586 40644
imp 40645 89
imp 40584 40646
imp 40568 40647
imp 34309 40648
imp 34414 40649
imp 29109 40650
all 40651
all 40652
imp 4681 1135
= 2136 1532
imp 40655 89
imp 29144 40656
imp 40657 89
imp 40658 89
all 40659
imp 40660 89
= 29154 17
imp 40662 89
all 40663
imp 40664 89
imp 40665 89
imp 5480 40666
imp 29153 40667
imp 40668 89
imp 40661 40669
imp 40670 89
imp 40671 89
imp 40654 40672
imp 40673 89
imp 40674 89
imp 29114 40675
imp 40676 89
imp 29200 40048
imp 40678 89
imp 40679 89
all 40680
imp 40681 89
imp 34414 29159
imp 29153 40683
imp 40684 89
imp 40682 40685
imp 40686 89
imp 40687 89
imp 40046 40688
imp 40689 89
imp 40690 89
imp 29186 40691
imp 40692 89
imp 29113 2896
imp 40271 2896
imp 2904 29130
all 40696
all 40697
imp 40698 2925
imp 40699 89
imp 40700 89
imp 262 40701
imp 40702 89
imp 40703 89
all 40704
imp 40705 89
imp 40706 89
all 40707
imp 40708 89
= 2937 26735
imp 40710 89
imp 40709 40711
imp 40712 89
imp 40713 89
all 40714
imp 40715 89
= 29154 69
imp 40717 89
all 40718
imp 40719 89
imp 40720 89
imp 40280 40721
imp 29153 40722
imp 40723 89
imp 40716 40724
imp 40725 89
imp 40726 89
imp 40695 40727
imp 40728 89
imp 40729 89
imp 40694 40730
imp 40731 89
imp 40693 40732
imp 40677 40733
imp 34414 40734
imp 5480 40735
imp 29590 40736
all 40737
all 40738
all 40739
imp 4580 89
imp 4580 1135
= 2136 1471
imp 40743 89
imp 29625 40744
imp 40745 89
imp 40746 89
all 40747
imp 40748 89
= 29635 17
imp 40750 89
all 40751
imp 40752 89
imp 40753 89
imp 40741 40754
imp 29634 40755
imp 40756 89
imp 40749 40757
imp 40758 89
imp 40759 89
imp 40742 40760
imp 40761 89
imp 40762 89
imp 29595 40763
imp 40764 89
imp 29716 2297
imp 40766 89
imp 40767 89
all 40768
imp 40769 89
imp 40770 40337
imp 40771 89
imp 40772 89
imp 2859 40773
imp 40774 89
imp 40775 89
imp 29702 40776
imp 40777 89
imp 29594 2896
= 35840 0
imp 40780 2896
imp 2904 29611
all 40782
all 40783
imp 40784 2925
imp 40785 89
imp 40786 89
imp 262 40787
imp 40788 89
imp 40789 89
all 40790
imp 40791 89
imp 40792 89
all 40793
imp 40794 89
* 1471 282
= 2937 40796
imp 40797 89
imp 40795 40798
imp 40799 89
imp 40800 89
all 40801
imp 40802 89
imp 40780 89
= 29635 69
imp 40805 89
all 40806
imp 40807 89
imp 40808 89
imp 40804 40809
imp 29634 40810
imp 40811 89
imp 40803 40812
imp 40813 89
imp 40814 89
imp 40781 40815
imp 40816 89
imp 40817 89
imp 40779 40818
imp 40819 89
imp 40778 40820
imp 40765 40821
imp 2262 40822
imp 40741 40823
imp 32202 40824
all 40825
all 40826
all 40827
all 40828
= 59 1425
imp 40830 89
all 40831
imp 40832 89
= 1 1463
imp 1122 40834
imp 40833 40835
all 40836
imp 40837 89
imp 32246 40838
imp 40839 89
imp 32237 2835
imp 40841 89
imp 40842 89
all 40843
imp 40844 89
= 32247 17
imp 40846 89
all 40847
imp 40848 89
imp 40849 89
imp 2796 40850
imp 32246 40851
imp 40852 89
imp 40845 40853
imp 40854 89
imp 40855 89
imp 2803 40856
imp 40857 89
imp 40858 89
imp 32207 40859
imp 40860 89
imp 32328 2297
imp 40862 89
imp 40863 89
all 40864
imp 40865 89
imp 2262 32252
imp 32246 40867
imp 40868 89
imp 40866 40869
imp 40870 89
imp 40871 89
imp 2859 40872
imp 40873 89
imp 40874 89
imp 32314 40875
imp 40876 89
imp 32206 2896
imp 2904 32223
all 40879
all 40880
imp 40881 2925
imp 40882 89
imp 40883 89
imp 262 40884
imp 40885 89
imp 40886 89
all 40887
imp 40888 89
imp 40889 89
all 40890
imp 40891 89
imp 40892 2940
imp 40893 89
imp 40894 89
all 40895
imp 40896 89
= 32247 69
imp 40898 89
all 40899
imp 40900 89
imp 40901 89
imp 2946 40902
imp 32246 40903
imp 40904 89
imp 40897 40905
imp 40906 89
imp 40907 89
imp 2900 40908
imp 40909 89
imp 40910 89
imp 40878 40911
imp 40912 89
imp 40877 40913
imp 40861 40914
imp 2262 40915
imp 2796 40916
imp 40840 40917
all 40918
all 40919
all 40920
all 40921
all 40922
spec 2973 606 5791
spec 40923 599 40924
spec 40829 282 40925
spec 40740 127 40926
spec 40653 17 40927
spec 40529 5 40928
spec 40426 1 40929
mp 28593 40930 5791
mp 15590 40931 5791
mp 2796 40932 5791
mp 40370 40933 5791
mp 40151 40934 5791
mp 40212 40357 40935
spec 40173 142 40936
mp 39916 40937 5791
mp 40154 5791 40938
intro 40939
gen 40940
mp 40153 5791 40941
intro 40942
dne 40943
mp 40138 5791 40944
intro 40945
gen 40946
mp 3017 5791 40947
intro 40948
dne 40949
intro 40950
intro 40951
intro 40952
gen 40953
gen 40954
gen 40955
intro 40956
intro 40957
intro 40958
gen 40959
gen 40960
gen 40961
mp 3062 40137 40962
intro 40963
imp 30201 40213
imp 33583 40213
imp 1797 30218
all 40967
all 40968
imp 40969 1818
imp 40970 89
imp 40971 89
imp 262 40972
imp 40973 89
imp 40974 89
all 40975
imp 40976 89
imp 40977 89
all 40978
imp 40979 89
* 1 436
= 40981 4103
imp 40982 89
imp 40980 40983
imp 40984 89
imp 40985 89
all 40986
imp 40987 89
= 27373 436
imp 40989 89
all 40990
imp 40991 89
imp 40992 89
imp 33592 40993
imp 28582 40994
imp 40995 89
imp 40988 40996
imp 40997 89
imp 40998 89
imp 40966 40999
imp 41000 89
imp 41001 89
imp 40965 41002
imp 41003 89
imp 33898 2835
imp 41005 89
imp 41006 89
all 41007
imp 41008 89
imp 2796 34192
imp 28582 41010
imp 41011 89
imp 41009 41012
imp 41013 89
imp 41014 89
imp 2803 41015
imp 41016 89
imp 41017 89
imp 33882 41018
imp 41019 89
imp 28597 26967
imp 39893 26967
imp 40469 28614
all 41023
all 41024
imp 41025 40489
imp 41026 89
imp 41027 89
imp 262 41028
imp 41029 89
imp 41030 89
all 41031
imp 41032 89
imp 41033 89
all 41034
imp 41035 89
* 1 2577
= 41037 3596
imp 41038 89
imp 41036 41039
imp 41040 89
imp 41041 89
all 41042
imp 41043 89
= 27860 2577
imp 41045 89
all 41046
imp 41047 89
imp 41048 89
imp 39902 41049
imp 28637 41050
imp 41051 89
imp 41044 41052
imp 41053 89
imp 41054 89
imp 41022 41055
imp 41056 89
imp 41057 89
imp 41021 41058
imp 41059 89
= 25273 5
imp 41061 89
all 41062
imp 41063 89
imp 41064 4087
imp 28815 41065
spec 34680 777 34681
spec 41066 51 41067
mp 28637 5791 5791
intro 41069
intro 41070
mp 28770 5791 41071
intro 41072
dne 41073
mp 28637 41068 41074
mp 28597 41075 5791
mp 34670 34671 41076
intro 41077
dne 41078
intro 41079
mp 41021 5791 41080
= 0 4103
= 319 3596
imp 41083 89
all 41084
imp 41085 89
spec 15892 4103 15893
= 319 26653
imp 41088 89
all 41089
imp 41090 89
imp 332 41091
imp 27047 41092
spec 339 606 5791
spec 41093 599 41094
= 0 606
imp 41096 89
= 2 777
imp 41098 89
all 41099
imp 41100 89
spec 28280 606 28281
spec 112 606 5791
mp 41101 41102 41103
subst 206 0 606 5791 28286
mp 4980 5791 41105
intro 41106
mp 41097 41104 41107
mp 27010 41095 41108
= 0 599
imp 41110 89
= 2 606
imp 41112 89
all 41113
imp 41114 89
spec 28280 599 28281
spec 112 599 5791
mp 41115 41116 41117
subst 206 0 599 5791 28286
mp 5005 5791 41119
intro 41120
mp 41111 41118 41121
mp 26972 41109 41122
mp 41086 41087 41123
= 1 3596
refl 4103
law 41126
subst 41125 4103 0 5791 41127
mp 41082 41124 41128
intro 41129
mp 39893 41130 5791
intro 41131
dne 41132
intro 41133
mp 41022 5791 41134
= 34783 1804
imp 41136 89
all 41137
imp 41138 89
+ 1809 2577
= 17 41140
imp 41141 89
all 41142
imp 41143 89
imp 41144 89
imp 41139 41145
imp 41146 89
imp 41147 89
imp 40969 41148
imp 41149 89
imp 41150 89
imp 262 41151
imp 41152 89
imp 41153 89
all 41154
imp 41155 89
imp 41156 89
all 41157
imp 41158 89
* 59 436
= 41160 4103
imp 41161 89
imp 41159 41162
imp 41163 89
spec 41042 59 5791
= 1948 40475
imp 41166 89
all 41167
imp 41168 89
+ 40480 1946
= 17 41170
imp 41171 89
all 41172
imp 41173 89
imp 41174 89
imp 41169 41175
imp 41176 89
imp 41177 89
imp 41025 41178
imp 41179 89
imp 41180 89
imp 262 41181
imp 41182 89
imp 41183 89
all 41184
imp 41185 89
imp 41186 89
all 41187
imp 41188 89
imp 28733 41189
imp 34852 28792
all 41191
all 41192
* 599 127
s 41194
+ 41195 1
= 41196 34859
imp 41197 89
all 41198
imp 41199 89
+ 34864 41194
= 17 41201
imp 41202 89
all 41203
imp 41204 89
imp 41205 89
imp 41200 41206
imp 41207 89
imp 41208 89
imp 41193 41209
imp 41210 89
imp 41211 89
imp 262 41212
imp 41213 89
imp 41214 89
all 41215
imp 41216 89
imp 41217 89
all 41218
imp 41219 89
imp 34452 41220
all 41221
imp 37068 1591
imp 41223 89
imp 41224 89
imp 262 41225
imp 41226 89
imp 41227 89
all 41228
imp 41229 89
imp 41230 89
all 41231
imp 41232 89
= 184 22411
imp 41234 89
all 41235
imp 41236 89
imp 41237 28960
all 41238
all 41239
s 22398
* 41241 5
s 41242
= 1948 41243
imp 41244 89
all 41245
imp 41246 89
* 1 41243
+ 41248 1946
= 17 41249
imp 41250 89
all 41251
imp 41252 89
imp 41253 89
imp 41247 41254
imp 41255 89
imp 41256 89
imp 41240 41257
imp 41258 89
imp 41259 89
imp 262 41260
imp 41261 89
imp 41262 89
all 41263
imp 41264 89
imp 41265 89
all 41266
imp 41267 89
imp 34531 41268
all 41269
all 41270
imp 29290 41271
imp 770 29130
all 41273
all 41274
imp 41275 864
imp 41276 89
imp 41277 89
imp 262 41278
imp 41279 89
imp 41280 89
all 41281
imp 41282 89
imp 41283 89
all 41284
imp 41285 89
imp 1942 29130
all 41287
all 41288
imp 41289 1966
imp 41290 89
imp 41291 89
imp 262 41292
imp 41293 89
imp 41294 89
all 41295
imp 41296 89
imp 41297 89
all 41298
imp 41299 89
imp 41286 41300
all 41301
all 41302
imp 34452 41303
all 41304
spec 1983 777 5791
spec 41305 282 41306
spec 41272 5 41307
mp 41233 41308 5791
spec 41222 142 41309
spec 41190 1 41310
mp 33898 41311 5791
mp 41159 5791 41312
* 69 2577
= 41314 1
* 34926 2136
* 2700 34926
= 41317 1
* 606 2136
* 777 34926
= 41320 27373
refl 41319
law 41322
subst 41321 2136 599 5791 41323
= 41317 34927
refl 41316
law 41326
subst 41325 34926 606 5791 41327
subst 41318 41319 4103 41324 41328
* 5 2705
* 1 41330
= 1 41317
* 1 2705
* 5 41333
* 5 33843
* 17 41335
= 41336 1
* 64 2705
spec 34932 2705 34934
* 59 2705
* 69 33843
* 1 33843
= 41341 41342
refl 41340
law 41344
subst 41343 59 64 34941 41345
= 1 41341
spec 84 2705 34951
subst 41347 41340 41334 41348 41345
subst 41337 41340 41338 41346 41349
subst 41337 41338 41331 41339 41350
* 127 2136
* 5 41352
* 142 34926
* 17 41354
= 41355 70
= 41354 1
* 5 2577
= 41358 59
refl 40981
law 41360
subst 41359 436 2705 35435 41361
* 1895 17
* 34920 1
* 5 1092
= 41364 41365
spec 85 127 34933
spec 41366 17 41367
* 341 17
* 2483 127
= 41370 1895
spec 35433 1 35434
refl 41369
law 41373
subst 41371 341 1895 41372 41374
= 1 41370
* 2483 1
* 142 59
= 41377 41378
* 2451 1
* 282 59
= 41380 41381
all 41382
spec 86 127 5791
spec 41383 1 41384
spec 41379 17 41385
subst 41376 41369 41352 41386 41374
subst 41357 41369 41363 41375 41387
subst 41357 41363 40981 41368 41388
subst 41357 40981 41333 41362 41389
refl 41353
law 41391
subst 41356 41352 41333 41390 41392
* 2700 1
* 17 1092
= 41394 41395
spec 34949 127 34950
spec 41396 2136 41397
subst 41318 41353 41334 41393 41398
subst 41318 41334 41331 41351 41399
subst 41332 41316 41331 41400 41327
* 64 436
* 34916 2577
= 41403 34930
refl 41402
law 41405
subst 41404 436 2705 35435 41406
= 41314 41037
refl 41160
law 41409
subst 41408 59 64 34941 41410
subst 41315 41402 41338 41407 41411
subst 41315 41338 41331 41339 41412
subst 41315 41331 41316 41401 41413
subst 41315 41316 4103 41329 41414
mp 41161 41313 41415
intro 41416
mp 41164 41165 41417
intro 41418
mp 41044 5791 41419
= 27860 142
imp 41421 89
all 41422
imp 41423 89
imp 41424 89
= 28816 282
imp 41426 89
all 41427
imp 41428 89
imp 41429 89
= 28816 2451
imp 41431 89
all 41432
imp 41433 89
imp 41434 89
imp 28821 41435
imp 41430 41436
imp 28939 41437
imp 28989 40635
imp 40557 41439
imp 29109 41440
all 41441
spec 2778 777 5791
spec 41442 127 41443
spec 41438 17 41444
mp 28771 41445 5791
= 3743 777
imp 41447 89
imp 29290 41448
imp 41449 89
imp 41450 89
all 41451
imp 41452 89
imp 16549 41425
imp 28637 41454
imp 41455 89
imp 41453 41456
imp 41457 89
imp 41458 89
imp 29824 41459
imp 41460 89
imp 41461 89
imp 29276 41462
imp 41463 89
imp 5503 5005
imp 29369 38921
imp 41466 89
imp 41467 89
all 41468
imp 41469 89
imp 41470 38929
imp 41471 89
imp 41472 89
imp 41465 41473
imp 41474 89
imp 41475 89
imp 29355 41476
imp 41477 89
imp 41478 38928
imp 30980 40048
imp 41480 89
imp 41481 89
all 41482
imp 41483 89
imp 41484 40056
imp 41485 89
imp 41486 89
imp 27432 41487
imp 41488 89
imp 41489 89
imp 30964 41490
imp 41491 89
imp 41492 40055
all 41493
imp 31671 1081
imp 41495 89
imp 41496 89
all 41497
imp 41498 89
imp 1091 29159
imp 29153 41500
imp 41501 89
imp 41499 41502
imp 41503 89
imp 41504 89
imp 1029 41505
imp 41506 89
imp 41507 89
imp 31657 41508
imp 41509 89
imp 41510 41501
all 41511
all 41512
spec 2176 777 5791
spec 41513 606 41514
spec 41494 282 41515
spec 41479 127 41516
mp 41464 41517 5791
mp 28637 41518 41074
mp 16549 41519 5791
mp 41425 41446 41520
imp 28733 36809
imp 41522 89
imp 41523 89
all 41524
imp 41525 89
imp 15590 34242
imp 28637 41527
imp 41528 89
imp 41526 41529
imp 41530 89
imp 41531 89
imp 29811 41532
imp 41533 89
imp 41534 89
imp 28719 41535
imp 41536 89
imp 30491 16543
imp 41538 89
imp 41539 89
all 41540
imp 41541 89
imp 41542 40005
imp 41543 89
imp 41544 89
imp 29824 41545
imp 41546 89
imp 41547 89
imp 30477 41548
imp 41549 89
imp 41550 40004
imp 30980 38921
imp 41552 89
imp 41553 89
all 41554
imp 41555 89
imp 41556 40576
imp 41557 89
imp 41558 89
imp 27043 41559
imp 41560 89
imp 41561 89
imp 30964 41562
imp 41563 89
imp 41564 40575
all 41565
spec 41513 599 41514
spec 41566 142 41567
spec 41551 17 41568
mp 41537 41569 5791
mp 28637 41570 41074
mp 15590 41571 5791
mp 34242 41521 41572
intro 41573
intro 41574
mp 41051 41420 41575
intro 41576
mp 41054 41135 41577
intro 41578
mp 41057 41081 41579
intro 41580
intro 41581
mp 2834 5791 5791
intro 41583
intro 41584
mp 41005 5791 41585
intro 41586
dne 41587
mp 2834 41582 41588
intro 41589
mp 33898 5791 5791
intro 41591
intro 41592
mp 41005 5791 41593
intro 41594
dne 41595
mp 33898 41590 41596
intro 41597
mp 41006 41598 5791
mp 41060 5791 41599
intro 41600
gen 41601
mp 41008 5791 41602
intro 41603
dne 41604
intro 41605
mp 41011 5791 5791
intro 41607
intro 41608
mp 41013 5791 41609
intro 41610
dne 41611
mp 41011 41606 41612
intro 41613
mp 41009 5791 5791
intro 41615
intro 41616
mp 41013 5791 41617
intro 41618
dne 41619
mp 41009 41614 41620
intro 41621
mp 41014 5791 5791
intro 41623
intro 41624
mp 41016 5791 41625
intro 41626
dne 41627
mp 41014 41622 41628
intro 41629
mp 2803 5791 5791
intro 41631
intro 41632
mp 41016 5791 41633
intro 41634
dne 41635
mp 2803 41630 41636
intro 41637
mp 41017 5791 5791
intro 41639
intro 41640
mp 41019 5791 41641
intro 41642
dne 41643
mp 41017 41638 41644
intro 41645
mp 33882 5791 5791
intro 41647
intro 41648
mp 41019 5791 41649
intro 41650
dne 41651
mp 33882 41646 41652
intro 41653
mp 41020 41654 5791
intro 41655
mp 2836 5791 41585
intro 41657
dne 41658
mp 2834 41656 41659
intro 41660
mp 2833 5791 5791
intro 41662
intro 41663
mp 2836 5791 41664
intro 41665
dne 41666
mp 2833 41661 41667
intro 41668
mp 2837 41669 5791
mp 41004 5791 41670
intro 41671
gen 41672
mp 2839 5791 41673
intro 41674
dne 41675
intro 41676
mp 2848 5791 5791
intro 41678
intro 41679
mp 2850 5791 41680
intro 41681
dne 41682
mp 2848 41677 41683
intro 41684
mp 2840 5791 5791
intro 41686
intro 41687
mp 2850 5791 41688
intro 41689
dne 41690
mp 2840 41685 41691
intro 41692
mp 2851 5791 5791
intro 41694
intro 41695
mp 2853 5791 41696
intro 41697
dne 41698
mp 2851 41693 41699
intro 41700
mp 2853 5791 41633
intro 41702
dne 41703
mp 2803 41701 41704
intro 41705
mp 2854 5791 5791
intro 41707
intro 41708
mp 2856 5791 41709
intro 41710
dne 41711
mp 2854 41706 41712
intro 41713
mp 2802 5791 5791
intro 41715
intro 41716
mp 2856 5791 41717
intro 41718
dne 41719
mp 2802 41714 41720
intro 41721
mp 2857 41722 5791
intro 41723
intro 41724
intro 41725
intro 41726
intro 41727
gen 41728
gen 41729
gen 41730
gen 41731
gen 41732
gen 41733
gen 41734
mp 2974 40964 41735
intro 41736
imp 349 1182
imp 1182 349
imp 41739 89
imp 41738 41740
imp 584 2744
all 41742
imp 455 1121
imp 371 41744
all 41745
= 59 161
imp 41747 89
all 41748
imp 41749 89
imp 41750 371
imp 371 41750
imp 41752 89
imp 41751 41753
imp 41754 89
imp 41746 41755
all 41756
spec 2770 5 5791
spec 41757 1 41758
spec 2768 17 41759
mp 3247 5791 5791
intro 41761
intro 41762
mp 3249 5791 41763
intro 41764
dne 41765
spec 3246 1 41766
mp 584 41767 5791
mp 1122 41768 5791
subst 584 1 127 41769 5791
mp 2509 5791 41770
intro 41771
dne 41772
intro 41773
intro 41774
gen 41775
mp 41743 41760 41776
mp 41738 5791 5791
intro 41778
intro 41779
mp 41741 41777 41780
intro 41781
dne 41782
mp 349 41783 5791
mp 1182 5791 41784
intro 41785
intro 41786
intro 41787
intro 41788
gen 41789
gen 41790
gen 41791
mp 2779 41737 41792
intro 41793
imp 2709 371
imp 371 2709
imp 41796 89
imp 41795 41797
= 59 33843
imp 41799 89
all 41800
imp 41801 89
imp 41802 503
imp 503 41802
imp 41804 89
imp 41803 41805
imp 41806 89
imp 41746 41807
imp 41750 584
imp 584 41750
imp 41810 89
imp 41809 41811
imp 41812 89
imp 2746 41813
all 41814
spec 2758 5 5791
spec 41815 17 41816
spec 41808 1 41817
mp 2762 41818 5791
mp 41795 5791 5791
intro 41820
intro 41821
mp 41798 41819 41822
intro 41823
dne 41824
= 341 1895
spec 66 17 5791
spec 41826 5 41827
subst 1845 69 34916 41828 5791
mp 2709 41825 41829
intro 41830
mp 2763 5791 41831
= 1 436
subst 41833 69 34916 41828 36561
= 70 163
imp 41835 89
all 41836
imp 41837 89
imp 36665 41838
spec 352 1 5791
spec 351 5 41840
spec 41839 17 41841
mp 371 41842 5791
subst 1845 34916 69 41834 41843
intro 41844
mp 2764 41832 41845
intro 41846
intro 41847
gen 41848
gen 41849
gen 41850
mp 2771 41794 41851
intro 41852
= 59 163
imp 41854 89
all 41855
imp 41856 89
imp 503 2731
imp 371 41858
all 41859
imp 41860 89
imp 2727 41861
imp 41862 89
imp 41863 89
imp 97 41864
imp 41865 89
= 55 127
imp 41867 89
all 41868
imp 41869 89
imp 584 2731
imp 503 41871
all 41872
imp 41873 89
imp 41870 41874
imp 41875 89
imp 41876 89
imp 2727 41877
imp 41878 89
= 59 2577
imp 41880 89
all 41881
imp 41882 89
* 142 51
= 59 41884
imp 41885 89
all 41886
imp 41887 89
imp 41883 41888
imp 41750 41889
imp 41879 41890
= 55 142
imp 41892 89
all 41893
imp 41894 89
imp 455 2731
imp 584 41896
all 41897
imp 41898 89
imp 41895 41899
imp 41900 89
imp 41901 89
imp 41870 41902
imp 41903 89
= 59 33174
imp 41905 89
all 41906
imp 41907 89
imp 2704 41908
imp 2709 41909
imp 41904 41910
all 41911
imp 2685 584
imp 455 41913
all 41914
imp 41915 89
imp 2677 41916
imp 41917 89
imp 41918 89
imp 2681 41919
imp 41920 89
imp 2699 2709
imp 2704 41922
imp 41921 41923
all 41924
all 41925
spec 2716 1 5791
spec 2715 5 41927
spec 41926 51 41928
spec 41912 17 41929
spec 41891 1 41930
spec 2742 1 5791
spec 2741 5 41932
mp 2746 41933 5791
mp 41866 41931 41934
= 2136 70
spec 41855 17 5791
spec 41826 1 41827
subst 36637 70 2136 41938 36634
mp 41936 41937 41939
intro 41940
mp 41857 41935 41941
mp 2750 41942 5791
subst 1845 33174 17 33180 41943
intro 41944
mp 2751 5791 41945
= 70 142
imp 41947 89
all 41948
imp 41949 89
= 70 2483
imp 41951 89
all 41952
imp 41953 89
imp 41950 41954
spec 351 17 41840
spec 41955 5 41956
mp 503 41957 5791
intro 41958
mp 2752 41946 41959
intro 41960
intro 41961
gen 41962
gen 41963
gen 41964
mp 2759 41853 41965
intro 41966
spec 97 5 5791
mp 2727 5791 41968
mp 97 5791 26468
spec 2719 1 5791
spec 2718 51 41971
spec 41742 1 5791
mp 503 41973 5791
mp 371 41974 5791
mp 1121 41972 41975
intro 41976
intro 41977
gen 41978
mp 2734 41970 41979
intro 41980
mp 2737 41969 41981
intro 41982
intro 41983
gen 41984
gen 41985
mp 2743 41967 41986
intro 41987
spec 92 5 5791
subst 1182 5 1 5791 41989
intro 41990
gen 41991
gen 41992
mp 2720 41988 41993
intro 41994
= 59 5098
imp 41996 89
all 41997
imp 41998 89
= 59 884
imp 42000 89
all 42001
imp 42002 89
= 59 25054
imp 42004 89
all 42005
imp 42006 89
= 59 3838
imp 42008 89
all 42009
imp 42010 89
imp 42011 371
imp 42007 42012
all 42013
imp 42014 89
imp 42003 42015
imp 42016 89
imp 42017 89
imp 41999 42018
imp 42019 89
imp 42020 89
all 42021
= 59 25094
imp 42023 89
all 42024
imp 42025 89
imp 42026 2403
all 42027
imp 42028 89
imp 371 42029
imp 42030 89
imp 42031 89
imp 42007 42032
imp 42033 89
imp 42034 89
all 42035
imp 42036 89
spec 2668 34920 5791
spec 42037 34926 42038
= 70 33843
imp 42040 89
all 42041
imp 42042 89
= 341 884
imp 42044 89
all 42045
imp 42046 89
= 341 5098
imp 42048 89
all 42049
imp 42050 89
mp 42017 5791 5791
intro 42052
intro 42053
mp 42019 5791 42054
intro 42055
dne 42056
mp 42014 5791 5791
intro 42058
intro 42059
mp 42016 42057 42060
intro 42061
dne 42062
spec 42013 17 42063
= 2695 2695
spec 42049 282 5791
refl 2695
law 42067
mp 42065 42066 42068
intro 42069
mp 42051 42064 42070
= 2700 2700
spec 42045 142 5791
refl 2700
law 42074
mp 42072 42073 42075
intro 42076
mp 42047 42071 42077
* 142 282
= 341 42079
imp 42080 89
all 42081
imp 42082 89
= 70 42079
imp 42084 89
all 42085
imp 42086 89
imp 1182 1096
imp 2509 42088
imp 1845 2067
imp 2147 42090
all 42091
spec 1849 17 5791
spec 42092 5 42093
spec 42089 33843 42094
= 341 3838
imp 42096 89
all 42097
imp 42098 89
= 341 25054
imp 42100 89
all 42101
imp 42102 89
= 59 25100
imp 42104 89
all 42105
imp 42106 89
imp 42107 503
imp 42026 42108
= 70 3838
imp 42110 89
all 42111
imp 42112 89
all 42109
imp 42114 89
imp 42113 42115
= 70 25054
imp 42117 89
all 42118
imp 42119 89
imp 42116 89
imp 42121 89
imp 42120 42122
mp 42121 5791 5791
intro 42124
intro 42125
mp 42123 5791 42126
intro 42127
dne 42128
mp 42114 5791 5791
intro 42130
intro 42131
mp 42116 42129 42132
intro 42133
dne 42134
spec 42109 17 42135
mp 42103 42136 5791
mp 42099 42137 5791
mp 345 42095 42138
= 59 27161
imp 42140 89
all 42141
imp 42142 89
* 282 17
* 42144 1
= 42145 2451
imp 42146 89
all 42147
imp 42148 89
imp 1845 42149
* 599 17
* 42151 1
= 42152 4258
imp 42153 89
all 42154
imp 42155 89
imp 1845 42156
all 42157
spec 2672 127 5791
spec 42158 1 42159
spec 42150 142 42160
imp 3066 2685
imp 2787 42162
= 2063 599
imp 42164 89
all 42165
imp 42166 89
all 42163
imp 42168 89
imp 42167 42169
= 2063 606
imp 42171 89
all 42172
imp 42173 89
imp 42170 89
imp 42175 89
imp 42174 42176
mp 42175 5791 5791
intro 42178
intro 42179
mp 42177 5791 42180
intro 42181
dne 42182
mp 42168 5791 5791
intro 42184
intro 42185
mp 42170 42183 42186
intro 42187
dne 42188
spec 42163 1 42189
= 41377 25054
imp 42191 89
all 42192
imp 42193 89
imp 42149 1845
imp 2262 42195
imp 42156 1845
imp 2796 42197
all 42198
spec 2025 127 5791
spec 42199 1 42200
spec 42196 599 42201
mp 1178 42202 5791
= 1 2483
refl 341
law 42205
subst 42204 341 5 5791 42206
mp 42120 5791 5791
intro 42208
intro 42209
mp 42123 5791 42210
intro 42211
dne 42212
subst 42026 5 341 42207 42213
mp 42194 42203 42214
mp 3066 42190 42215
= 41377 3838
imp 42217 89
all 42218
imp 42219 89
spec 42196 282 42201
mp 1178 42221 5791
mp 42113 5791 5791
intro 42223
intro 42224
mp 42116 42129 42225
intro 42226
dne 42227
subst 42107 5 341 42207 42228
mp 42220 42222 42229
mp 2685 42216 42230
mp 455 42161 42231
subst 42143 341 5 5791 42232
mp 42087 42139 42233
mp 42083 5791 42234
intro 42235
gen 42236
mp 1181 42078 42237
intro 42238
dne 42239
mp 42043 5791 42240
intro 42241
gen 42242
mp 42022 42039 42243
intro 42244
dne 42245
mp 2709 5791 42246
intro 42247
= 1 2705
= 1895 0
spec 49 17 5791
subst 42250 0 5 26492 42251
refl 34916
law 42253
subst 42249 34916 0 42252 42254
spec 102 1 5791
subst 1845 0 34916 42255 42256
mp 2709 5791 42257
intro 42258
mp 1273 42248 42259
intro 42260
dne 42261
intro 42262
intro 42263
intro 42264
gen 42265
gen 42266
gen 42267
gen 42268
gen 42269
mp 2717 41995 42270
intro 42271
* 2577 1
= 42273 161
imp 42274 89
all 42275
imp 42276 89
spec 42275 1 5791
* 2577 5
= 42279 1
* 127 70
* 142 163
= 42282 1092
refl 42281
law 42284
subst 42283 70 5 5791 42285
= 1 42282
= 42282 1
subst 42283 70 2136 41938 42285
subst 42288 41352 41333 41390 42289
subst 42287 42281 41333 42290 42285
* 2705 1
* 33843 5
= 42293 1
* 17 1895
* 127 34920
= 42296 1
* 2136 127
* 34926 1
* 5 341
= 42299 42300
spec 85 17 34933
spec 42301 127 42302
* 70 127
* 163 142
= 42305 3743
refl 42304
law 42307
subst 42306 70 2136 41938 42308
= 1 42305
all 41379
spec 86 17 5791
spec 42311 1 42312
spec 34948 127 42313
subst 42310 42304 42295 42314 42308
subst 42297 42304 42298 42309 42315
subst 42297 42298 41333 42303 42316
* 17 341
* 127 2483
= 42319 341
refl 42318
law 42321
subst 42320 341 1895 41372 42322
* 33843 1
* 127 1092
= 42324 42325
spec 42311 127 42312
spec 42326 1 42327
subst 42294 42318 42295 42323 42328
subst 42294 42295 41333 42317 42329
= 42279 64
refl 2017
law 42332
subst 42331 436 2705 35435 42333
subst 42280 42292 41333 42330 42334
subst 42280 41333 42281 42291 42335
subst 42280 42281 163 42286 42336
mp 2018 42278 42337
intro 42338
mp 42277 5791 42339
intro 42340
gen 42341
mp 1844 5791 42342
intro 42343
dne 42344
intro 42345
gen 42346
gen 42347
gen 42348
mp 2673 42272 42349
intro 42350
= 25 17
imp 42352 89
all 42353
imp 42354 89
imp 35775 89
all 42356
imp 42357 89
imp 455 2403
all 42359
imp 42360 89
imp 371 42361
imp 42362 89
imp 42363 89
imp 584 42364
imp 42365 89
imp 42366 89
all 42367
imp 42368 89
imp 42358 42369
= 25 142
imp 42371 89
all 42372
imp 42373 89
imp 42374 2663
all 42375
spec 2666 5 5791
spec 42376 5 42377
spec 42370 1 42378
spec 107 5 5791
mp 42355 42379 42380
gen 42381
gen 42382
mp 2669 42351 42383
intro 42384
= 25 386
imp 42386 89
all 42387
imp 42388 89
imp 42389 2663
all 42390
all 42391
imp 2666 42392
all 42393
= 25 0
imp 42395 89
all 42396
imp 42397 89
imp 42398 2663
all 42399
all 42400
ind 2666
imp 503 2343
all 42403
imp 42404 89
imp 92 42405
imp 42406 89
imp 42407 89
imp 371 42408
imp 42409 89
spec 2661 1 5791
= 70 17
imp 42412 89
all 42413
imp 42414 89
imp 503 503
imp 371 42416
all 42417
imp 42418 89
imp 42415 42419
imp 42420 89
imp 42421 89
imp 1845 42422
imp 42423 89
spec 2341 5 5791
mp 42398 42425 5791
subst 1123 5 0 42426 17882
spec 2351 1 5791
subst 42424 0 5 42427 42428
mp 42410 42411 42429
intro 42430
intro 42431
gen 42432
gen 42433
mp 42401 42402 42434
imp 1028 4088
= 2368 17
imp 42437 89
all 42438
imp 42439 89
imp 42440 89
imp 510 42441
imp 42442 89
imp 580 42443
imp 42444 89
imp 42436 42445
imp 42446 89
imp 42447 89
all 42448
spec 2401 1 5791
spec 2400 5 42450
imp 2654 89
all 42452
imp 42453 89
imp 2535 89
all 42455
= 25 282
imp 42457 89
all 42458
imp 42459 89
imp 42460 2663
= 25 599
imp 42462 89
all 42463
imp 42464 89
imp 42465 2663
all 42466
spec 42467 1 5791
spec 42461 17 42468
= 7 648
imp 42470 89
all 42471
imp 42472 89
spec 355 1 5791
spec 354 127 42474
= 128 648
imp 42476 89
all 42477
imp 42478 89
spec 36518 386 36527
mp 42444 5791 5791
intro 42481
intro 42482
mp 42446 5791 42483
intro 42484
dne 42485
mp 580 42486 28290
mp 510 5791 5791
intro 42488
intro 42489
mp 42442 42487 42490
intro 42491
dne 42492
mp 510 42480 42493
mp 42479 42494 5791
mp 42473 42475 42495
mp 451 42469 42496
imp 2685 2519
all 42498
imp 42499 89
imp 584 42500
imp 42501 89
imp 42502 89
imp 455 42503
imp 42504 89
imp 42505 89
all 42506
imp 42507 89
spec 42506 1 5791
= 17 127
imp 1415 42510
+ 2063 127
= 42512 142
imp 42513 89
all 42514
imp 42515 89
imp 42516 89
imp 2576 42517
imp 42518 89
imp 31748 42519
imp 42520 89
imp 42511 42521
imp 42522 89
imp 2685 371
imp 584 42524
all 42525
imp 42526 89
imp 455 42527
imp 42528 89
imp 42529 89
imp 503 42530
imp 42531 89
imp 42532 42505
imp 42523 42533
= 5 142
imp 2795 42535
+ 2263 17
= 42537 282
imp 42538 89
all 42539
imp 42540 89
imp 42541 89
imp 770 42542
imp 42543 89
imp 28509 42544
imp 42545 89
imp 42536 42546
imp 42547 89
imp 3066 371
imp 503 42549
all 42550
imp 42551 89
imp 2685 42552
imp 42553 89
imp 42554 89
imp 371 42555
imp 42556 89
imp 3066 42524
all 42558
imp 42559 89
imp 455 42560
imp 42561 89
imp 42562 89
imp 2685 42563
imp 42564 89
imp 42557 42565
imp 42548 42566
all 42567
imp 5005 2629
= 29753 127
imp 42570 89
all 42571
imp 42572 89
imp 42573 89
imp 1033 42574
imp 42575 89
imp 26972 42576
imp 42577 89
imp 42569 42578
imp 42579 89
imp 2787 371
imp 503 42581
all 42582
imp 42583 89
imp 3066 42584
imp 42585 89
imp 42586 89
imp 371 42587
imp 42588 89
imp 2787 2412
all 42590
imp 42591 89
imp 503 42592
imp 42593 89
imp 42594 89
imp 3066 42595
imp 42596 89
imp 42589 42597
imp 42580 42598
all 42599
all 42600
spec 2659 127 5791
spec 42601 17 42602
spec 42568 5 42603
spec 42534 1 42604
mp 2646 42605 5791
mp 2535 42606 5791
mp 2654 42509 42607
intro 42608
mp 42508 5791 42609
intro 42610
gen 42611
mp 42456 42497 42612
intro 42613
dne 42614
mp 42454 5791 42615
intro 42616
gen 42617
mp 42449 42451 42618
intro 42619
dne 42620
mp 2663 5791 42621
intro 42622
subst 42424 0 5 26492 42428
mp 42410 42411 42624
intro 42625
mp 2663 5791 42626
intro 42627
mp 1273 42623 42628
intro 42629
dne 42630
intro 42631
gen 42632
gen 42633
intro 42634
gen 42635
mp 42394 42435 42636
mp 2667 42385 42637
intro 42638
imp 455 42524
all 42640
imp 42641 89
imp 455 42642
imp 42643 89
imp 42644 89
imp 584 42645
imp 42646 89
imp 42647 42505
imp 2685 2403
all 42649
imp 42650 89
imp 371 42651
imp 42652 89
imp 42653 89
imp 455 42654
imp 42655 89
imp 503 42524
all 42657
imp 42658 89
imp 455 42659
imp 42660 89
imp 42661 89
imp 371 42662
imp 42663 89
imp 42656 42664
all 42665
spec 2423 17 5791
spec 42666 127 42667
spec 42648 1 42668
+ 142 2063
= 2461 42670
imp 42671 89
all 42672
imp 42673 89
imp 42674 89
all 42675
imp 42676 89
+ 142 4258
+ 282 2263
= 42678 42679
imp 42680 89
all 42681
imp 42682 89
imp 42683 89
all 42684
imp 42685 89
imp 42532 42647
imp 42686 42687
+ 282 28371
+ 127 2841
= 42689 42690
imp 42691 89
all 42692
imp 42693 89
imp 42694 89
all 42695
imp 42696 89
imp 455 42549
all 42698
imp 42699 89
imp 2685 42700
imp 42701 89
imp 42702 89
imp 584 42703
imp 42704 89
imp 42705 42557
imp 42697 42706
all 42707
+ 142 27028
+ 127 27373
= 42709 42710
imp 42711 89
all 42712
imp 42713 89
imp 42714 89
all 42715
imp 42716 89
imp 584 42581
all 42718
imp 42719 89
imp 3066 42720
imp 42721 89
imp 42722 89
imp 503 42723
imp 42724 89
imp 42725 42589
imp 42717 42726
all 42727
all 42728
spec 2540 127 5791
spec 42729 5 42730
spec 42708 17 42731
spec 42688 1 42732
imp 1415 1243
+ 2063 5
= 42735 142
imp 42736 89
all 42737
imp 42738 89
imp 42739 89
imp 2586 42740
imp 42741 89
imp 31748 42742
imp 42743 89
imp 42734 42744
imp 42745 89
+ 17 4258
= 42747 42679
imp 42748 89
all 42749
imp 42750 89
imp 42751 89
all 42752
imp 42753 89
imp 42746 42754
imp 1026 3244
= 2386 282
imp 42757 89
all 42758
imp 42759 89
imp 42760 89
imp 466 42761
imp 42762 89
imp 328 42763
imp 42764 89
imp 42756 42765
imp 42766 89
+ 599 341
= 2439 42768
imp 42769 89
all 42770
imp 42771 89
imp 42772 89
all 42773
imp 42774 89
imp 42767 42775
all 42776
spec 2627 17 5791
spec 42777 127 42778
spec 42755 5 42779
mp 2646 42780 5791
mp 42677 42733 42781
mp 2535 42782 5791
mp 2527 42669 42783
intro 42784
intro 42785
gen 42786
gen 42787
gen 42788
gen 42789
mp 2660 42639 42790
intro 42791
imp 4229 89
all 42793
= 2353 282
imp 42795 89
imp 510 42796
imp 42797 89
imp 42798 89
all 42799
imp 42800 89
imp 328 42801
imp 42802 89
imp 2563 42803
imp 42804 89
imp 42805 89
all 42806
imp 42807 89
spec 2571 17 5791
spec 42808 5 42809
+ 282 1092
= 2484 42811
imp 42812 89
all 42813
imp 42814 89
imp 42815 89
all 42816
imp 42817 89
spec 42816 1 5791
+ 5 70
+ 127 30137
= 42820 42821
spec 2619 0 5791
= 2439 1
+ 163 17
= 42825 1
* 127 0
+ 142 42827
= 1 42828
= 42828 1
add0 127
law 42831
= 42828 143
refl 42821
law 42834
subst 42833 30137 0 30139 42835
subst 42830 33281 127 42832 42836
subst 42829 42821 127 42837 42835
= 5 127
imp 1028 42839
+ 341 17
= 42841 142
imp 42842 89
all 42843
imp 42844 89
imp 42845 89
imp 827 42846
imp 42847 89
imp 580 42848
imp 42849 89
imp 42840 42850
imp 42851 89
imp 28301 89
imp 1135 3244
+ 1092 5
= 42855 282
imp 42856 89
all 42857
imp 42858 89
imp 42859 89
imp 2545 42860
imp 42861 89
imp 447 42862
imp 42863 89
imp 42854 42864
imp 42865 89
imp 42866 4219
imp 42853 42867
+ 42144 1
= 42869 599
imp 42870 89
imp 28340 42871
imp 42872 89
imp 42873 89
all 42874
imp 42875 89
imp 31748 42876
imp 42877 89
imp 2281 42878
imp 42879 89
imp 1415 3381
= 42735 599
imp 42882 89
all 42883
imp 42884 89
imp 42885 89
imp 2586 42886
imp 42887 89
imp 31748 42888
imp 42889 89
imp 42881 42890
imp 42891 89
imp 42892 2588
imp 42880 42893
all 42894
= 2546 606
imp 42896 89
imp 2545 42897
imp 42898 89
imp 42899 89
all 42900
imp 42901 89
imp 580 42902
imp 42903 89
imp 1029 42904
imp 42905 89
imp 1028 3067
= 2368 606
imp 42908 89
all 42909
imp 42910 89
imp 42911 89
imp 510 42912
imp 42913 89
imp 580 42914
imp 42915 89
imp 42907 42916
imp 42917 89
= 2353 599
imp 42918 42919
imp 42906 42920
all 42921
all 42922
spec 2615 127 5791
spec 42923 17 42924
spec 42895 1 42925
spec 42868 5 42926
mp 4229 42927 5791
mp 42852 42928 5791
subst 42826 127 42821 42838 42929
+ 2136 5
= 1 42825
= 42825 42
refl 2386
law 42934
subst 42933 70 2136 41938 42935
subst 42932 2386 42931 42936 42935
+ 5 2136
spec 31173 2136 31174
= 2439 25
refl 42820
law 42941
subst 42940 70 2136 41938 42942
subst 42824 42938 42931 42939 42943
subst 42824 42931 2386 42937 42944
subst 42824 2386 42821 42930 42945
mp 42822 42823 42946
intro 42947
mp 2621 42819 42948
intro 42949
mp 42818 5791 42950
intro 42951
gen 42952
mp 42794 42810 42953
intro 42954
dne 42955
intro 42956
gen 42957
gen 42958
gen 42959
mp 2628 42792 42960
intro 42961
+ 2577 1
= 42963 282
imp 42964 89
imp 2586 42965
imp 42966 89
imp 42967 89
all 42968
imp 42969 89
imp 447 42970
imp 42971 89
imp 2121 42972
imp 42973 89
imp 42866 2550
imp 42974 42975
imp 447 42976
imp 42892 2591
imp 42880 42978
imp 31748 42979
all 42980
imp 42919 89
imp 510 42982
imp 42983 89
imp 42918 42984
imp 42906 42985
imp 580 42986
all 42987
all 42988
spec 2609 127 5791
spec 42989 17 42990
spec 42981 5 42991
spec 42977 1 42992
mp 580 42993 28290
mp 2557 42994 5791
mp 2379 42995 5791
mp 2354 5791 5791
intro 42997
intro 42998
mp 2356 42996 42999
intro 43000
dne 43001
mp 2354 5791 43002
intro 43003
= 532 1
mp 2367 5791 5791
intro 43006
intro 43007
mp 2378 5791 43008
intro 43009
dne 43010
mp 1028 43011 5791
spec 3 1 5791
= 532 13
= 436 1
spec 49 5 5791
= 436 2136
subst 43017 17 0 5791 36561
subst 43015 26530 0 43016 43018
refl 2353
law 43020
subst 43014 69 0 43019 43021
subst 43005 2 1 43013 43022
subst 43005 1 127 43012 43023
mp 2354 5791 43024
intro 43025
mp 1091 43004 43026
intro 43027
dne 43028
intro 43029
intro 43030
gen 43031
gen 43032
gen 43033
gen 43034
mp 2616 42962 43035
intro 43036
mp 580 28273 5791
= 532 142
imp 43039 89
imp 2634 43040
imp 43041 89
= 2635 282
imp 43043 89
all 43044
imp 43045 89
imp 43046 89
imp 2634 43047
imp 43048 89
imp 2576 43044
imp 43050 89
= 31851 599
imp 43052 89
imp 28340 43053
imp 43054 89
imp 2629 89
imp 19602 43056
+ 2451 1
= 43058 599
imp 43059 89
imp 28340 43060
imp 43061 89
imp 36802 2593
imp 43063 89
imp 43062 43064
imp 28336 43065
spec 28365 1 28415
spec 43066 17 43067
mp 28327 43068 5791
mp 43051 43069 5791
mp 2629 5791 5791
intro 43071
intro 43072
mp 43057 43070 43073
intro 43074
dne 43075
subst 43055 5 17 43076 5791
intro 43077
mp 2576 5791 5791
mp 43043 43079 5791
intro 43080
mp 43051 43078 43081
mp 2582 5791 43082
intro 43083
gen 43084
mp 43045 5791 43085
intro 43086
dne 43087
intro 43088
mp 43046 5791 5791
intro 43090
intro 43091
mp 43048 5791 43092
intro 43093
dne 43094
mp 43046 43089 43095
intro 43096
mp 2634 5791 5791
intro 43098
intro 43099
mp 43048 5791 43100
intro 43101
dne 43102
mp 2634 43097 43103
intro 43104
imp 1135 42535
imp 447 43049
imp 43107 89
imp 43106 43108
mp 43107 5791 5791
intro 43110
intro 43111
mp 43109 5791 43112
intro 43113
dne 43114
mp 447 43115 5791
mp 43049 43105 43116
intro 43117
mp 2547 43118 28456
intro 43119
mp 2545 43120 28464
intro 43121
mp 2550 43122 5791
mp 43042 5791 43123
intro 43124
gen 43125
mp 2552 43038 43126
intro 43127
dne 43128
intro 43129
intro 43130
intro 43131
gen 43132
gen 43133
gen 43134
gen 43135
mp 2610 43037 43136
intro 43137
imp 32368 332
imp 39751 43139
spec 29780 183 29781
spec 43140 142 43141
imp 112 323
spec 190 0 5791
spec 43143 17 43144
mp 28278 43145 28283
mp 39747 43142 43146
intro 43079
intro 43148
mp 2581 5791 43149
intro 43150
dne 43151
mp 2576 43147 43152
mp 31748 31749 43153
= 142 17
imp 2319 89
imp 43155 43156
imp 43157 89
= 649 6
imp 43159 89
all 43160
imp 43161 89
* 208 142
+ 43163 127
= 43164 599
imp 43165 89
imp 43162 43166
imp 43167 89
* 208 17
+ 43169 5
= 43170 599
imp 43171 89
imp 188 43172
imp 43173 89
= 128 282
imp 43175 89
all 43176
imp 43177 89
= 1625 127
imp 43179 89
all 43180
imp 43181 89
= 8 599
imp 43183 89
all 43184
imp 43185 89
imp 43186 20115
imp 27656 43187
spec 229 142 5791
spec 43188 17 43189
= 752 183
imp 43191 89
all 43192
imp 43193 89
* 6 127
+ 43195 17
= 43196 606
+ 58 142
= 43198 606
imp 43199 451
imp 43197 43200
imp 43194 43201
= 649 386
imp 43203 89
all 43204
imp 43205 89
+ 924 127
= 43207 777
+ 1369 282
= 43209 777
imp 43210 219
imp 43208 43211
imp 43206 43212
all 43213
= 1433 648
imp 43215 89
all 43216
imp 43217 89
* 386 5
+ 43219 142
= 43220 810
= 674 810
imp 43222 219
imp 43221 43223
imp 43218 43224
all 43225
all 43226
= 656 1423
= 659 1423
imp 43229 219
imp 43228 43230
imp 654 43231
all 43232
all 43233
all 43234
= 656 1532
= 659 1532
imp 43237 219
imp 43236 43238
imp 654 43239
all 43240
all 43241
all 43242
all 43243
spec 668 599 5791
spec 43244 1 43245
spec 43235 5 43246
spec 43227 127 43247
spec 43214 17 43248
spec 43202 142 43249
mp 188 43250 5791
mp 43171 43251 5791
mp 43165 43252 5791
mp 43182 43190 43253
= 1433 183
imp 43255 89
all 43256
imp 43257 89
* 6 282
+ 43259 142
= 43260 606
+ 58 17
= 43262 606
imp 43263 43186
imp 43261 43264
imp 43258 43265
= 5058 386
imp 43267 89
all 43268
imp 43269 89
+ 924 282
= 43271 777
+ 1369 127
= 43273 777
imp 43274 219
imp 43272 43275
imp 43270 43276
all 43277
= 1410 648
imp 43279 89
all 43280
imp 43281 89
+ 43219 599
= 43283 810
imp 43284 43223
imp 43282 43285
all 43286
all 43287
spec 43235 127 43246
spec 43288 5 43289
spec 43278 142 43290
spec 43266 17 43291
mp 43162 43292 5791
mp 43165 43293 5791
mp 43171 43294 5791
mp 43178 43254 43295
mp 43155 5791 43296
+ 43163 5
= 43164 43298
= 27260 42
imp 43300 43155
= 6633 13
imp 43302 28359
all 43303
spec 46 127 5791
spec 43304 5 43305
spec 43301 43163 43306
= 43260 1
= 43196 43262
subst 3381 142 17 43296 16247
refl 43170
law 43311
subst 43309 17 142 43310 43312
= 1 43196
subst 43314 43170 599 5791 43312
subst 19665 43170 43298 43313 43315
subst 43308 599 43298 43316 5791
mp 43299 43307 43317
mp 2319 43297 43318
intro 43319
intro 43320
mp 43171 5791 5791
intro 43322
intro 43323
mp 43173 5791 43324
intro 43325
dne 43326
mp 43171 43321 43327
intro 43328
mp 188 5791 5791
intro 43330
intro 43331
mp 43173 5791 43332
intro 43333
dne 43334
mp 188 43329 43335
intro 43336
+ 1895 17
= 43338 606
imp 43339 89
imp 36522 43340
imp 43341 89
subst 43342 282 208 5791 5791
mp 43174 43337 43343
intro 43344
mp 43165 5791 5791
intro 43346
intro 43347
mp 43167 5791 43348
intro 43349
dne 43350
mp 43165 43345 43351
intro 43352
mp 43162 5791 5791
intro 43354
intro 43355
mp 43167 5791 43356
intro 43357
dne 43358
mp 43162 43353 43359
intro 43360
+ 35207 142
= 43362 606
imp 43363 89
imp 27646 43364
imp 43365 89
subst 43366 282 208 5791 5791
mp 43168 43361 43367
mp 43158 5791 43368
intro 43369
gen 43370
mp 31744 43154 43371
intro 43372
dne 43373
intro 43374
intro 43375
gen 43376
gen 43377
gen 43378
gen 43379
gen 43380
gen 43381
mp 2603 43138 43382
intro 43383
= 2353 142
imp 43385 89
imp 510 43386
imp 43387 89
imp 43388 89
all 43389
imp 43390 89
imp 43391 89
all 43392
imp 43393 89
imp 332 43394
spec 2365 5 5791
spec 43395 1 43396
mp 332 43397 36622
imp 42794 89
imp 1135 206
imp 2591 89
all 43401
imp 43402 89
imp 447 43403
imp 43404 89
imp 43400 43405
imp 43406 89
imp 43407 89
all 43408
imp 43409 89
spec 43408 5 5791
imp 2550 42974
imp 2591 42880
all 43413
imp 42984 42906
all 43415
all 43416
spec 2561 127 5791
spec 43417 17 43418
spec 43414 5 43419
spec 43412 1 43420
mp 2357 43421 5791
mp 2557 43411 43422
intro 43423
mp 43410 5791 43424
intro 43425
gen 43426
mp 2359 5791 43427
intro 43428
dne 43429
mp 43399 5791 43430
intro 43431
gen 43432
mp 2362 43398 43433
intro 43434
dne 43435
mp 2570 5791 43436
intro 43437
imp 206 2185
* 5 0
+ 43440 1
= 43441 17
imp 43442 89
imp 466 43443
imp 43444 89
imp 43445 89
all 43446
imp 43447 89
imp 332 43448
imp 43449 89
imp 43439 43450
imp 43451 89
spec 2568 0 5791
mp 43439 5791 36881
dne 36570
intro 43455
mp 43449 43454 43456
intro 43457
mp 43452 43453 43458
intro 43459
mp 2570 5791 43460
intro 43461
mp 207 43438 43462
intro 43463
dne 43464
gen 43465
gen 43466
mp 2572 43384 43467
intro 43468
= 319 183
imp 43470 89
all 43471
imp 43472 89
imp 201 332
imp 43473 43474
spec 29780 208 29781
spec 43475 17 43476
spec 43143 1 43144
mp 112 43478 36617
mp 323 43477 43479
mp 2356 5791 42490
intro 43481
dne 43482
mp 510 43480 43483
mp 580 16201 43484
mp 16200 43485 16236
intro 43486
dne 43487
intro 43488
mp 1029 5791 43489
spec 2551 1 5791
mp 2357 43491 5791
intro 43492
intro 43493
mp 2554 43490 43494
intro 43495
intro 43496
gen 43497
gen 43498
gen 43499
gen 43500
mp 2562 43469 43501
intro 43502
+ 127 69
+ 0 70
= 43504 43505
imp 43506 89
all 43507
imp 43508 89
imp 43509 89
all 43510
imp 43511 89
spec 2449 1 5791
spec 2448 5 43513
+ 142 69
= 43515 43505
imp 43516 89
all 43517
imp 43518 89
imp 43519 89
all 43520
imp 43521 89
+ 142 70
= 43504 43523
imp 43524 89
all 43525
imp 43526 89
imp 43527 89
all 43528
imp 43529 89
+ 142 163
+ 282 341
= 43531 43532
imp 43533 89
all 43534
imp 43535 89
imp 43536 89
all 43537
imp 43538 89
+ 282 163
+ 17 341
= 43540 43541
imp 43542 89
all 43543
imp 43544 89
imp 43545 89
all 43546
imp 43547 89
= 43531 43541
imp 43549 89
all 43550
imp 43551 89
imp 43552 89
all 43553
imp 43554 89
imp 43548 43555
imp 43539 43556
+ 282 2483
= 43558 2494
imp 43559 89
all 43560
imp 43561 89
imp 43562 89
all 43563
imp 43564 89
= 43558 2485
imp 43566 89
all 43567
imp 43568 89
imp 43569 89
all 43570
imp 43571 89
imp 2492 43572
imp 43565 43573
all 43574
spec 2481 1 5791
spec 2480 5 43576
spec 43575 17 43577
spec 43557 0 43578
+ 127 70
= 43515 43580
imp 43581 89
all 43582
imp 43583 89
imp 43584 89
all 43585
imp 43586 89
= 2439 43532
imp 43588 89
all 43589
imp 43590 89
imp 43591 89
all 43592
imp 43593 89
imp 43548 43594
spec 2504 1 5791
spec 2503 17 43596
spec 43595 5 43597
= 70 282
imp 43599 89
all 43600
imp 43601 89
+ 282 4258
+ 17 2263
= 43603 43604
imp 43605 89
all 43606
imp 43607 89
imp 43608 89
all 43609
imp 43610 89
imp 43611 43548
imp 43602 43612
= 341 599
imp 43614 89
all 43615
imp 43616 89
+ 127 28371
+ 17 2841
= 43618 43619
imp 43620 89
all 43621
imp 43622 89
imp 43623 89
all 43624
imp 43625 89
imp 43626 2492
imp 43617 43627
all 43628
spec 2514 1 5791
spec 2513 127 43630
spec 43629 17 43631
spec 43613 5 43632
mp 2524 5791 5791
intro 43634
intro 43635
mp 2526 5791 43636
intro 43637
dne 43638
mp 584 5791 5791
intro 43640
intro 43641
mp 2523 43639 43642
intro 43643
dne 43644
mp 584 43633 43645
mp 2460 43646 5791
mp 43587 43598 43647
mp 43530 43579 43648
spec 2517 1 5791
spec 2516 17 43650
mp 503 5791 5791
intro 43652
intro 43653
mp 2526 5791 43654
intro 43655
dne 43656
mp 503 43651 43657
mp 43522 43649 43658
mp 43512 43514 43659
mp 371 5791 43660
mp 584 5791 43645
imp 2685 503
imp 455 43663
all 43664
imp 43665 89
imp 43602 43666
imp 43667 89
imp 43668 89
imp 41950 43669
mp 43668 5791 5791
intro 43671
intro 43672
mp 43670 5791 43673
intro 43674
dne 43675
mp 43665 5791 5791
intro 43677
intro 43678
mp 43667 43676 43679
intro 43680
dne 43681
spec 43664 1 43682
+ 282 69
= 43684 43505
imp 43685 89
all 43686
imp 43687 89
imp 43688 89
all 43689
imp 43690 89
spec 2448 127 43513
= 43684 43523
imp 43693 89
all 43694
imp 43695 89
imp 43696 89
all 43697
imp 43698 89
+ 599 163
= 43700 43532
imp 43701 89
all 43702
imp 43703 89
imp 43704 89
all 43705
imp 43706 89
= 43700 43541
imp 43708 89
all 43709
imp 43710 89
imp 43711 89
all 43712
imp 43713 89
imp 43548 43714
imp 43707 43715
+ 606 2483
= 43717 2494
imp 43718 89
all 43719
imp 43720 89
imp 43721 89
all 43722
imp 43723 89
= 43717 2485
imp 43725 89
all 43726
imp 43727 89
imp 43728 89
all 43729
imp 43730 89
imp 2492 43731
imp 43724 43732
all 43733
spec 2480 127 43576
spec 43734 17 43735
spec 43716 0 43736
+ 282 70
= 43515 43738
imp 43739 89
all 43740
imp 43741 89
imp 43742 89
all 43743
imp 43744 89
spec 43595 127 43597
= 70 599
imp 43747 89
all 43748
imp 43749 89
= 42689 43619
imp 43751 89
all 43752
imp 43753 89
imp 43754 89
all 43755
imp 43756 89
imp 43757 43548
imp 43750 43758
= 341 606
imp 43760 89
all 43761
imp 43762 89
+ 127 27028
+ 17 27373
= 43764 43765
imp 43766 89
all 43767
imp 43768 89
imp 43769 89
all 43770
imp 43771 89
imp 43772 2492
imp 43763 43773
all 43774
spec 2513 142 43630
spec 43775 17 43776
spec 43759 127 43777
mp 455 43778 5791
+ 142 2263
= 43603 43780
imp 43781 89
all 43782
imp 43783 89
imp 43784 89
all 43785
imp 43786 89
+ 599 28371
= 43788 43619
imp 43789 89
all 43790
imp 43791 89
imp 43792 89
all 43793
imp 43794 89
+ 17 28371
+ 599 2841
= 43796 43797
imp 43798 89
all 43799
imp 43800 89
imp 43801 89
all 43802
imp 43803 89
imp 43795 43804
+ 17 27028
= 43806 42710
imp 43807 89
all 43808
imp 43809 89
imp 43810 89
all 43811
imp 43812 89
imp 43772 43813
all 43814
spec 2504 142 5791
spec 43815 127 43816
spec 43805 17 43817
mp 43787 43818 5791
mp 42686 43779 43819
mp 43745 43746 43820
mp 43699 43737 43821
mp 503 43651 5791
mp 43522 43822 43823
mp 43691 43692 43824
mp 584 43683 43825
mp 455 43826 5791
intro 43827
intro 43828
gen 43829
mp 2529 43662 43830
intro 43831
mp 2532 43661 43832
intro 43833
intro 43834
intro 43835
gen 43836
gen 43837
gen 43838
gen 43839
mp 2541 43503 43840
intro 43841
+ 0 1092
= 2484 43843
imp 43844 89
all 43845
imp 43846 89
imp 43847 89
all 43848
imp 43849 89
+ 17 42827
= 43851 2440
imp 43852 89
all 43853
imp 43854 89
spec 43848 0 5791
+ 5 30137
= 43857 43505
spec 43853 1 5791
= 43851 1
+ 0 163
= 1 43861
= 43861 1
+ 0 2136
spec 3 2136 5791
= 43861 2
refl 43505
law 43867
subst 43866 70 2136 41938 43868
subst 43863 43864 2136 43865 43869
subst 43862 43505 2136 43870 43868
subst 36625 2136 43505 43871 41938
subst 2592 70 43505 43872 36638
add0 5
law 43874
= 43851 25
refl 43857
law 43877
subst 43876 30137 0 30139 43878
subst 43860 30087 5 43875 43879
subst 43860 5 43505 43873 43880
mp 43858 43859 43881
intro 43882
mp 43855 43856 43883
intro 43884
mp 43850 5791 43885
intro 43886
gen 43887
mp 1844 5791 43888
intro 43889
dne 43890
intro 43891
gen 43892
gen 43893
mp 2518 43842 43894
intro 43895
+ 127 2263
= 42678 43897
imp 43898 89
all 43899
imp 43900 89
imp 43901 89
all 43902
imp 43903 89
+ 142 2841
= 42689 43905
imp 43906 89
all 43907
imp 43908 89
imp 43909 89
all 43910
imp 43911 89
+ 599 27028
+ 282 27373
= 43913 43914
imp 43915 89
all 43916
imp 43917 89
imp 43918 89
all 43919
imp 43920 89
* 606 436
+ 282 43922
= 43923 43905
imp 43924 89
all 43925
imp 43926 89
spec 43919 69 5791
* 599 69
+ 142 43929
* 599 70
+ 127 43931
= 43930 43932
spec 43925 70 5791
= 43923 1
* 42151 5
+ 142 43936
* 606 127
* 43938 17
+ 282 43939
= 43940 1
+ 282 42151
= 43942 1
= 42678 1
+ 127 42152
* 43938 5
+ 142 43946
= 43947 1
* 1 33110
+ 43949 127
* 606 163
+ 142 43951
= 1 43952
= 43952 1
+ 127 43949
spec 27341 43949 27342
= 43952 143
= 43951 1
* 599 2136
* 606 34926
= 43960 1
* 1 42151
* 5 43938
= 43963 59
spec 27245 17 27246
refl 43962
law 43966
subst 43964 42151 33110 43965 43967
* 34204 17
* 845 1
* 5 2841
= 43970 43971
spec 85 599 34933
spec 43972 17 43973
* 2263 17
* 28371 127
= 43976 1895
spec 27245 1 27246
refl 43975
law 43979
subst 43977 2263 34204 43978 43980
= 1 43976
* 28371 1
* 606 59
= 43983 43984
* 27028 1
* 777 59
= 43986 43987
all 43988
spec 86 599 5791
spec 43989 1 43990
spec 43985 17 43991
subst 43982 43975 43959 43992 43980
subst 43961 43975 43969 43981 43993
subst 43961 43969 43962 43974 43994
subst 43961 43962 43949 43968 43995
= 43951 2841
refl 43931
law 43998
subst 43997 70 2136 41938 43999
subst 43958 43959 43949 43996 44000
refl 43932
law 44002
subst 43957 43931 43949 44001 44003
subst 43954 43955 43950 43956 44004
subst 43953 43932 43950 44005 44003
= 43947 143
= 43946 1
* 33110 1
* 5091 5
= 44010 1
* 17 34204
* 127 845
= 44013 1
* 2136 599
spec 42301 599 42302
* 70 599
* 163 606
= 44018 27244
refl 44017
law 44020
subst 44019 70 2136 41938 44021
= 1 44018
spec 34948 599 42313
subst 44023 44017 44012 44024 44021
subst 44014 44017 44015 44022 44025
subst 44014 44015 43949 44016 44026
* 17 2263
* 127 28371
= 44029 341
refl 44028
law 44031
subst 44030 2263 34204 43978 44032
* 5091 1
* 127 2841
= 44034 44035
spec 42311 599 42312
spec 44036 1 44037
subst 44011 44028 44012 44033 44038
subst 44011 44012 43949 44027 44039
= 43946 64
refl 42152
law 44042
subst 44041 42151 33110 43965 44043
subst 44008 44009 43949 44040 44044
refl 43945
law 44046
subst 44007 42152 43949 44045 44047
subst 43948 43955 43950 43956 44048
subst 43948 43950 43932 44006 44049
+ 142 64
= 42678 44051
= 1 43938
refl 42151
law 44054
subst 44053 42151 282 5791 44055
refl 2453
law 44057
subst 44052 282 42151 44056 44058
subst 43944 43945 43932 44050 44059
subst 43943 2453 43932 44060 5791
+ 282 2136
= 43940 44062
refl 43937
law 44064
subst 44063 42151 282 5791 44065
subst 43941 2452 43932 44061 44066
* 5 33110
+ 44068 142
= 1 43940
+ 142 44068
spec 27832 44068 27833
= 43940 1625
= 43939 1
* 33110 5
* 5091 17
= 44076 1
* 17 1851
* 17 606
* 127 44079
= 44080 1
* 34916 599
= 42292 42318
spec 34949 17 34950
spec 44083 599 44084
* 69 599
* 436 606
= 44087 27244
refl 44086
law 44089
subst 44088 69 34916 41828 44090
= 1 44087
= 2017 42281
spec 42311 5 42312
spec 44093 599 44094
subst 44092 44086 44078 44095 44090
subst 44081 44086 44082 44091 44096
subst 44081 44082 44068 44085 44097
* 17 4258
* 127 26993
= 44100 341
spec 27245 5 27246
refl 44099
law 44103
subst 44101 4258 1851 44102 44104
spec 44036 5 44037
subst 44077 44099 44078 44105 44106
subst 44077 44078 44068 44098 44107
= 43939 2136
refl 43936
law 44110
subst 44109 42151 33110 43965 44111
subst 44074 44075 44068 44108 44112
subst 44073 43936 44068 44113 44065
subst 43941 44071 44069 44072 44114
subst 44070 43937 44069 44115 44065
= 43923 1625
= 43922 1
* 599 34916
* 606 2705
= 44120 1
* 5 42151
* 17 43938
= 44123 70
refl 44122
law 44125
subst 44124 42151 33110 43965 44126
* 1851 17
* 44079 1
* 17 2841
= 44129 44130
spec 34949 599 34950
spec 44131 17 44132
* 4258 17
* 26993 127
= 44135 1895
refl 44134
law 44137
subst 44136 4258 1851 44102 44138
= 1 44135
* 26993 1
* 606 70
= 44141 44142
spec 43989 5 43990
spec 44143 17 44144
subst 44140 44134 44119 44145 44138
subst 44121 44134 44128 44139 44146
subst 44121 44128 44122 44133 44147
subst 44121 44122 44068 44127 44148
= 43922 2841
refl 43929
law 44151
subst 44150 69 34916 41828 44152
subst 44118 44119 44068 44149 44153
refl 43930
law 44155
subst 44117 43929 44068 44154 44156
subst 43935 44071 44069 44072 44157
subst 43935 44069 43937 44116 44158
subst 43935 43937 43932 44067 44159
mp 43933 43934 44160
intro 44161
mp 43927 43928 44162
intro 44163
mp 43921 5791 44164
intro 44165
gen 44166
mp 2456 5791 44167
intro 44168
dne 44169
mp 43912 5791 44170
intro 44171
gen 44172
mp 2459 5791 44173
intro 44174
dne 44175
mp 43904 5791 44176
intro 44177
gen 44178
mp 2508 5791 44179
intro 44180
dne 44181
intro 44182
intro 44183
gen 44184
gen 44185
gen 44186
gen 44187
mp 2515 43896 44188
intro 44189
spec 42684 1 5791
= 2485 2484
spec 42672 5 5791
+ 142 42144
= 1 44194
refl 2484
law 44196
subst 44195 2484 2485 5791 44197
mp 44192 44193 44198
intro 44199
mp 42674 44191 44200
intro 44201
mp 42686 5791 44202
intro 44203
gen 44204
mp 2488 5791 44205
intro 44206
dne 44207
mp 42677 5791 44208
intro 44209
gen 44210
mp 2491 5791 44211
intro 44212
dne 44213
intro 44214
gen 44215
gen 44216
gen 44217
mp 2505 44190 44218
intro 44219
= 43603 43897
imp 44221 89
all 44222
imp 44223 89
imp 44224 89
all 44225
imp 44226 89
= 43788 43905
imp 44228 89
all 44229
imp 44230 89
imp 44231 89
all 44232
imp 44233 89
+ 606 27028
= 44235 43914
imp 44236 89
all 44237
imp 44238 89
imp 44239 89
all 44240
imp 44241 89
+ 777 26653
+ 599 27860
= 44243 44244
imp 44245 89
all 44246
imp 44247 89
imp 44248 89
all 44249
imp 44250 89
* 777 148
+ 606 44252
= 44253 43914
imp 44254 89
all 44255
imp 44256 89
spec 44249 150 5791
* 606 150
+ 599 44259
* 606 25
+ 142 44261
= 44260 44262
spec 44255 25 5791
= 44253 1
+ 599 43938
+ 44266 28371
+ 606 25214
* 777 17
+ 44268 44269
= 44270 1
+ 282 26993
+ 44272 28371
+ 599 27011
+ 44274 44269
= 44275 1
+ 42689 26993
+ 599 44269
+ 44278 27011
= 44279 1
+ 43905 26993
+ 282 27028
+ 44282 27011
= 44283 1
+ 44079 142
+ 27244 44285
* 777 150
+ 282 44287
= 1 44288
= 44288 1
+ 27244 44079
+ 142 44291
* 127 777
+ 1137 44293
+ 282 44294
= 44295 1
+ 142 44079
+ 27244 44297
+ 282 44293
+ 1137 44299
+ 1137 1
= 44300 44301
spec 27832 44079 27833
refl 44298
law 44304
subst 44302 44297 44285 44303 44305
+ 282 44301
+ 1137 1625
= 44307 44308
spec 27693 27244 27694
spec 44309 44079 44310
subst 44296 44298 44286 44306 44311
= 44288 1625
= 44287 1
* 606 42
* 777 28541
= 44316 1
+ 2841 26993
+ 27028 27011
= 44319 1
+ 27244 26993
+ 1137 27011
= 44322 44301
spec 27749 17 27750
refl 44321
law 44325
subst 44323 26993 44079 44324 44326
+ 1 27011
= 44319 44328
spec 27749 1 27750
refl 44318
law 44331
subst 44329 2841 27244 44330 44332
subst 44320 44321 44291 44327 44333
spec 27863 1 27864
spec 27375 17 44335
subst 44317 44318 44291 44334 44336
= 44287 27373
spec 33274 1 33275
refl 44261
law 44340
subst 44338 25 42 44339 44341
subst 44314 44315 44291 44337 44342
refl 44262
law 44344
subst 44313 44261 44291 44343 44345
subst 44290 44292 44286 44312 44346
subst 44289 44262 44286 44347 44345
+ 27244 142
+ 44349 44079
+ 1137 282
+ 44351 44293
= 44352 1
+ 44351 1
= 44354 44308
* 17 810
+ 44356 5
+ 44357 1
+ 44356 8
= 44358 44359
all 44360
spec 23 27244 5791
spec 44361 142 44362
spec 44355 44079 44363
subst 44353 44298 44286 44306 44364
+ 44349 26993
+ 44351 27011
= 44367 44354
refl 44366
law 44369
subst 44368 26993 44079 44324 44370
= 44283 44328
= 44282 1
+ 142 27244
spec 27832 27244 27833
= 44282 1625
refl 43905
law 44377
subst 44376 2841 27244 44330 44378
subst 44373 44374 44349 44375 44379
refl 44281
law 44381
subst 44372 43905 44349 44380 44382
subst 44284 44366 44350 44371 44383
subst 44284 44350 44286 44365 44384
subst 44284 44286 44262 44348 44385
= 44279 44328
refl 44277
law 44388
subst 44387 42689 43905 5791 44389
subst 44280 44281 44262 44386 44390
+ 44079 282
+ 845 44392
= 1 44279
+ 845 282
+ 44395 44079
* 17 777
+ 44397 599
+ 44398 44293
= 44399 1
+ 282 44079
+ 845 44401
+ 599 44293
+ 44397 44403
+ 44397 1
= 44404 44405
spec 27382 44079 27383
refl 44402
law 44408
subst 44406 44401 44392 44407 44409
+ 44398 1
+ 44397 1417
= 44411 44412
* 127 810
+ 44414 5
+ 44415 1
+ 44414 8
= 44416 44417
all 44418
spec 23 845 5791
spec 44419 282 44420
spec 44413 44079 44421
subst 44400 44402 44393 44410 44422
+ 44395 26993
+ 44398 27011
= 44425 44411
refl 44424
law 44427
subst 44426 26993 44079 44324 44428
= 44278 1
+ 282 845
spec 27382 845 27383
= 44278 1417
spec 27749 5 27750
refl 42689
law 44435
subst 44433 28371 845 44434 44436
subst 44430 44431 44395 44432 44437
subst 44387 42689 44395 44438 44389
subst 44280 44424 44396 44429 44439
subst 44280 44396 44393 44423 44440
subst 44394 44277 44393 44441 44389
+ 44392 845
+ 44293 599
+ 44444 44397
= 44445 1
+ 44079 44395
+ 44293 44405
+ 44293 1
+ 44397 44449
= 44448 44450
* 142 810
+ 44452 8
+ 44452 1
+ 5 44454
= 44453 44455
all 44456
spec 34 44079 5791
spec 44457 845 44458
spec 44451 282 44459
+ 44079 44431
+ 599 44397
+ 44293 44462
= 44463 44449
refl 44461
law 44465
subst 44464 44431 44395 44432 44466
+ 44444 1
+ 44293 1417
= 44468 44469
+ 44452 5
+ 44471 1
= 44472 44453
all 44473
spec 23 44079 5791
spec 44474 282 44475
spec 44470 845 44476
subst 44446 44461 44447 44467 44477
subst 44446 44447 44393 44460 44478
+ 44392 28371
+ 44444 44269
= 44481 44468
refl 44480
law 44483
subst 44482 28371 845 44434 44484
+ 1 44269
= 44275 44486
= 44274 1
= 44274 1417
refl 44272
law 44490
subst 44489 26993 44079 44324 44491
subst 44488 44401 44392 44407 44492
refl 44273
law 44494
subst 44487 44272 44392 44493 44495
subst 44276 44480 44443 44485 44496
subst 44276 44443 44393 44479 44497
subst 44276 44393 44277 44442 44498
subst 44276 44277 44262 44391 44499
= 44270 44486
refl 44267
law 44502
subst 44501 44266 44272 5791 44503
subst 44271 44273 44262 44500 44504
+ 5091 599
+ 845 44506
= 1 44270
+ 44506 845
+ 25048 606
+ 44510 44397
= 44511 1
+ 845 599
+ 5091 44513
+ 25048 44405
+ 44397 33331
= 44515 44516
+ 25084 8
+ 25084 1
+ 5 44519
= 44518 44520
all 44521
spec 34 5091 5791
spec 44522 845 44523
spec 44517 599 44524
+ 599 845
+ 5091 44526
+ 606 44397
+ 25048 44528
= 44529 33331
spec 16730 845 16731
refl 44527
law 44532
subst 44530 44526 44513 44531 44533
+ 44510 1
+ 25048 2797
= 44535 44536
+ 25084 5
+ 44538 1
= 44539 44518
all 44540
spec 23 5091 5791
spec 44541 599 44542
spec 44537 845 44543
subst 44512 44527 44514 44534 44544
subst 44512 44514 44507 44525 44545
+ 44506 28371
+ 44510 44269
= 44548 44535
refl 44547
law 44550
subst 44549 28371 845 44434 44551
= 44268 1
+ 599 5091
spec 16730 5091 16731
= 44268 2797
spec 27749 127 27750
refl 44266
law 44558
subst 44556 43938 5091 44557 44559
subst 44553 44554 44506 44555 44560
subst 44501 44266 44506 44561 44503
subst 44271 44547 44509 44552 44562
subst 44271 44509 44507 44546 44563
subst 44508 44267 44507 44564 44503
+ 845 5091
+ 599 44566
+ 44397 25048
+ 606 44568
= 44569 1
+ 845 44554
+ 606 25048
+ 44397 44572
= 44573 44405
refl 44571
law 44575
subst 44574 44554 44506 44555 44576
+ 606 44405
+ 44397 2797
= 44578 44579
spec 16684 845 16685
spec 44580 5091 44581
subst 44570 44571 44507 44577 44582
= 44253 2797
= 44252 1
* 606 28541
* 777 28717
= 44587 1
+ 28371 43938
+ 44269 25214
= 44590 1
+ 845 43938
+ 44397 25214
= 44593 44405
refl 44592
law 44595
subst 44594 43938 5091 44557 44596
+ 1 25214
= 44590 44598
refl 44589
law 44600
subst 44599 28371 845 44434 44601
subst 44591 44592 44566 44597 44602
* 777 25
+ 44269 27373
= 44604 44605
spec 27863 5 27864
spec 44606 127 44607
subst 44588 44589 44566 44603 44608
= 44252 27373
spec 27341 5 27342
refl 44259
law 44612
subst 44610 150 28541 44611 44613
subst 44585 44586 44566 44609 44614
refl 44260
law 44616
subst 44584 44259 44566 44615 44617
subst 44265 44567 44507 44583 44618
subst 44265 44507 44267 44565 44619
subst 44265 44267 44262 44505 44620
mp 44263 44264 44621
intro 44622
mp 44257 44258 44623
intro 44624
mp 44251 5791 44625
intro 44626
gen 44627
mp 43908 5791 44628
intro 44629
dne 44630
mp 44242 5791 44631
intro 44632
gen 44633
mp 43911 5791 44634
intro 44635
dne 44636
mp 44234 5791 44637
intro 44638
gen 44639
mp 2456 5791 44640
intro 44641
dne 44642
mp 44227 5791 44643
intro 44644
gen 44645
mp 2459 5791 44646
intro 44647
dne 44648
intro 44649
intro 44650
gen 44651
gen 44652
gen 44653
gen 44654
mp 2482 44220 44655
intro 44656
+ 127 161
= 1092 44658
imp 44659 89
all 44660
imp 44661 89
= 1092 161
imp 44663 89
all 44664
imp 44665 89
= 2063 28144
imp 44667 89
all 44668
imp 44669 89
= 2063 142
imp 44671 89
all 44672
imp 44673 89
imp 44670 44674
imp 2067 44675
= 2263 18
imp 44677 89
all 44678
imp 44679 89
imp 44680 38835
imp 2306 44681
all 44682
spec 2437 127 5791
spec 44683 17 44684
spec 44676 163 44685
= 163 163
spec 44664 5 5791
refl 163
law 44689
mp 44687 44688 44690
intro 44691
mp 44666 44686 44692
= 341 2439
spec 44660 1 5791
= 2483 1
= 1 44658
refl 2439
law 44698
subst 44697 2439 2440 5791 44699
+ 0 2483
= 1 44701
= 44701 1
+ 0 1895
spec 3 1895 5791
= 44701 2
refl 2440
law 44707
subst 44706 341 1895 41372 44708
subst 44703 44704 1895 44705 44709
subst 44702 2440 1895 44710 44708
subst 44696 1895 2440 44711 41372
subst 44696 2440 2439 44700 44712
mp 44694 44695 44713
intro 44714
mp 44662 44693 44715
mp 2509 5791 44716
intro 44717
gen 44718
mp 2443 5791 44719
intro 44720
dne 44721
mp 345 5791 44722
intro 44723
gen 44724
mp 2446 5791 44725
intro 44726
dne 44727
intro 44728
gen 44729
gen 44730
mp 2450 44657 44731
intro 44732
= 341 31108
imp 44734 89
all 44735
imp 44736 89
= 1092 17
imp 44738 89
all 44739
imp 44740 89
= 1092 18
imp 44742 89
all 44743
imp 44744 89
imp 44745 1096
imp 44741 44746
spec 36554 1 36555
spec 44747 5 44748
mp 1182 44749 5791
subst 1096 8 13 31175 5791
mp 44737 44750 44751
intro 44752
intro 44753
gen 44754
gen 44755
gen 44756
mp 2438 44733 44757
intro 44758
= 1092 2895
imp 44760 89
all 44761
= 2063 127
imp 44763 89
all 44764
imp 44765 89
= 3330 142
imp 44767 89
all 44768
imp 44769 89
spec 102 142 5791
subst 2306 0 17 16236 44771
intro 44772
= 128 0
imp 44774 89
all 44775
imp 44776 89
spec 2341 17 5791
+ 0 142
= 38215 44779
imp 44780 89
all 44781
imp 44782 89
+ 0 5
= 33362 44784
imp 44785 89
all 44786
imp 44787 89
= 143 0
imp 44789 89
all 44790
imp 44791 89
imp 44788 44792
= 27225 18
imp 44794 89
all 44795
imp 44796 89
imp 44797 36602
all 44798
spec 181 17 5791
spec 44799 0 44800
spec 44793 127 44801
= 3330 44779
imp 44803 89
all 44804
imp 44805 89
= 38215 3329
imp 44807 89
all 44808
imp 44809 89
= 32566 4283
imp 44811 89
all 44812
imp 44813 89
+ 4283 1
= 44815 5
imp 44816 89
all 44817
imp 44818 89
= 32566 5
imp 44820 89
all 44821
imp 44822 89
imp 44819 44823
imp 44814 44824
+ 0 127
= 38159 17
imp 44827 89
all 44828
imp 44829 89
= 38159 5
imp 44831 89
all 44832
imp 44833 89
imp 123 44834
imp 44830 44835
all 44836
spec 140 27273 5791
spec 44837 2895 44838
spec 44825 44826 44839
= 27273 2895
= 27276 1
imp 44842 44823
spec 125 27273 5791
spec 44843 2895 44844
refl 2895
law 44846
subst 40172 2895 27273 27343 44847
mp 44841 44845 44848
mp 44810 44840 44849
= 143 44779
imp 44851 89
all 44852
imp 44853 89
= 44815 282
imp 44855 89
all 44856
imp 44857 89
imp 27593 44819
imp 44858 44859
= 4343 17
imp 44861 89
all 44862
imp 44863 89
= 4343 5
imp 44865 89
all 44866
imp 44867 89
imp 123 44868
imp 44864 44869
all 44870
spec 140 2895 5791
spec 44871 127 44872
spec 44860 44826 44873
mp 44770 44874 5791
= 127 44826
imp 20235 27593
spec 125 127 5791
spec 44877 44826 44878
= 1 44779
spec 3 127 5791
refl 44826
law 44882
subst 44880 44826 127 44881 44883
mp 44876 44879 44884
mp 44854 44875 44885
mp 44806 44850 44886
mp 44783 44802 44887
mp 44777 44778 44888
mp 1028 44773 44889
intro 44890
= 43058 142
imp 44892 89
all 44893
imp 44894 89
= 3330 2451
imp 44896 89
all 44897
imp 44898 89
= 44815 42151
imp 44900 89
all 44901
imp 44902 89
+ 42151 1
= 44904 5
imp 44905 89
all 44906
imp 44907 89
imp 44908 44819
imp 44903 44909
spec 44871 1092 44872
spec 44910 127 44911
= 2895 1092
= 3329 1
imp 44914 44819
spec 125 2895 5791
spec 44915 1092 44916
= 1 2451
refl 1092
law 44919
subst 44918 1092 2895 5791 44920
mp 44913 44917 44921
mp 44899 44912 44922
= 42869 142
imp 44924 89
all 44925
imp 44926 89
= 43058 42144
imp 44928 89
all 44929
imp 44930 89
= 44904 41194
imp 44932 89
all 44933
imp 44934 89
+ 41194 1
= 44936 5
imp 44937 89
all 44938
imp 44939 89
imp 44940 44908
imp 44935 44941
+ 43938 1
= 44943 17
imp 44944 89
all 44945
imp 44946 89
= 44943 5
imp 44948 89
all 44949
imp 44950 89
imp 123 44951
imp 44947 44952
all 44953
spec 140 1092 5791
spec 44954 2483 44955
spec 44942 127 44956
= 1625 282
imp 44958 89
all 44959
imp 44960 89
= 1417 599
imp 44962 89
all 44963
imp 44964 89
= 44904 4258
imp 44966 89
all 44967
imp 44968 89
imp 123 44969
imp 44965 44970
= 2797 606
imp 44972 89
all 44973
imp 44974 89
= 26994 28371
imp 44976 89
all 44977
imp 44978 89
imp 123 44979
imp 44975 44980
all 44981
= 4337 127
imp 44983 89
all 44984
imp 44985 89
+ 44269 1
= 44987 163
imp 44988 89
all 44989
imp 44990 89
imp 123 44991
imp 44986 44992
all 44993
all 44994
spec 172 142 5791
spec 44995 142 44996
spec 44982 1 44997
spec 44971 5 44998
spec 107 142 5791
mp 44961 44999 45000
imp 375 367
spec 221 5 5791
spec 45002 1 45003
mp 215 45004 5791
mp 219 45001 45005
mp 44931 44957 45006
= 2483 127
= 42144 1
imp 45009 44940
spec 125 2483 5791
spec 45010 127 45011
mp 45008 45012 5791
mp 44927 45007 45013
mp 44895 44923 45014
mp 44770 44891 45015
mp 44766 5791 45016
intro 45017
= 2263 142
imp 45019 89
all 45020
imp 45021 89
spec 45020 1 5791
= 42670 3329
+ 1 4258
= 45025 27260
= 4258 142
imp 45026 45027
+ 1 26993
= 45029 13
= 26993 5
imp 45030 45031
all 45032
spec 46 2063 5791
spec 45033 127 45034
spec 45028 142 45035
= 43603 1
+ 42144 2063
+ 41194 4258
= 45039 1
* 282 25
* 599 150
= 45042 1
= 45042 2263
refl 45041
law 45045
subst 45044 25 5 5791 45046
subst 45043 2451 3329 5791 45047
= 1 45042
* 599 128
+ 41194 2263
= 45050 45051
* 606 8
+ 28371 2841
= 45053 45054
all 45055
spec 74 282 5791
spec 45056 17 45057
spec 45052 1 45058
subst 45049 45041 45038 45059 45046
subst 45040 45041 3329 45048 45060
= 43603 45025
= 1 41194
refl 42144
law 45064
subst 45063 42144 142 5791 45065
refl 42670
law 45067
subst 45062 142 42144 45066 45068
subst 45037 45038 3329 45061 45069
mp 45024 45036 45070
mp 44763 45023 45071
intro 45072
mp 45022 5791 45073
intro 45074
gen 45075
mp 122 5791 45076
intro 45077
dne 45078
mp 44766 5791 45079
intro 45080
mp 215 45018 45081
intro 45082
dne 45083
mp 44766 5791 45084
intro 45085
gen 45086
mp 44762 5791 45087
intro 45088
dne 45089
mp 44741 5791 45090
intro 45091
gen 45092
mp 344 5791 45093
intro 45094
dne 45095
intro 45096
intro 45097
gen 45098
gen 45099
gen 45100
mp 2433 44759 45101
intro 45102
mp 2408 5791 5791
intro 45104
intro 45105
mp 2410 5791 45106
intro 45107
dne 45108
mp 371 5791 5791
intro 45110
intro 45111
mp 2407 45109 45112
intro 45113
dne 45114
mp 371 5791 45115
mp 2410 5791 43654
intro 45117
dne 45118
mp 503 5791 45119
imp 584 503
imp 455 45121
all 45122
imp 45123 89
imp 36665 45124
imp 45125 89
imp 45126 89
imp 41950 45127
mp 45126 5791 5791
intro 45129
intro 45130
mp 45128 5791 45131
intro 45132
dne 45133
mp 45123 5791 5791
intro 45135
intro 45136
mp 45125 45134 45137
intro 45138
dne 45139
spec 45122 1 45140
mp 584 45141 5791
mp 503 45142 5791
intro 45143
intro 45144
gen 45145
mp 2414 45120 45146
intro 45147
mp 2417 45116 45148
intro 45149
intro 45150
gen 45151
gen 45152
gen 45153
mp 2424 45103 45154
intro 45155
imp 2379 89
all 45157
imp 45158 89
imp 42866 89
all 45160
imp 45161 89
spec 45160 1 5791
imp 2550 42866
imp 2591 42892
all 45165
imp 42984 42918
all 45167
all 45168
spec 2383 127 5791
spec 45169 17 45170
spec 45166 5 45171
spec 45164 1 45172
mp 2357 45173 5791
mp 2379 45163 45174
intro 45175
mp 45162 5791 45176
intro 45177
gen 45178
mp 2359 5791 45179
intro 45180
dne 45181
mp 45159 5791 45182
intro 45183
gen 45184
mp 2362 43398 45185
intro 45186
dne 45187
mp 2400 5791 45188
intro 45189
= 5 5
imp 206 45191
+ 59 17
= 45193 17
imp 45194 89
all 45195
imp 45196 89
imp 45197 89
imp 201 45198
imp 45199 89
imp 332 45200
imp 45201 89
imp 45192 45202
imp 45203 89
spec 2398 5 5791
intro 17882
mp 45192 5791 45206
mp 45201 45207 43456
intro 45208
mp 45204 45205 45209
intro 45210
mp 2400 5791 45211
intro 45212
mp 207 45190 45213
intro 45214
dne 45215
gen 45216
gen 45217
mp 2402 45156 45218
intro 45219
mp 2367 5791 43489
mp 510 5791 43483
spec 2370 5 5791
mp 2356 5791 42999
intro 45224
dne 45225
mp 2354 45223 45226
intro 45227
mp 2372 45222 45228
intro 45229
intro 45230
mp 2376 45221 45231
intro 45232
intro 45233
gen 45234
gen 45235
gen 45236
gen 45237
mp 2384 45220 45238
intro 45239
spec 425 1 5791
mp 332 45241 5791
imp 4225 89
all 45243
imp 45244 89
imp 42801 89
all 45246
imp 45247 89
subst 1123 5 208 5791 17882
= 7 183
imp 45250 89
all 45251
imp 45252 89
+ 1369 5
= 45254 142
imp 45255 89
all 45256
imp 45257 89
imp 45258 89
imp 45253 45259
imp 45260 89
imp 45261 89
all 45262
spec 403 1 5791
spec 402 17 45264
+ 43219 1
= 45266 282
imp 45267 89
imp 42473 45268
imp 45269 89
imp 45270 89
all 45271
imp 45272 89
imp 45273 89
all 45274
imp 45275 89
= 7 650
imp 45277 89
all 45278
imp 45279 89
+ 655 1
= 45281 599
imp 45282 89
imp 45280 45283
imp 45284 89
imp 45285 89
all 45286
imp 45287 89
imp 45288 89
all 45289
imp 45290 89
spec 45289 1 5791
imp 673 45256
imp 45293 89
spec 45271 5 5791
mp 673 5791 5791
mp 45255 45296 5791
intro 45297
mp 45294 45295 45298
intro 45299
mp 45273 45292 45300
intro 45301
mp 45291 5791 45302
intro 45303
gen 45304
mp 45257 5791 45305
intro 45306
dne 45307
intro 45308
mp 45258 5791 5791
intro 45310
intro 45311
mp 45260 5791 45312
intro 45313
dne 45314
mp 45258 45309 45315
intro 45316
mp 45253 5791 5791
intro 45318
intro 45319
mp 45260 5791 45320
intro 45321
dne 45322
mp 45253 45317 45323
intro 45324
mp 45261 45325 5791
mp 45276 5791 45326
intro 45327
gen 45328
mp 45263 45265 45329
intro 45330
dne 45331
subst 45248 208 5 45249 45332
mp 45245 5791 45333
intro 45334
gen 45335
mp 211 45242 45336
intro 45337
dne 45338
intro 45339
gen 45340
gen 45341
mp 2366 45240 45342
intro 45343
mp 102 5791 42256
spec 92 1 5791
mp 92 5791 45346
gen 36913
mp 2345 45347 45348
intro 45349
mp 2348 45345 45350
intro 45351
gen 45352
mp 2352 45344 45353
intro 45354
spec 229 1 5791
spec 228 0 45356
mp 2340 45357 5791
mp 112 45358 36617
intro 45359
gen 45360
mp 2342 45355 45361
intro 45362
imp 2873 2835
imp 45364 89
imp 45365 89
all 45366
imp 45367 89
imp 45368 2849
imp 45369 89
imp 45370 89
imp 2997 45371
imp 45372 89
imp 45373 89
imp 2858 45374
imp 45375 89
imp 4011 2999
imp 45377 89
imp 45378 89
all 45379
imp 45380 89
imp 45381 3007
imp 45382 89
imp 45383 89
imp 34964 45384
imp 45385 89
imp 45386 89
imp 3997 45387
imp 45388 89
= 17 142
imp 45389 45390
imp 45376 45391
imp 33736 36802
imp 40384 45393
all 45394
all 45395
spec 38942 5 38966
spec 45396 1 45397
spec 36833 127 45398
spec 45392 17 45399
mp 2318 45400 5791
mp 2279 45401 5791
mp 42839 5791 45402
intro 45403
gen 45404
mp 2329 5791 45405
intro 45406
dne 45407
intro 45408
gen 45409
intro 45410
gen 45411
gen 45412
gen 45413
gen 45414
mp 2337 45363 45415
intro 45416
imp 2218 89
= 8 282
imp 45419 89
all 45420
imp 45421 89
imp 45422 20235
imp 27593 45423
spec 229 127 5791
spec 45424 5 45425
imp 2250 2685
all 45427
imp 45428 2101
imp 2101 45428
imp 45430 89
imp 45429 45431
imp 2295 2296
all 45433
imp 2873 2998
all 45435
imp 4011 3066
all 45437
imp 45438 43182
imp 43182 45438
imp 45440 89
imp 45439 45441
imp 45442 89
imp 2883 45443
imp 45436 45444
imp 2796 45445
imp 2783 45446
imp 30290 15583
all 45448
imp 34998 2787
all 45450
imp 45451 27652
imp 27652 45451
imp 45453 89
imp 45452 45454
imp 45455 89
imp 30242 45456
imp 45449 45457
imp 15590 45458
imp 28582 45459
all 45460
imp 30722 1080
all 45462
imp 31291 584
all 45464
= 2797 17
imp 45466 89
all 45467
imp 45468 89
imp 45465 45469
imp 45469 45465
imp 45471 89
imp 45470 45472
imp 45473 89
imp 28642 45474
imp 45463 45475
imp 1091 45476
imp 28637 45477
all 45478
all 45479
imp 30849 1080
all 45481
imp 28806 584
all 45483
imp 45484 2101
imp 2101 45484
imp 45486 89
imp 45485 45487
imp 45488 89
imp 28821 45489
imp 45482 45490
imp 1091 45491
imp 28815 45492
all 45493
all 45494
all 45495
spec 2114 282 5791
spec 45496 127 45497
spec 45480 142 45498
spec 45461 5 45499
spec 45447 1 45500
= 2797 5
imp 45502 89
all 45503
imp 45504 89
imp 45505 89
imp 45506 4268
spec 646 282 5791
spec 45507 51 45508
mp 45418 45509 5791
mp 2261 45501 45510
mp 2262 45511 5791
imp 3015 45436
imp 33677 45449
all 45514
imp 30722 1081
imp 45516 89
imp 45517 89
all 45518
imp 45519 89
imp 1091 28642
imp 28637 45521
imp 45522 89
imp 45520 45523
imp 45524 89
imp 45525 89
imp 1029 45526
imp 45527 89
imp 45528 89
imp 30708 45529
imp 45530 89
imp 45531 45463
all 45532
all 45533
spec 2171 282 5791
spec 45534 142 45535
spec 45515 5 45536
spec 45513 1 45537
mp 2318 45538 5791
mp 45434 45512 45539
imp 3015 3006
imp 33677 33668
all 45542
imp 45531 45522
all 45544
all 45545
spec 2176 282 5791
spec 45546 142 45547
spec 45543 5 45548
spec 45541 1 45549
mp 2318 45550 5791
mp 2261 45551 45510
mp 2262 45552 5791
mp 2307 45540 45553
mp 45429 5791 5791
intro 45555
intro 45556
mp 45432 45554 45557
intro 45558
dne 45559
imp 45389 45438
imp 30290 2787
all 45562
imp 33677 45563
all 45564
imp 30722 584
all 45566
imp 45531 45567
all 45568
all 45569
spec 2183 282 5791
spec 45570 142 45571
spec 45565 127 45572
spec 45561 17 45573
mp 2279 45574 5791
mp 45428 45560 45575
mp 2101 45426 45576
imp 2295 2685
all 45578
imp 45579 42374
imp 42374 45579
imp 45581 89
imp 45580 45582
imp 2250 2251
all 45584
imp 4011 2998
all 45586
imp 2873 3066
all 45588
imp 45589 43178
imp 43178 45589
imp 45591 89
imp 45590 45592
imp 45593 89
imp 2883 45594
imp 45587 45595
imp 2796 45596
imp 2783 45597
imp 33898 2787
all 45599
imp 45600 2101
imp 2101 45600
imp 45602 89
imp 45601 45603
imp 45604 89
imp 30242 45605
imp 45449 45606
imp 15590 45607
imp 28582 45608
all 45609
imp 28733 584
all 45611
imp 45612 36602
imp 36602 45612
imp 45614 89
imp 45613 45615
imp 45616 89
imp 28642 45617
imp 45463 45618
imp 1091 45619
imp 28637 45620
all 45621
all 45622
spec 45496 5 45497
spec 45623 142 45624
spec 45610 127 45625
spec 45598 17 45626
mp 2261 45627 45510
mp 2262 45628 5791
imp 45389 45587
spec 45515 127 45536
spec 45630 17 45631
mp 2279 45632 5791
mp 45585 45629 45633
imp 45389 3006
spec 45543 127 45548
spec 45635 17 45636
mp 2279 45637 5791
mp 2261 45638 45510
mp 2262 45639 5791
mp 2268 45634 45640
mp 45580 5791 5791
intro 45642
intro 45643
mp 45583 45641 45644
intro 45645
dne 45646
imp 3015 45589
spec 45565 5 45572
spec 45648 1 45649
mp 2318 45650 5791
mp 45579 45647 45651
mp 42374 45577 45652
mp 2319 5791 45653
intro 45654
imp 2295 2188
imp 45656 89
imp 45657 89
all 45658
imp 45659 89
imp 2194 2307
imp 2261 45661
imp 45662 89
imp 45660 45663
imp 45664 89
imp 45665 89
imp 2186 45666
imp 45667 89
imp 45668 89
imp 2280 45669
imp 45670 89
imp 2185 1028
imp 2873 2188
imp 45673 89
imp 45674 89
all 45675
imp 45676 89
imp 2194 2883
imp 2783 45678
imp 45679 89
imp 45677 45680
imp 45681 89
imp 45682 89
imp 45672 45683
imp 45684 89
imp 45685 89
imp 2858 45686
imp 45687 89
imp 45688 1028
imp 30290 2188
imp 45690 89
imp 45691 89
all 45692
imp 45693 89
imp 2194 30242
imp 28582 45695
imp 45696 89
imp 45694 45697
imp 45698 89
imp 45699 89
imp 2186 45700
imp 45701 89
imp 45702 89
imp 30274 45703
imp 45704 89
imp 45705 1026
all 45706
spec 2208 282 5791
spec 45707 5 45708
spec 45689 1 45709
imp 206 1028
= 2136 5
imp 45712 89
imp 2873 45713
imp 45714 89
imp 45715 89
all 45716
imp 45717 89
imp 207 2846
imp 2783 45719
imp 45720 89
imp 45718 45721
imp 45722 89
imp 45723 89
imp 45711 45724
imp 45725 89
imp 45726 89
imp 2858 45727
imp 45728 89
subst 45729 142 0 5791 5791
mp 45671 45710 45730
subst 1123 5 0 45731 17882
imp 2185 1135
imp 42250 89
imp 2250 45734
imp 45735 89
imp 45736 89
all 45737
imp 45738 89
imp 2194 2268
imp 2261 45740
imp 45741 89
imp 45739 45742
imp 45743 89
imp 45744 89
imp 45733 45745
imp 45746 89
imp 45747 89
imp 2219 45748
imp 45749 89
imp 2185 1415
imp 4011 2188
imp 45752 89
imp 45753 89
all 45754
imp 45755 89
imp 45756 45680
imp 45757 89
imp 45758 89
imp 45751 45759
imp 45760 89
imp 45761 89
imp 3997 45762
imp 45763 89
imp 45764 1415
spec 45707 127 45708
spec 45765 17 45766
imp 206 1415
= 3743 5
imp 45769 89
imp 4011 45770
imp 45771 89
imp 45772 89
all 45773
imp 45774 89
imp 207 34655
imp 2783 45776
imp 45777 89
imp 45775 45778
imp 45779 89
imp 45780 89
imp 45768 45781
imp 45782 89
imp 45783 89
imp 3997 45784
imp 45785 89
subst 45786 142 0 5791 5791
mp 45750 45767 45787
subst 20235 0 5 45732 45788
mp 2319 5791 45789
intro 45790
mp 2262 45655 45791
intro 45792
dne 45793
mp 2319 5791 45794
intro 45795
imp 3015 2858
imp 33677 30274
all 45798
imp 45531 30708
all 45800
all 45801
spec 2213 282 5791
spec 45802 142 45803
spec 45799 5 45804
spec 45797 1 45805
mp 2318 45806 5791
mp 2218 45807 5791
subst 1123 5 0 45808 17882
imp 45389 3997
spec 45799 127 45804
spec 45810 17 45811
mp 2279 45812 5791
mp 2218 45813 5791
subst 20235 0 5 45809 45814
mp 2319 5791 45815
intro 45816
mp 45418 45796 45817
intro 45818
dne 45819
intro 45820
intro 45821
gen 45822
gen 45823
gen 45824
gen 45825
gen 45826
gen 45827
mp 2327 45417 45828
intro 45829
mp 1025 5791 5791
intro 45831
mp 1099 5791 5791
intro 45833
intro 45834
mp 1101 5791 45835
intro 45836
dne 45837
mp 1099 45832 45838
intro 45839
mp 1086 5791 5791
intro 45841
intro 45842
mp 1101 5791 45843
intro 45844
dne 45845
mp 1086 45840 45846
intro 45847
mp 1102 5791 5791
intro 45849
intro 45850
mp 1104 5791 45851
intro 45852
dne 45853
mp 1102 45848 45854
intro 45855
mp 1104 5791 28486
intro 45857
dne 45858
mp 1029 45856 45859
intro 45860
mp 1105 5791 5791
intro 45862
intro 45863
mp 1107 5791 45864
intro 45865
dne 45866
mp 1105 45861 45867
intro 45868
mp 1027 5791 5791
intro 45870
intro 45871
mp 1107 5791 45872
intro 45873
dne 45874
mp 1027 45869 45875
intro 45876
mp 1108 45877 5791
intro 45878
intro 45879
gen 45880
gen 45881
gen 45882
gen 45883
mp 2214 45830 45884
intro 45885
mp 2185 5791 28286
intro 45887
mp 2196 5791 5791
intro 45889
intro 45890
mp 2198 5791 45891
intro 45892
dne 45893
mp 2196 45888 45894
intro 45895
mp 2193 5791 5791
intro 45897
intro 45898
mp 2198 5791 45899
intro 45900
dne 45901
mp 2193 45896 45902
intro 45903
mp 2199 5791 5791
intro 45905
intro 45906
mp 2201 5791 45907
intro 45908
dne 45909
mp 2199 45904 45910
intro 45911
mp 2186 5791 5791
intro 45913
intro 45914
mp 2201 5791 45915
intro 45916
dne 45917
mp 2186 45912 45918
intro 45919
mp 2202 5791 5791
intro 45921
intro 45922
mp 2204 5791 45923
intro 45924
dne 45925
mp 2202 45920 45926
intro 45927
mp 1134 5791 5791
intro 45929
intro 45930
mp 2204 5791 45931
intro 45932
dne 45933
mp 1134 45928 45934
intro 45935
mp 2205 45936 5791
intro 45937
gen 45938
gen 45939
gen 45940
mp 2209 45886 45941
intro 45942
spec 582 5 5791
imp 2135 2137
imp 2279 45945
imp 4011 2835
imp 45947 89
imp 45948 89
all 45949
imp 45950 89
imp 45951 2849
imp 45952 89
imp 45953 89
imp 34964 45954
imp 45955 89
imp 45956 89
imp 3997 45957
imp 45958 89
imp 2250 2296
imp 45959 45960
all 45961
imp 3033 2998
imp 34203 45963
all 45964
all 45965
imp 28628 2138
imp 45967 89
imp 45968 89
all 45969
imp 45970 89
= 27860 17
imp 45972 89
all 45973
imp 45974 89
imp 45975 89
imp 1178 45976
imp 28637 45977
imp 45978 89
imp 45971 45979
imp 45980 89
imp 45981 89
imp 2121 45982
imp 45983 89
imp 45984 89
imp 28598 45985
imp 45986 89
imp 30290 1080
imp 45987 45988
all 45989
all 45990
all 45991
spec 2165 142 5791
spec 45992 127 45993
spec 45966 17 45994
spec 45962 5 45995
spec 45946 1 45996
mp 2159 45997 5791
mp 1079 45998 5791
mp 1080 45944 45999
intro 46000
intro 46001
gen 46002
intro 46003
gen 46004
gen 46005
gen 46006
gen 46007
mp 2184 45943 46008
intro 46009
mp 1090 5791 5791
mp 1091 46011 5791
intro 46012
mp 1099 46013 45838
intro 46014
mp 1086 46015 45846
intro 46016
mp 1102 46017 45854
intro 46018
mp 1029 46019 45859
intro 46020
mp 1105 46021 45867
intro 46022
mp 1027 46023 45875
intro 46024
mp 1108 46025 5791
intro 46026
intro 46027
intro 46028
gen 46029
gen 46030
gen 46031
gen 46032
mp 2177 46010 46033
intro 46034
intro 45999
gen 46036
intro 46037
gen 46038
gen 46039
gen 46040
gen 46041
mp 2172 46035 46042
intro 46043
= 34916 142
imp 2124 1997
imp 46046 89
imp 46047 89
imp 262 46048
imp 46049 89
imp 46050 89
all 46051
imp 46052 89
imp 46053 89
all 46054
imp 46055 89
imp 2239 1781
imp 46057 89
imp 46058 89
imp 262 46059
imp 46060 89
imp 46061 89
all 46062
imp 46063 89
imp 46064 89
all 46065
imp 46066 89
imp 2250 119
imp 46067 46068
imp 4000 1591
imp 46070 89
imp 46071 89
imp 262 46072
imp 46073 89
imp 46074 89
all 46075
imp 46076 89
imp 46077 89
all 46078
imp 46079 89
imp 4011 119
imp 46080 46081
all 46082
imp 30279 1392
imp 46084 89
imp 46085 89
imp 262 46086
imp 46087 89
imp 46088 89
all 46089
imp 46090 89
imp 46091 89
all 46092
imp 46093 89
imp 30290 119
imp 46094 46095
all 46096
all 46097
spec 1922 282 5791
spec 46098 127 46099
spec 46083 1 46100
spec 46069 5 46101
mp 2135 46102 5791
mp 46056 46103 5791
subst 2251 1 5 46104 5791
intro 46105
mp 2137 5791 5791
intro 46107
intro 46108
mp 2139 5791 46109
intro 46110
dne 46111
mp 2137 46106 46112
intro 46113
mp 2135 5791 5791
intro 46115
intro 46116
mp 2139 5791 46117
intro 46118
dne 46119
mp 2135 46114 46120
intro 46121
mp 2140 46122 5791
mp 46045 5791 46123
intro 46124
gen 46125
mp 2142 5791 46126
intro 46127
dne 46128
intro 46129
mp 2150 5791 5791
intro 46131
intro 46132
mp 2152 5791 46133
intro 46134
dne 46135
mp 2150 46130 46136
intro 46137
mp 2143 5791 5791
intro 46139
intro 46140
mp 2152 5791 46141
intro 46142
dne 46143
mp 2143 46138 46144
intro 46145
mp 2153 5791 5791
intro 46147
intro 46148
mp 2155 5791 46149
intro 46150
dne 46151
mp 2153 46146 46152
intro 46153
mp 2121 5791 5791
intro 46155
intro 46156
mp 2155 5791 46157
intro 46158
dne 46159
mp 2121 46154 46160
intro 46161
mp 2156 5791 5791
intro 46163
intro 46164
mp 2158 5791 46165
intro 46166
dne 46167
mp 2156 46162 46168
intro 46169
mp 2120 5791 5791
intro 46171
intro 46172
mp 2158 5791 46173
intro 46174
dne 46175
mp 2120 46170 46176
intro 46177
mp 2159 46178 5791
intro 46179
intro 46180
gen 46181
gen 46182
gen 46183
gen 46184
gen 46185
mp 2166 46044 46186
intro 46187
imp 2060 89
all 46189
imp 770 2236
all 46191
all 46192
imp 46193 864
imp 46194 89
imp 46195 89
imp 262 46196
imp 46197 89
imp 46198 89
all 46199
imp 46200 89
imp 46201 89
all 46202
imp 46203 89
imp 46204 89
all 46205
imp 46206 89
spec 922 142 5791
spec 46207 5 46208
imp 3403 89
all 46210
imp 770 2819
all 46212
all 46213
imp 46214 864
imp 46215 89
imp 46216 89
imp 262 46217
imp 46218 89
imp 46219 89
all 46220
imp 46221 89
imp 46222 89
all 46223
imp 46224 89
imp 46225 89
all 46226
imp 46227 89
spec 922 282 5791
spec 46228 142 46229
= 44129 282
imp 46231 89
all 46232
imp 46233 89
= 44129 2705
imp 46235 89
all 46236
imp 46237 89
* 44293 1
= 46239 163
imp 46240 89
all 46241
imp 46242 89
imp 46243 30241
imp 1091 46244
* 161 1
= 46246 2483
imp 46247 89
all 46248
imp 46249 89
imp 46250 1845
imp 1178 46251
all 46252
spec 2025 5 5791
spec 46253 599 46254
spec 46245 17 46255
subst 42249 34916 142 5791 42254
subst 20115 34916 0 42252 46257
mp 1415 5791 46258
intro 46259
mp 1273 46256 46260
= 46239 5
imp 46262 89
all 46263
imp 46264 89
subst 46265 142 34916 46257 5791
mp 46238 46261 46266
mp 36789 5791 46267
intro 46268
= 44129 5
imp 46270 89
all 46271
imp 46272 89
= 46239 17
imp 46274 89
all 46275
imp 46276 89
imp 1845 46265
imp 46277 46278
* 44452 1
= 46280 17
imp 46281 89
all 46282
imp 46283 89
= 46280 5
imp 46285 89
all 46286
imp 46287 89
imp 1845 46288
imp 46284 46289
all 46290
spec 1849 1851 5791
spec 46291 1 46292
spec 46279 142 46293
imp 29989 2236
all 46295
all 46296
s 44452
+ 46298 1
= 46299 29995
imp 46300 89
all 46301
imp 46302 89
+ 30000 44452
= 17 46304
imp 46305 89
all 46306
imp 46307 89
imp 46308 89
imp 46303 46309
imp 46310 89
imp 46311 89
imp 46297 46312
imp 46313 89
imp 46314 89
imp 262 46315
imp 46316 89
imp 46317 89
all 46318
imp 46319 89
imp 46320 89
all 46321
imp 46322 89
= 184 1540
imp 46324 89
all 46325
imp 46326 89
imp 46327 2819
all 46328
all 46329
* 282 1423
s 46331
+ 46332 1
s 1409
* 46334 5
s 46335
= 46333 46336
imp 46337 89
all 46338
imp 46339 89
* 1 46336
+ 46341 46331
= 17 46342
imp 46343 89
all 46344
imp 46345 89
imp 46346 89
imp 46340 46347
imp 46348 89
imp 46349 89
imp 46330 46350
imp 46351 89
imp 46352 89
imp 262 46353
imp 46354 89
imp 46355 89
all 46356
imp 46357 89
imp 46358 89
all 46359
imp 46360 89
imp 36960 46265
imp 46361 46362
imp 35712 46363
= 5058 777
imp 46365 89
all 46366
imp 46367 89
imp 3439 30218
all 46369
all 46370
= 649 3445
imp 46372 89
all 46373
imp 46374 89
+ 3450 142
= 17 46376
imp 46377 89
all 46378
imp 46379 89
imp 46380 89
imp 46375 46381
imp 46382 89
imp 46383 89
imp 46371 46384
imp 46385 89
imp 46386 89
imp 262 46387
imp 46388 89
imp 46389 89
all 46390
imp 46391 89
imp 46392 89
all 46393
imp 46394 89
imp 7111 30218
all 46396
all 46397
imp 46398 7146
imp 46399 89
imp 46400 89
imp 262 46401
imp 46402 89
imp 46403 89
all 46404
imp 46405 89
imp 46406 89
all 46407
imp 46408 89
imp 46409 1845
imp 46395 46410
imp 46368 46411
all 46412
imp 30589 28614
all 46414
all 46415
= 649 30595
imp 46417 89
all 46418
imp 46419 89
+ 30600 142
= 17 46421
imp 46422 89
all 46423
imp 46424 89
imp 46425 89
imp 46420 46426
imp 46427 89
imp 46428 89
imp 46416 46429
imp 46430 89
imp 46431 89
imp 262 46432
imp 46433 89
imp 46434 89
all 46435
imp 46436 89
imp 46437 89
all 46438
imp 46439 89
imp 30722 1845
imp 46440 46441
imp 28167 46442
all 46443
all 46444
imp 28851 1997
imp 46446 89
imp 46447 89
imp 262 46448
imp 46449 89
imp 46450 89
all 46451
imp 46452 89
imp 46453 89
all 46454
imp 46455 89
imp 30849 1845
imp 46456 46457
imp 147 46458
all 46459
all 46460
all 46461
spec 2015 599 5791
spec 46462 386 46463
spec 46445 282 46464
spec 46413 1851 46465
spec 46364 1 46466
= 1417 142
imp 46468 89
all 46469
imp 46470 89
imp 46471 89
spec 45507 127 45508
mp 46472 46473 5791
mp 25093 46467 46474
imp 4140 1997
imp 46476 89
imp 46477 89
imp 262 46478
imp 46479 89
imp 46480 89
all 46481
imp 46482 89
imp 46483 89
all 46484
imp 46485 89
* 127 1423
s 46487
+ 46488 1
= 46489 46336
imp 46490 89
all 46491
imp 46492 89
+ 46341 46487
= 17 46494
imp 46495 89
all 46496
imp 46497 89
imp 46498 89
imp 46493 46499
imp 46500 89
imp 46501 89
imp 46330 46502
imp 46503 89
imp 46504 89
imp 262 46505
imp 46506 89
imp 46507 89
all 46508
imp 46509 89
imp 46510 89
all 46511
imp 46512 89
imp 2833 46513
imp 880 30218
all 46515
all 46516
* 127 1532
s 46518
+ 46519 1
= 46520 889
imp 46521 89
all 46522
imp 46523 89
+ 894 46518
= 17 46525
imp 46526 89
all 46527
imp 46528 89
imp 46529 89
imp 46524 46530
imp 46531 89
imp 46532 89
imp 46517 46533
imp 46534 89
imp 46535 89
imp 262 46536
imp 46537 89
imp 46538 89
all 46539
imp 46540 89
imp 46541 89
all 46542
imp 46543 89
imp 34267 46544
all 46545
spec 917 599 5791
spec 46546 127 46547
spec 46514 5 46548
mp 46486 46549 5791
mp 46323 46475 46550
mp 3403 46551 5791
mp 46273 46294 46552
imp 36960 2685
spec 46554 1 5791
mp 3403 46555 5791
mp 455 46553 46556
mp 46234 46269 46557
intro 46558
imp 2833 2251
spec 46560 5 5791
mp 46486 46561 5791
mp 46045 46559 46562
mp 89 5791 46563
intro 46564
gen 46565
mp 46211 46230 46566
intro 46567
dne 46568
mp 89 5791 46569
intro 46570
gen 46571
mp 46190 46209 46572
intro 46573
dne 46574
intro 46575
dne 46576
intro 46577
mp 2102 5791 46578
imp 4151 89
all 46580
spec 46228 17 46229
imp 1845 1096
imp 44741 46583
all 46584
spec 1849 5 5791
spec 46585 1 46586
spec 1847 142 46587
imp 3392 1591
imp 46589 89
imp 46590 89
imp 262 46591
imp 46592 89
imp 46593 89
all 46594
imp 46595 89
imp 46596 89
all 46597
imp 46598 89
= 2797 282
imp 46600 89
all 46601
imp 46602 89
imp 36949 1556
imp 46604 89
imp 46605 89
imp 262 46606
imp 46607 89
imp 46608 89
all 46609
imp 46610 89
imp 46611 89
all 46612
imp 46613 89
imp 2833 1182
imp 46614 46615
imp 46603 46616
= 4337 599
imp 46618 89
all 46619
imp 46620 89
imp 46398 38569
imp 46622 89
imp 46623 89
imp 262 46624
imp 46625 89
imp 46626 89
all 46627
imp 46628 89
imp 46629 89
all 46630
imp 46631 89
imp 37079 1845
imp 46632 46633
imp 46621 46634
all 46635
= 25225 127
imp 46637 89
all 46638
imp 46639 89
imp 1673 28614
all 46641
all 46642
imp 46643 1693
imp 46644 89
imp 46645 89
imp 262 46646
imp 46647 89
imp 46648 89
all 46649
imp 46650 89
imp 46651 89
all 46652
imp 46653 89
imp 46654 46441
imp 46640 46655
all 46656
all 46657
spec 46462 282 46463
spec 46658 127 46659
spec 46636 5 46660
spec 46617 1 46661
mp 46471 46662 5791
mp 46599 46663 5791
mp 4151 46664 5791
mp 1845 46588 46665
spec 453 17 5791
spec 46560 1 5791
mp 4151 46668 5791
mp 2137 46667 46669
intro 46670
mp 455 46666 46671
mp 43602 5791 46672
intro 46673
gen 46674
mp 46581 46582 46675
intro 46676
dne 46677
intro 46678
gen 46679
intro 46680
mp 2103 46579 46681
intro 46682
intro 46683
intro 46684
intro 46685
intro 46686
gen 46687
gen 46688
gen 46689
gen 46690
gen 46691
mp 2115 46188 46692
intro 46693
spec 343 1 5791
= 142 208
imp 46696 89
all 46697
spec 213 127 5791
mp 1178 46699 5791
= 163 17
* 163 208
= 46702 235
* 161 208
* 127 208
= 46704 46705
= 161 127
imp 46706 46707
* 1946 208
= 46709 236
= 1946 5
imp 46710 46711
all 46712
spec 244 163 5791
spec 46713 17 46714
spec 46708 1 46715
= 46246 341
* 161 282
= 46718 1
* 2898 17
= 46720 1
= 2063 35207
spec 66 142 5791
spec 46722 17 46723
subst 46721 161 2700 46724 5791
= 1 46720
* 42079 17
= 46727 1
* 142 2695
= 46729 1
* 34926 142
spec 41396 142 41397
= 46718 35207
spec 35433 5 35434
refl 42305
law 46735
subst 46733 163 34926 46734 46736
= 1 46718
* 142 70
= 46246 46739
spec 41383 5 41384
spec 46740 142 46741
subst 46738 42305 42296 46742 46736
subst 46730 42305 46731 46737 46743
subst 46730 46731 41335 46732 46744
* 142 42144
= 46746 1092
spec 46722 5 46723
refl 42319
law 46749
subst 46747 2483 34920 46748 46750
* 42079 1
* 142 2063
= 46752 46753
spec 41383 142 41384
spec 46754 5 46755
subst 46728 42319 42296 46751 46756
subst 46728 42296 41335 46745 46757
= 46720 2136
spec 46722 127 46723
refl 42279
law 46761
subst 46759 2577 33843 46760 46762
subst 46721 42293 41335 46758 46763
subst 46726 42279 41335 46764 46762
subst 46719 46731 41335 46732 46737
subst 46719 41335 42279 46765 46766
subst 46719 42279 2700 46725 46767
subst 46717 142 208 5791 46768
mp 46703 46716 46769
mp 46701 5791 46770
intro 46771
gen 46772
mp 46698 46700 46773
intro 46774
dne 46775
mp 1842 46695 46776
intro 46777
mp 345 5791 46778
intro 46779
gen 46780
mp 2020 5791 46781
intro 46782
dne 46783
intro 46784
intro 46785
gen 46786
gen 46787
gen 46788
mp 2026 46694 46789
intro 46790
spec 46228 1 46229
= 1433 1767
imp 46793 89
all 46794
imp 46795 89
+ 1772 282
= 17 46797
imp 46798 89
all 46799
imp 46800 89
imp 46801 89
imp 46796 46802
imp 46803 89
imp 46804 89
imp 2239 46805
imp 46806 89
imp 46807 89
imp 262 46808
imp 46809 89
imp 46810 89
all 46811
imp 46812 89
imp 46813 89
all 46814
imp 46815 89
= 41196 1767
imp 46817 89
all 46818
imp 46819 89
+ 1772 41194
= 17 46821
imp 46822 89
all 46823
imp 46824 89
imp 46825 89
imp 46820 46826
imp 46827 89
imp 46828 89
imp 2239 46829
imp 46830 89
imp 46831 89
imp 262 46832
imp 46833 89
imp 46834 89
all 46835
imp 46836 89
imp 46837 89
all 46838
imp 46839 89
s 4326
+ 46841 1
= 46842 1577
imp 46843 89
all 46844
imp 46845 89
+ 1582 4326
= 17 46847
imp 46848 89
all 46849
imp 46850 89
imp 46851 89
imp 46846 46852
imp 46853 89
imp 46854 89
imp 4000 46855
imp 46856 89
imp 46857 89
imp 262 46858
imp 46859 89
imp 46860 89
all 46861
imp 46862 89
imp 46863 89
all 46864
imp 46865 89
imp 4011 44696
imp 46866 46867
imp 34987 37409
imp 46869 89
imp 46870 89
imp 262 46871
imp 46872 89
imp 46873 89
all 46874
imp 46875 89
imp 46876 89
all 46877
imp 46878 89
imp 34998 119
imp 46879 46880
all 46881
imp 30711 1392
imp 46883 89
imp 46884 89
imp 262 46885
imp 46886 89
imp 46887 89
all 46888
imp 46889 89
imp 46890 89
all 46891
imp 46892 89
imp 30722 119
imp 46893 46894
all 46895
all 46896
spec 1922 599 5791
spec 46897 142 46898
spec 46882 341 46899
spec 46868 17 46900
imp 598 2819
all 46902
all 46903
s 43219
= 46842 46905
imp 46906 89
all 46907
imp 46908 89
* 1 46905
+ 46910 4326
= 17 46911
imp 46912 89
all 46913
imp 46914 89
imp 46915 89
imp 46909 46916
imp 46917 89
imp 46918 89
imp 46904 46919
imp 46920 89
imp 46921 89
imp 262 46922
imp 46923 89
imp 46924 89
all 46925
imp 46926 89
imp 46927 89
all 46928
imp 46929 89
= 184 3335
imp 46931 89
all 46932
imp 46933 89
imp 46934 2819
all 46935
all 46936
s 43938
+ 46938 1
* 5173 5
s 46940
= 46939 46941
imp 46942 89
all 46943
imp 46944 89
* 1 46941
+ 46946 43938
= 17 46947
imp 46948 89
all 46949
imp 46950 89
imp 46951 89
imp 46945 46952
imp 46953 89
imp 46954 89
imp 46937 46955
imp 46956 89
imp 46957 89
imp 262 46958
imp 46959 89
imp 46960 89
all 46961
imp 46962 89
imp 46963 89
all 46964
imp 46965 89
imp 3033 46966
imp 34852 30218
all 46968
all 46969
s 27011
+ 46971 1
= 46972 34859
imp 46973 89
all 46974
imp 46975 89
+ 34864 27011
= 17 46977
imp 46978 89
all 46979
imp 46980 89
imp 46981 89
imp 46976 46982
imp 46983 89
imp 46984 89
imp 46970 46985
imp 46986 89
imp 46987 89
imp 262 46988
imp 46989 89
imp 46990 89
all 46991
imp 46992 89
imp 46993 89
all 46994
imp 46995 89
imp 34267 46996
all 46997
= 5058 1577
imp 46999 89
all 47000
imp 47001 89
+ 1582 599
= 17 47003
imp 47004 89
all 47005
imp 47006 89
imp 47007 89
imp 47002 47008
imp 47009 89
imp 47010 89
imp 3392 47011
imp 47012 89
imp 47013 89
imp 262 47014
imp 47015 89
imp 47016 89
all 47017
imp 47018 89
imp 47019 89
all 47020
imp 47021 89
imp 41237 28614
all 47023
all 47024
imp 47025 41257
imp 47026 89
imp 47027 89
imp 262 47028
imp 47029 89
imp 47030 89
all 47031
imp 47032 89
imp 47033 89
all 47034
imp 47035 89
imp 34347 47036
all 47037
all 47038
imp 36960 47039
spec 34907 282 34908
spec 47040 127 47041
mp 47022 47042 5791
spec 46998 5 47043
spec 46967 1 47044
mp 46204 47045 5791
subst 46930 562 142 5791 47046
mp 46840 46901 47047
mp 46816 47048 5791
= 341 341
= 1092 2483
imp 47051 89
spec 47052 1 5791
mp 47050 47053 42206
intro 47054
subst 2067 341 17 47049 47055
mp 2509 5791 47056
intro 47057
gen 47058
mp 46206 46792 47059
intro 47060
dne 47061
mp 345 5791 47062
intro 47063
gen 47064
mp 146 5791 47065
intro 47066
dne 47067
intro 47068
intro 47069
intro 47070
gen 47071
gen 47072
gen 47073
gen 47074
gen 47075
mp 2016 46791 47076
intro 47077
+ 777 876
= 184 47079
imp 47080 89
all 47081
imp 47082 89
imp 47083 1049
all 47084
all 47085
+ 599 648
s 47087
* 47088 5
s 47089
= 1948 47090
imp 47091 89
all 47092
imp 47093 89
* 1 47090
+ 47095 1946
= 17 47096
imp 47097 89
all 47098
imp 47099 89
imp 47100 89
imp 47094 47101
imp 47102 89
imp 47103 89
imp 47086 47104
imp 47105 89
imp 47106 89
imp 262 47107
imp 47108 89
imp 47109 89
all 47110
imp 47111 89
imp 47112 89
all 47113
imp 47114 89
imp 35206 47115
all 47116
imp 1979 47117
all 47118
imp 36886 1317
imp 47120 89
imp 47121 89
imp 262 47122
imp 47123 89
imp 47124 89
all 47125
imp 47126 89
imp 47127 89
all 47128
imp 47129 89
= 184 33253
imp 47131 89
all 47132
imp 47133 89
imp 47134 1152
all 47135
all 47136
* 31153 5
s 47138
= 34783 47139
imp 47140 89
all 47141
imp 47142 89
* 1 47139
+ 47144 2577
= 17 47145
imp 47146 89
all 47147
imp 47148 89
imp 47149 89
imp 47143 47150
imp 47151 89
imp 47152 89
imp 47137 47153
imp 47154 89
imp 47155 89
imp 262 47156
imp 47157 89
imp 47158 89
all 47159
imp 47160 89
imp 47161 89
all 47162
imp 47163 89
imp 47130 47164
all 47165
ind 1979
+ 777 0
= 184 47168
imp 47169 89
all 47170
imp 47171 89
imp 47172 1049
all 47173
all 47174
* 31155 5
s 47176
= 752 47177
imp 47178 89
all 47179
imp 47180 89
* 1 47177
+ 47182 127
= 17 47183
imp 47184 89
all 47185
imp 47186 89
imp 47187 89
imp 47181 47188
imp 47189 89
imp 47190 89
imp 47175 47191
imp 47192 89
imp 47193 89
imp 262 47194
imp 47195 89
imp 47196 89
all 47197
imp 47198 89
imp 47199 89
all 47200
imp 47201 89
= 1 69
imp 36728 1121
spec 1882 127 5791
spec 47204 1 47205
mp 47130 47206 5791
subst 4088 1 51 47207 16663
spec 53 5 5791
subst 42412 51 1 47208 47209
refl 59
law 47211
subst 47203 59 5 47210 47212
imp 598 1049
all 47214
all 47215
= 1433 46905
imp 47217 89
all 47218
imp 47219 89
+ 46910 282
= 17 47221
imp 47222 89
all 47223
imp 47224 89
imp 47225 89
imp 47220 47226
imp 47227 89
imp 47228 89
imp 47216 47229
imp 47230 89
imp 47231 89
imp 262 47232
imp 47233 89
imp 47234 89
all 47235
imp 47236 89
imp 47237 89
all 47238
imp 47239 89
= 1 33281
refl 33279
law 47242
subst 47241 33279 17 33285 47243
subst 47240 17 33279 47244 5791
subst 47202 5 59 47213 47245
intro 47246
gen 47247
mp 47166 47167 47248
imp 35153 2046
all 47250
all 47251
imp 47252 35173
imp 47253 89
imp 47254 89
imp 262 47255
imp 47256 89
imp 47257 89
all 47258
imp 47259 89
imp 47260 89
all 47261
imp 47262 89
= 5 34204
imp 47264 89
imp 4151 47265
imp 47266 89
imp 47267 89
all 47268
imp 47269 89
imp 47263 47270
imp 880 2236
all 47272
all 47273
imp 47274 1343
imp 47275 89
imp 47276 89
imp 262 47277
imp 47278 89
imp 47279 89
all 47280
imp 47281 89
imp 47282 89
all 47283
imp 47284 89
= 5 27244
imp 47286 89
imp 3033 47287
imp 47288 89
imp 47289 89
all 47290
imp 47291 89
imp 47285 47292
all 47293
spec 1905 142 5791
spec 47294 5 47295
spec 47271 1 47296
mp 35206 47297 5791
+ 810 1409
= 184 47299
imp 47300 89
all 47301
imp 47302 89
imp 47303 2046
all 47304
all 47305
s 4261
+ 47307 1
+ 606 650
s 47309
* 47310 5
s 47311
= 47308 47312
imp 47313 89
all 47314
imp 47315 89
* 1 47312
+ 47317 4261
= 17 47318
imp 47319 89
all 47320
imp 47321 89
imp 47322 89
imp 47316 47323
imp 47324 89
imp 47325 89
imp 47306 47326
imp 47327 89
imp 47328 89
imp 262 47329
imp 47330 89
imp 47331 89
all 47332
imp 47333 89
imp 47334 89
all 47335
imp 47336 89
+ 1423 1575
= 184 47338
imp 47339 89
all 47340
imp 47341 89
imp 47342 2236
all 47343
all 47344
s 47079
* 47346 5
s 47347
= 752 47348
imp 47349 89
all 47350
imp 47351 89
* 1 47348
+ 47353 127
= 17 47354
imp 47355 89
all 47356
imp 47357 89
imp 47358 89
imp 47352 47359
imp 47360 89
imp 47361 89
imp 47345 47362
imp 47363 89
imp 47364 89
imp 262 47365
imp 47366 89
imp 47367 89
all 47368
imp 47369 89
imp 47370 89
all 47371
imp 47372 89
* 341 282
* 2483 599
= 47375 1
* 127 35207
* 142 1851
= 47378 1092
subst 1123 5 35207 5791 17882
refl 47377
law 47381
subst 47379 35207 5 47380 47382
* 1 884
= 1 47378
= 47378 1
* 1895 282
spec 41366 282 41367
= 47375 34204
refl 47374
law 47390
subst 47389 341 1895 41372 47391
= 1 47375
spec 41379 282 41385
subst 47393 47374 47377 47394 47391
subst 47386 47374 47387 47392 47395
subst 47386 47387 47384 47388 47396
subst 47385 47377 47384 47397 47382
subst 47376 47387 47384 47388 47392
subst 47376 47384 47377 47398 47399
subst 47376 47377 163 47383 47400
imp 598 2236
all 47402
all 47403
* 4326 810
s 47405
+ 47406 1
= 47407 46905
imp 47408 89
all 47409
imp 47410 89
+ 46910 47405
= 17 47412
imp 47413 89
all 47414
imp 47415 89
imp 47416 89
imp 47411 47417
imp 47418 89
imp 47419 89
imp 47404 47420
imp 47421 89
imp 47422 89
imp 262 47423
imp 47424 89
imp 47425 89
all 47426
imp 47427 89
imp 47428 89
all 47429
imp 47430 89
+ 142 183
= 28091 1
+ 51 28717
+ 282 386
= 1 47435
= 47435 1
+ 142 33118
+ 282 32578
= 47439 1
+ 51 148
+ 51 1530
= 47442 319
refl 47441
law 47444
subst 47443 148 28717 36941 47445
spec 32590 17 32591
subst 47440 47441 47434 47446 47447
= 47435 1625
refl 47432
law 47450
subst 47449 183 33118 33295 47451
subst 47437 47438 47434 47448 47452
subst 47436 47432 47434 47453 47451
+ 28717 51
+ 127 282
+ 47456 51
= 47457 1
+ 17 32552
spec 33311 142 33317
+ 17 32543
+ 127 31148
= 47462 128
refl 47461
law 47464
subst 47463 32543 32552 32562 47465
+ 47456 1
+ 127 1625
= 47467 47468
spec 33364 142 33365
spec 47469 51 47470
subst 47458 47461 47459 47466 47471
subst 47458 47459 47434 47460 47472
s 28717
= 1 47457
+ 28717 0
s 47476
+ 47456 0
s 47478
= 47479 208
add0 28717
law 47481
refl 47477
law 47483
subst 47480 47476 28717 47482 47484
addS 28717 0
law 47486
subst 47458 47477 47474 47485 47487
refl 47455
law 47489
subst 47475 47455 47474 47488 47490
= 28091 208
refl 4246
law 47493
subst 47492 148 28717 36941 47494
subst 47433 47474 47455 47491 47495
subst 47433 47455 47434 47473 47496
subst 47433 47434 47432 47454 47497
imp 3750 2046
all 47499
all 47500
= 41196 3757
imp 47502 89
all 47503
imp 47504 89
+ 3762 41194
= 17 47506
imp 47507 89
all 47508
imp 47509 89
imp 47510 89
imp 47505 47511
imp 47512 89
imp 47513 89
imp 47501 47514
imp 47515 89
imp 47516 89
imp 262 47517
imp 47518 89
imp 47519 89
all 47520
imp 47521 89
imp 47522 89
all 47523
imp 47524 89
imp 34611 2236
all 47526
all 47527
imp 47528 34631
imp 47529 89
imp 47530 89
imp 262 47531
imp 47532 89
imp 47533 89
all 47534
imp 47535 89
imp 47536 89
all 47537
imp 47538 89
s 34607
= 184 47540
imp 47541 89
all 47542
imp 47543 89
imp 47544 2236
all 47545
all 47546
s 44414
+ 47548 1
s 34615
* 47550 5
s 47551
= 47549 47552
imp 47553 89
all 47554
imp 47555 89
* 1 47552
+ 47557 44414
= 17 47558
imp 47559 89
all 47560
imp 47561 89
imp 47562 89
imp 47556 47563
imp 47564 89
imp 47565 89
imp 47547 47566
imp 47567 89
imp 47568 89
imp 262 47569
imp 47570 89
imp 47571 89
all 47572
imp 47573 89
imp 47574 89
all 47575
imp 47576 89
imp 47539 47577
imp 880 2819
all 47579
all 47580
= 46489 889
imp 47582 89
all 47583
imp 47584 89
+ 894 46487
= 17 47586
imp 47587 89
all 47588
imp 47589 89
imp 47590 89
imp 47585 47591
imp 47592 89
imp 47593 89
imp 47581 47594
imp 47595 89
imp 47596 89
imp 262 47597
imp 47598 89
imp 47599 89
all 47600
imp 47601 89
imp 47602 89
all 47603
imp 47604 89
imp 46225 47605
all 47606
spec 917 282 5791
spec 47607 148 47608
spec 47578 341 47609
= 46939 34617
imp 47611 89
all 47612
imp 47613 89
+ 34622 43938
= 17 47615
imp 47616 89
all 47617
imp 47618 89
imp 47619 89
imp 47614 47620
imp 47621 89
imp 47622 89
imp 47528 47623
imp 47624 89
imp 47625 89
imp 262 47626
imp 47627 89
imp 47628 89
all 47629
imp 47630 89
imp 47631 89
all 47632
imp 47633 89
imp 4151 47634
spec 47635 1 5791
mp 2060 47636 5791
mp 47525 47610 47637
subst 47431 4246 47432 47498 47638
subst 47373 47374 163 47401 47639
intro 47640
mp 35208 5791 5791
intro 47642
intro 47643
mp 35210 5791 47644
intro 47645
dne 47646
mp 35208 47641 47647
intro 47648
mp 2060 5791 5791
intro 47650
intro 47651
mp 35210 5791 47652
intro 47653
dne 47654
mp 2060 47649 47655
intro 47656
mp 35211 47657 5791
mp 47337 5791 47658
intro 47659
gen 47660
mp 35213 47298 47661
intro 47662
dne 47663
intro 47664
gen 47665
intro 47666
gen 47667
mp 47119 47249 47668
intro 47669
gen 47670
gen 47671
gen 47672
mp 1984 47078 47673
intro 47674
= 649 35159
imp 47676 89
all 47677
imp 47678 89
+ 35164 142
= 17 47680
imp 47681 89
all 47682
imp 47683 89
imp 47684 89
imp 47679 47685
imp 47686 89
imp 47687 89
imp 35156 47688
imp 47689 89
imp 47690 89
imp 262 47691
imp 47692 89
imp 47693 89
all 47694
imp 47695 89
imp 47696 89
all 47697
imp 47698 89
imp 35184 119
imp 47699 47700
all 47701
all 47702
imp 1921 47703
all 47704
imp 35128 26298
imp 47706 89
imp 47707 89
imp 262 47708
imp 47709 89
imp 47710 89
all 47711
imp 47712 89
imp 47713 89
all 47714
imp 47715 89
imp 35139 119
imp 47716 47717
all 47718
all 47719
ind 1921
imp 47130 1121
spec 1882 17 5791
spec 47722 1 47723
mp 35139 47724 5791
subst 4088 1 51 47725 16663
spec 47722 5 47723
mp 47716 47727 5791
subst 2592 51 1 47726 47728
intro 47729
intro 47730
gen 47731
gen 47732
mp 47720 47721 47733
= 17 3743
imp 47735 89
imp 1265 47736
imp 47737 89
imp 47738 89
all 47739
imp 29989 1049
all 47741
all 47742
imp 47743 30009
imp 47744 89
imp 47745 89
imp 262 47746
imp 47747 89
imp 47748 89
all 47749
imp 47750 89
imp 47751 89
all 47752
imp 47753 89
imp 2095 35209
imp 47755 89
imp 47756 89
all 47757
imp 47758 89
imp 47754 47759
imp 880 2046
all 47761
all 47762
imp 47763 1343
imp 47764 89
imp 47765 89
imp 262 47766
imp 47767 89
imp 47768 89
all 47769
imp 47770 89
imp 47771 89
all 47772
imp 47773 89
imp 2295 47265
imp 47775 89
imp 47776 89
all 47777
imp 47778 89
imp 47774 47779
all 47780
spec 1905 127 5791
spec 47781 17 47782
spec 47760 5 47783
mp 47699 47784 5791
= 17 35207
imp 47786 89
imp 2095 47787
imp 47788 89
imp 47789 89
all 47790
= 649 29995
imp 47792 89
all 47793
imp 47794 89
+ 30000 142
= 17 47796
imp 47797 89
all 47798
imp 47799 89
imp 47800 89
imp 47795 47801
imp 47802 89
imp 47803 89
imp 47743 47804
imp 47805 89
imp 47806 89
imp 262 47807
imp 47808 89
imp 47809 89
all 47810
imp 47811 89
imp 47812 89
all 47813
imp 47814 89
imp 46327 2046
all 47816
all 47817
= 752 46336
imp 47819 89
all 47820
imp 47821 89
+ 46341 127
= 17 47823
imp 47824 89
all 47825
imp 47826 89
imp 47827 89
imp 47822 47828
imp 47829 89
imp 47830 89
imp 47818 47831
imp 47832 89
imp 47833 89
imp 262 47834
imp 47835 89
imp 47836 89
all 47837
imp 47838 89
imp 47839 89
all 47840
imp 47841 89
imp 3403 47265
imp 47843 89
imp 47844 89
all 47845
imp 47846 89
imp 47842 47847
spec 47294 127 47295
spec 47848 5 47849
mp 47815 47850 5791
= 33110 1
mp 47786 5791 5791
intro 47853
intro 47854
mp 47788 5791 47855
intro 47856
dne 47857
subst 1243 17 35207 47858 16235
= 33110 34204
imp 2071 1781
imp 47861 89
imp 47862 89
imp 262 47863
imp 47864 89
imp 47865 89
all 47866
imp 47867 89
imp 47868 89
all 47869
imp 47870 89
imp 3392 1747
imp 47872 89
imp 47873 89
imp 262 47874
imp 47875 89
imp 47876 89
all 47877
imp 47878 89
imp 47879 89
all 47880
imp 47881 89
imp 3403 2592
imp 47882 47883
imp 36949 37409
imp 47885 89
imp 47886 89
imp 262 47887
imp 47888 89
imp 47889 89
all 47890
imp 47891 89
imp 47892 89
all 47893
imp 47894 89
imp 36960 119
imp 47895 47896
all 47897
spec 47898 5 5791
spec 47884 1 47899
= 127 283
imp 47901 89
imp 47871 47902
mp 47871 5791 5791
intro 47904
intro 47905
mp 47903 5791 47906
intro 47907
dne 47908
mp 47871 47900 47909
mp 2095 5791 5791
intro 47911
intro 47912
mp 47788 5791 47913
intro 47914
dne 47915
mp 2095 47910 47916
subst 47860 5 1 47917 34743
subst 47852 35207 17 47859 47918
mp 47901 5791 5791
intro 47920
intro 47921
mp 47903 5791 47922
intro 47923
dne 47924
subst 20235 283 17 47919 47925
mp 28321 5791 47926
intro 47927
gen 47928
mp 47791 47851 47929
intro 47930
dne 47931
mp 37 5791 47932
intro 47933
gen 47934
mp 47740 47785 47935
intro 47936
dne 47937
intro 47938
intro 47939
gen 47940
gen 47941
intro 47942
gen 47943
mp 47705 47734 47944
gen 47945
mp 1923 47675 47946
intro 47947
imp 47740 89
= 127 35207
imp 47950 89
imp 2095 47951
imp 47952 89
imp 47953 89
all 47954
imp 47955 89
* 650 17
s 47957
= 7 47958
imp 47959 89
all 47960
imp 47961 89
* 1 47958
+ 47963 5
= 127 47964
imp 47965 89
all 47966
imp 47967 89
imp 47968 89
imp 47962 47969
imp 47970 89
imp 47971 89
all 47972
= 282 274
imp 47974 89
all 47975
imp 47976 89
imp 47977 89
imp 272 47978
imp 47979 89
imp 47980 89
all 47981
imp 47982 89
all 47983
spec 423 5 5791
spec 47984 1 47985
spec 421 127 47986
= 142 34204
imp 47988 89
imp 3403 47989
imp 47990 89
imp 47991 89
all 47992
imp 47993 89
spec 47992 1 5791
= 142 255
imp 47996 89
all 47997
imp 47998 89
imp 47999 89
imp 253 48000
imp 48001 89
= 599 274
imp 48003 89
all 48004
imp 48005 89
imp 48006 89
imp 272 48007
imp 48008 89
= 599 1041
imp 48010 89
all 48011
imp 48012 89
imp 48013 89
imp 1040 48014
imp 48015 89
imp 48009 48016
imp 1212 48017
all 48018
all 48019
= 184 1217
imp 48021 89
all 48022
imp 48023 89
+ 1222 17
= 142 48025
imp 48026 89
all 48027
imp 48028 89
imp 48029 89
imp 48024 48030
imp 48031 89
imp 48032 89
imp 48020 48033
imp 48034 89
imp 48035 89
imp 48002 48036
imp 48037 89
imp 48038 89
all 48039
imp 48040 89
spec 2093 17 5791
s 36898
= 247 48043
imp 48044 89
all 48045
imp 48046 89
* 1 48043
+ 48048 51
= 127 48049
imp 48050 89
all 48051
imp 48052 89
imp 48053 89
imp 48047 48054
imp 48055 89
* 286 142
s 48057
= 1139 48058
imp 48059 89
all 48060
imp 48061 89
* 1 48058
+ 48063 1137
= 282 48064
imp 48065 89
all 48066
imp 48067 89
imp 48068 89
imp 48062 48069
imp 48070 89
imp 834 48071
imp 1033 48072
all 48073
all 48074
imp 48075 47972
imp 48076 89
imp 48077 89
imp 48056 48078
imp 48079 89
spec 48039 5 5791
mp 48056 5791 5791
= 752 1575
imp 48083 89
all 48084
imp 48085 89
= 7 471
imp 48087 89
all 48088
imp 48089 89
* 1 471
+ 48091 5
= 599 48092
imp 48093 89
all 48094
imp 48095 89
imp 48096 89
imp 48090 48097
imp 48098 89
s 386
* 48100 282
s 48101
= 1036 48102
imp 48103 89
all 48104
imp 48105 89
* 1 48102
+ 48107 1034
= 599 48108
imp 48109 89
all 48110
imp 48111 89
imp 48112 89
imp 48106 48113
imp 48114 89
imp 48099 48115
imp 48086 48116
* 286 599
s 48118
= 2033 48119
imp 48120 89
all 48121
imp 48122 89
* 1 48119
+ 48124 2031
= 606 48125
imp 48126 89
all 48127
imp 48128 89
imp 48129 89
imp 48123 48130
imp 48131 89
imp 615 48132
imp 46327 48133
all 48134
spec 48135 5 5791
spec 48117 1 48136
= 2797 1409
imp 48138 89
all 48139
imp 48140 89
imp 34675 36522
imp 4319 48142
= 649 17
imp 48144 89
all 48145
imp 48146 89
imp 123 32368
imp 48147 48148
all 48149
spec 140 6 5791
spec 48150 599 48151
spec 48143 876 48152
mp 1033 48153 5791
spec 117 599 5791
mp 48141 48154 48155
mp 35153 48137 48156
mp 834 48157 5791
intro 48158
intro 48159
gen 48160
gen 48161
mp 48075 5791 48162
mp 47971 48163 5791
intro 48164
mp 48077 48082 48165
intro 48166
mp 48080 48081 48167
intro 48168
mp 48041 48042 48169
intro 48170
mp 2095 5791 48171
* 35157 17
s 48173
= 1853 48174
imp 48175 89
all 48176
imp 48177 89
* 1 48174
+ 48179 1851
= 127 48180
imp 48181 89
all 48182
imp 48183 89
imp 48184 89
imp 48178 48185
imp 48186 89
= 649 48174
imp 48188 89
all 48189
imp 48190 89
+ 48179 142
= 127 48192
imp 48193 89
all 48194
imp 48195 89
imp 48196 89
imp 48191 48197
imp 48198 89
* 29993 127
s 48200
= 1433 48201
imp 48202 89
all 48203
imp 48204 89
* 1 48201
+ 48206 282
= 142 48207
imp 48208 89
all 48209
imp 48210 89
imp 48211 89
imp 48205 48212
imp 48213 89
= 7 48201
imp 48215 89
all 48216
imp 48217 89
+ 48206 5
= 142 48219
imp 48220 89
all 48221
imp 48222 89
imp 48223 89
imp 48218 48224
imp 48225 89
imp 48226 20235
imp 48214 48227
* 46334 142
s 48229
= 184 48230
imp 48231 89
all 48232
imp 48233 89
* 1 48230
+ 48235 17
= 282 48236
imp 48237 89
all 48238
imp 48239 89
imp 48240 89
imp 48234 48241
imp 48242 89
= 7 48230
imp 48244 89
all 48245
imp 48246 89
+ 48235 5
= 282 48248
imp 48249 89
all 48250
imp 48251 89
imp 48252 89
imp 48247 48253
imp 48254 89
imp 48255 119
imp 48243 48256
all 48257
= 184 471
imp 48259 89
all 48260
imp 48261 89
+ 48091 17
= 599 48263
imp 48264 89
all 48265
imp 48266 89
imp 48267 89
imp 48262 48268
imp 48269 89
imp 48099 119
imp 48270 48271
all 48272
all 48273
= 606 549
imp 48275 89
all 48276
imp 48277 89
imp 48278 89
imp 547 48279
imp 48280 89
= 606 704
imp 48282 89
all 48283
imp 48284 89
imp 48285 89
imp 703 48286
imp 48287 89
imp 48288 119
imp 48281 48289
all 48290
all 48291
all 48292
spec 717 17 5791
spec 48293 5 48294
spec 48274 648 48295
spec 48258 127 48296
spec 48228 35207 48297
mp 48199 48298 5791
* 876 127
s 48300
= 7 48301
imp 48302 89
all 48303
imp 48304 89
* 1 48301
+ 48306 5
= 142 48307
imp 48308 89
all 48309
imp 48310 89
imp 48311 89
imp 48305 48312
imp 48313 89
= 847 48201
imp 48315 89
all 48316
imp 48317 89
+ 48206 845
= 142 48319
imp 48320 89
all 48321
imp 48322 89
imp 48323 89
imp 48318 48324
imp 48325 89
imp 48314 48326
imp 35720 48327
imp 35153 48072
all 48329
spec 48330 142 5791
spec 48328 1 48331
mp 35716 48332 35741
mp 47971 48333 5791
mp 48187 48299 48334
mp 47950 48172 48335
intro 48336
mp 47953 47995 48337
intro 48338
mp 47994 5791 48339
intro 48340
gen 48341
mp 47973 47987 48342
intro 48343
dne 48344
intro 48345
mp 1342 5791 5791
intro 48347
intro 48348
mp 1884 5791 48349
intro 48350
dne 48351
mp 1342 48346 48352
intro 48353
mp 883 5791 5791
intro 48355
intro 48356
mp 1884 5791 48357
intro 48358
dne 48359
mp 883 48354 48360
intro 48361
mp 1885 5791 5791
intro 48363
intro 48364
mp 1887 5791 48365
intro 48366
dne 48367
mp 1885 48362 48368
intro 48369
mp 262 5791 5791
intro 48371
intro 48372
mp 1887 5791 48373
intro 48374
dne 48375
mp 262 48370 48376
intro 48377
mp 1888 48378 5791
mp 47956 5791 48379
intro 48380
gen 48381
mp 1890 5791 48382
intro 48383
dne 48384
mp 47949 5791 48385
intro 48386
gen 48387
mp 1893 5791 48388
intro 48389
dne 48390
intro 48391
gen 48392
gen 48393
gen 48394
mp 1906 47948 48395
intro 48396
= 5 51
= 17 51
= 649 48043
imp 48400 89
all 48401
imp 48402 89
+ 48048 142
= 127 48404
imp 48405 89
all 48406
imp 48407 89
imp 48408 89
imp 48403 48409
imp 48410 89
= 7 48043
imp 48412 89
all 48413
imp 48414 89
+ 48048 5
= 127 48416
imp 48417 89
all 48418
imp 48419 89
imp 48420 89
imp 48415 48421
imp 48422 89
imp 48423 19602
imp 48411 48424
= 184 4830
imp 48426 89
all 48427
imp 48428 89
+ 4835 17
= 142 48430
imp 48431 89
all 48432
imp 48433 89
imp 48434 89
imp 48429 48435
imp 48436 89
= 7 4830
imp 48438 89
all 48439
imp 48440 89
+ 4835 5
= 142 48442
imp 48443 89
all 48444
imp 48445 89
imp 48446 89
imp 48441 48447
imp 48448 89
imp 48449 119
imp 48437 48450
all 48451
= 599 549
imp 48453 89
all 48454
imp 48455 89
imp 48456 89
imp 547 48457
imp 48458 89
= 599 704
imp 48460 89
all 48461
imp 48462 89
imp 48463 89
imp 703 48464
imp 48465 89
imp 48466 119
imp 48459 48467
all 48468
all 48469
all 48470
spec 717 5 5791
spec 48471 1 48472
spec 715 0 48473
spec 48452 17 48474
spec 48425 51 48475
mp 1316 48476 5791
mp 262 48477 5791
intro 48478
mp 1316 5791 5791
intro 48480
intro 48481
mp 1870 5791 48482
intro 48483
dne 48484
mp 1316 48479 48485
intro 48486
mp 1869 5791 5791
intro 48488
intro 48489
mp 1870 5791 48490
intro 48491
dne 48492
mp 1869 48487 48493
intro 48494
mp 1871 5791 5791
intro 48496
intro 48497
mp 1873 5791 48498
intro 48499
dne 48500
mp 1871 48495 48501
intro 48502
mp 1873 5791 48373
intro 48504
dne 48505
mp 262 48503 48506
intro 48507
mp 1874 48508 5791
mp 48399 5791 48509
intro 48510
gen 48511
mp 1876 5791 48512
intro 48513
dne 48514
mp 48398 5791 48515
intro 48516
gen 48517
mp 1879 5791 48518
intro 48519
dne 48520
intro 48521
gen 48522
gen 48523
mp 1883 48397 48524
intro 48525
= 41378 17
spec 44764 59 5791
* 282 69
= 48529 1
* 42144 5
= 48531 1
= 48531 64
refl 41377
law 48534
subst 48533 2483 127 5791 48535
subst 48532 341 17 5791 48536
= 1 48531
* 282 70
= 42145 48539
* 4258 1
* 599 59
= 48541 48542
all 48543
spec 86 142 5791
spec 48544 5 48545
spec 48540 1 48546
subst 48538 41377 41378 48547 48535
subst 48530 41377 17 48537 48548
mp 48527 48528 48549
intro 48550
mp 44766 5791 48551
intro 48552
gen 48553
mp 344 5791 48554
intro 48555
dne 48556
mp 44741 5791 48557
intro 48558
gen 48559
mp 344 5791 48560
intro 48561
dne 48562
intro 48563
intro 48564
gen 48565
gen 48566
gen 48567
mp 1850 48526 48568
intro 48569
* 2577 17
= 48571 1
* 69 127
* 436 142
= 48574 1
* 34916 127
= 27350 4283
+ 2909 1
= 48578 599
imp 48579 89
all 48580
imp 48581 89
imp 48582 1415
= 1417 2908
imp 48584 89
all 48585
imp 48586 89
= 1422 1793
= 184 4826
imp 48589 89
all 48590
imp 48591 89
imp 48592 939
all 48593
all 48594
s 11419
* 48596 5
s 48597
= 1433 48598
imp 48599 89
all 48600
imp 48601 89
* 1 48598
+ 48603 282
= 17 48604
imp 48605 89
all 48606
imp 48607 89
imp 48608 89
imp 48602 48609
imp 48610 89
imp 48611 89
imp 48595 48612
imp 48613 89
imp 48614 89
imp 262 48615
imp 48616 89
imp 48617 89
all 48618
imp 48619 89
imp 48620 89
all 48621
imp 48622 89
imp 48623 1508
imp 48624 89
imp 48625 89
imp 48588 48626
imp 48627 89
imp 48628 89
all 48629
imp 48630 89
imp 48631 89
all 48632
imp 48633 89
imp 48634 89
all 48635
imp 48636 89
imp 48637 89
all 48638
imp 48639 89
imp 48587 48640
imp 48641 89
imp 48583 48642
imp 48643 89
= 16715 1617
imp 40469 939
all 48646
all 48647
= 649 40475
imp 48649 89
all 48650
imp 48651 89
+ 40480 142
= 17 48653
imp 48654 89
all 48655
imp 48656 89
imp 48657 89
imp 48652 48658
imp 48659 89
imp 48660 89
imp 48648 48661
imp 48662 89
imp 48663 89
imp 262 48664
imp 48665 89
imp 48666 89
all 48667
imp 48668 89
imp 48669 89
all 48670
imp 48671 89
* 70 142
= 48673 5
imp 17625 48674
imp 1758 48675
imp 48672 48676
imp 48645 48677
imp 48644 48678
+ 1802 1
= 48680 606
imp 48681 89
all 48682
imp 48683 89
imp 48684 2795
= 2797 1801
imp 48686 89
all 48687
imp 48688 89
= 39039 3320
+ 4420 1425
= 184 48691
imp 48692 89
all 48693
imp 48694 89
imp 48695 939
all 48696
all 48697
* 5306 5
s 48699
= 1433 48700
imp 48701 89
all 48702
imp 48703 89
* 1 48700
+ 48705 282
= 17 48706
imp 48707 89
all 48708
imp 48709 89
imp 48710 89
imp 48704 48711
imp 48712 89
imp 48713 89
imp 48698 48714
imp 48715 89
imp 48716 89
imp 262 48717
imp 48718 89
imp 48719 89
all 48720
imp 48721 89
imp 48722 89
all 48723
imp 48724 89
imp 48725 39100
imp 48726 89
imp 48727 89
imp 48690 48728
imp 48729 89
imp 48730 89
all 48731
imp 48732 89
imp 48733 89
all 48734
imp 48735 89
imp 48736 89
all 48737
imp 48738 89
imp 48739 89
all 48740
imp 48741 89
imp 48689 48742
imp 48743 89
imp 48685 48744
imp 48745 89
= 16717 2908
= 184 1641
imp 48748 89
all 48749
imp 48750 89
imp 48751 939
all 48752
all 48753
s 1793
* 48755 5
s 48756
= 1433 48757
imp 48758 89
all 48759
imp 48760 89
* 1 48757
+ 48762 282
= 17 48763
imp 48764 89
all 48765
imp 48766 89
imp 48767 89
imp 48761 48768
imp 48769 89
imp 48770 89
imp 48754 48771
imp 48772 89
imp 48773 89
imp 262 48774
imp 48775 89
imp 48776 89
all 48777
imp 48778 89
imp 48779 89
all 48780
imp 48781 89
* 59 282
= 48783 17
imp 17572 48784
imp 37420 48785
imp 48782 48786
imp 48747 48787
imp 48746 48788
all 48789
+ 40473 1
= 48791 777
imp 48792 89
all 48793
imp 48794 89
imp 48795 5005
= 4337 1631
imp 48797 89
all 48798
imp 48799 89
= 22608 1641
= 184 5319
imp 48802 89
all 48803
imp 48804 89
imp 48805 939
all 48806
all 48807
* 4827 5
s 48809
= 1433 48810
imp 48811 89
all 48812
imp 48813 89
* 1 48810
+ 48815 282
= 17 48816
imp 48817 89
all 48818
imp 48819 89
imp 48820 89
imp 48814 48821
imp 48822 89
imp 48823 89
imp 48808 48824
imp 48825 89
imp 48826 89
imp 262 48827
imp 48828 89
imp 48829 89
all 48830
imp 48831 89
imp 48832 89
all 48833
imp 48834 89
imp 48835 39223
imp 48836 89
imp 48837 89
imp 48801 48838
imp 48839 89
imp 48840 89
all 48841
imp 48842 89
imp 48843 89
all 48844
imp 48845 89
imp 48846 89
all 48847
imp 48848 89
imp 48849 89
all 48850
imp 48851 89
imp 48800 48852
imp 48853 89
imp 48796 48854
imp 48855 89
+ 606 777
= 48857 1801
= 184 11419
imp 48859 89
all 48860
imp 48861 89
imp 48862 939
all 48863
all 48864
s 3320
* 48866 5
s 48867
= 1433 48868
imp 48869 89
all 48870
imp 48871 89
* 1 48868
+ 48873 282
= 17 48874
imp 48875 89
all 48876
imp 48877 89
imp 48878 89
imp 48872 48879
imp 48880 89
imp 48881 89
imp 48865 48882
imp 48883 89
imp 48884 89
imp 262 48885
imp 48886 89
imp 48887 89
all 48888
imp 48889 89
imp 48890 89
all 48891
imp 48892 89
= 39270 17
imp 22231 48894
imp 38580 48895
imp 48893 48896
imp 48858 48897
imp 48856 48898
all 48899
all 48900
+ 48755 1
= 48902 810
imp 48903 89
all 48904
imp 48905 89
imp 48906 4980
= 25225 1793
imp 48908 89
all 48909
imp 48910 89
= 18070 11419
= 184 4700
imp 48913 89
all 48914
imp 48915 89
imp 48916 939
all 48917
all 48918
s 48691
* 48920 5
s 48921
= 1433 48922
imp 48923 89
all 48924
imp 48925 89
* 1 48922
+ 48927 282
= 17 48928
imp 48929 89
all 48930
imp 48931 89
imp 48932 89
imp 48926 48933
imp 48934 89
imp 48935 89
imp 48919 48936
imp 48937 89
imp 48938 89
imp 262 48939
imp 48940 89
imp 48941 89
all 48942
imp 48943 89
imp 48944 89
all 48945
imp 48946 89
imp 48947 39344
imp 48948 89
imp 48949 89
imp 48912 48950
imp 48951 89
imp 48952 89
all 48953
imp 48954 89
imp 48955 89
all 48956
imp 48957 89
imp 48958 89
all 48959
imp 48960 89
imp 48961 89
all 48962
imp 48963 89
imp 48911 48964
imp 48965 89
imp 48907 48966
imp 48967 89
imp 1242 1706
imp 1704 48969
imp 1669 48970
imp 1632 48971
imp 48968 48972
all 48973
all 48974
all 48975
+ 48866 1
= 48977 1423
imp 48978 89
all 48979
imp 48980 89
imp 48981 1415
= 25273 3320
imp 48983 89
all 48984
imp 48985 89
= 39407 1633
+ 4591 4445
= 184 48988
imp 48989 89
all 48990
imp 48991 89
imp 48992 939
all 48993
all 48994
s 5319
* 48996 5
s 48997
= 1433 48998
imp 48999 89
all 49000
imp 49001 89
* 1 48998
+ 49003 282
= 17 49004
imp 49005 89
all 49006
imp 49007 89
imp 49008 89
imp 49002 49009
imp 49010 89
imp 49011 89
imp 48995 49012
imp 49013 89
imp 49014 89
imp 262 49015
imp 49016 89
imp 49017 89
all 49018
imp 49019 89
imp 49020 89
all 49021
imp 49022 89
imp 39456 1505
imp 49024 89
imp 49025 89
imp 49023 49026
imp 49027 89
imp 49028 89
imp 48987 49029
imp 49030 89
imp 49031 89
all 49032
imp 49033 89
imp 49034 89
all 49035
imp 49036 89
imp 49037 89
all 49038
imp 49039 89
imp 49040 89
all 49041
imp 49042 89
imp 48986 49043
imp 49044 89
imp 48982 49045
imp 49046 89
imp 1499 1605
imp 48623 49048
imp 48588 49049
imp 49047 49050
all 49051
all 49052
all 49053
all 49054
+ 1642 1
= 49056 599
imp 49057 89
all 49058
imp 49059 89
imp 49060 1415
= 1417 1641
imp 49062 89
all 49063
imp 49064 89
= 1422 4826
= 1433 4703
imp 49067 89
all 49068
imp 49069 89
+ 4708 282
= 17 49071
imp 49072 89
all 49073
imp 49074 89
imp 49075 89
imp 49070 49076
imp 49077 89
imp 49078 89
imp 4699 49079
imp 49080 89
imp 49081 89
imp 262 49082
imp 49083 89
imp 49084 89
all 49085
imp 49086 89
imp 49087 89
all 49088
imp 49089 89
imp 49090 1508
imp 49091 89
imp 49092 89
imp 49066 49093
imp 49094 89
imp 49095 89
all 49096
imp 49097 89
imp 49098 89
all 49099
imp 49100 89
imp 49101 89
all 49102
imp 49103 89
imp 49104 89
all 49105
imp 49106 89
imp 49065 49107
imp 49108 89
imp 49061 49109
imp 49110 89
= 1530 3320
imp 48725 1606
imp 49112 49113
imp 49111 49114
all 49115
all 49116
all 49117
all 49118
all 49119
spec 1615 4283 5791
spec 49120 142 49121
spec 49055 127 49122
spec 48976 282 49123
spec 48901 1 49124
spec 48790 5 49125
spec 48679 17 49126
mp 1734 49127 5791
= 1 1617
refl 4283
law 49130
subst 49129 4283 27350 27384 49131
mp 48577 49128 49132
mp 1829 49133 5791
mp 1792 49134 5791
mp 1758 49135 5791
* 2705 142
= 1 49137
spec 44083 127 44084
refl 48576
law 49140
subst 49138 48576 41330 49139 49141
= 48574 3743
refl 48573
law 49144
subst 49143 69 34916 41828 49145
subst 48575 48576 41330 49139 49146
subst 48575 41330 48576 49142 49147
subst 48575 48576 1 49136 49148
= 1 48574
subst 49150 48573 41330 49147 49145
* 2705 5
* 33843 17
= 49153 1
* 17 34926
* 127 2700
= 49156 1
spec 44093 127 44094
subst 49150 48573 49155 49158 49145
subst 49157 48573 48576 49146 49159
subst 49157 48576 41330 49139 49160
* 17 163
* 127 161
= 49163 341
refl 49162
law 49165
subst 49164 163 34926 46734 49166
spec 42326 5 42327
subst 49154 49162 49155 49167 49168
subst 49154 49155 41330 49161 49169
= 48571 2136
refl 1830
law 49172
subst 49171 436 2705 35435 49173
subst 48572 49152 41330 49170 49174
subst 48572 41330 48573 49151 49175
subst 48572 48573 1 49149 49176
intro 49177
intro 49178
intro 49179
intro 49180
gen 49181
gen 49182
gen 49183
gen 49184
gen 49185
gen 49186
mp 1841 48570 49187
intro 49188
mp 1526 5791 5791
intro 49190
intro 49191
mp 1528 5791 49192
intro 49193
dne 49194
spec 1419 127 5791
mp 1531 49196 5791
intro 49197
mp 1421 49195 49198
= 39028 127
* 436 599
= 49201 142
* 2577 606
= 49203 282
* 2898 777
= 49205 599
* 2938 810
= 49207 1
= 21283 1437
imp 49209 89
all 49210
imp 49211 89
+ 1442 810
= 17 49213
imp 49214 89
all 49215
imp 49216 89
imp 49217 89
imp 49212 49218
imp 49219 89
imp 49220 89
imp 1432 49221
imp 49222 89
imp 49223 89
imp 262 49224
imp 49225 89
imp 49226 89
all 49227
imp 49228 89
imp 49229 89
all 49230
imp 49231 89
= 21531 4740
imp 49233 89
all 49234
imp 49235 89
+ 4745 1423
= 17 49237
imp 49238 89
all 49239
imp 49240 89
imp 49241 89
imp 49236 49242
imp 49243 89
imp 49244 89
imp 39043 49245
imp 49246 89
imp 49247 89
imp 262 49248
imp 49249 89
imp 49250 89
all 49251
imp 49252 89
imp 49253 89
all 49254
imp 49255 89
imp 39043 4754
imp 49257 89
imp 49258 89
imp 262 49259
imp 49260 89
imp 49261 89
all 49262
imp 49263 89
imp 49264 89
all 49265
imp 49266 89
imp 49267 19665
imp 49256 49268
imp 39166 4652
imp 49270 89
imp 49271 89
imp 262 49272
imp 49273 89
imp 49274 89
all 49275
imp 49276 89
imp 49277 89
all 49278
imp 49279 89
imp 49280 119
imp 39335 49281
all 49282
spec 1407 1423 5791
spec 49283 599 49284
spec 49269 17 49285
mp 49232 49286 5791
mp 1462 49287 5791
refl 599
law 49289
subst 2788 599 17 49288 49290
* 35207 810
= 49292 127
= 5124 1474
imp 49294 89
all 49295
imp 49296 89
+ 1479 777
= 17 49298
imp 49299 89
all 49300
imp 49301 89
imp 49302 89
imp 49297 49303
imp 49304 89
imp 49305 89
imp 1470 49306
imp 49307 89
imp 49308 89
imp 262 49309
imp 49310 89
imp 49311 89
all 49312
imp 49313 89
imp 49314 89
all 49315
imp 49316 89
imp 24815 19890
imp 49232 49318
imp 49267 119
imp 39214 49320
all 49321
spec 1407 810 5791
spec 49322 282 49323
spec 49319 5 49324
mp 49317 49325 5791
mp 1499 49326 5791
refl 282
law 49328
subst 3067 282 5 49327 49329
* 70 810
= 49331 127
= 1410 7132
imp 49333 89
all 49334
imp 49335 89
+ 7137 606
= 17 49337
imp 49338 89
all 49339
imp 49340 89
imp 49341 89
imp 49336 49342
imp 49343 89
imp 49344 89
imp 17561 49345
imp 49346 89
imp 49347 89
imp 262 49348
imp 49349 89
imp 49350 89
all 49351
imp 49352 89
imp 49353 89
all 49354
imp 49355 89
= 5124 1679
imp 49357 89
all 49358
imp 49359 89
+ 1684 777
= 17 49361
imp 49362 89
all 49363
imp 49364 89
imp 49365 89
imp 49360 49366
imp 49367 89
imp 49368 89
imp 1676 49369
imp 49370 89
imp 49371 89
imp 262 49372
imp 49373 89
imp 49374 89
all 49375
imp 49376 89
imp 49377 89
all 49378
imp 49379 89
imp 22231 20115
imp 49380 49381
imp 24790 119
imp 1499 49383
all 49384
spec 1407 606 5791
spec 49385 142 49386
spec 49382 1 49387
mp 49356 49388 5791
imp 598 939
all 49390
all 49391
= 649 46905
imp 49393 89
all 49394
imp 49395 89
+ 46910 142
= 17 49397
imp 49398 89
all 49399
imp 49400 89
imp 49401 89
imp 49396 49402
imp 49403 89
imp 49404 89
imp 49392 49405
imp 49406 89
imp 49407 89
imp 262 49408
imp 49409 89
imp 49410 89
all 49411
imp 49412 89
imp 49413 89
all 49414
imp 49415 89
= 1422 3746
= 27260 24796
= 142 777
imp 49418 49419
spec 43304 606 43305
spec 49420 810 49421
= 34856 1
= 1 34607
refl 3746
law 49425
subst 49424 3746 1423 5791 49426
subst 49423 1423 3746 49427 5791
mp 49417 49422 49428
subst 49416 127 606 49429 5791
mp 17572 49389 49430
subst 3381 142 1 49431 16247
subst 49332 1 142 49432 5791
subst 49293 5 282 49330 49433
subst 49208 17 599 49291 49434
intro 49435
mp 1501 5791 5791
intro 49437
intro 49438
mp 1503 5791 49439
intro 49440
dne 49441
mp 1501 49436 49442
intro 49443
mp 1242 5791 5791
intro 49445
intro 49446
mp 1503 5791 49447
intro 49448
dne 49449
mp 1242 49444 49450
intro 49451
mp 1504 5791 5791
intro 49453
intro 49454
mp 1506 5791 49455
intro 49456
dne 49457
mp 1504 49452 49458
intro 49459
mp 1499 5791 5791
intro 49461
intro 49462
mp 1506 5791 49463
intro 49464
dne 49465
mp 1499 49460 49466
intro 49467
mp 1507 5791 5791
intro 49469
intro 49470
mp 1509 5791 49471
intro 49472
dne 49473
mp 1507 49468 49474
intro 49475
mp 1462 5791 5791
intro 49477
intro 49478
mp 1509 5791 49479
intro 49480
dne 49481
mp 1462 49476 49482
intro 49483
mp 1510 5791 5791
intro 49485
intro 49486
mp 1512 5791 49487
intro 49488
dne 49489
mp 1510 49484 49490
intro 49491
mp 1424 5791 5791
intro 49493
intro 49494
mp 1512 5791 49495
intro 49496
dne 49497
mp 1424 49492 49498
intro 49499
mp 1513 49500 5791
mp 49206 5791 49501
intro 49502
gen 49503
mp 1515 5791 49504
intro 49505
dne 49506
mp 49204 5791 49507
intro 49508
gen 49509
mp 1518 5791 49510
intro 49511
dne 49512
mp 49202 5791 49513
intro 49514
gen 49515
mp 1521 5791 49516
intro 49517
dne 49518
mp 49200 5791 49519
intro 49520
gen 49521
mp 1524 49199 49522
intro 49523
dne 49524
intro 49525
intro 49526
intro 49527
intro 49528
intro 49529
gen 49530
gen 49531
gen 49532
gen 49533
gen 49534
gen 49535
gen 49536
mp 1616 49189 49537
intro 49538
imp 39720 47688
imp 49540 89
imp 49541 89
imp 262 49542
imp 49543 89
imp 49544 89
all 49545
imp 49546 89
imp 49547 89
all 49548
imp 49549 89
imp 39731 119
imp 49550 49551
all 49552
all 49553
imp 1407 49554
all 49555
all 26312
ind 1407
spec 1329 5 5791
mp 26309 49559 5791
subst 2592 51 1 39712 49560
intro 49561
intro 49562
gen 49563
gen 49564
mp 49557 49558 49565
= 17 391
imp 49567 89
imp 1242 49568
imp 49569 89
imp 49570 89
all 49571
= 5 658
imp 49573 89
imp 3243 49574
imp 49575 89
imp 49576 89
all 49577
imp 49578 89
imp 30020 49579
spec 1378 17 5791
spec 49580 5 49581
mp 49550 49582 5791
= 17 658
imp 49584 89
imp 3243 49585
imp 49586 89
imp 49587 89
all 49588
imp 29992 47804
imp 49590 89
imp 49591 89
imp 262 49592
imp 49593 89
imp 49594 89
all 49595
imp 49596 89
imp 49597 89
all 49598
imp 49599 89
imp 46327 939
all 49601
all 49602
imp 49603 47831
imp 49604 89
imp 49605 89
imp 262 49606
imp 49607 89
imp 49608 89
all 49609
imp 49610 89
imp 49611 89
all 49612
imp 49613 89
* 650 1
= 5 49615
imp 49616 89
imp 3380 49617
imp 49618 89
imp 49619 89
all 49620
imp 49621 89
imp 49614 49622
spec 1378 127 5791
spec 49623 5 49624
mp 49600 49625 5791
= 47957 1
mp 49584 5791 5791
intro 49628
intro 49629
mp 49586 5791 49630
intro 49631
dne 49632
subst 1243 17 658 49633 16235
= 47957 49615
imp 3380 2592
imp 1758 49636
imp 17625 119
imp 37420 49638
all 49639
spec 49640 5 5791
spec 49637 1 49641
= 127 655
imp 49643 89
imp 1792 49644
mp 1792 5791 5791
intro 49646
intro 49647
mp 49645 5791 49648
intro 49649
dne 49650
mp 1792 49642 49651
mp 49586 5791 38624
intro 49653
dne 49654
mp 3243 49652 49655
refl 655
law 49657
subst 49635 5 1 49656 49658
subst 49627 658 17 49634 49659
mp 49643 5791 5791
intro 49661
intro 49662
mp 49645 5791 49663
intro 49664
dne 49665
subst 20235 655 17 49660 49666
mp 28321 5791 49667
intro 49668
gen 49669
mp 49589 49626 49670
intro 49671
dne 49672
mp 37 5791 49673
intro 49674
gen 49675
mp 49572 49583 49676
intro 49677
dne 49678
intro 49679
intro 49680
gen 49681
gen 49682
intro 49683
gen 49684
mp 49556 49566 49685
mp 1408 49539 49686
intro 49687
imp 49572 89
= 127 658
imp 49690 89
imp 3243 49691
imp 49692 89
imp 49693 89
all 49694
imp 49695 89
= 142 49615
imp 49697 89
imp 3380 49698
imp 49699 89
imp 49700 89
all 49701
imp 49702 89
spec 49701 1 5791
= 599 931
imp 49705 89
all 49706
imp 49707 89
imp 49708 89
imp 930 49709
imp 49710 89
imp 48009 49711
imp 1212 49712
all 49713
all 49714
imp 49715 48033
imp 49716 89
imp 49717 89
imp 48002 49718
imp 49719 89
imp 49720 89
all 49721
imp 49722 89
spec 3241 17 5791
= 926 48058
imp 49725 89
all 49726
imp 49727 89
+ 48063 924
= 282 49729
imp 49730 89
all 49731
imp 49732 89
imp 49733 89
imp 49728 49734
imp 49735 89
imp 834 49736
imp 1033 49737
all 49738
all 49739
imp 49740 47972
imp 49741 89
imp 49742 89
imp 48056 49743
imp 49744 89
spec 49721 5 5791
+ 46905 1
= 49747 48102
imp 49748 89
all 49749
imp 49750 89
+ 48107 43219
= 599 49752
imp 49753 89
all 49754
imp 49755 89
imp 49756 89
imp 49751 49757
imp 49758 89
imp 48099 49759
imp 48086 49760
= 926 48119
imp 49762 89
all 49763
imp 49764 89
+ 48124 924
= 606 49766
imp 49767 89
all 49768
imp 49769 89
imp 49770 89
imp 49765 49771
imp 49772 89
imp 615 49773
imp 46327 49774
all 49775
spec 49776 5 5791
spec 49761 1 49777
mp 35153 49778 48156
mp 834 49779 5791
intro 49780
intro 49781
gen 49782
gen 49783
mp 49740 5791 49784
mp 47971 49785 5791
intro 49786
mp 49742 48082 49787
intro 49788
mp 49745 49746 49789
intro 49790
mp 49723 49724 49791
intro 49792
mp 3243 5791 49793
+ 1054 1
= 49795 48174
imp 49796 89
all 49797
imp 49798 89
+ 48179 1053
= 127 49800
imp 49801 89
all 49802
imp 49803 89
imp 49804 89
imp 49799 49805
imp 49806 89
spec 48228 658 48297
mp 48199 49808 5791
+ 1217 1
= 49810 48201
imp 49811 89
all 49812
imp 49813 89
+ 48206 1216
= 142 49815
imp 49816 89
all 49817
imp 49818 89
imp 49819 89
imp 49814 49820
imp 49821 89
imp 48314 49822
imp 35720 49823
imp 35153 49737
all 49825
spec 49826 142 5791
spec 49824 1 49827
mp 35716 49828 35741
mp 47971 49829 5791
mp 49807 49809 49830
mp 49690 49794 49831
intro 49832
mp 49693 49704 49833
intro 49834
mp 49703 5791 49835
intro 49836
gen 49837
mp 47973 47987 49838
intro 49839
dne 49840
intro 49841
mp 1344 5791 48349
intro 49843
dne 49844
mp 1342 49842 49845
intro 49846
mp 970 5791 5791
intro 49848
intro 49849
mp 1344 5791 49850
intro 49851
dne 49852
mp 970 49847 49853
intro 49854
mp 1345 5791 5791
intro 49856
intro 49857
mp 1347 5791 49858
intro 49859
dne 49860
mp 1345 49855 49861
intro 49862
mp 1347 5791 48373
intro 49864
dne 49865
mp 262 49863 49866
intro 49867
mp 1348 49868 5791
mp 49696 5791 49869
intro 49870
gen 49871
mp 1350 5791 49872
intro 49873
dne 49874
mp 49689 5791 49875
intro 49876
gen 49877
mp 1353 5791 49878
intro 49879
dne 49880
intro 49881
gen 49882
gen 49883
mp 1379 49688 49884
intro 49885
mp 1318 5791 48482
intro 49887
dne 49888
mp 1316 48479 49889
intro 49890
mp 942 5791 5791
intro 49892
intro 49893
mp 1318 5791 49894
intro 49895
dne 49896
mp 942 49891 49897
intro 49898
mp 1319 5791 5791
intro 49900
intro 49901
mp 1321 5791 49902
intro 49903
dne 49904
mp 1319 49899 49905
intro 49906
mp 1321 5791 48373
intro 49908
dne 49909
mp 262 49907 49910
intro 49911
mp 1322 49912 5791
mp 48399 5791 49913
intro 49914
gen 49915
mp 1324 5791 49916
intro 49917
dne 49918
mp 48398 5791 49919
intro 49920
gen 49921
mp 1327 5791 49922
intro 49923
dne 49924
intro 49925
gen 49926
mp 1330 49886 49927
intro 49928
imp 1368 89
all 49930
spec 1003 5 5791
imp 3310 89
all 49933
imp 49934 89
imp 1249 1111
imp 49936 3224
imp 49937 89
imp 49938 89
all 49939
spec 1207 1 5791
spec 1206 5 49941
imp 3380 4173
imp 49943 89
imp 49944 89
all 49945
imp 49946 89
imp 49947 89
all 49948
imp 49949 89
spec 49948 1 5791
imp 1215 1997
imp 49952 89
imp 49953 89
imp 262 49954
imp 49955 89
imp 49956 89
all 49957
imp 49958 89
imp 49959 89
all 49960
imp 49961 89
imp 49962 49939
imp 49963 89
spec 3308 5 5791
mp 49962 5791 5791
mp 49938 49966 5791
intro 49967
mp 49964 49965 49968
intro 49969
mp 3310 49951 49970
intro 49971
mp 49950 5791 49972
intro 49973
gen 49974
mp 49940 49942 49975
intro 49976
dne 49977
mp 49935 5791 49978
intro 49979
gen 49980
mp 49931 49932 49981
intro 49982
dne 49983
gen 49984
gen 49985
mp 1304 49929 49986
intro 49987
imp 4094 89
imp 4375 2185
imp 35139 1081
imp 49991 89
imp 49992 89
all 49993
imp 49994 89
imp 1091 3536
imp 1120 49996
imp 49997 89
imp 49995 49998
imp 49999 89
imp 50000 89
imp 36714 50001
imp 50002 89
imp 50003 89
imp 49990 50004
imp 50005 89
imp 50006 89
all 50007
imp 50008 89
imp 4094 50009
imp 49989 2185
imp 50011 89
imp 50010 50012
imp 50013 89
spec 1204 0 5791
mp 4094 5791 5791
intro 50016
dne 50017
intro 50018
mp 50010 5791 50019
mp 50011 50020 36881
intro 50021
mp 50014 50015 50022
intro 50023
mp 1206 5791 50024
intro 50025
imp 1197 89
all 50027
spec 1115 1 5791
spec 1114 5 50029
imp 3226 89
all 50031
imp 50032 89
spec 50031 1 5791
mp 1198 5791 36912
mp 1129 5791 5791
intro 50036
dne 50037
intro 50038
mp 1200 50035 50039
intro 50040
mp 1203 50034 50041
intro 50042
mp 50033 5791 50043
intro 50044
gen 50045
mp 50028 50030 50046
intro 50047
dne 50048
mp 1206 5791 50049
intro 50050
mp 49989 50026 50051
intro 50052
dne 50053
gen 50054
gen 50055
mp 1208 49988 50056
intro 50057
imp 36685 89
all 50059
imp 50060 89
spec 1115 5 5791
spec 50061 1 50062
imp 3177 89
all 50064
imp 50065 89
imp 2330 89
all 50067
imp 50068 89
spec 50067 5 5791
spec 3158 1 5791
mp 1108 50071 5791
intro 50072
mp 3160 50070 50073
intro 50074
mp 50069 5791 50075
intro 50076
gen 50077
mp 1110 5791 50078
intro 50079
dne 50080
mp 50066 5791 50081
intro 50082
gen 50083
mp 1113 50063 50084
intro 50085
dne 50086
gen 50087
gen 50088
mp 1116 50058 50089
intro 50090
imp 466 50061
all 50092
all 50093
= 7 6
imp 50095 89
all 50096
imp 50097 89
imp 45253 50061
imp 2295 1081
imp 50100 89
imp 50101 89
all 50102
imp 50103 89
imp 1091 2307
imp 2261 50105
imp 50106 89
imp 50104 50107
imp 50108 89
imp 50109 89
imp 1029 50110
imp 50111 89
imp 50112 89
imp 2280 50113
imp 50114 89
imp 50115 89
all 50116
imp 50117 89
imp 50118 89
all 50119
imp 50120 89
imp 466 50121
all 50122
spec 50123 208 5791
spec 50099 1 50124
spec 107 208 5791
mp 50098 50125 50126
gen 50127
intro 50128
all 50099
imp 50093 50130
all 50131
= 7 0
imp 50133 89
all 50134
imp 50135 89
imp 50136 1114
all 50137
ind 50093
imp 112 201
imp 266 50140
spec 36525 0 36526
spec 50141 1 50142
mp 50136 50143 5791
mp 112 50144 36617
mp 195 36516 50145
intro 50146
dne 50147
intro 50148
gen 50149
mp 50138 50139 50150
imp 1133 89
imp 1026 2185
imp 36728 1267
imp 50154 89
imp 50155 89
all 50156
imp 50157 89
imp 50158 1276
imp 50159 89
imp 50160 89
imp 50153 50161
imp 50162 89
imp 50163 89
imp 36713 50164
imp 50165 89
imp 50166 89
all 50167
imp 50168 89
spec 50059 0 5791
imp 1133 2185
= 64 5
imp 50172 89
imp 47130 50173
imp 50174 89
imp 50175 89
all 50176
imp 50177 89
imp 207 1183
imp 1177 50179
imp 50180 89
imp 50178 50181
imp 50182 89
imp 50183 89
imp 43439 50184
imp 50185 89
imp 50186 89
imp 50171 50187
imp 50188 89
spec 50167 1 5791
mp 50171 5791 36881
imp 35128 306
imp 50192 89
imp 50193 89
imp 262 50194
imp 50195 89
imp 50196 89
all 50197
imp 50198 89
imp 50199 89
all 50200
imp 50201 89
imp 56 89
imp 50202 50203
imp 50204 89
spec 50176 51 5791
spec 317 17 5791
mp 50202 5791 50207
mp 56 50208 33842
intro 50209
mp 50205 50206 50210
intro 50211
mp 50178 5791 50212
mp 50180 50213 36913
intro 50214
mp 50183 43454 50215
intro 50216
mp 50186 50191 50217
intro 50218
mp 50189 50190 50219
intro 50220
mp 50169 50170 50221
intro 50222
mp 50061 5791 50223
intro 50224
imp 2295 1168
imp 50226 89
imp 50227 89
all 50228
imp 50229 89
imp 1178 2307
imp 2261 50231
imp 50232 89
imp 50230 50233
imp 50234 89
imp 50235 89
imp 1136 50236
imp 50237 89
imp 50238 89
imp 2280 50239
imp 50240 89
imp 50241 89
all 50242
imp 50243 89
imp 50244 89
all 50245
imp 50246 89
imp 38504 89
all 50248
imp 50249 89
imp 510 50250
spec 50251 1 5791
+ 249 1
= 50253 17
imp 50254 89
all 50255
imp 50256 89
= 7 249
imp 50258 89
all 50259
imp 50260 89
= 184 48043
imp 50262 89
all 50263
imp 50264 89
+ 48043 1
= 50266 5
imp 50267 89
all 50268
imp 50269 89
imp 50270 201
imp 50265 50271
s 55
spec 36525 50273 36526
spec 50272 5 50274
= 208 50273
= 6 1
imp 50277 201
spec 125 208 5791
spec 50278 50273 50279
= 1 249
= 249 1
spec 15 1 5791
spec 14 51 50283
+ 5 51
= 1 50285
= 50285 1
s 17889
s 30087
= 50289 208
refl 50288
law 50291
subst 50290 17889 1 30090 50292
addS 1 0
law 50294
subst 50287 50288 208 50293 50295
refl 3950
law 50297
subst 50286 3950 208 50296 50298
= 249 208
refl 50273
law 50301
subst 50300 55 1 33842 50302
subst 50282 208 3950 50299 50303
subst 50282 3950 319 50284 50304
subst 50281 50273 319 50305 50302
subst 50277 3950 319 50284 50299
subst 50277 319 50273 50306 50307
mp 50276 50280 50308
mp 50261 50275 50309
= 2587 17
imp 50311 89
all 50312
imp 50313 89
= 50253 2483
imp 50315 89
all 50316
imp 50317 89
= 50266 42144
imp 50319 89
all 50320
imp 50321 89
= 42869 5
imp 50323 89
all 50324
imp 50325 89
imp 50326 50270
imp 50322 50327
+ 4830 1
= 50329 17
imp 50330 89
all 50331
imp 50332 89
= 50329 5
imp 50334 89
all 50335
imp 50336 89
imp 123 50337
imp 50333 50338
all 50339
spec 140 50273 5791
spec 50340 341 50341
spec 50328 5 50342
= 50266 2451
imp 50344 89
all 50345
imp 50346 89
imp 123 50347
imp 328 50348
imp 2030 50349
= 50266 4258
imp 50351 89
all 50352
imp 50353 89
imp 123 50354
imp 328 50355
imp 2261 50356
all 50357
= 50266 163
imp 50359 89
all 50360
imp 50361 89
imp 123 50362
imp 328 50363
imp 1177 50364
all 50365
all 50366
spec 1020 51 5791
spec 50367 127 50368
spec 50358 1 50369
spec 50350 1 50370
imp 1025 89
imp 27593 89
imp 50373 2586
spec 646 127 5791
spec 50374 51 50375
mp 50372 50376 5791
mp 1090 50371 50377
= 1092 0
mul0 127
law 50380
subst 50379 0 1 26511 50381
subst 2592 341 0 50382 42207
mp 1026 5791 50383
intro 50384
mp 206 50385 36619
intro 50386
mp 15891 36618 50387
mp 332 50378 50388
spec 107 1 5791
mp 107 50389 50390
mp 50318 50343 50391
imp 44696 50326
spec 125 341 5791
spec 50393 5 50394
mp 1179 50395 5791
mp 50314 50392 50396
mp 50257 50310 50397
mp 466 50252 50398
imp 3049 89
all 50400
imp 50401 89
imp 39888 89
all 50403
imp 50404 89
imp 39951 89
all 50406
imp 50407 89
= 386 0
imp 30201 50409
imp 2795 50409
imp 46327 30218
all 50412
all 50413
imp 50414 47831
imp 50415 89
imp 50416 89
imp 262 50417
imp 50418 89
imp 50419 89
all 50420
imp 50421 89
imp 50422 89
all 50423
imp 50424 89
imp 50425 2999
imp 50426 89
imp 50427 89
all 50428
imp 50429 89
imp 50430 39877
imp 50431 89
imp 50432 89
imp 50411 50433
imp 50434 89
imp 50435 89
imp 50410 50436
imp 50437 89
imp 50438 89
all 50439
imp 50440 89
spec 50406 183 5791
= 183 0
imp 2801 50443
imp 1415 50443
imp 29989 2819
all 50446
all 50447
imp 50448 30009
imp 50449 89
imp 50450 89
imp 262 50451
imp 50452 89
imp 50453 89
all 50454
imp 50455 89
imp 50456 89
all 50457
imp 50458 89
imp 50459 38826
imp 50460 89
imp 50461 89
all 50462
imp 50463 89
imp 2262 2846
imp 2783 50465
imp 50466 89
imp 50464 50467
imp 50468 89
imp 50469 89
imp 50445 50470
imp 50471 89
imp 50472 89
imp 50444 50473
imp 50474 89
spec 50439 5 5791
mp 2801 5791 5791
intro 50477
dne 50478
intro 50479
mp 50444 5791 50480
mp 1415 5791 5791
intro 50482
dne 50483
intro 50484
mp 50445 5791 50485
imp 35153 2236
all 50487
all 50488
= 47549 35159
imp 50490 89
all 50491
imp 50492 89
+ 35164 44414
= 17 50494
imp 50495 89
all 50496
imp 50497 89
imp 50498 89
imp 50493 50499
imp 50500 89
imp 50501 89
imp 50489 50502
imp 50503 89
imp 50504 89
imp 262 50505
imp 50506 89
imp 50507 89
all 50508
imp 50509 89
imp 50510 89
all 50511
imp 50512 89
* 34204 5
= 50514 142
imp 50515 89
imp 50513 50516
imp 50517 89
spec 50462 34204 5791
= 46489 29995
imp 50520 89
all 50521
imp 50522 89
+ 30000 46487
= 17 50524
imp 50525 89
all 50526
imp 50527 89
imp 50528 89
imp 50523 50529
imp 50530 89
imp 50531 89
imp 50448 50532
imp 50533 89
imp 50534 89
imp 262 50535
imp 50536 89
imp 50537 89
all 50538
imp 50539 89
imp 50540 89
all 50541
imp 50542 89
imp 2873 50543
spec 46546 17 46547
spec 50544 1 50545
mp 2295 50546 5791
mp 50513 5791 50547
* 845 17
= 50549 1
* 599 64
* 606 34916
= 50552 1
= 50552 2841
refl 50551
law 50555
subst 50554 64 127 5791 50556
subst 50553 41194 142 5791 50557
* 1 1851
= 1 50552
* 1 4258
* 5 26993
= 50562 59
refl 50561
law 50564
subst 50563 4258 1851 44102 50565
spec 43972 5 43973
* 2263 5
* 28371 17
= 50569 2136
refl 50568
law 50571
subst 50570 2263 34204 43978 50572
= 1 50569
spec 43985 5 43991
subst 50574 50568 50551 50575 50572
subst 50553 50568 50514 50573 50576
subst 50553 50514 50561 50567 50577
subst 50553 50561 50559 50566 50578
subst 50560 50551 50559 50579 50556
subst 50550 50561 50559 50566 50567
subst 50550 50559 50551 50580 50581
subst 50550 50551 142 50558 50582
mp 50515 50548 50583
intro 50584
mp 50518 50519 50585
intro 50586
mp 50464 5791 50587
= 2841 0
mul0 599
law 50590
subst 50589 0 127 16652 50591
= 1 4326
refl 41194
law 50594
subst 50593 41194 142 5791 50595
subst 20115 41194 0 50592 50596
mp 1415 5791 50597
intro 50598
mp 1178 29786 50599
intro 50600
intro 50601
mp 50466 50588 50602
intro 50603
mp 50469 50486 50604
intro 50605
mp 50472 50481 50606
intro 50607
mp 50475 50476 50608
intro 50609
mp 50441 50442 50610
intro 50611
intro 50612
mp 1080 5791 5791
intro 50614
intro 50615
mp 50100 5791 50616
intro 50617
dne 50618
mp 1080 50613 50619
intro 50620
mp 2295 5791 5791
intro 50622
intro 50623
mp 50100 5791 50624
intro 50625
dne 50626
mp 2295 50621 50627
intro 50628
mp 50101 50629 5791
mp 50408 5791 50630
intro 50631
gen 50632
mp 50103 5791 50633
intro 50634
dne 50635
intro 50636
mp 50106 5791 5791
intro 50638
intro 50639
mp 50108 5791 50640
intro 50641
dne 50642
mp 50106 50637 50643
intro 50644
mp 50104 5791 5791
intro 50646
intro 50647
mp 50108 5791 50648
intro 50649
dne 50650
mp 50104 50645 50651
intro 50652
mp 50109 5791 5791
intro 50654
intro 50655
mp 50111 5791 50656
intro 50657
dne 50658
mp 50109 50653 50659
intro 50660
mp 50111 5791 28486
intro 50662
dne 50663
mp 1029 50661 50664
intro 50665
mp 50112 5791 5791
intro 50667
intro 50668
mp 50114 5791 50669
intro 50670
dne 50671
mp 50112 50666 50672
intro 50673
mp 2280 5791 5791
intro 50675
intro 50676
mp 50114 5791 50677
intro 50678
dne 50679
mp 2280 50674 50680
intro 50681
mp 50115 50682 5791
mp 50405 5791 50683
intro 50684
gen 50685
mp 50117 5791 50686
intro 50687
dne 50688
mp 50402 5791 50689
intro 50690
gen 50691
mp 50120 50399 50692
intro 50693
dne 50694
mp 50247 5791 50695
intro 50696
gen 50697
mp 1181 5791 50698
intro 50699
dne 50700
mp 50061 5791 50701
intro 50702
mp 1183 50225 50703
intro 50704
dne 50705
mp 50061 5791 50706
intro 50707
mp 206 5791 5791
intro 50709
dne 50710
intro 50711
intro 50712
mp 50180 50213 50713
intro 50714
mp 50183 43454 50715
intro 50716
mp 50186 50191 50717
intro 50718
mp 50189 50190 50719
intro 50720
mp 50169 50170 50721
intro 50722
mp 50061 5791 50723
intro 50724
mp 207 50708 50725
intro 50726
dne 50727
mp 50061 5791 50728
intro 50729
imp 722 4087
imp 1090 50731
spec 34680 17 34681
spec 50732 51 50733
mp 1177 50734 5791
mp 1133 50735 5791
mp 34670 34671 50736
intro 50737
dne 50738
intro 50739
intro 50740
mp 50180 50213 50741
intro 50742
mp 50183 43454 50743
intro 50744
mp 50186 50191 50745
intro 50746
mp 50189 50190 50747
intro 50748
mp 50169 50170 50749
intro 50750
mp 50061 5791 50751
intro 50752
mp 50152 50730 50753
intro 50754
dne 50755
intro 50756
imp 2545 50250
spec 50758 1 5791
imp 136 201
imp 827 50760
spec 36525 5 36526
spec 50761 17 50762
mp 466 50763 5791
= 752 6
imp 50765 89
all 50766
imp 50767 89
imp 50768 136
spec 355 5 5791
spec 50769 17 50770
mp 673 50771 5791
mp 462 50764 50772
mp 510 50759 50773
intro 50774
gen 50775
mp 50123 50757 50776
intro 50777
gen 50778
intro 50779
gen 50780
mp 50132 50151 50781
mp 50094 50129 50782
gen 50783
mp 1116 50091 50784
intro 50785
* 648 17
+ 50787 1
= 50788 163
imp 50789 89
all 50790
imp 50791 89
= 1010 50787
imp 50793 89
all 50794
imp 50795 89
* 650 127
= 1948 50797
imp 50798 89
all 50799
imp 50800 89
+ 50797 1
= 50802 5
imp 50803 89
all 50804
imp 50805 89
= 1948 5
imp 50807 89
all 50808
imp 50809 89
imp 50806 50810
imp 50801 50811
= 47308 17
imp 50813 89
all 50814
imp 50815 89
= 47308 5
imp 50817 89
all 50818
imp 50819 89
imp 123 50820
imp 50816 50821
all 50822
s 163
spec 140 50824 5791
spec 50823 43219 50825
spec 50812 70 50826
+ 161 51
+ 50828 1
= 50829 50787
imp 50830 89
all 50831
imp 50832 89
= 1010 50828
imp 50834 89
all 50835
imp 50836 89
+ 1946 51
= 1948 50838
imp 50839 89
all 50840
imp 50841 89
+ 50838 1
= 50843 5
imp 50844 89
all 50845
imp 50846 89
imp 50847 50810
imp 50842 50848
+ 163 51
spec 50823 50850 50825
spec 50849 43219 50851
= 50824 50850
= 1009 1
imp 50854 50810
spec 125 50824 5791
spec 50855 50850 50856
+ 51 34926
= 1 50828
= 50828 1
+ 34926 51
+ 2700 1
+ 1 2700
= 50862 50863
spec 15 34926 5791
spec 50864 51 50865
= 50828 3950
refl 50850
law 50868
subst 50867 163 34926 46734 50869
subst 50860 50861 50858 50866 50870
subst 50859 50850 50858 50871 50869
s 34926
+ 2700 51
= 1 50874
= 50874 1
+ 34926 0
s 50877
+ 2700 0
s 50879
= 50880 208
add0 34926
law 50882
refl 50878
law 50884
subst 50881 50877 34926 50883 50885
addS 34926 0
law 50887
subst 50876 50878 50873 50886 50888
refl 50861
law 50890
subst 50875 50861 50873 50889 50891
= 1009 208
refl 50824
law 50894
subst 50893 163 34926 46734 50895
subst 50854 50873 50861 50892 50896
subst 50854 50861 50858 50866 50897
subst 50854 50858 50850 50872 50898
mp 50853 50857 50899
mp 50837 50852 50900
+ 161 17
+ 50902 1
= 50903 50787
imp 50904 89
all 50905
imp 50906 89
= 50829 50902
imp 50908 89
all 50909
imp 50910 89
+ 1946 127
= 50843 50912
imp 50913 89
all 50914
imp 50915 89
+ 50912 1
= 50917 5
imp 50918 89
all 50919
imp 50920 89
imp 50921 50847
imp 50916 50922
+ 4261 51
+ 50924 1
= 50925 17
imp 50926 89
all 50927
imp 50928 89
= 50925 5
imp 50930 89
all 50931
imp 50932 89
imp 123 50933
imp 50929 50934
all 50935
+ 163 5
spec 140 50850 5791
spec 50936 50937 50938
spec 50923 43219 50939
= 162 161
imp 50941 89
all 50942
imp 50943 89
= 28341 1946
imp 50945 89
all 50946
imp 50947 89
+ 1946 5
= 50843 50949
imp 50950 89
all 50951
imp 50952 89
imp 332 50953
imp 50948 50954
+ 4261 1
= 50956 4261
imp 50957 89
all 50958
imp 50959 89
+ 4262 1
= 50961 29808
imp 50962 89
all 50963
imp 50964 89
imp 123 50965
imp 50960 50966
all 50967
= 29812 127
imp 50969 89
all 50970
imp 50971 89
+ 4321 1
= 50973 150
imp 50974 89
all 50975
imp 50976 89
imp 123 50977
imp 50972 50978
all 50979
all 50980
spec 159 163 5791
spec 50981 163 50982
spec 50968 51 50983
spec 50955 5 50984
spec 107 163 5791
mp 50944 50985 50986
mp 328 50987 5791
mp 50911 50940 50988
= 50937 43219
= 50902 1
imp 50991 50921
spec 125 50937 5791
spec 50992 43219 50993
+ 5 34926
= 1 50787
= 50787 1
* 32578 5
* 32552 17
= 50999 1
+ 248 163
+ 36898 161
= 51002 1
+ 5 163
+ 17 161
= 51005 25
refl 51004
law 51007
subst 51006 163 34926 46734 51008
+ 1 161
= 51002 51010
spec 56 5 5791
refl 51001
law 51013
subst 51011 248 5 51012 51014
subst 51003 51004 50995 51009 51015
* 32552 1
+ 55 1092
= 51017 51018
spec 33241 127 33242
spec 51019 5 51020
subst 51000 51001 50995 51016 51021
= 50787 2136
= 648 1
= 1 32543
= 32543 1
= 36420 208
refl 33282
law 51028
subst 51027 33281 127 42832 51029
addS 127 0
law 51031
subst 51026 33282 386 51030 51032
refl 32381
law 51034
subst 51025 32381 386 51033 51035
subst 51024 32381 32578 32595 51036
refl 43219
law 51038
subst 51023 386 32578 51037 51039
subst 50997 50998 50995 51022 51040
subst 50996 43219 50995 51041 51039
+ 34926 5
spec 50864 5 50865
= 50902 42
refl 50937
law 51046
subst 51045 163 34926 46734 51047
subst 50991 51043 50995 51044 51048
subst 50991 50995 43219 51042 51049
mp 50990 50994 51050
mp 50907 50989 51051
mp 50833 50901 51052
mp 50796 50827 51053
= 50802 2483
imp 51055 89
all 51056
imp 51057 89
imp 136 51058
imp 28143 51059
* 876 17
+ 51061 1
= 51062 2451
imp 51063 89
all 51064
imp 51065 89
imp 123 51066
imp 28154 51067
all 51068
+ 37005 1
= 51070 163
imp 51071 89
all 51072
imp 51073 89
imp 123 51074
imp 28167 51075
all 51076
all 51077
spec 172 386 5791
spec 51078 17 51079
spec 51069 5 51080
spec 51060 1 51081
mp 1008 51082 5791
mp 123 51083 5791
mp 50792 51054 51084
intro 51085
intro 51086
intro 51087
gen 51088
gen 51089
gen 51090
gen 51091
mp 1021 50786 51092
intro 51093
imp 1354 89
all 51095
imp 51096 89
imp 1003 51097
all 51098
imp 1328 89
all 51100
imp 51101 89
ind 1003
spec 51100 51 5791
mp 953 51104 5791
intro 51105
mp 51102 51103 51106
imp 39731 89
all 51108
imp 51109 89
spec 51108 58 5791
s 50797
+ 51112 1
= 51113 35159
imp 51114 89
all 51115
imp 51116 89
+ 35164 50797
= 17 51118
imp 51119 89
all 51120
imp 51121 89
imp 51122 89
imp 51117 51123
imp 51124 89
imp 51125 89
imp 39720 51126
imp 51127 89
imp 51128 89
imp 262 51129
imp 51130 89
imp 51131 89
all 51132
imp 51133 89
imp 51134 89
all 51135
imp 51136 89
imp 1368 51137
spec 999 5 5791
spec 51138 1 51139
mp 967 51140 5791
mp 997 51111 51141
intro 51142
mp 51110 5791 51143
intro 51144
gen 51145
mp 1002 5791 51146
intro 51147
dne 51148
intro 51149
gen 51150
mp 51099 51107 51151
mp 1004 51094 51152
intro 51153
* 650 142
s 51155
+ 51156 1
= 51157 35159
imp 51158 89
all 51159
imp 51160 89
+ 35164 51155
= 17 51162
imp 51163 89
all 51164
imp 51165 89
imp 51166 89
imp 51161 51167
imp 51168 89
imp 51169 89
imp 39720 51170
imp 51171 89
imp 51172 89
imp 262 51173
imp 51174 89
imp 51175 89
all 51176
imp 51177 89
imp 51178 89
all 51179
imp 51180 89
* 876 282
s 51182
+ 51183 1
= 51184 29995
imp 51185 89
all 51186
imp 51187 89
+ 30000 51182
= 17 51189
imp 51190 89
all 51191
imp 51192 89
imp 51193 89
imp 51188 51194
imp 51195 89
imp 51196 89
imp 29992 51197
imp 51198 89
imp 51199 89
imp 262 51200
imp 51201 89
imp 51202 89
all 51203
imp 51204 89
imp 51205 89
all 51206
imp 51207 89
= 7 468
imp 51209 89
all 51210
imp 51211 89
* 1 468
+ 51213 5
= 599 51214
imp 51215 89
all 51216
imp 51217 89
imp 51218 89
imp 51212 51219
imp 51220 89
imp 51221 281
imp 29989 51222
all 51223
all 51224
imp 51225 89
imp 51196 51226
imp 51227 89
imp 51228 89
all 51229
imp 51230 89
imp 51231 89
all 51232
imp 615 281
imp 46327 51234
all 51235
all 51236
imp 51237 89
imp 47830 51238
imp 51239 89
imp 51240 89
all 51241
imp 51242 89
imp 51243 89
all 51244
imp 51245 89
* 386 17
= 810 779
imp 51248 89
all 51249
imp 51250 89
imp 51251 89
imp 776 51252
imp 51253 89
imp 51254 281
imp 770 51255
all 51256
all 51257
imp 51258 89
imp 766 51259
imp 51260 89
imp 51261 89
all 51262
imp 51263 89
imp 51264 89
all 51265
imp 51266 89
all 51267
all 51268
spec 802 5 5791
spec 51269 1 51270
spec 800 386 51271
spec 51246 51247 51272
* 1409 599
s 51274
+ 51275 1
= 51276 46336
imp 51277 89
all 51278
imp 51279 89
+ 46341 51274
= 17 51281
imp 51282 89
all 51283
imp 51284 89
imp 51285 89
imp 51280 51286
imp 51287 89
imp 51288 89
imp 49603 51289
imp 51290 89
imp 51291 89
imp 262 51292
imp 51293 89
imp 51294 89
all 51295
imp 51296 89
imp 51297 89
all 51298
imp 51299 89
* 1575 606
s 51301
+ 51302 1
= 51303 3445
imp 51304 89
all 51305
imp 51306 89
+ 3450 51301
= 17 51308
imp 51309 89
all 51310
imp 51311 89
imp 51312 89
imp 51307 51313
imp 51314 89
imp 51315 89
imp 3442 51316
imp 51317 89
imp 51318 89
imp 262 51319
imp 51320 89
imp 51321 89
all 51322
imp 51323 89
imp 51324 89
all 51325
imp 51326 89
= 127 255
imp 51328 89
all 51329
imp 51330 89
imp 51331 89
imp 253 51332
imp 51333 89
= 282 931
imp 51335 89
all 51336
imp 51337 89
imp 51338 89
imp 930 51339
imp 51340 89
imp 47980 51341
imp 46327 51342
all 51343
all 51344
= 127 51281
imp 51346 89
all 51347
imp 51348 89
imp 51349 89
imp 51280 51350
imp 51351 89
imp 51352 89
imp 51345 51353
imp 51354 89
imp 51355 89
imp 51334 51356
imp 51357 89
imp 51358 89
all 51359
imp 51360 89
spec 51325 5 5791
spec 51359 1 5791
= 247 4830
imp 51364 89
all 51365
imp 51366 89
+ 4835 51
= 142 51368
imp 51369 89
all 51370
imp 51371 89
imp 51372 89
imp 51367 51373
imp 51374 89
= 319 876
imp 51376 89
all 51377
imp 51378 89
* 51 142
s 51380
= 7 51381
imp 51382 89
all 51383
imp 51384 89
* 1 51381
+ 51386 5
= 282 51387
imp 51388 89
all 51389
imp 51390 89
imp 51391 89
imp 51385 51392
imp 51393 89
imp 51394 48423
imp 32511 51395
spec 51224 0 5791
spec 51396 51 51397
spec 323 282 5791
mp 51379 51398 51399
mp 51375 51400 5791
mp 262 5791 51401
= 5 606
imp 51403 89
* 286 282
s 51405
= 926 51406
imp 51407 89
all 51408
imp 51409 89
* 1 51406
+ 51411 924
= 599 51412
imp 51413 89
all 51414
imp 51415 89
imp 51416 89
imp 51410 51417
imp 51418 89
+ 286 1
= 51420 1575
imp 51421 89
all 51422
imp 51423 89
+ 48100 1
= 51425 1540
imp 51426 89
all 51427
imp 51428 89
* 48100 599
s 51430
= 7 51431
imp 51432 89
all 51433
imp 51434 89
* 1 51431
+ 51436 5
= 606 51437
imp 51438 89
all 51439
imp 51440 89
imp 51441 89
imp 51435 51442
imp 51443 89
* 48100 142
s 51445
= 7 51446
imp 51447 89
all 51448
imp 51449 89
* 1 51446
+ 51451 5
= 282 51452
imp 51453 89
all 51454
imp 51455 89
imp 51456 89
imp 51450 51457
imp 51458 89
imp 51444 51459
imp 51429 51460
imp 786 51221
imp 3439 51462
all 51463
spec 51464 6 5791
spec 51461 58 51465
= 51425 6
imp 51467 89
all 51468
imp 51469 89
imp 36522 51470
spec 190 6 5791
spec 51471 606 51472
mp 1212 51473 5791
mp 51424 51466 51474
* 386 599
s 51476
= 7 51477
imp 51478 89
all 51479
imp 51480 89
* 1 51477
+ 51482 5
= 606 51483
imp 51484 89
all 51485
imp 51486 89
imp 51487 89
imp 51481 51488
imp 51489 89
= 49747 51431
imp 51491 89
all 51492
imp 51493 89
+ 51436 43219
= 606 51495
imp 51496 89
all 51497
imp 51498 89
imp 51499 89
imp 51494 51500
imp 51501 89
imp 51490 51502
imp 25207 51503
* 286 606
s 51505
= 926 51506
imp 51507 89
all 51508
imp 51509 89
* 1 51506
+ 51511 924
= 777 51512
imp 51513 89
all 51514
imp 51515 89
imp 51516 89
imp 51510 51517
imp 51518 89
imp 786 51519
imp 1571 51520
all 51521
spec 51522 5 5791
spec 51504 1 51523
mp 1212 51524 5791
all 51464
imp 30589 820
all 51527
all 51528
= 752 1540
imp 51530 89
all 51531
imp 51532 89
imp 711 51490
imp 51533 51534
imp 51529 51535
* 183 810
s 51537
= 7 51538
imp 51539 89
all 51540
imp 51541 89
* 1 51538
+ 51543 5
= 1423 51544
imp 51545 89
all 51546
imp 51547 89
imp 51548 89
imp 51542 51549
imp 51550 89
imp 51551 786
imp 30671 51552
all 51553
all 51554
imp 51221 786
imp 3439 51556
imp 51555 51557
all 51558
* 183 1423
s 51560
= 7 51561
imp 51562 89
all 51563
imp 51564 89
* 1 51561
+ 51566 5
= 1532 51567
imp 51568 89
all 51569
imp 51570 89
imp 51571 89
imp 51565 51572
imp 51573 89
imp 51574 819
imp 598 51575
all 51576
all 51577
imp 615 819
imp 827 51579
imp 51578 51580
all 51581
all 51582
* 183 1532
s 51584
= 7 51585
imp 51586 89
all 51587
imp 51588 89
* 1 51585
+ 51590 5
= 1471 51591
imp 51592 89
all 51593
imp 51594 89
imp 51595 89
imp 51589 51596
imp 51597 89
= 1423 608
imp 51599 89
all 51600
imp 51601 89
imp 51602 89
imp 605 51603
imp 51604 89
imp 51598 51605
imp 598 51606
all 51607
all 51608
= 777 730
imp 51610 89
all 51611
imp 51612 89
imp 51613 89
imp 728 51614
imp 51615 89
imp 51616 51551
imp 827 51617
imp 51609 51618
all 51619
all 51620
all 51621
* 183 1471
s 51623
= 7 51624
imp 51625 89
all 51626
imp 51627 89
* 1 51624
+ 51629 5
= 1434 51630
imp 51631 89
all 51632
imp 51633 89
imp 51634 89
imp 51628 51635
imp 51636 89
imp 51637 615
imp 598 51638
all 51639
all 51640
imp 834 51574
imp 827 51642
imp 51641 51643
all 51644
all 51645
all 51646
all 51647
= 1463 812
imp 51649 89
all 51650
imp 51651 89
imp 51652 89
imp 809 51653
imp 51654 89
imp 51655 615
imp 598 51656
all 51657
all 51658
= 1471 608
imp 51660 89
all 51661
imp 51662 89
imp 51663 89
imp 605 51664
imp 51665 89
imp 834 51666
imp 827 51667
imp 51659 51668
all 51669
all 51670
all 51671
all 51672
all 51673
spec 843 282 5791
spec 51674 142 51675
spec 51648 127 51676
spec 51622 17 51677
spec 51583 1409 51678
spec 51559 5 51679
spec 51536 1 51680
mp 51526 51681 5791
mp 29989 51682 5791
mp 281 51683 5791
mp 51221 51525 51684
mp 51419 51475 51685
intro 51686
= 25 777
imp 51688 89
all 51689
imp 51690 89
imp 2593 36522
imp 136 51692
spec 225 5 5791
spec 51693 606 51694
spec 50769 606 50770
mp 29989 51696 5791
mp 51691 51695 51697
mp 51404 51698 5791
mp 1212 51687 51699
mp 938 5791 51700
intro 51701
* 6 17
s 51703
+ 51704 1
* 35257 142
s 51706
= 51705 51707
imp 51708 89
all 51709
imp 51710 89
* 1 51707
+ 51712 51703
= 282 51713
imp 51714 89
all 51715
imp 51716 89
imp 51717 89
imp 51711 51718
imp 51719 89
subst 1123 5 606 5791 17882
+ 1542 1
* 30593 142
s 51723
= 51722 51724
imp 51725 89
all 51726
imp 51727 89
* 1 51724
+ 51729 1541
= 282 51730
imp 51731 89
all 51732
imp 51733 89
imp 51734 89
imp 51728 51735
imp 51736 89
s 37008
= 7 51738
imp 51739 89
all 51740
imp 51741 89
* 1 51738
+ 51743 5
= 142 51744
imp 51745 89
all 51746
imp 51747 89
imp 51748 89
imp 51742 51749
imp 51750 89
= 1410 51738
imp 51752 89
all 51753
imp 51754 89
+ 51743 606
= 142 51756
imp 51757 89
all 51758
imp 51759 89
imp 51760 89
imp 51755 51761
imp 51762 89
= 5124 37451
imp 51764 89
all 51765
imp 51766 89
* 1 37451
+ 51768 777
= 282 51769
imp 51770 89
all 51771
imp 51772 89
imp 51773 89
imp 51767 51774
imp 51775 89
= 7 37451
imp 51777 89
all 51778
imp 51779 89
+ 51768 5
= 282 51781
imp 51782 89
all 51783
imp 51784 89
imp 51785 89
imp 51780 51786
imp 51787 89
imp 51788 19665
imp 51776 51789
s 37132
= 184 51791
imp 51792 89
all 51793
imp 51794 89
* 1 51791
+ 51796 17
= 599 51797
imp 51798 89
all 51799
imp 51800 89
imp 51801 89
imp 51795 51802
imp 51803 89
= 7 51791
imp 51805 89
all 51806
imp 51807 89
+ 51796 5
= 599 51809
imp 51810 89
all 51811
imp 51812 89
imp 51813 89
imp 51808 51814
imp 51815 89
imp 51816 119
imp 51804 51817
all 51818
= 184 51477
imp 51820 89
all 51821
imp 51822 89
+ 51482 17
= 606 51824
imp 51825 89
all 51826
imp 51827 89
imp 51828 89
imp 51823 51829
imp 51830 89
imp 51490 119
imp 51831 51832
all 51833
all 51834
= 777 549
imp 51836 89
all 51837
imp 51838 89
imp 51839 89
imp 547 51840
imp 51841 89
= 777 704
imp 51843 89
all 51844
imp 51845 89
imp 51846 89
imp 703 51847
imp 51848 89
imp 51849 119
imp 51842 51850
all 51851
all 51852
all 51853
spec 717 127 5791
spec 51854 17 51855
spec 51835 606 51856
spec 51819 599 51857
spec 51790 1 51858
* 1575 282
s 51860
= 1410 51861
imp 51862 89
all 51863
imp 51864 89
* 1 51861
+ 51866 606
= 599 51867
imp 51868 89
all 51869
imp 51870 89
imp 51871 89
imp 51865 51872
imp 51873 89
= 5124 1575
imp 51875 89
all 51876
imp 51877 89
= 21283 1540
imp 51879 89
all 51880
imp 51881 89
* 1540 599
s 51883
= 7 51884
imp 51885 89
all 51886
imp 51887 89
* 1 51884
+ 51889 5
= 606 51890
imp 51891 89
all 51892
imp 51893 89
imp 51894 89
imp 51888 51895
imp 51896 89
imp 51897 51788
imp 51882 51898
spec 51464 606 5791
spec 51899 599 51900
spec 107 1409 5791
mp 51878 51901 51902
mp 51874 51903 5791
mp 51763 51859 51904
= 184 512
imp 51906 89
all 51907
imp 51908 89
* 1 512
+ 51910 17
= 282 51911
imp 51912 89
all 51913
imp 51914 89
imp 51915 89
imp 51909 51916
imp 51917 89
subst 51918 5 606 5791 5791
mp 51751 51905 51919
subst 51737 599 1 51920 5791
subst 51720 606 5 51721 51921
mp 938 5791 51922
intro 51923
mp 51404 51702 51924
intro 51925
dne 51926
intro 51927
intro 51928
gen 51929
gen 51930
mp 29992 5791 51931
mp 51196 51932 5791
intro 51933
mp 51199 51402 51934
intro 51935
mp 51202 51363 51936
intro 51937
mp 51361 51362 51938
intro 51939
intro 51940
mp 51225 5791 5791
intro 51942
intro 51943
mp 51227 5791 51944
intro 51945
dne 51946
mp 51225 51941 51947
intro 51948
mp 51196 5791 5791
intro 51950
intro 51951
mp 51227 5791 51952
intro 51953
dne 51954
mp 51196 51949 51955
intro 51956
mp 51228 51957 5791
mp 51327 5791 51958
intro 51959
gen 51960
mp 51230 5791 51961
intro 51962
dne 51963
mp 51300 5791 51964
intro 51965
gen 51966
mp 51233 51273 51967
intro 51968
dne 51969
intro 51970
mp 766 5791 5791
intro 51972
intro 51973
mp 957 5791 51974
intro 51975
dne 51976
mp 766 51971 51977
intro 51978
mp 956 5791 5791
intro 51980
intro 51981
mp 957 5791 51982
intro 51983
dne 51984
mp 956 51979 51985
intro 51986
mp 958 5791 5791
intro 51988
intro 51989
mp 960 5791 51990
intro 51991
dne 51992
mp 958 51987 51993
intro 51994
mp 960 5791 48373
intro 51996
dne 51997
mp 262 51995 51998
intro 51999
mp 961 52000 5791
mp 51208 5791 52001
intro 52002
gen 52003
mp 963 5791 52004
intro 52005
dne 52006
mp 51181 5791 52007
intro 52008
gen 52009
mp 966 5791 52010
intro 52011
dne 52012
intro 52013
gen 52014
gen 52015
mp 1000 51154 52016
intro 52017
= 51 255
imp 52019 89
all 52020
imp 52021 89
imp 52022 89
imp 253 52023
imp 52024 89
= 51 274
imp 52026 89
all 52027
imp 52028 89
imp 52029 89
imp 272 52030
imp 52031 89
= 51 931
imp 52033 89
all 52034
imp 52035 89
imp 52036 89
imp 930 52037
imp 52038 89
imp 52032 52039
imp 266 52040
all 52041
all 52042
imp 52025 89
imp 52043 52044
imp 52045 89
imp 52046 89
imp 52025 52047
imp 52048 89
imp 52049 89
all 52050
imp 52051 89
spec 951 51 5791
s 33201
= 247 52054
imp 52055 89
all 52056
imp 52057 89
* 1 52054
+ 52059 51
= 51 52060
imp 52061 89
all 52062
imp 52063 89
imp 52064 89
imp 52058 52065
imp 52066 89
* 183 51
s 52068
= 7 52069
imp 52070 89
all 52071
imp 52072 89
* 1 52069
+ 52074 5
= 51 52075
imp 52076 89
all 52077
imp 52078 89
imp 52079 89
imp 52073 52080
imp 52081 89
* 286 51
s 52083
= 926 52084
imp 52085 89
all 52086
imp 52087 89
* 1 52084
+ 52089 924
= 51 52090
imp 52091 89
all 52092
imp 52093 89
imp 52094 89
imp 52088 52095
imp 52096 89
imp 52082 52097
imp 266 52098
all 52099
all 52100
imp 52067 89
imp 52101 52102
imp 52103 89
imp 52104 89
imp 52067 52105
imp 52106 89
spec 52050 51 5791
+ 246 0
= 52109 52054
spec 52056 0 5791
= 52109 1
+ 51 51
= 1 52054
= 52054 1
= 1 52113
= 52113 1
+ 51 0
s 52118
= 52119 208
add0 51
law 52121
refl 52119
law 52123
subst 52120 52118 51 52122 52124
addS 51 0
law 52126
subst 52117 52119 246 52125 52127
refl 52113
law 52129
subst 52116 52113 246 52128 52130
= 52054 208
refl 52054
law 52133
subst 52132 33201 51 33215 52134
subst 52115 246 52113 52131 52135
subst 52114 52054 52113 52136 52134
+ 52113 0
add0 52113
law 52139
= 52109 17889
refl 52109
law 52142
subst 52141 246 52113 52131 52143
subst 52112 52138 52113 52140 52144
subst 52112 52113 52054 52137 52145
mp 52110 52111 52146
intro 52147
mp 52058 5791 52148
* 0 52054
+ 52150 51
= 51 52151
spec 52062 0 5791
= 1 52151
= 52151 1
+ 0 51
spec 3 51 5791
= 52151 3950
= 52150 1
* 0 52113
spec 49 52113 5791
= 52150 48
refl 52150
law 52163
subst 52162 52054 52113 52136 52164
subst 52159 52160 0 52161 52165
refl 52151
law 52167
subst 52158 52150 0 52166 52168
subst 52155 52156 51 52157 52169
subst 52154 52151 51 52170 52168
mp 52152 52153 52171
intro 52172
mp 52064 52149 52173
intro 52174
mp 52067 5791 52175
= 184 17
imp 52177 89
all 52178
imp 52179 89
spec 196 5 5791
= 2 17
imp 52182 89
all 52183
imp 52184 89
= 752 0
imp 52186 89
all 52187
imp 52188 89
imp 112 36522
imp 52189 52190
spec 48150 0 48151
spec 52191 5 52192
mp 266 52193 5791
spec 112 5 5791
mp 52185 52194 52195
mp 52180 52181 52196
intro 52197
dne 52198
intro 52199
intro 52200
gen 52201
gen 52202
mp 52101 5791 52203
mp 52067 52204 52175
intro 52205
mp 52104 52176 52206
intro 52207
mp 52107 52108 52208
intro 52209
mp 52052 52053 52210
intro 52211
mp 953 52018 52212
intro 52213
imp 1894 89
all 52215
imp 52216 89
imp 921 52217
all 52218
imp 1880 89
all 52220
imp 52221 89
ind 921
spec 52220 51 5791
mp 317 52224 33874
intro 52225
mp 52222 52223 52226
imp 35184 89
all 52228
imp 52229 89
spec 52228 2136 5791
s 5098
+ 52232 1
= 52233 35159
imp 52234 89
all 52235
imp 52236 89
+ 35164 5098
= 17 52238
imp 52239 89
all 52240
imp 52241 89
imp 52242 89
imp 52237 52243
imp 52244 89
imp 52245 89
imp 35156 52246
imp 52247 89
imp 52248 89
imp 262 52249
imp 52250 89
imp 52251 89
all 52252
imp 52253 89
imp 52254 89
all 52255
imp 52256 89
imp 1166 52257
s 5091
+ 52259 1
= 52260 889
imp 52261 89
all 52262
imp 52263 89
+ 894 5091
= 17 52265
imp 52266 89
all 52267
imp 52268 89
imp 52269 89
imp 52264 52270
imp 52271 89
imp 52272 89
imp 35195 52273
imp 52274 89
imp 52275 89
imp 262 52276
imp 52277 89
imp 52278 89
all 52279
imp 52280 89
imp 52281 89
all 52282
imp 52283 89
imp 1937 52284
all 52285
spec 917 17 5791
spec 52286 5 52287
spec 52258 1 52288
mp 875 52289 5791
mp 914 52231 52290
intro 52291
mp 52230 5791 52292
intro 52293
gen 52294
mp 920 5791 52295
intro 52296
dne 52297
intro 52298
gen 52299
mp 52219 52227 52300
gen 52301
mp 923 52214 52302
intro 52303
s 3838
+ 52305 1
= 52306 35159
imp 52307 89
all 52308
imp 52309 89
+ 35164 3838
= 17 52311
imp 52312 89
all 52313
imp 52314 89
imp 52315 89
imp 52310 52316
imp 52317 89
imp 52318 89
imp 35156 52319
imp 52320 89
imp 52321 89
imp 262 52322
imp 52323 89
imp 52324 89
all 52325
imp 52326 89
imp 52327 89
all 52328
imp 52329 89
s 25100
+ 52331 1
= 52332 29995
imp 52333 89
all 52334
imp 52335 89
+ 30000 25100
= 17 52337
imp 52338 89
all 52339
imp 52340 89
imp 52341 89
imp 52336 52342
imp 52343 89
imp 52344 89
imp 47743 52345
imp 52346 89
imp 52347 89
imp 262 52348
imp 52349 89
imp 52350 89
all 52351
imp 52352 89
imp 52353 89
all 52354
imp 52355 89
imp 52344 51226
imp 52357 89
imp 52358 89
all 52359
imp 52360 89
imp 52361 89
all 52362
spec 51246 2700 51272
s 25140
+ 52365 1
= 52366 46336
imp 52367 89
all 52368
imp 52369 89
+ 46341 25140
= 17 52371
imp 52372 89
all 52373
imp 52374 89
imp 52375 89
imp 52370 52376
imp 52377 89
imp 52378 89
imp 47818 52379
imp 52380 89
imp 52381 89
imp 262 52382
imp 52383 89
imp 52384 89
all 52385
imp 52386 89
imp 52387 89
all 52388
imp 52389 89
imp 3439 2236
all 52391
all 52392
s 25178
+ 52394 1
= 52395 3445
imp 52396 89
all 52397
imp 52398 89
+ 3450 25178
= 17 52400
imp 52401 89
all 52402
imp 52403 89
imp 52404 89
imp 52399 52405
imp 52406 89
imp 52407 89
imp 52393 52408
imp 52409 89
imp 52410 89
imp 262 52411
imp 52412 89
imp 52413 89
all 52414
imp 52415 89
imp 52416 89
all 52417
imp 52418 89
= 282 2038
imp 52420 89
all 52421
imp 52422 89
imp 52423 89
imp 2037 52424
imp 52425 89
imp 47980 52426
imp 46327 52427
all 52428
all 52429
= 127 52371
imp 52431 89
all 52432
imp 52433 89
imp 52434 89
imp 52370 52435
imp 52436 89
imp 52437 89
imp 52430 52438
imp 52439 89
imp 52440 89
imp 51334 52441
imp 52442 89
imp 52443 89
all 52444
imp 52445 89
spec 52417 5 5791
spec 52444 1 5791
= 1036 51406
imp 52449 89
all 52450
imp 52451 89
+ 51411 1034
= 599 52453
imp 52454 89
all 52455
imp 52456 89
imp 52457 89
imp 52452 52458
imp 52459 89
spec 51461 27748 51465
mp 51424 52461 51474
= 2033 51431
imp 52463 89
all 52464
imp 52465 89
+ 51436 2031
= 606 52467
imp 52468 89
all 52469
imp 52470 89
imp 52471 89
imp 52466 52472
imp 52473 89
imp 51490 52474
imp 25207 52475
= 2223 51506
imp 52477 89
all 52478
imp 52479 89
+ 51511 2221
= 777 52481
imp 52482 89
all 52483
imp 52484 89
imp 52485 89
imp 52480 52486
imp 52487 89
imp 786 52488
imp 1571 52489
all 52490
spec 52491 5 5791
spec 52476 1 52492
mp 1212 52493 5791
mp 51221 52494 51684
mp 52460 52462 52495
intro 52496
mp 1212 52497 51699
mp 1048 5791 52498
intro 52499
* 17 1423
s 52501
+ 52502 1
= 52503 51707
imp 52504 89
all 52505
imp 52506 89
+ 51712 52501
= 282 52508
imp 52509 89
all 52510
imp 52511 89
imp 52512 89
imp 52507 52513
imp 52514 89
= 2033 51724
imp 52516 89
all 52517
imp 52518 89
+ 51729 2031
= 282 52520
imp 52521 89
all 52522
imp 52523 89
imp 52524 89
imp 52519 52525
imp 52526 89
subst 52527 599 1 51920 5791
subst 52515 606 5 51721 52528
mp 1048 5791 52529
intro 52530
mp 51404 52500 52531
intro 52532
dne 52533
intro 52534
intro 52535
gen 52536
gen 52537
mp 47743 5791 52538
mp 52344 52539 5791
intro 52540
mp 52347 51402 52541
intro 52542
mp 52350 52448 52543
intro 52544
mp 52446 52447 52545
intro 52546
intro 52547
mp 52357 5791 51944
intro 52549
dne 52550
mp 51225 52548 52551
intro 52552
mp 52344 5791 5791
intro 52554
intro 52555
mp 52357 5791 52556
intro 52557
dne 52558
mp 52344 52553 52559
intro 52560
mp 52358 52561 5791
mp 52419 5791 52562
intro 52563
gen 52564
mp 52360 5791 52565
intro 52566
dne 52567
mp 52390 5791 52568
intro 52569
gen 52570
mp 52363 52364 52571
intro 52572
dne 52573
intro 52574
mp 865 5791 51974
intro 52576
dne 52577
mp 766 52575 52578
intro 52579
mp 863 5791 5791
intro 52581
intro 52582
mp 865 5791 52583
intro 52584
dne 52585
mp 863 52580 52586
intro 52587
mp 866 5791 5791
intro 52589
intro 52590
mp 868 5791 52591
intro 52592
dne 52593
mp 866 52588 52594
intro 52595
mp 868 5791 48373
intro 52597
dne 52598
mp 262 52596 52599
intro 52600
mp 869 52601 5791
mp 52356 5791 52602
intro 52603
gen 52604
mp 871 5791 52605
intro 52606
dne 52607
mp 52330 5791 52608
intro 52609
gen 52610
mp 874 5791 52611
intro 52612
dne 52613
intro 52614
gen 52615
gen 52616
gen 52617
mp 918 52304 52618
intro 52619
s 33106
= 7 52621
imp 52622 89
all 52623
imp 52624 89
* 1 52621
+ 52626 5
= 777 52627
imp 52628 89
all 52629
imp 52630 89
imp 52631 89
imp 52625 52632
imp 52633 89
imp 52634 89
all 52635
imp 819 89
all 52637
imp 52638 89
= 1423 274
imp 52640 89
all 52641
imp 52642 89
imp 52643 89
imp 272 52644
imp 52645 89
imp 52646 89
all 52647
imp 52648 89
all 52649
spec 423 599 5791
spec 52650 282 52651
spec 52639 5 52652
= 184 52621
imp 52654 89
all 52655
imp 52656 89
+ 52626 17
= 777 52658
imp 52659 89
all 52660
imp 52661 89
imp 52662 89
imp 52657 52663
imp 52664 89
* 648 777
s 52666
= 7 52667
imp 52668 89
all 52669
imp 52670 89
* 1 52667
+ 52672 5
= 810 52673
imp 52674 89
all 52675
imp 52676 89
imp 52677 89
imp 52671 52678
imp 52679 89
* 648 599
s 52681
= 184 52682
imp 52683 89
all 52684
imp 52685 89
* 1 52682
+ 52687 17
= 606 52688
imp 52689 89
all 52690
imp 52691 89
imp 52692 89
imp 52686 52693
imp 52694 89
= 7 52682
imp 52696 89
all 52697
imp 52698 89
+ 52687 5
= 606 52700
imp 52701 89
all 52702
imp 52703 89
imp 52704 89
imp 52699 52705
imp 52706 89
imp 52707 119
imp 52695 52708
* 650 606
s 52710
= 184 52711
imp 52712 89
all 52713
imp 52714 89
* 1 52711
+ 52716 17
= 777 52717
imp 52718 89
all 52719
imp 52720 89
imp 52721 89
imp 52715 52722
imp 52723 89
= 7 52711
imp 52725 89
all 52726
imp 52727 89
+ 52716 5
= 777 52729
imp 52730 89
all 52731
imp 52732 89
imp 52733 89
imp 52728 52734
imp 52735 89
imp 52736 119
imp 52724 52737
all 52738
* 386 777
s 52740
= 184 52741
imp 52742 89
all 52743
imp 52744 89
* 1 52741
+ 52746 17
= 810 52747
imp 52748 89
all 52749
imp 52750 89
imp 52751 89
imp 52745 52752
imp 52753 89
= 7 52741
imp 52755 89
all 52756
imp 52757 89
+ 52746 5
= 810 52759
imp 52760 89
all 52761
imp 52762 89
imp 52763 89
imp 52758 52764
imp 52765 89
imp 52766 119
imp 52754 52767
all 52768
all 52769
= 1423 549
imp 52771 89
all 52772
imp 52773 89
imp 52774 89
imp 547 52775
imp 52776 89
= 1423 704
imp 52778 89
all 52779
imp 52780 89
imp 52781 89
imp 703 52782
imp 52783 89
imp 52784 119
imp 52777 52785
all 52786
all 52787
all 52788
spec 717 282 5791
spec 52789 142 52790
spec 52770 17 52791
spec 52739 1 52792
spec 52709 5 52793
imp 52680 52707
imp 25047 52795
imp 770 51552
all 52797
spec 52798 17 5791
spec 52796 1 52799
mp 5090 52800 5791
mp 52634 52801 5791
mp 48099 52794 52802
mp 48270 52803 5791
subst 52680 1 5 52804 5791
mp 52665 5791 52805
intro 52806
gen 52807
mp 52636 52653 52808
intro 52809
dne 52810
intro 52811
intro 52812
intro 52813
gen 52814
gen 52815
gen 52816
gen 52817
gen 52818
gen 52819
gen 52820
mp 844 52620 52821
intro 52822
imp 451 371
imp 332 52824
all 52825
+ 3327 1
= 52827 5
imp 52828 89
all 52829
imp 52830 89
imp 52831 89
imp 52826 52832
imp 52833 89
imp 52834 89
imp 332 52835
imp 52836 89
imp 52837 89
all 52838
+ 3325 1
= 52840 5
imp 52841 89
all 52842
imp 52843 89
imp 52844 89
imp 374 52845
imp 52846 89
imp 52847 89
imp 332 52848
imp 52849 89
imp 52850 89
all 52851
imp 52852 89
spec 384 128 5791
spec 52853 5 52854
imp 819 281
imp 1033 52856
all 52857
all 52858
imp 52859 89
imp 1391 52860
imp 52861 89
imp 52862 89
all 52863
imp 52864 89
imp 52865 89
all 52866
imp 52867 89
imp 786 737
imp 770 52869
all 52870
all 52871
imp 52872 89
all 52873
imp 45422 371
imp 332 52875
all 52876
imp 819 737
imp 1033 52878
all 52879
all 52880
imp 52881 89
all 52882
imp 52883 89
imp 27656 52884
imp 52877 52885
imp 332 52886
imp 51551 737
imp 598 52888
all 52889
all 52890
imp 52891 89
all 52892
imp 52893 89
imp 45505 52894
imp 374 52895
imp 332 52896
all 52897
= 1532 608
imp 52899 89
all 52900
imp 52901 89
imp 52902 89
imp 605 52903
imp 52904 89
imp 52905 737
imp 598 52906
all 52907
all 52908
imp 52909 89
all 52910
imp 52911 89
imp 34675 52912
imp 374 52913
imp 332 52914
all 52915
all 52916
spec 750 142 5791
spec 52917 127 52918
spec 52898 17 52919
spec 52887 1 52920
mp 332 52921 5791
mp 52826 52922 5791
= 1625 3327
imp 52924 89
all 52925
imp 52926 89
= 1417 3325
imp 52928 89
all 52929
imp 52930 89
imp 52844 27656
imp 52931 52932
imp 123 45505
imp 45469 52934
all 52935
spec 140 142 5791
spec 52936 28144 52937
spec 52933 1 52938
= 28144 28144
spec 52925 5 5791
refl 28144
law 52942
mp 52940 52941 52943
intro 52944
mp 52927 52939 52945
mp 52831 52946 5791
mp 27593 52923 52947
imp 51551 281
imp 1212 52949
all 52950
all 52951
imp 52952 89
imp 3823 52953
imp 52954 89
imp 52955 89
all 52956
imp 52957 89
imp 52958 89
all 52959
imp 52960 89
= 649 51112
imp 52962 89
all 52963
imp 52964 89
* 1 51112
+ 52966 142
= 5 52967
imp 52968 89
all 52969
imp 52970 89
imp 52971 89
imp 52965 52972
imp 52973 89
= 142 51214
imp 52975 89
all 52976
imp 52977 89
imp 52978 89
imp 51212 52979
imp 52980 89
= 127 51214
imp 52982 89
all 52983
imp 52984 89
imp 52985 89
imp 51212 52986
imp 52987 89
imp 52981 52988
imp 1033 52989
all 52990
all 52991
imp 52992 89
imp 52974 52993
imp 52994 89
imp 52995 89
all 52996
imp 45422 503
imp 332 52998
all 52999
imp 43186 584
imp 332 53001
all 53002
* 876 142
s 53004
= 184 53005
imp 53006 89
all 53007
imp 53008 89
* 1 53005
+ 53010 17
= 5 53011
imp 53012 89
all 53013
imp 53014 89
imp 53015 89
imp 53009 53016
imp 53017 89
= 282 608
imp 53019 89
all 53020
imp 53021 89
imp 53022 89
imp 605 53023
imp 53024 89
imp 53025 622
imp 1212 53026
all 53027
all 53028
imp 53029 89
imp 53018 53030
imp 53031 89
imp 53032 89
all 53033
imp 53034 89
imp 367 53035
imp 53003 53036
imp 580 53037
imp 367 455
imp 332 53039
all 53040
= 5 48263
imp 53042 89
all 53043
imp 53044 89
imp 53045 89
imp 48262 53046
imp 53047 89
= 599 779
imp 53049 89
all 53050
imp 53051 89
imp 53052 89
imp 776 53053
imp 53054 89
= 127 779
imp 53056 89
all 53057
imp 53058 89
imp 53059 89
imp 776 53060
imp 53061 89
imp 53055 53062
imp 598 53063
all 53064
all 53065
imp 53066 89
imp 53048 53067
imp 53068 89
imp 53069 89
all 53070
imp 53071 89
imp 451 53072
imp 53041 53073
imp 447 53074
all 53075
spec 638 1 5791
spec 637 5 53077
spec 53076 127 53078
spec 53038 17 53079
mp 328 53080 5791
mp 53000 53081 5791
= 52840 17
imp 53083 89
all 53084
imp 53085 89
= 128 3325
imp 53087 89
all 53088
imp 53089 89
= 143 3323
imp 53091 89
all 53092
imp 53093 89
+ 3323 1
= 53095 5
imp 53096 89
all 53097
imp 53098 89
imp 53099 722
imp 53094 53100
spec 36605 3327 36606
spec 53101 5 53102
= 33945 3327
spec 53088 282 5791
spec 33274 282 33275
mp 53104 53105 53106
intro 53107
mp 53090 53103 53108
mp 53086 53109 5791
mp 132 53082 53110
imp 51574 281
imp 1762 53112
all 53113
all 53114
imp 53115 89
imp 34167 53116
imp 53117 89
imp 53118 89
all 53119
imp 53120 89
imp 53121 89
all 53122
imp 53123 89
spec 53122 1 5791
imp 819 52988
imp 1033 53126
all 53127
all 53128
imp 53129 89
imp 52974 53130
imp 53131 89
spec 52956 17 5791
mp 52974 5791 5791
= 282 51483
imp 53135 89
all 53136
imp 53137 89
imp 53138 89
imp 51481 53139
imp 53140 89
= 142 51483
imp 53142 89
all 53143
imp 53144 89
imp 53145 89
imp 51481 53146
imp 53147 89
imp 53141 53148
imp 4319 53149
= 282 779
imp 53151 89
all 53152
imp 53153 89
imp 53154 89
imp 776 53155
imp 53156 89
imp 53055 53157
imp 1762 53158
all 53159
spec 53160 5 5791
spec 53150 1 53161
mp 1033 53162 5791
* 386 810
s 53164
= 7 53165
imp 53166 89
all 53167
imp 53168 89
* 1 53165
+ 53170 5
= 1423 53171
imp 53172 89
all 53173
imp 53174 89
imp 53175 89
imp 53169 53176
imp 53177 89
imp 53178 53141
imp 4319 53179
imp 51574 53055
imp 1762 53181
all 53182
spec 53183 5 5791
spec 53180 1 53184
mp 1033 53185 5791
mp 819 53186 5791
mp 52981 53163 53187
intro 53188
intro 53189
gen 53190
gen 53191
mp 53129 53134 53192
intro 53193
mp 53132 53133 53194
intro 53195
mp 52958 53125 53196
intro 53197
intro 53198
mp 52992 5791 5791
intro 53200
intro 53201
mp 52994 5791 53202
intro 53203
dne 53204
mp 52992 53199 53205
intro 53206
intro 53134
intro 53208
mp 52994 5791 53209
intro 53210
dne 53211
mp 52974 53207 53212
intro 53213
mp 52995 53214 5791
mp 53124 5791 53215
intro 53216
gen 53217
mp 52997 53111 53218
intro 53219
dne 53220
mp 52961 5791 53221
intro 53222
gen 53223
mp 52874 52948 53224
intro 53225
dne 53226
intro 53227
mp 52831 5791 5791
intro 53229
intro 53230
mp 52833 5791 53231
intro 53232
dne 53233
mp 52831 53228 53234
intro 53235
mp 52826 5791 5791
intro 53237
intro 53238
mp 52833 5791 53239
intro 53240
dne 53241
mp 52826 53236 53242
intro 53243
mp 52834 5791 5791
intro 53245
intro 53246
mp 52836 5791 53247
intro 53248
dne 53249
mp 52834 53244 53250
intro 53251
mp 332 5791 5791
intro 53253
intro 53254
mp 52836 5791 53255
intro 53256
dne 53257
mp 332 53252 53258
intro 53259
mp 52837 53260 5791
mp 52868 5791 53261
intro 53262
gen 53263
mp 52839 52855 53264
intro 53265
dne 53266
gen 53267
gen 53268
gen 53269
gen 53270
mp 803 52823 53271
intro 53272
imp 786 52988
imp 2634 53274
all 53275
all 53276
imp 53277 89
all 53278
imp 53279 89
imp 367 53280
all 53281
spec 53281 5 5791
mp 42355 53283 42380
intro 53284
= 184 648
imp 53286 89
all 53287
imp 53288 89
imp 53289 53274
all 53290
all 53291
imp 53292 89
all 53293
imp 53294 89
imp 510 53295
imp 53281 53296
all 53297
imp 266 738
all 53299
all 53300
imp 53301 89
all 53302
imp 53303 89
imp 52185 53304
ind 53281
= 0 274
imp 53307 89
all 53308
imp 53309 89
imp 53310 89
imp 272 53311
imp 53312 89
imp 51221 53313
imp 266 53314
all 53315
all 53316
spec 53302 0 5791
mp 53317 53318 52203
intro 53319
intro 53320
mp 53305 53306 53321
mp 367 5791 5791
= 184 650
imp 53324 89
all 53325
imp 53326 89
imp 819 622
imp 53327 53328
all 53329
all 53330
imp 53331 89
all 53332
imp 53333 89
imp 51490 89
all 53335
imp 786 89
all 53337
imp 53338 89
= 810 274
imp 53340 89
all 53341
imp 53342 89
imp 53343 89
imp 272 53344
imp 53345 89
imp 53346 89
all 53347
imp 53348 89
all 53349
spec 423 282 5791
spec 53350 142 53351
spec 53339 5 53352
imp 51551 53062
imp 880 53354
all 53355
all 53356
imp 53357 89
all 53358
imp 53359 89
* 648 282
s 53361
= 184 53362
imp 53363 89
all 53364
imp 53365 89
* 1 53362
+ 53367 17
= 5 53368
imp 53369 89
all 53370
imp 53371 89
imp 53372 89
imp 53366 53373
imp 53374 89
imp 53157 53062
imp 770 53376
all 53377
all 53378
imp 53379 89
imp 53375 53380
imp 53381 89
imp 53382 89
all 53383
imp 45422 2685
imp 332 53385
all 53386
= 184 4964
imp 53388 89
all 53389
imp 53390 89
+ 4969 17
= 5 53392
imp 53393 89
all 53394
imp 53395 89
imp 53396 89
imp 53391 53397
imp 53398 89
= 599 812
imp 53400 89
all 53401
imp 53402 89
imp 53403 89
imp 809 53404
imp 53405 89
= 127 812
imp 53407 89
all 53408
imp 53409 89
imp 53410 89
imp 809 53411
imp 53412 89
imp 53406 53413
imp 1033 53414
all 53415
all 53416
imp 53417 89
imp 53399 53418
imp 53419 89
imp 53420 89
all 53421
imp 53422 89
imp 45422 53423
imp 53387 53424
imp 31748 53425
imp 367 3066
imp 332 53427
all 53428
= 5 52658
imp 53430 89
all 53431
imp 53432 89
imp 53433 89
imp 52657 53434
imp 53435 89
= 606 51544
imp 53437 89
all 53438
imp 53439 89
imp 53440 89
imp 51542 53441
imp 53442 89
= 127 51544
imp 53444 89
all 53445
imp 53446 89
imp 53447 89
imp 51542 53448
imp 53449 89
imp 53443 53450
imp 598 53451
all 53452
all 53453
imp 53454 89
imp 53436 53455
imp 53456 89
imp 53457 89
all 53458
imp 53459 89
imp 43186 53460
imp 53429 53461
imp 28509 53462
all 53463
= 777 608
imp 53465 89
all 53466
imp 53467 89
imp 53468 89
imp 605 53469
imp 53470 89
imp 53471 622
imp 598 53472
all 53473
all 53474
imp 53475 89
imp 594 53476
imp 53477 89
imp 53478 89
all 53479
imp 53480 89
imp 367 53481
imp 587 53482
imp 580 53483
all 53484
all 53485
spec 638 5 5791
spec 53486 127 53487
spec 53464 17 53488
spec 53426 1 53489
mp 447 53490 5791
= 8 606
imp 53492 89
all 53493
imp 53494 89
imp 53495 2685
imp 332 53496
spec 53497 1 5791
mp 332 53498 5791
= 143 599
imp 53500 89
all 53501
imp 53502 89
imp 27593 123
imp 42460 53504
spec 140 1 5791
spec 139 127 53506
spec 53505 282 53507
mp 451 53508 5791
mp 53503 53509 5791
mp 43186 53499 53510
intro 53511
intro 53512
gen 53513
mp 458 53491 53514
= 2797 142
imp 53516 89
all 53517
imp 53518 89
imp 34675 123
imp 51691 53520
spec 139 599 53506
spec 53521 127 53522
* 648 606
s 53524
= 7 53525
imp 53526 89
all 53527
imp 53528 89
* 1 53525
+ 53530 5
= 777 53531
imp 53532 89
all 53533
imp 53534 89
imp 53535 89
imp 53529 53536
imp 53537 89
= 8 777
imp 53539 89
all 53540
imp 53541 89
imp 53538 53542
= 8 810
imp 53544 89
all 53545
imp 53546 89
imp 819 53547
all 53548
= 8 1423
imp 53550 89
all 53551
imp 53552 89
imp 52646 53553
all 53554
all 53555
spec 643 599 5791
spec 53556 282 53557
spec 53549 17 53558
spec 53543 1 53559
mp 51490 53560 5791
mp 53495 53523 53561
mp 53519 53562 5791
mp 451 53515 53563
imp 51574 53413
imp 35153 53565
all 53566
all 53567
imp 53568 89
all 53569
imp 53570 89
spec 53569 1 5791
imp 29760 89
= 599 52759
imp 53574 89
all 53575
imp 53576 89
imp 53577 89
imp 52758 53578
imp 53579 89
= 142 52759
imp 53581 89
all 53582
imp 53583 89
imp 53584 89
imp 52758 53585
imp 53586 89
imp 53580 53587
imp 4276 53588
= 282 51544
imp 53590 89
all 53591
imp 53592 89
imp 53593 89
imp 51542 53594
imp 53595 89
imp 53443 53596
imp 1212 53597
all 53598
spec 53599 5 5791
spec 53589 1 53600
mp 770 53601 5791
* 386 1423
s 53603
= 7 53604
imp 53605 89
all 53606
imp 53607 89
* 1 53604
+ 53609 5
= 1532 53610
imp 53611 89
all 53612
imp 53613 89
imp 53614 89
imp 53608 53615
imp 53616 89
imp 53617 53580
imp 4276 53618
imp 51598 53443
imp 1212 53620
all 53621
spec 53622 5 5791
spec 53619 1 53623
mp 770 53624 5791
mp 51551 53625 5791
mp 53157 53602 53626
intro 53627
spec 51693 282 51694
spec 50769 282 50770
mp 880 53630 5791
mp 42465 53629 53631
mp 53573 53632 5791
mp 770 53628 53633
mp 53062 5791 53634
intro 53635
* 6 777
s 53637
= 184 53638
imp 53639 89
all 53640
imp 53641 89
* 1 53638
+ 53643 17
= 142 53644
imp 53645 89
all 53646
imp 53647 89
imp 53648 89
imp 53642 53649
imp 53650 89
subst 1123 5 282 5791 17882
* 876 810
s 53653
= 7 53654
imp 53655 89
all 53656
imp 53657 89
* 1 53654
+ 53659 5
= 1423 53660
imp 53661 89
all 53662
imp 53663 89
imp 53664 89
imp 53658 53665
imp 53666 89
* 1409 777
s 53668
= 7 53669
imp 53670 89
all 53671
imp 53672 89
* 1 53669
+ 53674 5
= 142 53675
imp 53676 89
all 53677
imp 53678 89
imp 53679 89
imp 53673 53680
imp 53681 89
= 649 53654
imp 53683 89
all 53684
imp 53685 89
+ 53659 142
= 1423 53687
imp 53688 89
all 53689
imp 53690 89
imp 53691 89
imp 53686 53692
imp 53693 89
* 1409 1423
s 53695
= 1433 53696
imp 53697 89
all 53698
imp 53699 89
* 1 53696
+ 53701 282
= 1532 53702
imp 53703 89
all 53704
imp 53705 89
imp 53706 89
imp 53700 53707
imp 53708 89
= 7 53696
imp 53710 89
all 53711
imp 53712 89
+ 53701 5
= 1532 53714
imp 53715 89
all 53716
imp 53717 89
imp 53718 89
imp 53713 53719
imp 53720 89
imp 53721 20235
imp 53709 53722
= 184 17530
imp 53724 89
all 53725
imp 53726 89
+ 17535 17
= 1471 53728
imp 53729 89
all 53730
imp 53731 89
imp 53732 89
imp 53727 53733
imp 53734 89
= 7 17530
imp 53736 89
all 53737
imp 53738 89
+ 17535 5
= 1471 53740
imp 53741 89
all 53742
imp 53743 89
imp 53744 89
imp 53739 53745
imp 53746 89
imp 53747 119
imp 53735 53748
all 53749
* 386 1471
s 53751
= 184 53752
imp 53753 89
all 53754
imp 53755 89
* 1 53752
+ 53757 17
= 1434 53758
imp 53759 89
all 53760
imp 53761 89
imp 53762 89
imp 53756 53763
imp 53764 89
= 7 53752
imp 53766 89
all 53767
imp 53768 89
+ 53757 5
= 1434 53770
imp 53771 89
all 53772
imp 53773 89
imp 53774 89
imp 53769 53775
imp 53776 89
imp 53777 119
imp 53765 53778
all 53779
all 53780
= 1463 549
imp 53782 89
all 53783
imp 53784 89
imp 53785 89
imp 547 53786
imp 53787 89
= 1463 704
imp 53789 89
all 53790
imp 53791 89
imp 53792 89
imp 703 53793
imp 53794 89
imp 53795 119
imp 53788 53796
all 53797
all 53798
all 53799
spec 717 810 5791
spec 53800 777 53801
spec 53781 282 53802
spec 53750 127 53803
spec 53723 1 53804
mp 53694 53805 5791
mp 53667 53806 5791
subst 53682 127 1 53807 5791
intro 53808
* 6 1423
s 53810
= 184 53811
imp 53812 89
all 53813
imp 53814 89
* 1 53811
+ 53816 17
= 1532 53817
imp 53818 89
all 53819
imp 53820 89
imp 53821 89
imp 53815 53822
imp 53823 89
subst 3067 282 5 53652 49329
subst 53824 5 282 53825 5791
mp 53667 53809 53826
subst 53651 282 5 53652 53827
mp 53062 5791 53828
intro 53829
mp 53573 53636 53830
intro 53831
dne 53832
intro 53833
intro 53834
gen 53835
gen 53836
mp 53357 53572 53837
intro 53838
intro 53839
mp 53379 5791 5791
intro 53841
intro 53842
mp 53381 5791 53843
intro 53844
dne 53845
mp 53379 53840 53846
intro 53847
mp 53375 5791 5791
intro 53849
intro 53850
mp 53381 5791 53851
intro 53852
dne 53853
mp 53375 53848 53854
intro 53855
mp 53382 53856 5791
mp 53571 5791 53857
intro 53858
gen 53859
mp 53384 53564 53860
intro 53861
dne 53862
mp 53360 5791 53863
intro 53864
gen 53865
mp 53336 53353 53866
intro 53867
dne 53868
mp 53334 5791 53869
intro 53870
gen 53871
mp 53279 53323 53872
intro 53873
dne 53874
intro 53875
= 25 183
imp 53877 89
all 53878
imp 53879 89
imp 201 123
imp 53880 53881
spec 139 208 53506
spec 53882 17 53883
spec 117 1 5791
mp 117 53884 53885
mp 510 53886 5791
mp 367 53876 53887
intro 53888
intro 53889
gen 53890
mp 53298 53322 53891
mp 53282 53285 53892
intro 53893
intro 53894
intro 53895
gen 53896
gen 53897
gen 53898
gen 53899
mp 751 53273 53900
intro 53901
+ 557 5
= 53903 282
imp 53904 89
all 53905
imp 53906 89
imp 53907 89
imp 703 53908
imp 53909 89
+ 557 17
= 53911 282
imp 53912 89
all 53913
imp 53914 89
imp 53915 89
imp 547 53916
imp 53917 89
= 752 53362
imp 53919 89
all 53920
imp 53921 89
* 53362 1
+ 53923 127
= 53924 599
imp 53925 89
all 53926
imp 53927 89
imp 53928 89
imp 53922 53929
imp 53930 89
= 7 53362
imp 53932 89
all 53933
imp 53934 89
+ 53923 5
= 53936 599
imp 53937 89
all 53938
imp 53939 89
imp 53940 89
imp 53935 53941
imp 53942 89
imp 53943 2592
imp 53931 53944
* 4964 1
+ 53946 17
= 53947 606
imp 53948 89
all 53949
imp 53950 89
imp 53951 89
imp 53391 53952
imp 53953 89
+ 53946 5
= 53955 606
imp 53956 89
all 53957
imp 53958 89
imp 53959 89
imp 4968 53960
imp 53961 89
imp 53962 119
imp 53954 53963
all 53964
= 674 777
imp 53966 89
all 53967
imp 53968 89
imp 53969 89
imp 673 53970
imp 53971 89
= 392 777
imp 53973 89
all 53974
imp 53975 89
imp 53976 89
imp 390 53977
imp 53978 89
imp 53979 119
imp 53972 53980
all 53981
all 53982
spec 693 142 5791
spec 53983 267 53984
spec 53965 5 53985
spec 53945 1 53986
+ 53367 5
= 599 53988
imp 53989 89
all 53990
imp 53991 89
imp 53992 89
imp 53935 53993
imp 53994 89
imp 53995 53943
* 601 1
+ 53997 5
= 53998 606
imp 53999 89
all 54000
imp 54001 89
imp 54002 89
imp 605 54003
imp 54004 89
imp 615 54005
all 54006
= 777 274
imp 54008 89
all 54009
imp 54010 89
imp 54011 89
imp 272 54012
imp 54013 89
= 406 777
imp 54015 89
all 54016
imp 54017 89
imp 54018 89
imp 272 54019
imp 54020 89
imp 54014 54021
all 54022
all 54023
spec 698 142 5791
spec 54024 127 54025
spec 54007 17 54026
spec 53996 5 54027
mp 556 54028 5791
mp 53918 53987 54029
spec 53996 1 54027
mp 711 54031 5791
mp 53910 54030 54032
intro 54033
intro 54034
gen 54035
gen 54036
gen 54037
gen 54038
gen 54039
mp 718 53902 54040
intro 54041
mp 272 5791 5791
intro 54043
intro 54044
mp 280 5791 54045
intro 54046
dne 54047
mp 272 5791 54048
mp 278 5791 5791
intro 54050
intro 54051
mp 280 5791 54052
intro 54053
dne 54054
spec 53913 1 5791
* 515 5
+ 54057 17
= 54058 1
subst 3381 142 274 5791 16247
= 54058 42
= 557 548
spec 66 268 5791
spec 54062 1 54063
refl 406
law 54065
subst 54061 405 273 54064 54066
subst 54059 274 142 54060 54067
mp 407 54056 54068
intro 54069
mp 53915 5791 54070
intro 54071
gen 54072
mp 277 54055 54073
intro 54074
dne 54075
mp 410 54049 54076
intro 54077
intro 54078
gen 54079
gen 54080
gen 54081
gen 54082
mp 699 54042 54083
intro 54084
imp 660 89
all 54086
+ 655 17
= 656 54088
= 27260 3878
imp 54090 28346
spec 43304 17 43305
spec 54091 655 54092
+ 47957 142
= 54094 1
+ 49615 127
+ 47957 127
= 54096 54097
= 752 650
imp 54099 89
all 54100
imp 54101 89
= 649 876
imp 54103 89
all 54104
imp 54105 89
+ 1053 127
= 54107 599
+ 49615 142
= 54109 599
imp 54110 219
imp 54108 54111
imp 54106 54112
= 1433 1409
imp 54114 89
all 54115
imp 54116 89
+ 1216 142
= 54118 606
* 876 1
+ 54120 282
= 54121 606
imp 54122 219
imp 54119 54123
imp 54117 54124
all 54125
= 5058 1575
imp 54127 89
all 54128
imp 54129 89
+ 1766 282
= 54131 777
* 1409 1
+ 54133 17
= 54134 777
imp 54135 219
imp 54132 54136
imp 54130 54137
all 54138
all 54139
= 649 1540
imp 54141 89
all 54142
imp 54143 89
+ 1576 127
= 54145 810
* 1575 1
+ 54147 17
= 54148 810
imp 54149 219
imp 54146 54150
imp 54144 54151
all 54152
all 54153
all 54154
all 43235
spec 668 282 5791
spec 54156 142 54157
spec 54155 17 54158
spec 54140 127 54159
spec 54126 1 54160
spec 54113 5 54161
mp 54102 54162 5791
mp 660 54163 5791
mp 657 54164 5791
mp 123 26477 54165
= 1433 876
imp 54167 89
all 54168
imp 54169 89
= 54094 599
= 54096 599
imp 54172 367
imp 54171 54173
imp 54170 54174
= 5058 1409
imp 54176 89
all 54177
imp 54178 89
+ 1216 282
= 54180 606
+ 54120 142
= 54182 606
imp 54183 219
imp 54181 54184
imp 54179 54185
all 54186
= 1410 1575
imp 54188 89
all 54189
imp 54190 89
+ 1766 599
= 54192 777
imp 54193 54136
imp 54191 54194
all 54195
all 54196
spec 54155 127 54158
spec 54197 17 54198
spec 54187 5 54199
spec 54175 1 54200
mp 654 54201 5791
mp 657 54202 5791
mp 660 54203 5791
mp 219 54166 54204
subst 1123 5 1 54205 17882
subst 4088 1 5 54206 16663
refl 54088
law 54208
subst 54098 5 1 54207 54209
= 1 54107
refl 659
law 54212
subst 54211 659 282 5791 54213
subst 19890 659 54088 54210 54214
subst 54095 282 54088 54215 5791
mp 54089 54093 54216
mp 28321 5791 54217
intro 54218
gen 54219
mp 54087 5791 54220
intro 54221
dne 54222
mp 37 5791 54223
intro 54224
gen 54225
mp 677 5791 54226
intro 54227
dne 54228
intro 54229
mp 685 5791 5791
intro 54231
intro 54232
mp 687 5791 54233
intro 54234
dne 54235
mp 685 54230 54236
intro 54237
mp 390 5791 5791
intro 54239
intro 54240
mp 687 5791 54241
intro 54242
dne 54243
mp 390 54238 54244
intro 54245
mp 688 54246 5791
intro 54247
mp 678 5791 5791
intro 54249
intro 54250
mp 680 5791 54251
intro 54252
dne 54253
mp 678 54248 54254
intro 54255
intro 45296
intro 54257
mp 680 5791 54258
intro 54259
dne 54260
mp 673 54256 54261
intro 54262
mp 681 54263 5791
intro 54264
intro 54265
gen 54266
gen 54267
gen 54268
gen 54269
mp 694 54085 54270
intro 54271
s 54094
+ 54273 1
= 54274 54094
imp 54275 89
all 54276
imp 54277 89
spec 196 656 5791
+ 54107 1
= 54280 54094
imp 54281 89
all 54282
imp 54283 89
= 54274 54107
imp 54285 89
all 54286
imp 54287 89
+ 48300 282
s 54289
+ 54290 1
+ 51061 142
= 54291 54292
imp 54293 89
all 54294
imp 54295 89
+ 54292 1
= 54297 5
imp 54298 89
all 54299
imp 54300 89
= 54291 5
imp 54302 89
all 54303
imp 54304 89
imp 54301 54305
imp 54296 54306
* 1409 142
+ 54308 599
s 54309
+ 54310 1
= 54311 17
imp 54312 89
all 54313
imp 54314 89
= 54311 5
imp 54316 89
all 54317
imp 54318 89
imp 123 54319
imp 54315 54320
all 54321
s 656
spec 140 54323 5791
spec 54322 659 54324
spec 54307 656 54325
+ 47957 650
+ 54327 1
= 54328 54107
imp 54329 89
all 54330
imp 54331 89
= 54274 54327
imp 54333 89
all 54334
imp 54335 89
+ 48300 876
= 54291 54337
imp 54338 89
all 54339
imp 54340 89
+ 54337 1
= 54342 5
imp 54343 89
all 54344
imp 54345 89
imp 54346 54305
imp 54341 54347
+ 655 648
spec 54322 54349 54324
spec 54348 659 54350
+ 47957 648
+ 54352 1
= 54353 54327
imp 54354 89
all 54355
imp 54356 89
= 54274 54352
imp 54358 89
all 54359
imp 54360 89
+ 48300 650
= 54291 54362
imp 54363 89
all 54364
imp 54365 89
+ 54362 1
= 54367 5
imp 54368 89
all 54369
imp 54370 89
imp 54371 54305
imp 54366 54372
+ 655 386
spec 54322 54374 54324
spec 54373 54349 54375
= 54323 54374
= 54273 1
imp 54378 54305
spec 125 54323 5791
spec 54379 54374 54380
= 1 54352
addS 655 127
law 54383
refl 54374
law 54385
subst 54382 54374 54323 54384 54386
mp 54377 54381 54387
mp 54361 54376 54388
+ 47957 1
= 54390 47957
imp 54391 89
all 54392
imp 54393 89
+ 48300 1
= 54395 48300
imp 54396 89
all 54397
imp 54398 89
+ 48300 5
= 54367 54400
imp 54401 89
all 54402
imp 54403 89
imp 27646 54404
imp 54399 54405
+ 54308 1
= 54407 54308
imp 54408 89
all 54409
imp 54410 89
+ 54308 17
+ 54412 1
+ 54308 5
= 54413 54414
imp 54415 89
all 54416
imp 54417 89
imp 123 54418
imp 54411 54419
all 54420
+ 51860 1
= 54422 127
imp 54423 89
all 54424
imp 54425 89
+ 51860 17
+ 54427 1
= 54428 150
imp 54429 89
all 54430
imp 54431 89
imp 123 54432
imp 54426 54433
all 54434
all 54435
spec 159 655 5791
spec 54436 655 54437
spec 54421 386 54438
spec 54406 648 54439
spec 107 655 5791
mp 54394 54440 54441
mp 654 54442 5791
mp 54357 54389 54443
mp 54336 54351 54444
+ 1053 1
= 54446 54107
imp 54447 89
all 54448
imp 54449 89
= 54328 1053
imp 54451 89
all 54452
imp 54453 89
= 54342 51061
imp 54455 89
all 54456
imp 54457 89
= 51062 5
imp 54459 89
all 54460
imp 54461 89
imp 54462 54346
imp 54458 54463
+ 54308 1409
+ 54465 1
= 54466 17
imp 54467 89
all 54468
imp 54469 89
= 54466 5
imp 54471 89
all 54472
imp 54473 89
imp 123 54474
imp 54470 54475
all 54476
spec 140 54349 5791
spec 54477 658 54478
spec 54464 659 54479
* 650 183
+ 54481 1
= 54482 1053
imp 54483 89
all 54484
imp 54485 89
= 54328 54481
imp 54487 89
all 54488
imp 54489 89
* 876 386
= 54342 54491
imp 54492 89
all 54493
imp 54494 89
+ 54491 1
= 54496 5
imp 54497 89
all 54498
imp 54499 89
imp 54500 54346
imp 54495 54501
* 648 6
spec 54477 54503 54478
spec 54502 658 54504
= 54349 54503
= 54327 1
imp 54507 54346
spec 125 54349 5791
spec 54508 54503 54509
= 1 54481
mulS 648 5
law 54512
refl 54503
law 54514
subst 54511 54503 54349 54513 54515
mp 54506 54510 54516
mp 54490 54505 54517
= 54496 1216
imp 54519 89
all 54520
imp 54521 89
imp 36522 54522
imp 35720 54523
= 1410 1409
imp 54525 89
all 54526
imp 54527 89
= 51070 1766
imp 54529 89
all 54530
imp 54531 89
imp 123 54532
imp 54528 54533
all 54534
* 1575 17
+ 54536 1
= 54537 163
imp 54538 89
all 54539
imp 54540 89
imp 123 54541
imp 27618 54542
all 54543
all 54544
spec 172 648 5791
spec 54545 648 54546
spec 54535 6 54547
spec 54524 1 54548
mp 35716 54549 35741
mp 201 54550 5791
mp 54486 54518 54551
mp 54454 54480 54552
= 659 659
spec 54448 17 5791
mp 54554 54555 54213
intro 54556
mp 54450 54553 54557
mp 54332 54445 54558
mp 54288 54326 54559
= 659 656
= 54107 1
imp 54562 54301
spec 125 659 5791
spec 54563 656 54564
= 1 54094
refl 656
law 54567
subst 54566 656 282 5791 54568
subst 54562 282 656 54569 5791
mp 54561 54565 54570
mp 54284 54560 54571
mp 54278 54279 54572
intro 54573
imp 219 89
spec 646 1 5791
spec 645 5 54576
mp 54575 54577 5791
mp 201 54574 54578
intro 54579
dne 54580
intro 54581
intro 54582
intro 54583
gen 54584
gen 54585
gen 54586
gen 54587
gen 54588
gen 54589
mp 669 54272 54590
intro 54591
imp 4088 89
spec 225 1 5791
spec 224 5 54594
mp 219 54595 45005
imp 2592 136
spec 125 5 5791
spec 54597 1 54598
subst 4088 1 5 5791 16663
mp 119 54599 54600
mp 123 5791 54601
intro 54602
mp 54593 54596 54603
intro 54604
gen 54605
gen 54606
mp 647 54592 54607
intro 54608
+ 5 273
= 54610 142
spec 42458 273 5791
* 5 515
+ 17 54613
= 54614 1
spec 31173 273 31174
subst 54615 274 142 54060 54616
mp 54611 54612 54617
intro 54618
mp 42460 5791 54619
intro 54620
gen 54621
mp 277 54055 54622
intro 54623
dne 54624
intro 54625
gen 54626
gen 54627
gen 54628
gen 54629
mp 644 54609 54630
intro 54631
s 43259
* 54633 1
* 53362 17
s 54635
= 54634 54636
imp 54637 89
all 54638
imp 54639 89
imp 2545 54640
all 54641
imp 54642 89
all 54643
imp 219 455
imp 332 54645
all 54646
* 6 599
s 54648
* 54649 1
* 51477 17
s 54651
= 54650 54652
imp 54653 89
all 54654
imp 54655 89
imp 510 54656
all 54657
imp 54658 89
all 54659
imp 54660 89
imp 54647 54661
imp 447 54662
spec 529 17 5791
spec 54663 5 54664
mp 580 54665 5791
mp 587 54666 5791
+ 53367 127
= 5 54668
imp 54669 89
all 54670
imp 54671 89
imp 54672 89
imp 53922 54673
imp 54674 89
imp 786 53062
imp 770 54676
all 54677
all 54678
imp 54679 89
imp 54675 54680
imp 54681 89
imp 54682 89
all 54683
imp 54684 89
s 54057
* 514 282
+ 54687 17
* 54686 54688
+ 282 54689
= 54690 549
imp 54691 89
all 54692
imp 54693 89
imp 54694 89
imp 547 54695
imp 54696 89
* 4964 127
s 54698
* 4963 606
+ 54700 142
* 54699 54701
+ 606 54702
= 54703 608
imp 54704 89
all 54705
imp 54706 89
imp 54707 89
imp 605 54708
imp 54709 89
imp 615 54710
imp 598 54711
all 54712
all 54713
imp 54714 89
imp 54697 54715
imp 54716 89
s 405
* 267 142
+ 54719 5
* 54718 54720
+ 142 54721
spec 54683 54722 5791
= 25 514
imp 54724 89
all 54725
imp 54726 89
imp 136 50768
spec 190 5 5791
spec 54728 267 54729
= 143 514
imp 54731 89
all 54732
imp 54733 89
imp 27593 136
imp 43178 54735
imp 123 722
imp 2101 54737
all 54738
spec 140 5 5791
spec 54739 127 54740
spec 54736 267 54741
mp 42374 54742 5791
+ 51380 1
= 54744 514
imp 54745 89
all 54746
imp 54747 89
= 143 51380
imp 54749 89
all 54750
imp 54751 89
= 1625 4811
imp 54753 89
all 54754
imp 54755 89
+ 4811 1
= 54757 5
imp 54758 89
all 54759
imp 54760 89
imp 54761 27593
imp 54756 54762
spec 27659 4829 27660
spec 54763 267 54764
= 127 4829
spec 44877 4829 44878
= 1 51380
spec 56 127 5791
refl 4829
law 54770
subst 54768 4829 127 54769 54771
mp 54766 54767 54772
mp 54752 54765 54773
= 143 142
imp 54775 89
all 54776
imp 54777 89
= 54757 655
imp 54779 89
all 54780
imp 54781 89
imp 27593 54782
imp 39751 54783
+ 36898 1
= 54785 1053
imp 54786 89
all 54787
imp 54788 89
imp 123 54789
imp 35802 54790
all 54791
= 54785 163
imp 54793 89
all 54794
imp 54795 89
imp 123 54796
imp 580 54797
all 54798
all 54799
spec 172 51 5791
spec 54800 183 54801
spec 54792 127 54802
spec 54784 127 54803
mp 39747 54804 39760
spec 107 127 5791
mp 54778 54805 54806
mp 54748 54774 54807
mp 54734 54743 54808
mp 54727 54730 54809
mp 547 5791 54810
* 1 54720
+ 54812 142
* 54813 268
+ 54814 5
= 54722 54815
spec 54692 54813 5791
s 557
* 54818 54688
+ 282 54819
* 1 54688
+ 54821 282
* 54822 515
+ 54823 17
= 54820 54824
s 53923
* 53361 599
+ 54827 5
* 54826 54828
+ 599 54829
* 1 54828
+ 54831 599
* 54832 53362
+ 54833 5
= 54830 54834
all 54835
s 53946
* 4963 17
+ 54838 5
* 54837 54839
+ 17 54840
* 1 54839
+ 54842 17
* 54843 4964
+ 54844 5
= 54841 54845
all 54846
all 54847
spec 542 267 5791
spec 54848 142 54849
spec 54836 5 54850
spec 54825 1 54851
mp 54816 54817 54852
intro 54853
mp 54694 54811 54854
intro 54855
mp 54697 5791 54856
= 53997 54702
imp 54858 89
all 54859
imp 54860 89
* 52621 1
= 54862 5
imp 54863 89
all 54864
imp 54865 89
= 16702 52658
imp 54867 89
all 54868
imp 54869 89
imp 54870 89
imp 52657 54871
imp 54872 89
imp 54866 54873
imp 52665 54874
+ 54827 127
* 54636 54876
= 184 52667
imp 54878 89
all 54879
imp 54880 89
+ 52672 17
= 810 54882
imp 54883 89
all 54884
imp 54885 89
imp 54886 89
imp 54881 54887
imp 54888 89
* 52667 1
= 54890 5
imp 54891 89
all 54892
imp 54893 89
= 27555 54882
imp 54895 89
all 54896
imp 54897 89
imp 54898 89
imp 54881 54899
imp 54900 89
imp 54894 54901
imp 54889 54902
all 54903
= 184 53165
imp 54905 89
all 54906
imp 54907 89
+ 53170 17
= 1423 54909
imp 54910 89
all 54911
imp 54912 89
imp 54913 89
imp 54908 54914
imp 54915 89
* 53165 1
= 54917 5
imp 54918 89
all 54919
imp 54920 89
= 27607 54909
imp 54922 89
all 54923
imp 54924 89
imp 54925 89
imp 54908 54926
imp 54927 89
imp 54921 54928
imp 54916 54929
all 54930
all 54931
= 1532 549
imp 54933 89
all 54934
imp 54935 89
imp 54936 89
imp 547 54937
imp 54938 89
+ 1532 5
= 54940 549
imp 54941 89
all 54942
imp 54943 89
imp 54944 89
imp 547 54945
imp 54946 89
imp 561 54947
imp 54939 54948
all 54949
all 54950
all 54951
spec 575 599 5791
spec 54952 282 54953
spec 54932 5 54954
spec 54904 1 54955
spec 54875 54877 54956
mp 615 54957 5791
= 53997 54699
imp 54959 89
all 54960
imp 54961 89
* 876 606
s 54963
* 54964 142
s 54965
= 54862 54966
imp 54967 89
all 54968
imp 54969 89
* 54966 5
= 54862 54971
imp 54972 89
all 54973
imp 54974 89
imp 54970 54975
= 54890 17
imp 54977 89
all 54978
imp 54979 89
= 54890 69
imp 54981 89
all 54982
imp 54983 89
imp 54980 54984
all 54985
spec 352 54633 5791
spec 54986 54636 54987
spec 54976 54876 54988
* 6 606
s 54990
* 54991 1
= 54992 54966
imp 54993 89
all 54994
imp 54995 89
imp 28340 54996
spec 54997 5 5791
mp 598 54998 5791
mp 54962 54989 54999
mp 54861 54958 55000
intro 55001
intro 55002
gen 55003
gen 55004
mp 54714 54857 55005
intro 55006
mp 54717 54723 55007
intro 55008
mp 54685 5791 55009
intro 55010
gen 55011
mp 54644 54667 55012
intro 55013
dne 55014
intro 55015
intro 55016
intro 55017
gen 55018
gen 55019
gen 55020
gen 55021
mp 639 54632 55022
intro 55023
mp 547 5791 5791
intro 55025
intro 55026
mp 555 5791 55027
intro 55028
dne 55029
mp 547 5791 55030
mp 553 5791 5791
intro 55032
intro 55033
mp 555 5791 55034
intro 55035
dne 55036
= 33400 54668
imp 55038 89
all 55039
imp 55040 89
= 53923 17
imp 55042 89
all 55043
+ 4969 142
= 26708 55045
imp 55046 89
all 55047
imp 55048 89
* 8 53362
+ 55050 127
= 33400 55051
spec 55047 8 5791
* 18 4964
+ 55054 142
= 3878 55055
* 5 53362
+ 55057 127
subst 2788 599 55058 5791 49290
* 17 4964
+ 55060 142
+ 55061 1
= 55062 55055
* 4964 5
= 1 55064
refl 53923
law 55066
subst 55065 53923 17 5791 55067
subst 1243 17 53923 55068 16235
+ 55061 55064
= 55070 1
* 1 42079
* 5 42079
+ 283 127
+ 55073 55074
+ 5 55075
+ 35207 55076
+ 55072 55077
+ 1 55078
= 1 55055
= 55055 1
+ 55073 283
+ 5 55082
+ 35207 55083
+ 55072 55084
+ 1 55085
+ 55086 127
* 5 27161
* 17 27161
+ 55089 33110
+ 17 55090
+ 1851 55091
+ 55088 55092
+ 5 55093
+ 55094 142
= 55095 1
+ 55085 127
+ 1 55097
+ 55093 142
+ 5 55099
= 55100 8
= 55099 1
+ 55084 127
+ 55072 55103
+ 55092 142
+ 55088 55105
+ 55088 1
= 55106 55107
= 55105 1
+ 55083 127
+ 35207 55110
+ 55091 142
+ 1851 55112
+ 1851 1
= 55113 55114
= 55112 1
+ 55082 127
+ 5 55117
+ 55090 142
+ 17 55119
= 55120 25
+ 55090 1
+ 33110 1
+ 55089 55123
= 55122 55124
* 127 27170
+ 55126 5
+ 55127 1
+ 55126 8
= 55128 55129
all 55130
spec 23 55073 5791
spec 55131 283 55132
spec 55125 127 55133
refl 55118
law 55135
subst 55121 55117 55075 55134 55136
+ 55091 1
+ 17 55122
= 55138 55139
spec 31202 55082 31203
spec 55140 127 55141
subst 55116 55118 55076 55137 55142
refl 55111
law 55144
subst 55115 55110 55076 55143 55145
+ 55092 1
+ 1851 55138
= 55147 55148
+ 44079 5
+ 55150 1
+ 44079 8
= 55151 55152
all 55153
spec 23 35207 5791
spec 55154 55083 55155
spec 55149 127 55156
subst 55109 55111 55077 55146 55157
refl 55104
law 55159
subst 55108 55103 55077 55158 55160
+ 55093 1
+ 55088 55147
= 55162 55163
* 17 27170
+ 55165 5
+ 55166 1
+ 55165 8
= 55167 55168
all 55169
spec 23 55072 5791
spec 55170 55084 55171
spec 55164 127 55172
subst 55102 55104 55078 55161 55173
refl 55098
law 55175
subst 55101 55097 55078 55174 55176
+ 55094 1
+ 5 55162
= 55178 55179
spec 22 55085 31139
spec 55180 127 55181
subst 55096 55098 55079 55177 55182
= 55055 27260
= 55054 1
+ 42079 282
+ 51 55186
* 13 55187
+ 27161 599
+ 51 55189
* 31108 55190
= 55191 1
+ 55072 35207
+ 1 55193
+ 55194 55083
+ 55088 1851
+ 5 55196
+ 55197 55091
= 55198 1
+ 55193 55083
+ 1 55200
+ 55196 55091
+ 5 55202
= 55203 8
+ 55196 1
+ 55088 55114
= 55205 55206
spec 55170 35207 55171
spec 55207 55083 55208
refl 55201
law 55210
subst 55204 55200 55085 55209 55211
+ 55197 1
+ 5 55205
= 55213 55214
spec 22 55193 31139
spec 55215 55083 55216
subst 55199 55201 55086 55212 55217
* 1 55187
* 5 55187
+ 55219 55220
* 5 55190
* 17 55190
+ 55222 55223
= 55224 1
+ 55194 55220
+ 55197 55223
= 55227 55213
= 55223 1
* 5 51
* 5 55186
+ 55230 55231
* 17 55189
+ 33174 55233
= 55234 1
+ 5 55231
+ 17 55233
= 55237 25
+ 27161 1
* 17 55239
+ 55089 70
= 55240 55241
* 127 8
+ 163 341
= 55243 55244
all 55245
spec 74 5 5791
spec 55246 42079 55247
spec 55242 282 55248
refl 55236
law 55250
subst 55238 55231 55082 55249 55251
+ 1 55233
= 55234 55253
refl 55232
law 55255
subst 55254 55230 5 47209 55256
subst 55235 55236 55083 55252 55257
* 17 319
+ 33174 70
= 55259 55260
spec 55246 51 55247
spec 55261 55186 55262
subst 55229 55232 55083 55258 55263
refl 55226
law 55265
subst 55228 55220 55083 55264 55266
+ 1 55223
= 55224 55268
= 55222 1
* 1 55186
+ 52 55271
* 5 55189
+ 55230 55273
= 55274 1
+ 1 55271
+ 5 55273
= 55277 8
* 5 55239
+ 55088 59
= 55279 55280
spec 74 1 5791
spec 73 42079 55282
spec 55281 282 55283
refl 55276
law 55285
subst 55278 55271 55193 55284 55286
+ 1 55273
= 55274 55288
spec 53 1 5791
refl 55272
law 55291
subst 55289 52 1 55290 55292
subst 55275 55276 55194 55287 55293
* 5 319
+ 55230 59
= 55295 55296
spec 73 51 55282
spec 55297 55186 55298
subst 55270 55272 55194 55294 55299
refl 55221
law 55301
subst 55269 55219 55194 55300 55302
subst 55225 55226 55195 55267 55303
* 31108 1
+ 59 70
= 55305 55306
spec 80 1 5791
spec 79 5 55308
spec 55307 55187 55309
subst 55192 55221 55195 55304 55310
subst 55192 55195 55086 55218 55311
* 13 53362
* 31108 4964
= 55314 55305
= 4964 1
+ 55186 51
+ 55189 51
= 55318 1
+ 42079 31106
+ 27161 319
+ 51 55239
= 55321 55322
+ 27170 8
+ 5 27198
= 55324 55325
all 55326
spec 34 42079 5791
spec 55327 51 55328
spec 55323 282 55329
+ 42079 31148
+ 27161 28030
= 55332 55239
refl 55331
law 55334
subst 55333 31148 31106 31149 55335
+ 55189 1
+ 27161 1417
= 55337 55338
+ 27170 5
+ 55340 1
= 55341 55324
all 55342
spec 23 42079 5791
spec 55343 282 55344
spec 55339 51 55345
subst 55319 55331 55320 55336 55346
subst 55319 55320 55187 55330 55347
s 55186
= 1 55318
+ 55186 0
s 55351
+ 55189 0
s 55353
= 55354 208
add0 55186
law 55356
refl 55352
law 55358
subst 55355 55351 55186 55357 55359
addS 55186 0
law 55361
subst 55319 55352 55349 55360 55362
refl 55317
law 55364
subst 55350 55317 55349 55363 55365
= 4964 208
= 4963 1
* 32552 282
* 31106 599
= 55370 1
+ 282 42079
spec 27382 42079 27383
+ 4811 42079
+ 33202 27161
+ 1 27161
= 55375 55376
spec 56 282 5791
refl 55374
law 55379
subst 55377 4811 282 55378 55380
* 31106 1
+ 55 2063
= 55382 55383
spec 33241 142 33242
spec 55384 282 55385
subst 55371 55374 55372 55381 55386
subst 55371 55372 55186 55373 55387
= 4963 34204
refl 53361
law 55390
subst 55389 648 32552 36433 55391
subst 55368 55369 55186 55388 55392
refl 53362
law 55394
subst 55367 53361 55186 55393 55395
subst 55316 55349 55317 55366 55396
subst 55316 55317 55187 55348 55397
refl 55313
law 55399
subst 55315 53362 55187 55398 55400
= 55054 4969
refl 55050
law 55403
subst 55402 8 13 31175 55404
subst 55185 55313 55188 55401 55405
subst 55185 55188 55086 55312 55406
refl 55051
law 55408
subst 55184 55050 55086 55407 55409
subst 55081 55087 55079 55183 55410
subst 55080 55051 55079 55411 55409
+ 55076 55194
+ 33110 142
+ 55089 55414
+ 17 55415
+ 55416 55197
= 55417 1
+ 35207 55075
+ 55072 55419
+ 1 55420
+ 5 55421
+ 1851 55415
+ 55088 55423
+ 5 55424
+ 17 55425
= 55426 1
+ 5 55420
+ 1 55428
+ 17 55424
+ 5 55430
= 55431 8
= 55430 1
+ 5 55419
+ 55072 55434
+ 17 55423
+ 55088 55436
= 55437 55107
+ 17 55114
+ 1851 25
= 55439 55440
spec 31130 35207 31131
spec 55441 55075 55442
refl 55435
law 55444
subst 55438 55434 55077 55443 55445
+ 17 55107
+ 55088 25
= 55447 55448
spec 31130 55072 31131
spec 55449 55419 55450
subst 55433 55435 55078 55446 55451
refl 55429
law 55453
subst 55432 55428 55078 55452 55454
spec 32 55420 31222
subst 55427 55429 55079 55455 55456
+ 55075 55194
+ 5 55458
+ 55415 55197
+ 17 55460
= 55461 25
= 55460 1
+ 35207 55074
+ 55072 55464
+ 1 55465
+ 55073 55466
+ 1851 55414
+ 55088 55468
+ 5 55469
+ 55089 55470
= 55471 1
+ 55073 55465
+ 1 55473
+ 55089 55469
+ 5 55475
= 55476 8
= 55475 1
+ 55073 55464
+ 55072 55479
+ 55089 55468
+ 55088 55481
= 55482 55107
+ 55089 55114
+ 55089 1
+ 1851 55485
= 55484 55486
+ 55126 1
+ 5 55488
= 55129 55489
all 55490
spec 34 55073 5791
spec 55491 35207 55492
spec 55487 55074 55493
refl 55480
law 55495
subst 55483 55479 55419 55494 55496
+ 55089 55107
+ 55088 55485
= 55498 55499
spec 55491 55072 55492
spec 55500 55464 55501
subst 55478 55480 55420 55497 55502
refl 55474
law 55504
subst 55477 55473 55420 55503 55505
+ 55089 8
+ 5 55485
= 55507 55508
spec 55491 1 55492
spec 55509 55465 55510
subst 55472 55474 55421 55506 55511
+ 55074 55194
+ 55073 55513
+ 55414 55197
+ 55089 55515
= 55516 55485
= 55515 1
+ 35207 127
+ 55072 55519
+ 1 55520
+ 283 55521
+ 1851 142
+ 55088 55523
+ 5 55524
+ 33110 55525
= 55526 1
+ 283 55520
+ 1 55528
+ 33110 55524
+ 5 55530
= 55531 8
= 55530 1
+ 283 55519
+ 55072 55534
+ 33110 55523
+ 55088 55536
= 55537 55107
+ 33110 55114
+ 1851 55123
= 55539 55540
+ 5091 8
+ 5 33327
= 55542 55543
all 55544
spec 34 283 5791
spec 55545 35207 55546
spec 55541 127 55547
refl 55535
law 55549
subst 55538 55534 55464 55548 55550
+ 33110 55107
+ 55088 55123
= 55552 55553
spec 55545 55072 55546
spec 55554 55519 55555
subst 55533 55535 55465 55551 55556
refl 55529
law 55558
subst 55532 55528 55465 55557 55559
+ 33110 8
+ 5 55123
= 55561 55562
spec 55545 1 55546
spec 55563 55520 55564
subst 55527 55529 55466 55560 55565
+ 127 55194
+ 283 55567
+ 142 55197
+ 33110 55569
= 55570 55123
= 55569 1
+ 127 55193
+ 1 55573
+ 142 55196
+ 5 55575
= 55576 8
= 55575 1
+ 127 35207
+ 55072 55579
+ 142 1851
+ 55088 55581
= 55582 55107
spec 27341 35207 27342
refl 55580
law 55585
subst 55583 55579 55519 55584 55586
+ 142 55107
+ 55088 143
= 55588 55589
spec 27183 55072 27184
spec 55590 35207 55591
subst 55578 55580 55520 55587 55592
refl 55574
law 55594
subst 55577 55573 55520 55593 55595
spec 33314 55193 38219
subst 55572 55574 55521 55596 55597
refl 55568
law 55599
subst 55571 55567 55521 55598 55600
+ 55414 1
+ 33110 143
= 55602 55603
+ 5091 5
+ 55605 1
= 55606 55542
all 55607
spec 23 283 5791
spec 55608 127 55609
spec 55604 55194 55610
subst 55518 55568 55522 55601 55611
subst 55518 55522 55466 55566 55612
refl 55514
law 55614
subst 55517 55513 55466 55613 55615
+ 55415 1
+ 55089 55602
= 55617 55618
spec 55131 55074 55132
spec 55619 55194 55620
subst 55463 55514 55467 55616 55621
subst 55463 55467 55421 55512 55622
refl 55459
law 55624
subst 55462 55458 55421 55623 55625
+ 55416 1
+ 17 55617
= 55627 55628
spec 31202 55075 31203
spec 55629 55194 55630
subst 55418 55459 55422 55626 55631
subst 55418 55422 55079 55457 55632
+ 55076 53923
+ 55416 55064
= 55635 55627
= 55064 1
* 55187 1
* 55190 5
= 55639 1
* 55186 1
+ 55 55641
* 55189 5
+ 248 55643
= 55644 1
+ 1 55641
+ 5 55643
= 55647 8
= 55643 1
+ 46752 2063
* 27161 5
+ 55651 4258
= 55652 1
+ 55072 2063
+ 55088 4258
= 55655 55107
= 2263 34204
spec 66 282 5791
spec 55657 1 55658
refl 55654
law 55660
subst 55656 2063 35207 55659 55661
= 55652 45025
= 55651 1
* 142 35207
* 282 1851
= 55666 1
* 3743 282
* 283 1
* 5 2063
= 55669 55670
spec 85 142 34933
spec 55671 282 55672
* 1092 282
* 2451 599
= 55675 34204
spec 46722 1 46723
refl 55674
law 55678
subst 55676 1092 3743 55677 55679
= 1 55675
spec 48544 1 48545
spec 41382 282 55682
subst 55681 55674 55665 55683 55679
subst 55667 55674 55668 55680 55684
subst 55667 55668 55072 55673 55685
* 282 4258
= 55687 2063
refl 46753
law 55689
subst 55688 2063 35207 55659 55690
* 27161 1
* 282 2263
= 55692 55693
spec 48544 282 48545
spec 55694 1 55695
subst 55664 46753 55665 55691 55696
subst 55664 55665 55072 55686 55697
refl 55650
law 55699
subst 55663 46752 55072 55698 55700
subst 55653 55654 55193 55662 55701
* 55189 1
+ 55692 2263
= 55703 55704
* 55340 1
* 27170 1
+ 55707 59
= 55706 55708
all 55709
spec 80 42079 5791
spec 55710 282 55711
spec 55705 1 55712
subst 55649 55650 55193 55702 55713
refl 55646
law 55715
subst 55648 55641 55193 55714 55716
+ 1 55643
= 55644 55718
refl 55642
law 55720
subst 55719 55 1 33842 55721
subst 55645 55646 55194 55717 55722
* 55190 1
+ 55 55703
= 55724 55725
spec 33241 55186 33242
spec 55726 1 55727
subst 55640 55642 55194 55723 55728
= 55064 64
subst 55730 53362 55187 55398 55067
subst 55637 55638 55194 55729 55731
refl 55634
law 55733
subst 55636 53923 55194 55732 55734
+ 1 55064
= 55070 55736
= 55061 1
= 55061 27260
= 55060 1
= 55060 70
refl 55057
law 55742
subst 55741 53362 55187 55398 55743
subst 55740 55220 55083 55264 55744
refl 55058
law 55746
subst 55739 55057 55083 55745 55747
subst 55738 55110 55076 55143 55748
+ 55058 53923
refl 55750
law 55751
subst 55737 55058 55076 55749 55752
subst 55071 55634 55413 55735 55753
subst 55071 55413 55079 55633 55754
subst 55071 55079 55051 55412 55755
subst 55063 53923 17 55069 55756
subst 55056 55058 599 55059 55757
mp 55052 55053 55758
intro 55759
mp 55049 5791 55760
intro 55761
gen 55762
mp 55044 5791 55763
intro 55764
dne 55765
mp 55041 5791 55766
intro 55767
gen 55768
mp 552 55037 55769
intro 55770
dne 55771
mp 566 55031 55772
intro 55773
intro 55774
intro 55775
gen 55776
gen 55777
gen 55778
gen 55779
gen 55780
mp 576 55024 55781
intro 55782
* 753 2578
+ 127 55784
= 55785 1
* 127 127
* 17 55787
* 1 55788
+ 17 2705
+ 5 55790
+ 55789 55791
+ 41333 55792
+ 34927 55793
+ 64 55794
* 5 2578
+ 55796 127
* 55797 648
+ 55798 17
= 1 55799
= 55799 1
+ 55789 55790
+ 41333 55802
+ 34927 55803
+ 64 55804
+ 55805 5
* 5 2700
* 142 142
* 127 55808
* 5 55809
+ 127 33843
+ 55810 55811
+ 41335 55812
+ 55807 55813
+ 34916 55814
+ 55815 17
= 55816 1
+ 55804 5
+ 64 55818
+ 55814 17
+ 34916 55820
+ 34916 1
= 55821 55822
= 55820 1
+ 55803 5
+ 34927 55825
+ 55813 17
+ 55807 55827
+ 55807 1
= 55828 55829
= 55827 1
+ 55802 5
+ 41333 55832
+ 55812 17
+ 41335 55834
+ 41335 1
= 55835 55836
= 55834 1
+ 55790 5
+ 55789 55839
+ 55811 17
+ 55810 55841
+ 55810 1
= 55842 55843
= 55841 1
+ 5 2705
+ 17 55846
+ 127 25
+ 17 128
= 55848 55849
spec 33315 5 33316
spec 55850 2705 55851
+ 2705 5
+ 17 55853
+ 33843 17
+ 127 55855
= 55856 128
+ 33843 1
+ 1 33843
= 55858 55859
spec 15 2705 5791
spec 55860 5 55861
refl 55854
law 55863
subst 55857 55853 55846 55862 55864
+ 55811 1
+ 127 55858
= 55866 55867
spec 33364 2705 33365
spec 55868 5 55869
subst 55845 55854 55847 55865 55870
subst 55845 55847 55791 55852 55871
refl 55840
law 55873
subst 55844 55839 55791 55872 55874
+ 55812 1
+ 55810 55866
= 55876 55877
* 282 282
* 142 55879
* 17 55880
+ 55881 5
+ 55882 1
+ 55881 8
= 55883 55884
all 55885
spec 23 55789 5791
spec 55886 55790 55887
spec 55878 5 55888
subst 55838 55840 55792 55875 55889
refl 55833
law 55891
subst 55837 55832 55792 55890 55892
+ 55813 1
+ 41335 55876
= 55894 55895
* 17 42079
+ 55897 5
+ 55898 1
+ 55897 8
= 55899 55900
all 55901
spec 23 41333 5791
spec 55902 55802 55903
spec 55896 5 55904
subst 55831 55833 55793 55893 55905
refl 55826
law 55907
subst 55830 55825 55793 55906 55908
+ 55814 1
+ 55807 55894
= 55910 55911
* 17 884
+ 55913 5
+ 55914 1
+ 55913 8
= 55915 55916
all 55917
spec 23 34927 5791
spec 55918 55803 55919
spec 55912 5 55920
subst 55824 55826 55794 55909 55921
refl 55819
law 55923
subst 55823 55818 55794 55922 55924
+ 55815 1
+ 34916 55910
= 55926 55927
+ 55853 1
+ 2705 8
= 55929 55930
all 55931
spec 23 64 5791
spec 55932 55804 55933
spec 55928 5 55934
subst 55817 55819 55795 55925 55935
= 55799 42
= 55798 1
+ 41333 17
+ 64 55939
* 55940 32578
+ 41335 127
+ 34916 55942
* 55943 32552
= 55944 1
+ 64 34927
+ 55946 55803
+ 34916 55807
+ 55948 1
+ 34916 55829
= 55949 55950
spec 55932 34927 55933
spec 55951 55803 55952
* 64 32578
* 55939 32578
+ 55954 55955
* 34916 32552
* 55942 32552
+ 55957 55958
= 55959 1
+ 55946 55955
+ 55948 55958
= 55962 55949
= 55958 1
+ 41333 55789
+ 55965 55790
+ 41335 55810
+ 55967 1
+ 41335 55843
= 55968 55969
spec 55902 55789 55903
spec 55970 55790 55971
* 41333 32578
* 17 32578
+ 55973 55974
* 41335 32552
* 127 32552
+ 55976 55977
= 55978 1
+ 55965 55974
+ 55967 55977
= 55981 55968
= 55977 1
+ 33174 2705
+ 33176 33843
= 55985 55859
refl 55984
law 55987
subst 55986 33174 17 33180 55988
spec 33186 127 33192
subst 55983 55984 55790 55989 55990
refl 55980
law 55992
subst 55982 55974 55790 55991 55993
+ 1 55977
= 55978 55995
= 55976 1
* 41333 51
* 41333 127
+ 55998 55999
* 41335 51
* 41335 142
+ 56001 56002
= 56003 1
+ 41333 55999
+ 41335 56002
= 56006 55836
= 56002 1
* 2705 127
* 1 56009
* 33843 142
* 5 56011
= 56012 59
spec 42326 127 42327
refl 56010
law 56015
subst 56013 56009 55788 56014 56016
* 41335 1
* 5 42324
= 56018 56019
spec 85 2705 34933
spec 56020 127 56021
subst 56008 56010 55789 56017 56022
refl 56005
law 56024
subst 56007 55999 55789 56023 56025
+ 1 56002
= 56003 56027
spec 53 41333 5791
refl 56000
law 56030
subst 56028 55998 41333 56029 56031
subst 56004 56005 55965 56026 56032
* 41335 319
+ 56001 56018
= 56034 56035
* 55897 8
* 55897 5
* 55897 1
+ 56038 56039
= 56037 56040
all 56041
spec 74 41333 5791
spec 56042 51 56043
spec 56036 127 56044
subst 55997 56000 55965 56033 56045
refl 55975
law 56047
subst 55996 55973 55965 56046 56048
subst 55979 55980 55966 55994 56049
* 55942 1
+ 56018 341
= 56051 56052
* 55898 1
+ 56039 59
= 56054 56055
all 56056
spec 80 41333 5791
spec 56057 17 56058
spec 56053 32578 56059
subst 55964 55975 55966 56050 56060
subst 55964 55966 55803 55972 56061
refl 55961
law 56063
subst 55963 55955 55803 56062 56064
+ 1 55958
= 55959 56066
= 55957 1
* 64 51
+ 56069 34776
* 34916 51
+ 56071 34917
= 56072 1
+ 64 34776
+ 34916 34917
= 56075 55822
refl 56074
law 56077
subst 56076 34776 34927 34935 56078
+ 1 34917
= 56072 56080
spec 53 64 5791
refl 56070
law 56083
subst 56081 56069 64 56082 56084
subst 56073 56074 55946 56079 56085
* 34916 319
+ 56071 34930
= 56087 56088
* 2705 8
+ 49152 42292
= 56090 56091
all 56092
spec 74 64 5791
spec 56093 51 56094
spec 56089 127 56095
subst 56068 56070 55946 56086 56096
refl 55956
law 56098
subst 56067 55954 55946 56097 56099
subst 55960 55961 55947 56065 56100
* 55943 1
+ 34930 56051
= 56102 56103
* 55853 1
+ 42292 59
= 56105 56106
all 56107
spec 80 64 5791
spec 56108 55939 56109
spec 56104 32578 56110
subst 55945 55956 55947 56101 56111
subst 55945 55947 55805 55953 56112
* 55940 386
* 55943 648
= 56115 56102
refl 56114
law 56117
subst 56116 386 32578 51037 56118
* 1 648
= 55798 56120
= 55797 1
+ 64 41333
+ 56123 17
+ 34916 41335
+ 56125 1
+ 34916 55836
= 56126 56127
spec 55932 41333 55933
spec 56128 17 56129
= 55797 3878
= 55796 1
* 1 55846
* 5 25
+ 34916 59
= 56134 56135
spec 73 5 55282
spec 56136 2705 56137
= 55796 59
= 2578 1
= 2578 42
refl 532
law 56142
subst 56141 436 2705 35435 56143
subst 56140 55853 55846 55862 56144
refl 535
law 56146
subst 56139 532 55846 56145 56147
subst 56132 56133 56123 56138 56148
refl 536
law 56150
subst 56131 535 56123 56149 56151
subst 56122 56124 55940 56130 56152
refl 537
law 56154
subst 56121 536 55940 56153 56155
subst 55938 56114 55941 56119 56156
subst 55938 55941 55805 56113 56157
refl 538
law 56159
subst 55937 537 55805 56158 56160
subst 55801 55806 55795 55936 56161
subst 55800 538 55795 56162 56160
+ 55789 55846
+ 41333 56164
+ 34927 56165
+ 64 56166
+ 17 56167
+ 17 33843
+ 55810 56169
+ 41335 56170
+ 55807 56171
+ 34916 56172
+ 127 56173
= 56174 1
+ 17 56166
+ 64 56176
+ 127 56172
+ 34916 56178
= 56179 55822
= 56178 1
+ 17 56165
+ 34927 56182
+ 127 56171
+ 55807 56184
= 56185 55829
= 56184 1
+ 17 56164
+ 41333 56188
+ 127 56170
+ 41335 56190
= 56191 55836
= 56190 1
+ 55789 55847
+ 127 56169
+ 55810 56195
= 56196 55843
refl 56194
law 56198
subst 56197 55847 55791 55852 56199
+ 127 55843
+ 55810 128
= 56201 56202
spec 33315 55789 33316
spec 56203 55846 56204
subst 56193 56194 55792 56200 56205
refl 56189
law 56207
subst 56192 56188 55792 56206 56208
+ 127 55836
+ 41335 128
= 56210 56211
spec 33315 41333 33316
spec 56212 56164 56213
subst 56187 56189 55793 56209 56214
refl 56183
law 56216
subst 56186 56182 55793 56215 56217
+ 127 55829
+ 55807 128
= 56219 56220
spec 33315 34927 33316
spec 56221 56165 56222
subst 56181 56183 55794 56218 56223
refl 56177
law 56225
subst 56180 56176 55794 56224 56226
+ 127 55822
+ 34916 128
= 56228 56229
spec 33315 64 33316
spec 56230 56166 56231
subst 56175 56177 55795 56227 56232
= 55785 128
= 55784 1
+ 1 1895
+ 51 56236
* 56237 55846
+ 5 34920
+ 51 56239
* 56240 56169
= 56241 1
+ 34927 55965
+ 64 56243
+ 55846 56244
+ 55807 55967
+ 34916 56246
+ 56169 56247
= 56248 1
+ 55789 2705
+ 41333 56250
+ 34927 56251
+ 64 56252
+ 5 56253
+ 55810 33843
+ 41335 56255
+ 55807 56256
+ 34916 56257
+ 17 56258
= 56259 1
+ 5 56252
+ 64 56261
+ 17 56257
+ 34916 56263
= 56264 55822
= 56263 1
+ 5 56251
+ 34927 56267
+ 17 56256
+ 55807 56269
= 56270 55829
= 56269 1
+ 5 56250
+ 41333 56273
+ 17 56255
+ 41335 56275
= 56276 55836
+ 17 55843
+ 55810 25
= 56278 56279
spec 31130 55789 31131
spec 56280 2705 56281
refl 56274
law 56283
subst 56277 56273 56164 56282 56284
+ 17 55836
+ 41335 25
= 56286 56287
spec 31130 41333 31131
spec 56288 56250 56289
subst 56272 56274 56165 56285 56290
refl 56268
law 56292
subst 56271 56267 56165 56291 56293
+ 17 55829
+ 55807 25
= 56295 56296
spec 31130 34927 31131
spec 56297 56251 56298
subst 56266 56268 56166 56294 56299
refl 56262
law 56301
subst 56265 56261 56166 56300 56302
+ 17 55822
+ 34916 25
= 56304 56305
spec 31130 64 31131
spec 56306 56252 56307
subst 56260 56262 56167 56303 56308
+ 2705 56244
+ 5 56310
+ 33843 56247
+ 17 56312
= 56313 25
= 56312 1
+ 2705 56243
+ 64 56316
+ 33843 56246
+ 34916 56318
= 56319 55822
= 56318 1
+ 2705 55965
+ 34927 56322
+ 33843 55967
+ 55807 56324
= 56325 55829
= 56324 1
+ 2705 55789
+ 41333 56328
+ 33843 55810
+ 41335 56330
= 56331 55836
spec 55860 55789 55861
refl 56329
law 56334
subst 56332 56328 56250 56333 56335
+ 33843 55836
+ 41335 55858
= 56337 56338
+ 42079 8
+ 42079 1
+ 5 56341
= 56340 56342
all 56343
spec 34 2705 5791
spec 56344 41333 56345
spec 56339 55789 56346
subst 56327 56329 56251 56336 56347
refl 56323
law 56349
subst 56326 56322 56251 56348 56350
+ 33843 55829
+ 55807 55858
= 56352 56353
spec 56344 34927 56345
spec 56354 55965 56355
subst 56321 56323 56252 56351 56356
refl 56317
law 56358
subst 56320 56316 56252 56357 56359
+ 33843 55822
+ 34916 55858
= 56361 56362
spec 56344 64 56345
spec 56363 56243 56364
subst 56315 56317 56253 56360 56365
refl 56311
law 56367
subst 56314 56310 56253 56366 56368
+ 56169 1
+ 17 55858
= 56370 56371
spec 31202 2705 31203
spec 56372 56244 56373
subst 56249 56311 56254 56369 56374
subst 56249 56254 56167 56309 56375
* 51 55846
* 56236 55846
+ 56377 56378
* 51 56169
* 56239 56169
+ 56380 56381
= 56382 1
+ 55846 56378
+ 56169 56381
= 56385 56370
= 56381 1
+ 34927 55789
+ 56123 56388
+ 55807 55810
+ 56125 56390
= 56391 1
+ 41333 56388
+ 64 56393
+ 41335 56390
+ 34916 56395
= 56396 55822
+ 41335 55829
+ 55807 55836
= 56398 56399
+ 55897 1
+ 5 56401
= 55900 56402
all 56403
spec 34 41333 5791
spec 56404 34927 56405
spec 56400 55789 56406
refl 56394
law 56408
subst 56397 56393 56243 56407 56409
spec 56128 56388 56129
subst 56392 56394 56244 56410 56411
* 1895 55846
+ 56133 56413
* 5 56169
* 34920 56169
+ 56415 56416
= 56417 1
+ 56123 56413
+ 56125 56416
= 56420 56126
= 56416 1
* 1895 5
* 1895 2705
+ 56423 56424
* 34920 17
* 34920 33843
+ 56426 56427
= 56428 1
+ 34927 56424
+ 55807 56427
= 56431 55829
= 56427 1
* 127 2705
* 1 56434
* 142 33843
* 5 56436
= 56437 59
= 56436 1
* 436 127
* 2577 142
= 56441 3743
refl 56440
law 56443
subst 56442 436 2705 35435 56444
= 1 56441
* 142 341
= 42273 56447
spec 41383 17 41384
spec 56448 127 56449
subst 56446 56440 56434 56450 56444
subst 56439 56440 56009 56445 56451
subst 56439 56009 55788 56014 56452
refl 56435
law 56454
subst 56438 56434 55788 56453 56455
spec 41366 2705 41367
subst 56433 56435 55789 56456 56457
refl 56430
law 56459
subst 56432 56424 55789 56458 56460
+ 1 56427
= 56428 56462
= 56426 1
* 5 161
= 56465 59
refl 40398
law 56467
subst 56466 163 34926 46734 56468
spec 41366 5 41367
subst 56464 40398 34927 56469 56470
refl 56425
law 56472
subst 56463 56423 34927 56471 56473
subst 56429 56430 56388 56461 56474
* 34920 25
+ 56426 41364
= 56476 56477
* 2695 8
* 2695 5
* 2695 1
+ 56480 56481
= 56479 56482
all 56483
spec 74 1895 5791
spec 56484 5 56485
spec 56478 2705 56486
subst 56422 56425 56388 56475 56487
refl 56419
law 56489
subst 56421 56413 56388 56488 56490
+ 1 56416
= 56417 56492
refl 56414
law 56494
subst 56493 56133 56123 56138 56495
subst 56418 56419 56389 56491 56496
* 56239 1
+ 59 41364
= 56498 56499
spec 79 1895 55308
spec 56500 55846 56501
subst 56387 56414 56389 56497 56502
subst 56387 56389 56244 56412 56503
refl 56384
law 56505
subst 56386 56378 56244 56504 56506
+ 1 56381
= 56382 56508
= 56380 1
* 51 2705
+ 248 56511
* 51 33843
+ 36898 56513
= 56514 1
+ 5 56511
+ 17 56513
= 56517 25
spec 56 2705 5791
refl 56516
law 56520
subst 56518 56511 2705 56519 56521
+ 1 56513
= 56514 56523
refl 56512
law 56525
subst 56524 248 5 51012 56526
subst 56515 56516 55846 56522 56527
* 51 25
+ 36898 55
= 56529 56530
spec 33226 5 33227
spec 56531 2705 56532
subst 56510 56512 55846 56528 56533
refl 56379
law 56535
subst 56509 56377 55846 56534 56536
subst 56383 56384 56245 56507 56537
* 56240 1
+ 55 56498
= 56539 56540
spec 33241 56236 33242
spec 56541 55846 56542
subst 56242 56379 56245 56538 56543
subst 56242 56245 56167 56376 56544
* 56237 532
* 56240 2578
= 56547 56539
refl 56546
law 56549
subst 56548 532 55846 56145 56550
* 1 2578
= 55784 56552
= 753 1
+ 56236 51
+ 56239 51
= 56556 1
+ 51 1895
+ 1 56558
spec 31115 1895 31117
+ 1895 51
+ 1 56561
+ 34920 51
+ 5 56563
= 56564 8
+ 34920 1
+ 1 34920
= 56566 56567
spec 15 1895 5791
spec 56568 51 56569
refl 56562
law 56571
subst 56565 56561 56558 56570 56572
+ 56239 1
+ 5 56566
= 56574 56575
spec 22 1895 31139
spec 56576 51 56577
subst 56557 56562 56559 56573 56578
subst 56557 56559 56237 56560 56579
s 56236
= 1 56556
+ 56236 0
s 56583
+ 56239 0
s 56585
= 56586 208
add0 56236
law 56588
refl 56584
law 56590
subst 56587 56583 56236 56589 56591
addS 56236 0
law 56593
subst 56557 56584 56581 56592 56594
refl 56555
law 56596
subst 56582 56555 56581 56595 56597
= 753 208
= 655 1
* 32552 5
= 56601 1
+ 248 2483
= 56603 1
+ 1 341
+ 5 2483
= 56606 8
refl 56605
law 56608
subst 56607 341 1895 41372 56609
+ 1 2483
= 56603 56611
refl 33236
law 56613
subst 56612 55 1 33842 56614
subst 56604 56605 56236 56610 56615
spec 51019 1 51020
subst 56602 33236 56236 56616 56617
= 655 64
refl 391
law 56620
subst 56619 386 32578 51037 56621
subst 56600 33235 56236 56618 56622
refl 531
law 56624
subst 56599 391 56236 56623 56625
subst 56554 56581 56555 56598 56626
subst 56554 56555 56237 56580 56627
refl 533
law 56629
subst 56553 531 56237 56628 56630
subst 56235 56546 56238 56551 56631
subst 56235 56238 56167 56545 56632
refl 534
law 56634
subst 56234 533 56167 56633 56635
subst 55786 56168 55795 56233 56636
subst 55786 55795 538 56163 56637
gen 56638
gen 56639
gen 56640
gen 56641
mp 543 55783 56642
intro 56643
imp 510 54640
all 56645
imp 56646 89
all 56647
imp 56648 89
imp 219 56649
all 56650
spec 56650 1 5791
mp 107 56652 50390
intro 56653
imp 390 54640
all 56655
imp 56656 89
all 56657
imp 56658 89
imp 466 56659
imp 56650 56660
all 56661
imp 50136 521
all 56663
imp 56664 89
all 56665
imp 56666 89
imp 112 56667
ind 56650
s 43195
* 56670 1
* 268 0
s 56672
= 56671 56673
imp 56674 89
all 56675
imp 56676 89
imp 50136 56677
all 56678
spec 56665 0 5791
mp 56679 56680 50150
intro 56681
intro 56682
mp 56668 56669 56683
spec 53882 5 53883
mp 117 56685 53885
mp 466 56686 5791
mp 219 5791 56687
* 4964 17
s 56689
= 54650 56690
imp 56691 89
all 56692
imp 56693 89
imp 42473 56694
all 56695
imp 56696 89
all 56697
imp 56698 89
* 471 5
= 56700 54826
imp 56701 89
all 56702
imp 56703 89
imp 56704 89
all 56705
* 601 5
= 56707 54837
imp 56708 89
all 56709
imp 56710 89
imp 56711 89
all 56712
imp 56713 89
imp 2545 56714
imp 54778 56715
imp 53387 56716
imp 31748 56717
imp 43186 3066
imp 332 56719
all 56720
* 772 5
s 54862
= 56722 56723
imp 56724 89
all 56725
imp 56726 89
imp 56727 89
all 56728
imp 56729 89
imp 466 56730
imp 42460 56731
imp 56721 56732
imp 28509 56733
all 56734
imp 451 2787
imp 332 56736
all 56737
* 805 5
* 52741 1
s 56740
= 56739 56741
imp 56742 89
all 56743
imp 56744 89
imp 56745 89
all 56746
imp 56747 89
imp 466 56748
imp 462 56749
imp 56738 56750
imp 26972 56751
all 56752
all 56753
spec 487 127 5791
spec 56754 17 56755
spec 56735 17 56756
spec 56718 5 56757
mp 447 56758 5791
mp 458 56759 5791
spec 107 17 5791
mp 42358 56760 56761
mp 827 56762 5791
* 54964 17
s 56764
= 54992 56765
imp 56766 89
all 56767
imp 56768 89
imp 45280 56769
all 56770
imp 56771 89
all 56772
imp 56773 89
= 7 876
imp 56775 89
all 56776
imp 56777 89
* 53638 1
* 53669 17
s 56780
= 56779 56781
imp 56782 89
all 56783
imp 56784 89
imp 56778 56785
all 56786
imp 56787 89
all 56788
imp 56789 89
* 142 56765
+ 56791 17
* 54964 56792
s 56793
= 54992 56794
imp 56795 89
all 56796
imp 56797 89
imp 45280 56798
all 56799
* 17 54826
+ 56801 1
spec 56788 56802 5791
* 805 1
= 56804 5
imp 56805 89
all 56806
imp 56807 89
s 55064
* 54699 56809
* 127 56809
+ 56811 5
* 4964 56812
s 56813
= 1 56794
* 54964 1
s 56816
* 142 56817
+ 56818 1
* 54964 56819
s 56820
* 54966 56817
= 56821 56822
* 53669 1
s 56824
* 5 56825
+ 56826 1
* 53669 56827
s 56828
* 53669 5
s 56830
* 56831 56825
= 56829 56832
all 56833
spec 498 4964 5791
spec 56834 127 56835
spec 56823 5 56836
refl 56814
law 56838
subst 56815 56814 56810 56837 56839
imp 3244 89
* 54966 56765
= 54992 56842
imp 56843 89
all 56844
imp 56845 89
* 53669 282
s 56847
= 56804 56848
imp 56849 89
all 56850
imp 56851 89
* 56848 5
= 56804 56853
imp 56854 89
all 56855
imp 56856 89
imp 56852 56857
= 54917 17
imp 56859 89
all 56860
imp 56861 89
= 54917 69
imp 56863 89
all 56864
imp 56865 89
imp 56862 56866
all 56867
* 208 599
s 56869
spec 352 56870 5791
spec 56868 54699 56871
spec 56858 56809 56872
= 56779 56848
imp 56874 89
all 56875
imp 56876 89
imp 28340 56877
spec 56878 1 5791
spec 224 142 54594
spec 354 142 42474
mp 45280 56881 5791
mp 45422 56880 56882
mp 56841 56883 5791
mp 2586 56879 56884
mp 54996 56873 56885
mp 56846 5791 56886
intro 56887
* 53669 127
s 56889
* 56848 56890
= 56779 56891
imp 56892 89
all 56893
imp 56894 89
subst 4088 1 142 5791 16663
* 876 777
s 56897
* 56898 1
= 56899 5
imp 56900 89
all 56901
imp 56902 89
* 56809 54699
= 1 56842
* 54966 1
* 1 54966
= 56906 56907
spec 66 54699 5791
spec 56908 56809 56909
refl 56810
law 56911
subst 56905 56810 56904 56910 56912
* 52711 1
= 56914 56765
imp 56915 89
all 56916
imp 56917 89
= 56899 56890
imp 56919 89
all 56920
imp 56921 89
* 56890 5
= 56899 56923
imp 56924 89
all 56925
imp 56926 89
imp 56922 56927
* 1409 810
s 56929
* 56930 1
= 56931 17
imp 56932 89
all 56933
imp 56934 89
= 56931 69
imp 56936 89
all 56937
imp 56938 89
imp 56935 56939
all 56940
spec 352 52682 5791
spec 56941 56809 56942
spec 56928 54699 56943
* 52682 17
= 56945 56809
spec 56916 17 5791
mp 56946 56947 5791
intro 56948
mp 56918 56944 56949
subst 56903 56904 56810 56913 56950
subst 56895 142 1 56896 56951
mp 56846 5791 56952
intro 56953
mp 56841 56888 56954
intro 56955
dne 56956
subst 56808 56810 56814 56840 56957
intro 56958
gen 56959
mp 56800 56803 56960
intro 56961
mp 56790 5791 56962
intro 56963
gen 56964
mp 56703 5791 56965
intro 56966
dne 56967
mp 56774 5791 56968
intro 56969
gen 56970
mp 56706 56763 56971
intro 56972
dne 56973
mp 56699 5791 56974
intro 56975
gen 56976
mp 56648 56688 56977
intro 56978
dne 56979
intro 56980
intro 56981
gen 56982
mp 56662 56684 56983
mp 56651 56654 56984
intro 56985
intro 56986
gen 56987
gen 56988
mp 530 56644 56989
intro 56990
* 17 50824
+ 56992 5
* 127 56993
s 56994
= 56995 1
* 17 17
* 5 56997
* 1 56998
+ 2136 34916
+ 56999 57000
+ 51 57001
s 436
* 57003 50824
= 1 57004
= 57004 1
+ 51 34916
+ 51 2136
* 57007 57008
+ 51 2705
* 57010 50858
= 57011 1
+ 56999 34916
+ 57008 57013
* 5 55788
+ 57015 2705
+ 50858 57016
= 57017 1
+ 2136 57013
+ 51 57019
+ 34926 57016
+ 51 57021
= 57022 319
+ 57015 1
+ 34926 57024
+ 34926 1
+ 57015 57026
= 57025 57027
+ 2700 8
+ 5 50862
= 57029 57030
all 57031
spec 34 2136 5791
spec 57032 56999 57033
spec 57028 34916 57034
refl 57020
law 57036
subst 57023 57019 57001 57035 57037
+ 50858 1
+ 51 57026
= 57039 57040
spec 33158 2136 33159
spec 57041 57013 57042
subst 57018 57020 57002 57038 57043
* 51 57008
* 34916 57008
+ 57045 57046
* 51 50858
* 2705 50858
+ 57048 57049
= 57050 1
+ 57008 57046
+ 50858 57049
= 57053 57039
= 57049 1
+ 34916 56999
+ 2705 1
+ 1 2705
= 57057 57058
spec 15 34916 5791
spec 57059 56999 57060
* 34916 2136
+ 56071 57062
* 2705 51
* 2705 34926
+ 57064 57065
= 57066 1
+ 34916 57062
+ 2705 57065
= 57069 57057
= 57065 1
* 1 56997
* 5 57072
* 5 55787
* 17 57074
= 57075 1
* 64 56997
spec 34932 56997 34934
* 59 56997
* 69 55787
* 1 55787
= 57080 57081
refl 57079
law 57083
subst 57082 59 64 34941 57084
= 1 57080
spec 84 56997 34951
subst 57086 57079 57073 57087 57084
subst 57076 57079 57077 57085 57088
subst 57076 57077 56999 57078 57089
* 17 2136
* 5 57091
* 127 34926
* 17 57093
= 57094 70
= 57093 1
* 2136 17
spec 42301 17 42302
* 70 17
* 163 127
= 57100 1895
refl 57099
law 57102
subst 57101 70 2136 41938 57103
= 1 57100
spec 34948 17 42313
subst 57105 57099 57091 57106 57103
subst 57096 57099 57097 57104 57107
subst 57096 57097 57072 57098 57108
refl 57092
law 57110
subst 57095 57091 57072 57109 57111
spec 44083 2136 44084
subst 57071 57092 57073 57112 57113
subst 57071 57073 56999 57090 57114
refl 57068
law 57116
subst 57070 57062 56999 57115 57117
+ 1 57065
= 57066 57119
spec 53 34916 5791
refl 57063
law 57122
subst 57120 56071 34916 57121 57123
subst 57067 57068 57056 57118 57124
* 2705 319
+ 57064 42292
= 57126 57127
* 33843 8
+ 42293 42324
= 57129 57130
all 57131
spec 74 34916 5791
spec 57132 51 57133
spec 57128 2136 57134
subst 57055 57063 57056 57125 57135
subst 57055 57056 57013 57061 57136
refl 57052
law 57138
subst 57054 57046 57013 57137 57139
+ 1 57049
= 57050 57141
= 57048 1
* 51 2136
+ 33201 57144
* 51 34926
+ 33201 57146
= 57147 1
+ 51 57144
+ 51 57146
= 57150 319
spec 56 2136 5791
refl 57149
law 57153
subst 57151 57144 2136 57152 57154
+ 1 57146
= 57147 57156
refl 57145
law 57158
subst 57157 33201 51 33215 57159
subst 57148 57149 57008 57155 57160
spec 33222 2136 33228
subst 57143 57145 57008 57161 57162
refl 57047
law 57164
subst 57142 57045 57008 57163 57165
subst 57051 57052 57014 57140 57166
* 57010 1
+ 55 42292
= 57168 57169
spec 33241 34916 33242
spec 57170 57008 57171
subst 57012 57047 57014 57167 57172
subst 57012 57014 57002 57044 57173
* 57007 489
* 57010 50824
= 57176 57168
= 50824 1
+ 2136 51
+ 1 34926
= 57026 57180
spec 15 2136 5791
spec 57181 51 57182
s 2136
= 1 50861
= 50861 1
+ 2136 0
s 57187
= 50878 208
add0 2136
law 57190
refl 57188
law 57192
subst 57189 57187 2136 57191 57193
addS 2136 0
law 57195
subst 57186 57188 57184 57194 57196
refl 57179
law 57198
subst 57185 57179 57184 57197 57199
= 50824 208
refl 489
law 57202
subst 57201 70 2136 41938 57203
subst 57178 57184 57179 57200 57204
subst 57178 57179 57008 57183 57205
refl 57175
law 57207
subst 57177 489 57008 57206 57208
* 1 50824
= 57004 57210
= 57003 1
+ 34916 51
spec 57059 51 57060
s 34916
+ 2705 51
= 1 57216
= 57216 1
+ 34916 0
s 57219
s 35439
= 57221 208
add0 34916
law 57223
refl 57220
law 57225
subst 57222 57219 34916 57224 57226
addS 34916 0
law 57228
subst 57218 57220 57215 57227 57229
refl 57213
law 57231
subst 57217 57213 57215 57230 57232
= 57003 208
refl 494
law 57235
subst 57234 69 34916 41828 57236
subst 57212 57215 57213 57233 57237
subst 57212 57213 57007 57214 57238
refl 495
law 57240
subst 57211 494 57007 57239 57241
subst 57006 57175 57009 57209 57242
subst 57006 57009 57002 57174 57243
subst 57005 495 57002 57244 57241
+ 57001 51
+ 34926 2705
+ 57015 57247
+ 57248 51
= 57249 1
+ 51 57000
+ 56999 57251
+ 57015 319
+ 51 57024
= 57253 57254
* 17 55809
+ 57256 8
+ 57256 1
+ 5 57258
= 57257 57259
all 57260
spec 34 56999 5791
spec 57261 51 57262
spec 57255 57000 57263
+ 57000 51
+ 56999 57265
+ 57247 51
+ 57015 57267
= 57268 57024
= 57267 1
+ 2136 57007
+ 34926 319
= 57272 57040
spec 57032 51 57033
spec 57273 34916 57274
+ 2136 57213
+ 34926 57216
= 57277 57026
refl 57276
law 57279
subst 57278 57213 57007 57214 57280
+ 57247 1
+ 34926 57057
= 57282 57283
+ 2700 5
+ 57285 1
= 57286 57029
all 57287
spec 23 2136 5791
spec 57288 34916 57289
spec 57284 51 57290
subst 57270 57276 57271 57281 57291
subst 57270 57271 57251 57275 57292
refl 57266
law 57294
subst 57269 57265 57251 57293 57295
+ 57248 1
+ 57015 57282
= 57297 57298
+ 57256 5
+ 57300 1
= 57301 57257
all 57302
spec 23 56999 5791
spec 57303 57000 57304
spec 57299 51 57305
subst 57250 57266 57252 57296 57306
subst 57250 57252 57002 57264 57307
s 57001
= 1 57249
+ 57001 0
s 57311
+ 57248 0
s 57313
= 57314 208
add0 57001
law 57316
refl 57312
law 57318
subst 57315 57311 57001 57317 57319
addS 57001 0
law 57321
subst 57250 57312 57309 57320 57322
refl 57246
law 57324
subst 57310 57246 57309 57323 57325
= 56995 208
= 56994 1
* 1 34916
+ 57329 5
+ 1 57330
* 17 57331
+ 41330 17
+ 5 57333
* 127 57334
= 57335 1
* 17 57330
+ 70 57337
* 127 57333
+ 163 57339
= 57340 1
+ 2136 57337
+ 34926 57339
= 57343 57026
= 57339 1
* 17 57329
+ 57346 69
* 127 41330
+ 57348 436
= 57349 1
+ 56999 69
+ 57015 436
= 57352 57024
refl 57351
law 57354
subst 57353 69 34916 41828 57355
+ 1 436
= 57349 57357
= 57348 1
* 17 34916
* 1 57360
* 5 56434
= 57362 59
= 56434 1
* 34916 17
spec 44083 17 44084
* 69 17
= 56440 1895
refl 57367
law 57369
subst 57368 69 34916 41828 57370
= 1 56440
spec 44093 17 44094
subst 57372 57367 57360 57373 57370
subst 57364 57367 57365 57371 57374
subst 57364 57365 56998 57366 57375
refl 57361
law 57377
subst 57363 57360 56998 57376 57378
* 2136 34916
spec 42301 34916 42302
* 70 34916
* 163 2705
= 57383 41333
refl 57382
law 57385
subst 57384 70 2136 41938 57386
= 1 57383
spec 34948 34916 42313
subst 57388 57382 57346 57389 57386
subst 57359 57382 57380 57387 57390
subst 57359 57380 57361 57381 57391
subst 57359 57361 56999 57379 57392
refl 57347
law 57394
subst 57358 57346 56999 57393 57395
subst 57350 57351 57013 57356 57396
+ 41330 1
* 127 57398
+ 57348 341
= 57399 57400
spec 33190 57329 33191
spec 57401 5 57402
subst 57345 57347 57013 57397 57403
refl 57342
law 57405
subst 57344 57337 57013 57404 57406
+ 1 57339
= 57340 57408
refl 57338
law 57410
subst 57409 70 2136 41938 57411
subst 57341 57342 57019 57407 57412
spec 33190 1 33191
spec 55245 57330 57414
subst 57336 57338 57019 57413 57415
subst 57336 57019 57001 57035 57416
= 56994 341
= 56993 1
+ 57330 1
+ 57333 5
= 57421 1
+ 57329 13
+ 41330 8
+ 5 57398
= 57424 57425
* 17 33843
+ 57427 8
+ 57427 1
+ 5 57429
= 57428 57430
all 57431
spec 34 57329 5791
spec 57432 1 57433
spec 57426 5 57434
+ 57329 8
+ 41330 18
= 57437 57398
refl 57436
law 57439
subst 57438 8 13 31175 57440
+ 57333 1
+ 41330 25
= 57442 57443
+ 57427 5
+ 57445 1
= 57446 57428
all 57447
spec 23 57329 5791
spec 57448 5 57449
spec 57444 1 57450
subst 57422 57436 57423 57441 57451
subst 57422 57423 57331 57435 57452
= 56993 13
= 56992 1
* 5 57008
* 17 50858
= 57457 1
+ 5 57329
spec 31173 57329 31174
* 5 2136
+ 55230 57461
+ 33174 49155
= 57463 1
+ 5 57461
+ 17 49155
= 57466 25
= 49155 1
* 64 17
spec 34932 17 34934
* 59 17
= 48573 1895
refl 57471
law 57473
subst 57472 59 64 34941 57474
= 1 48573
spec 84 17 34951
subst 57476 57471 57461 57477 57474
subst 57468 57471 57469 57475 57478
subst 57468 57469 57329 57470 57479
refl 57465
law 57481
subst 57467 57461 57329 57480 57482
+ 1 49155
= 57463 57484
refl 57462
law 57486
subst 57485 55230 5 47209 57487
subst 57464 57465 57459 57483 57488
spec 55261 2136 55262
subst 57458 57462 57459 57489 57490
subst 57458 57459 57330 57460 57491
= 56992 70
refl 490
law 57494
subst 57493 489 57008 57206 57495
subst 57455 57456 57330 57492 57496
refl 491
law 57498
subst 57454 490 57330 57497 57499
subst 57419 57420 57331 57453 57500
refl 492
law 57502
subst 57418 491 57331 57501 57503
subst 57328 57332 57001 57417 57504
refl 493
law 57506
subst 57327 492 57001 57505 57507
subst 56996 57309 57246 57326 57508
subst 56996 57246 57002 57308 57509
subst 56996 57002 495 57245 57510
gen 57511
gen 57512
gen 57513
mp 499 56991 57514
intro 57515
* 51477 5
* 52682 1
s 57518
= 57517 57519
imp 57520 89
all 57521
imp 57522 89
imp 57523 89
all 57524
imp 57525 89
= 58 282
imp 57527 89
all 57528
spec 53386 208 5791
spec 323 1 5791
mp 323 57530 57531
= 128 142
imp 57533 89
all 57534
imp 57535 89
spec 36518 127 36527
+ 208 5
= 57538 17
spec 508 5 5791
+ 6 17
= 57541 1
+ 51 13
+ 183 5
= 1 57544
= 57544 1
+ 33118 5
= 57547 1
+ 51 18
= 57549 319
refl 31114
law 57551
subst 57550 8 13 31175 57552
+ 33118 1
= 57554 31125
spec 33158 5 33159
spec 57555 1 57556
subst 57548 31114 57543 57553 57557
= 57544 13
= 183 1
spec 31173 51 31174
= 1 33273
= 33273 1
= 33280 208
refl 50289
law 57565
subst 57564 30087 5 43875 57566
addS 5 0
law 57568
subst 57563 50289 6 57567 57569
refl 50285
law 57571
subst 57562 50285 6 57570 57572
subst 57560 50285 33155 57561 57573
refl 7
law 57575
subst 57559 6 33155 57574 57576
subst 57546 33156 57543 57558 57577
subst 57545 7 57543 57578 57576
+ 319 5
spec 33158 1 33159
spec 33157 5 57581
= 57541 42
refl 57538
law 57584
subst 57583 208 319 50307 57585
subst 57542 57580 57543 57582 57586
subst 57542 57543 7 57579 57587
subst 57542 7 17 5791 57588
mp 57539 57540 57589
intro 57590
mp 510 57537 57591
mp 57536 57592 5791
mp 2545 57532 57593
* 53525 5
s 56914
= 57595 57596
imp 57597 89
all 57598
imp 57599 89
imp 57600 89
all 57601
imp 57602 89
* 51477 1
* 51476 51476
* 51476 57605
s 57606
= 57604 57607
imp 57608 89
all 57609
= 319 51476
imp 57611 89
all 57612
imp 57613 89
spec 434 467 5791
spec 39757 282 39758
mp 39747 57616 39760
mp 28509 57617 5791
mp 57614 57615 57618
* 4949 5
s 56899
= 57620 57621
imp 57622 89
all 57623
imp 57624 89
imp 57625 89
all 57626
imp 57627 89
* 648 53524
* 50787 57629
+ 57630 5
* 53525 57631
= 57632 57596
imp 57633 89
all 57634
imp 57635 89
* 386 51476
* 43219 57637
+ 57638 1
spec 57626 57639 5791
* 51477 57639
* 52682 57638
s 57642
= 57641 57643
spec 57634 57638 5791
= 57632 1
* 51477 57638
+ 57647 57604
* 53525 57630
+ 57649 57595
= 57650 1
+ 57647 57607
* 53524 53524
* 53524 57653
s 57654
+ 57649 57655
= 57656 1
* 600 57638
s 57658
+ 57647 57659
* 33106 57630
s 57661
+ 57649 57662
= 57663 1
+ 51477 600
* 57665 57638
s 57666
+ 53525 33106
* 57668 57630
s 57669
* 1 57630
s 57671
= 57670 57672
= 1 52711
= 52711 1
+ 386 183
* 57676 599
s 57677
+ 648 386
* 57679 606
s 57680
= 57681 1
+ 51476 600
s 57683
= 1 57668
+ 53525 1
+ 53524 1
s 57687
= 57686 57688
spec 11 51476 5791
spec 57689 600 57690
refl 57665
law 57692
subst 57685 57665 57684 57691 57693
= 57681 208
* 57679 1
+ 658 391
= 57696 57697
* 28205 1
+ 49615 59
= 57699 57700
all 57701
spec 80 386 5791
spec 57702 183 57703
spec 57698 599 57704
refl 57678
law 57706
subst 57695 57677 57683 57705 57707
subst 57682 57684 57665 57694 57708
s 27244
= 52711 57710
+ 386 17
s 57712
= 1 57679
addS 386 17
law 57715
refl 57676
law 57717
subst 57714 57676 57713 57716 57718
= 650 208
+ 648 127
= 1 57721
refl 57712
law 57723
subst 57722 57712 142 5791 57724
refl 648
law 57726
subst 57720 142 57712 57725 57727
subst 36416 57713 57676 57719 57728
refl 52682
law 57730
subst 57711 648 57676 57729 57731
subst 57675 57678 57665 57709 57732
subst 57674 52682 57665 57733 57731
refl 57667
law 57735
subst 57673 57665 52682 57734 57736
+ 57647 57658
s 57738
+ 57649 57661
s 57740
= 57741 208
= 1 57669
* 57668 1
* 53525 1
* 33106 1
+ 57745 57746
= 57744 57747
+ 4949 5
* 57749 1
* 4949 1
+ 57751 59
= 57750 57752
all 57753
spec 80 51477 5791
spec 57754 600 57755
spec 57748 57638 57756
refl 57666
law 57758
subst 57743 57666 57738 57757 57759
refl 57739
law 57761
subst 57742 57738 57666 57760 57762
addS 57647 57658
law 57764
subst 57664 57739 57667 57763 57765
subst 57664 57667 57643 57737 57766
+ 57649 208
= 57656 57768
= 1 57661
= 57661 1
* 183 43219
* 599 57637
* 57772 57773
* 606 57629
* 1 57775
= 57776 57654
* 386 50787
= 1 57778
= 57778 1
* 386 924
* 648 51247
= 57782 658
refl 57781
law 57784
subst 57783 924 599 5791 57785
+ 41330 34926
+ 34916 57787
+ 5 57788
= 1 57782
= 57782 1
+ 5 34916
* 32578 57792
* 32552 55790
= 57794 1
+ 57792 57787
+ 55790 1
+ 17 57057
= 57797 57798
spec 31202 34916 31203
spec 57799 57787 57800
* 51 57792
* 127 57792
+ 57802 57803
* 51 55790
* 142 55790
+ 57805 57806
= 57807 1
+ 57792 57803
+ 55790 57806
= 57810 57797
= 57806 1
+ 34926 41330
spec 50864 41330 50865
* 127 34916
+ 163 57815
* 142 2705
+ 161 57817
= 57818 1
+ 34926 57815
+ 2700 57817
= 57821 50862
= 57817 1
* 5 436
* 17 2577
= 57825 70
refl 57824
law 57827
subst 57826 436 2705 35435 57828
* 34926 17
spec 41396 17 41397
* 163 17
* 161 127
= 57833 1895
refl 57832
law 57835
subst 57834 163 34926 46734 57836
= 1 57833
spec 46740 17 46741
subst 57838 57832 57815 57839 57836
subst 57823 57832 57830 57837 57840
subst 57823 57830 57824 57831 57841
subst 57823 57824 41330 57829 57842
refl 57820
law 57844
subst 57822 57815 41330 57843 57845
+ 1 57817
= 57818 57847
refl 57816
law 57849
subst 57848 163 34926 46734 57850
subst 57819 57820 57813 57846 57851
* 142 25
+ 161 1092
= 57853 57854
* 282 8
+ 2451 2063
= 57856 57857
all 57858
spec 74 127 5791
spec 57859 5 57860
spec 57855 34916 57861
subst 57812 57816 57813 57852 57862
subst 57812 57813 57787 57814 57863
refl 57809
law 57865
subst 57811 57803 57787 57864 57866
+ 1 57806
= 57807 57868
= 57805 1
* 51 34916
+ 248 57871
+ 36898 56511
= 57873 1
+ 5 57871
+ 17 56511
= 57876 25
spec 56 34916 5791
refl 57875
law 57879
subst 57877 57871 34916 57878 57880
+ 1 56511
= 57873 57882
refl 57872
law 57884
subst 57883 248 5 51012 57885
subst 57874 57875 57792 57881 57886
spec 56531 34916 56532
subst 57870 57872 57792 57887 57888
refl 57804
law 57890
subst 57869 57802 57792 57889 57891
subst 57808 57809 57796 57867 57892
spec 51019 57792 51020
subst 57795 57804 57796 57893 57894
subst 57795 57796 57789 57801 57895
* 32578 924
* 32552 51247
= 57898 51017
= 51247 1
* 33118 5
* 32578 17
= 57902 1
+ 248 69
+ 36898 436
= 57905 1
+ 5 69
+ 17 436
= 57908 25
refl 57907
law 57910
subst 57909 69 34916 41828 57911
= 57905 57357
refl 57904
law 57914
subst 57913 248 5 51012 57915
subst 57906 57907 57792 57912 57916
spec 33237 5 33243
subst 57903 57904 57792 57917 57918
= 51247 2136
refl 924
law 57921
subst 57920 183 33118 33295 57922
subst 57900 57901 57792 57919 57923
refl 57897
law 57925
subst 57899 924 57792 57924 57926
* 1 51247
= 57782 57928
subst 57929 386 32578 51037 57785
subst 57791 57897 57793 57927 57930
subst 57791 57793 57789 57896 57931
subst 57790 57781 57789 57932 57785
* 33118 50995
+ 17 2700
* 32578 57935
= 57936 1
+ 34916 41330
+ 50995 57938
+ 2705 57427
+ 57935 57940
= 57941 1
+ 34926 57938
+ 5 57943
+ 2700 57940
+ 17 57945
= 57946 25
= 57945 1
+ 34916 57813
+ 2700 57427
+ 2705 57950
= 57951 57057
refl 57949
law 57953
subst 57952 57813 57787 57814 57954
+ 2700 57057
+ 2705 50862
= 57956 57957
+ 884 8
+ 5 5105
= 57959 57960
all 57961
spec 34 34926 5791
spec 57962 34916 57963
spec 57958 41330 57964
subst 57948 57949 57788 57955 57965
refl 57944
law 57967
subst 57947 57943 57788 57966 57968
+ 57935 1
+ 17 50862
= 57970 57971
spec 31202 34926 31203
spec 57972 57938 57973
subst 57942 57944 57789 57969 57974
* 51 50995
* 17 50995
+ 57976 57977
* 51 57935
* 127 57935
+ 57979 57980
= 57981 1
+ 50995 57977
+ 57935 57980
= 57984 57970
= 57980 1
+ 69 49155
+ 436 49156
= 57988 1
+ 34916 49155
+ 2705 49156
= 57991 57057
refl 57990
law 57993
subst 57992 49155 41330 49161 57994
+ 1 49156
= 57988 57996
refl 57987
law 57998
subst 57997 69 34916 41828 57999
subst 57989 57990 57938 57995 58000
* 127 25
+ 436 341
= 58002 58003
spec 33190 5 33191
spec 58004 34926 58005
subst 57986 57987 57938 58001 58006
refl 57983
law 58008
subst 57985 57977 57938 58007 58009
+ 1 57980
= 57981 58011
= 57979 1
+ 248 57146
* 51 2700
+ 36898 58015
= 58016 1
+ 5 57146
+ 17 58015
= 58019 25
spec 56 34926 5791
refl 58018
law 58022
subst 58020 57146 34926 58021 58023
+ 1 58015
= 58016 58025
refl 58014
law 58027
subst 58026 248 5 51012 58028
subst 58017 58018 50995 58024 58029
spec 56531 34926 56532
subst 58013 58014 50995 58030 58031
refl 57978
law 58033
subst 58012 57976 50995 58032 58034
subst 57982 57983 57939 58010 58035
spec 33237 50995 33243
subst 57937 57978 57939 58036 58037
subst 57937 57939 57789 57975 58038
* 33118 43219
* 32578 50787
= 58041 33235
refl 58040
law 58043
subst 58042 43219 50995 51041 58044
* 1 50787
= 57778 58046
refl 57772
law 58048
subst 58047 183 33118 33295 58049
subst 57780 58040 57934 58045 58050
subst 57780 57934 57789 58039 58051
subst 57780 57789 57781 57933 58052
subst 57780 57781 51476 57786 58053
subst 57779 57772 51476 58054 58049
* 53524 1
= 58056 57654
= 1 57775
= 57775 1
* 599 386
* 58060 51476
* 606 648
* 58062 53524
* 1 53524
= 58063 58064
spec 27245 386 27246
refl 58061
law 58067
subst 58065 58060 51476 58066 58068
= 1 58063
* 58062 1
* 606 658
= 58071 58072
spec 43989 386 43990
spec 58073 51476 58074
subst 58070 58061 57773 58075 58068
subst 58059 58061 57605 58069 58076
refl 57773
law 58078
subst 58058 57773 57605 58077 58079
refl 57606
law 58081
subst 58057 57605 57773 58080 58082
subst 57777 51476 57772 58055 58083
* 50787 1
* 33106 58085
* 57778 2841
= 58086 58087
* 52666 59
* 655 27373
= 58089 58090
all 58091
* 47957 59
* 1053 70
= 58093 58094
all 58095
all 58096
spec 442 183 5791
spec 58097 599 58098
spec 58092 43219 58099
spec 58088 57637 58100
subst 57771 57774 57606 58084 58101
refl 57658
law 58103
subst 57770 57658 57606 58102 58104
refl 57652
law 58106
subst 57769 57606 57658 58105 58107
subst 57657 57660 57643 57767 58108
+ 57649 1
= 57650 58110
refl 57648
law 58112
subst 58111 57604 57607 5791 58113
subst 57651 57652 57643 58109 58114
+ 57630 1
* 53525 58116
+ 57649 57745
= 58117 58118
* 4949 8
+ 57620 57751
= 58120 58121
all 58122
spec 74 51477 5791
spec 58123 57638 58124
spec 58119 1 58125
subst 57646 57648 57643 58115 58126
mp 57644 57645 58127
intro 58128
mp 57636 57640 58129
intro 58130
mp 57628 5791 58131
intro 58132
gen 58133
mp 57610 57619 58134
intro 58135
dne 58136
mp 57603 5791 58137
intro 58138
gen 58139
mp 57529 57594 58140
intro 58141
dne 58142
mp 57526 5791 58143
intro 58144
gen 58145
mp 465 5791 58146
intro 58147
dne 58148
intro 58149
intro 58150
intro 58151
intro 58152
gen 58153
gen 58154
gen 58155
gen 58156
mp 488 57516 58157
intro 58158
* 2577 69
= 58160 1
* 127 83
* 127 69
* 142 58163
= 58164 1
* 127 34931
* 161 163
= 1 58167
spec 46740 70 46741
refl 438
law 58170
subst 58168 438 58166 58169 58171
= 58164 1092
= 58163 1
= 1 49162
= 49162 1
= 49162 70
refl 34931
law 58178
subst 58177 70 2136 41938 58179
subst 58176 57461 57329 57480 58180
subst 58175 34931 57329 58181 58179
* 17 64
= 57815 1
= 57824 59
refl 2937
law 58186
subst 58185 69 34916 41828 58187
* 2136 5
spec 42301 5 42302
* 70 5
= 57832 2136
refl 58191
law 58193
subst 58192 70 2136 41938 58194
= 1 57832
spec 34948 5 42313
subst 58196 58191 58183 58197 58194
subst 58184 58191 58189 58195 58198
subst 58184 58189 2937 58190 58199
subst 58184 2937 57329 58188 58200
= 58163 341
refl 83
law 58203
subst 58202 59 64 34941 58204
subst 58174 58183 57329 58201 58205
subst 58174 57329 34931 58182 58206
refl 58162
law 58208
subst 58173 83 34931 58207 58209
subst 58165 58166 438 58172 58210
spec 56448 59 56449
subst 58161 58162 438 58211 58212
gen 58213
gen 58214
gen 58215
gen 58216
mp 443 58159 58217
intro 58218
* 17 56997
s 58220
= 1369 58221
imp 58222 89
all 58223
imp 58224 89
s 59
* 6 58226
= 58227 429
spec 58223 58226 5791
s 64
* 208 58230
* 1 1
* 1 58232
s 58233
= 58231 58234
* 6 5
s 58236
* 35257 58237
= 58238 1
+ 58232 58233
+ 58232 58240
+ 58232 58241
+ 1 58242
+ 1 58243
+ 1 58244
+ 51 58245
+ 51 58246
* 208 208
* 208 58248
s 58249
* 6 6
* 6 58251
s 58252
= 1 58253
= 58253 1
+ 58246 51
+ 427 428
+ 427 58257
+ 427 58258
+ 5 58259
+ 5 58260
+ 5 58261
+ 51 58262
+ 58263 51
= 58264 1
+ 58245 51
+ 51 58266
+ 58262 51
+ 51 58268
= 58269 319
= 58268 1
+ 51 58244
+ 1 58272
spec 31115 58244 31117
+ 58244 51
+ 1 58275
+ 58261 51
+ 5 58277
= 58278 8
= 58277 1
+ 51 58243
+ 1 58281
spec 31115 58243 31117
+ 58243 51
+ 1 58284
+ 58260 51
+ 5 58286
= 58287 8
= 58286 1
+ 51 58242
+ 1 58290
spec 31115 58242 31117
+ 58242 51
+ 1 58293
+ 58259 51
+ 5 58295
= 58296 8
= 58295 1
+ 51 58241
+ 58232 58299
+ 427 319
+ 427 1
+ 51 58302
= 58301 58303
+ 56997 8
+ 56997 1
+ 5 58306
= 58305 58307
all 58308
spec 34 58232 5791
spec 58309 51 58310
spec 58304 58241 58311
+ 58241 51
+ 58232 58313
+ 58258 51
+ 427 58315
= 58316 58302
= 58315 1
+ 51 58240
+ 58232 58319
spec 58304 58240 58311
+ 58240 51
+ 58232 58322
+ 58257 51
+ 427 58324
= 58325 58302
= 58324 1
+ 51 58233
+ 58232 58328
spec 58304 58233 58311
+ 58233 51
+ 58232 58331
+ 428 51
+ 427 58333
= 58334 58302
+ 428 1
+ 1 428
= 58336 58337
spec 15 58233 5791
spec 58338 51 58339
refl 58332
law 58341
subst 58335 58331 58328 58340 58342
+ 58257 1
+ 427 58336
= 58344 58345
+ 56997 5
+ 58347 1
= 58348 58305
all 58349
spec 23 58232 5791
spec 58350 58233 58351
spec 58346 51 58352
subst 58327 58332 58329 58343 58353
subst 58327 58329 58319 58330 58354
refl 58323
law 58356
subst 58326 58322 58319 58355 58357
+ 58258 1
+ 427 58344
= 58359 58360
spec 58350 58240 58351
spec 58361 51 58362
subst 58318 58323 58320 58358 58363
subst 58318 58320 58299 58321 58364
refl 58314
law 58366
subst 58317 58313 58299 58365 58367
+ 58259 1
+ 427 58359
= 58369 58370
spec 58350 58241 58351
spec 58371 51 58372
subst 58298 58314 58300 58368 58373
subst 58298 58300 58290 58312 58374
refl 58294
law 58376
subst 58297 58293 58290 58375 58377
+ 58260 1
+ 5 58369
= 58379 58380
spec 22 58242 31139
spec 58381 51 58382
subst 58289 58294 58291 58378 58383
subst 58289 58291 58281 58292 58384
refl 58285
law 58386
subst 58288 58284 58281 58385 58387
+ 58261 1
+ 5 58379
= 58389 58390
spec 22 58243 31139
spec 58391 51 58392
subst 58280 58285 58282 58388 58393
subst 58280 58282 58272 58283 58394
refl 58276
law 58396
subst 58279 58275 58272 58395 58397
+ 58262 1
+ 5 58389
= 58399 58400
spec 22 58244 31139
spec 58401 51 58402
subst 58271 58276 58273 58398 58403
subst 58271 58273 58246 58274 58404
refl 58267
law 58406
subst 58270 58266 58246 58405 58407
+ 58263 1
+ 51 58399
= 58409 58410
spec 33158 58245 33159
spec 58411 51 58412
subst 58265 58267 58247 58408 58413
s 58246
= 1 58264
+ 58246 0
s 58417
+ 58263 0
s 58419
= 58420 208
add0 58246
law 58422
refl 58418
law 58424
subst 58421 58417 58246 58423 58425
addS 58246 0
law 58427
subst 58265 58418 58415 58426 58428
refl 58256
law 58430
subst 58416 58256 58415 58429 58431
= 58253 208
= 58252 1
+ 1 58232
+ 1 58435
+ 51 58436
* 319 58437
+ 5 427
+ 5 58439
+ 51 58440
* 33155 58441
= 58442 1
+ 1 58241
+ 58437 58444
+ 5 58258
+ 58441 58446
= 58447 1
+ 58436 58444
+ 51 58449
+ 58440 58446
+ 51 58451
= 58452 319
= 58451 1
+ 58435 58444
+ 1 58455
+ 58439 58446
+ 5 58457
= 58458 8
= 58457 1
+ 58232 58444
+ 1 58461
+ 427 58446
+ 5 58463
= 58464 8
+ 427 8
+ 5 58302
= 58466 58467
spec 58309 1 58310
spec 58468 58241 58469
refl 58462
law 58471
subst 58465 58461 58243 58470 58472
+ 58439 1
= 58474 58467
spec 22 58232 31139
spec 58475 58444 58476
subst 58460 58462 58244 58473 58477
refl 58456
law 58479
subst 58459 58455 58244 58478 58480
+ 58440 1
+ 5 58474
= 58482 58483
spec 22 58435 31139
spec 58484 58444 58485
subst 58454 58456 58245 58481 58486
refl 58450
law 58488
subst 58453 58449 58245 58487 58489
+ 58441 1
+ 51 58482
= 58491 58492
spec 33158 58436 33159
spec 58493 58444 58494
subst 58448 58450 58246 58490 58495
* 51 58437
* 1 58437
+ 58497 58498
* 51 58441
* 5 58441
+ 58500 58501
= 58502 1
+ 58437 58498
+ 58441 58501
= 58505 58491
= 58501 1
* 1 58436
+ 52 58508
* 5 58440
+ 55230 58510
= 58511 1
+ 1 58508
+ 5 58510
= 58514 8
= 58510 1
* 1 58435
+ 58232 58517
* 5 58439
+ 427 58519
= 58520 58302
* 5 8
+ 427 59
= 58522 58523
spec 73 1 55282
spec 58524 58232 58525
refl 58518
law 58527
subst 58521 58517 58240 58526 58528
spec 58524 58435 58525
subst 58516 58518 58241 58529 58530
refl 58513
law 58532
subst 58515 58508 58241 58531 58533
+ 1 58510
= 58511 58535
refl 58509
law 58537
subst 58536 52 1 55290 58538
subst 58512 58513 58444 58534 58539
spec 55297 58436 55298
subst 58507 58509 58444 58540 58541
refl 58504
law 58543
subst 58506 58498 58444 58542 58544
+ 1 58501
= 58502 58546
= 58500 1
* 51 58436
+ 33201 58549
* 51 58440
+ 33201 58551
= 58552 1
+ 51 58549
+ 51 58551
= 58555 319
= 58551 1
* 51 58435
+ 55 58558
* 51 58439
+ 248 58560
= 58561 1
+ 1 58558
+ 5 58560
= 58564 8
= 58560 1
* 51 58232
+ 55 58567
* 51 427
+ 248 58569
= 58570 1
+ 1 58567
+ 5 58569
= 58573 8
spec 56 58232 5791
refl 58572
law 58576
subst 58574 58567 58232 58575 58577
+ 1 58569
= 58570 58579
refl 58568
law 58581
subst 58580 55 1 33842 58582
subst 58571 58572 58435 58578 58583
spec 33226 1 33227
spec 33225 58232 58585
subst 58566 58568 58435 58584 58586
refl 58563
law 58588
subst 58565 58558 58435 58587 58589
+ 1 58560
= 58561 58591
refl 58559
law 58593
subst 58592 55 1 33842 58594
subst 58562 58563 58436 58590 58595
spec 33225 58435 58585
subst 58557 58559 58436 58596 58597
refl 58554
law 58599
subst 58556 58549 58436 58598 58600
+ 1 58551
= 58552 58602
refl 58550
law 58604
subst 58603 33201 51 33215 58605
subst 58553 58554 58437 58601 58606
spec 33222 58436 33228
subst 58548 58550 58437 58607 58608
refl 58499
law 58610
subst 58547 58497 58437 58609 58611
subst 58503 58504 58445 58545 58612
spec 33241 1 33242
spec 33240 58437 58614
subst 58443 58499 58445 58613 58615
subst 58443 58445 58246 58496 58616
* 319 58248
* 33155 58251
= 58619 33238
= 58251 1
* 319 319
* 33155 33155
= 58623 1
+ 319 58435
spec 33157 58435 57581
* 1 319
+ 33220 58627
* 51 33155
* 5 33155
+ 58629 58630
= 58631 1
+ 319 58627
+ 33155 58630
= 58634 33156
= 58630 1
+ 52 58232
+ 55230 427
+ 1 427
= 58638 58639
refl 58637
law 58641
subst 58640 52 1 55290 58642
spec 55297 1 55298
subst 58636 58637 58435 58643 58644
refl 58633
law 58646
subst 58635 58627 58435 58645 58647
+ 1 58630
= 58631 58649
= 58629 1
+ 33201 248
= 58652 1
+ 51 55
+ 51 248
= 58655 319
refl 58654
law 58657
subst 58656 55 1 33842 58658
+ 1 248
= 58652 58660
refl 33221
law 58662
subst 58661 33201 51 33215 58663
subst 58653 58654 319 58659 58664
spec 33222 1 33228
subst 58651 33221 319 58665 58666
refl 58628
law 58668
subst 58650 33220 319 58667 58669
subst 58632 58633 58625 58648 58670
spec 33240 319 58614
subst 58624 58628 58625 58671 58672
subst 58624 58625 58437 58626 58673
* 319 208
* 33155 6
= 58676 33238
refl 58675
law 58678
subst 58677 208 319 50307 58679
* 1 6
= 58251 58681
refl 58248
law 58683
subst 58682 208 319 50307 58684
subst 58621 58675 58622 58680 58685
subst 58621 58622 58437 58674 58686
refl 58618
law 58688
subst 58620 58248 58437 58687 58689
* 1 58251
= 58252 58691
refl 58249
law 58693
subst 58692 208 319 50307 58694
subst 58434 58618 58438 58690 58695
subst 58434 58438 58246 58617 58696
refl 58250
law 58698
subst 58433 58249 58246 58697 58699
subst 58255 58415 58256 58432 58700
subst 58255 58256 58247 58414 58701
subst 58254 58250 58247 58702 58699
+ 51 319
+ 51 58435
* 58704 58705
+ 51 33155
+ 51 58439
* 58707 58708
= 58709 1
+ 1 58444
+ 51 58711
+ 58705 58712
+ 5 58446
+ 51 58714
+ 58708 58715
= 58716 1
+ 58435 58712
+ 51 58718
+ 58439 58715
+ 51 58720
= 58721 319
= 58720 1
+ 58232 58712
+ 1 58724
+ 427 58715
+ 5 58726
= 58727 8
= 58726 1
+ 58232 58711
+ 51 58730
+ 427 58714
+ 51 58732
= 58733 319
= 58732 1
spec 58468 58444 58469
subst 58735 58462 58244 58473 58736
refl 58731
law 58738
subst 58734 58730 58244 58737 58739
spec 58304 58711 58311
subst 58729 58731 58272 58740 58741
refl 58725
law 58743
subst 58728 58724 58272 58742 58744
spec 58475 58712 58476
subst 58723 58725 58273 58745 58746
subst 58723 58273 58246 58274 58747
refl 58719
law 58749
subst 58722 58718 58246 58748 58750
+ 58708 1
+ 51 58474
= 58752 58753
spec 33158 58435 33159
spec 58754 58712 58755
subst 58717 58719 58247 58751 58756
* 51 58705
* 319 58705
+ 58758 58759
* 51 58708
* 33155 58708
+ 58761 58762
= 58763 1
+ 58705 58759
+ 58708 58762
= 58766 58752
= 58762 1
+ 1 58240
+ 58705 58769
+ 5 58257
+ 58708 58771
= 58772 1
+ 58435 58769
+ 51 58774
+ 58439 58771
+ 51 58776
= 58777 319
= 58776 1
+ 58232 58769
+ 1 58780
+ 427 58771
+ 5 58782
= 58783 8
spec 58468 58240 58469
refl 58781
law 58786
subst 58784 58780 58444 58785 58787
spec 58475 58769 58476
subst 58779 58781 58711 58788 58789
refl 58775
law 58791
subst 58778 58774 58711 58790 58792
spec 58754 58769 58755
subst 58773 58775 58712 58793 58794
* 1 58705
+ 58758 58796
* 5 58708
+ 58761 58798
= 58799 1
+ 58705 58796
+ 58708 58798
= 58802 58752
= 58798 1
+ 52 58517
+ 55230 58519
= 58806 1
+ 1 58517
+ 5 58519
= 58809 8
refl 58808
law 58811
subst 58810 58517 58240 58526 58812
+ 1 58519
= 58806 58814
refl 58805
law 58816
subst 58815 52 1 55290 58817
subst 58807 58808 58769 58813 58818
spec 55297 58435 55298
subst 58804 58805 58769 58819 58820
refl 58801
law 58822
subst 58803 58796 58769 58821 58823
+ 1 58798
= 58799 58825
= 58761 1
+ 33201 58558
+ 33201 58560
= 58829 1
+ 51 58558
+ 51 58560
= 58832 319
refl 58831
law 58834
subst 58833 58558 58435 58587 58835
= 58829 58591
refl 58828
law 58838
subst 58837 33201 51 33215 58839
subst 58830 58831 58705 58836 58840
spec 33222 58435 33228
subst 58827 58828 58705 58841 58842
refl 58797
law 58844
subst 58826 58758 58705 58843 58845
subst 58800 58801 58770 58824 58846
spec 33240 58705 58614
subst 58768 58797 58770 58847 58848
subst 58768 58770 58712 58795 58849
refl 58765
law 58851
subst 58767 58759 58712 58850 58852
+ 1 58762
= 58763 58854
refl 58760
law 58856
subst 58855 58758 58705 58843 58857
subst 58764 58765 58713 58853 58858
* 58707 1
+ 55 33238
= 58860 58861
spec 33241 319 33242
spec 58862 58705 58863
subst 58710 58760 58713 58859 58864
subst 58710 58713 58247 58757 58865
* 208 1
s 58867
* 58704 58868
* 58707 58237
= 58870 58860
= 58237 1
+ 58435 51
+ 58439 51
= 58874 1
+ 51 58232
+ 1 58876
spec 31115 58232 31117
+ 58232 51
+ 1 58879
+ 427 51
+ 5 58881
= 58882 8
= 58302 58639
spec 15 58232 5791
spec 58884 51 58885
refl 58880
law 58887
subst 58883 58879 58876 58886 58888
spec 58475 51 58476
subst 58875 58880 58877 58889 58890
subst 58875 58877 58705 58878 58891
s 58435
= 1 58874
+ 58435 0
s 58895
+ 58439 0
s 58897
= 58898 208
add0 58435
law 58900
refl 58896
law 58902
subst 58899 58895 58435 58901 58903
addS 58435 0
law 58905
subst 58875 58896 58893 58904 58906
refl 58873
law 58908
subst 58894 58873 58893 58907 58909
= 58237 208
= 58236 1
* 319 1
* 33155 5
= 58914 1
+ 55 58232
+ 248 427
= 58917 58639
refl 58916
law 58919
subst 58918 55 1 33842 58920
spec 33240 1 58614
subst 58915 58916 58435 58921 58922
= 58236 64
refl 58867
law 58925
subst 58924 208 319 50307 58926
subst 58912 58913 58435 58923 58927
refl 58868
law 58929
subst 58911 58867 58435 58928 58930
subst 58872 58893 58873 58910 58931
subst 58872 58873 58705 58892 58932
refl 58869
law 58934
subst 58871 58868 58705 58933 58935
* 1 58237
= 58238 58937
s 208
= 35257 1
+ 319 51
+ 33155 51
= 58942 1
+ 51 3950
+ 51 50285
= 58945 319
refl 58944
law 58947
subst 58946 3950 319 50284 58948
spec 33157 51 57581
subst 58943 58944 58704 58949 58950
s 319
= 1 58942
+ 319 0
s 58954
+ 33155 0
s 58956
= 58957 208
add0 319
law 58959
refl 58955
law 58961
subst 58958 58954 319 58960 58962
addS 319 0
law 58964
subst 58943 58955 58952 58963 58965
refl 58941
law 58967
subst 58953 58941 58952 58966 58968
= 35257 208
refl 58939
law 58971
subst 58970 208 319 50307 58972
subst 58940 58952 58941 58969 58973
subst 58940 58941 58704 58951 58974
* 58939 58868
refl 58976
law 58977
subst 58938 58939 58704 58975 58978
subst 58239 58869 58706 58936 58979
subst 58239 58706 58247 58866 58980
subst 58239 58247 58250 58703 58981
subst 58235 208 5 45249 58982
mp 58228 58229 58983
intro 58984
mp 58225 5791 58985
intro 58986
gen 58987
mp 211 45242 58988
intro 58989
dne 58990
intro 58991
gen 58992
mp 435 58219 58993
intro 58994
spec 213 1 5791
mp 207 58996 36570
intro 58997
gen 58998
mp 426 58995 58999
intro 59000
imp 413 89
all 59002
= 53903 17
imp 59004 89
all 59005
imp 59006 89
imp 59007 89
imp 703 59008
imp 59009 89
imp 59010 89
all 59011
imp 59012 89
* 208 5
spec 403 59014 5791
spec 59013 17 59015
imp 711 89
all 59017
imp 59018 89
spec 59017 1 5791
imp 53910 711
* 468 1
+ 59022 5
= 59023 599
imp 59024 89
all 59025
imp 59026 89
imp 59027 89
imp 51212 59028
imp 59029 89
imp 59030 51221
all 59031
= 406 606
imp 59033 89
all 59034
imp 59035 89
imp 59036 89
imp 272 59037
imp 59038 89
= 606 274
imp 59040 89
all 59041
imp 59042 89
imp 59043 89
imp 272 59044
imp 59045 89
imp 59039 59046
all 59047
all 59048
spec 417 127 5791
spec 59049 17 59050
spec 59032 5 59051
spec 59021 1 59052
mp 413 59053 5791
mp 281 59020 59054
intro 59055
mp 59019 5791 59056
intro 59057
gen 59058
mp 59003 59016 59059
intro 59060
dne 59061
gen 59062
gen 59063
gen 59064
mp 424 59001 59065
intro 59066
mp 412 5791 54045
intro 59068
dne 59069
mp 272 5791 59070
mp 410 5791 5791
intro 59072
intro 59073
mp 412 5791 59074
intro 59075
dne 59076
spec 551 1 5791
= 1 54058
subst 59079 406 142 5791 54066
subst 20115 406 274 54067 59080
mp 275 59078 59081
intro 59082
mp 553 5791 59083
intro 59084
gen 59085
mp 409 59077 59086
intro 59087
dne 59088
mp 278 59071 59089
intro 59090
intro 59091
gen 59092
gen 59093
gen 59094
gen 59095
mp 418 59067 59096
intro 59097
= 392 183
imp 59099 89
all 59100
imp 59101 89
imp 59102 89
imp 390 59103
imp 59104 89
imp 59105 89
all 59106
imp 59107 89
imp 402 59108
all 59109
= 45254 0
imp 59111 89
all 59112
imp 59113 89
imp 59114 89
imp 45253 59115
imp 59116 89
imp 59117 89
all 59118
imp 59119 89
ind 402
+ 58 0
= 59122 0
imp 59123 89
all 59124
imp 59125 89
imp 59126 89
imp 323 59127
imp 59128 89
spec 59118 0 5791
mp 323 5791 57531
* 208 0
+ 59132 0
= 59133 0
spec 59124 0 5791
* 6 0
+ 59136 0
= 59137 1
mul0 208
law 59139
add0 59132
law 59141
subst 59138 59132 0 59140 59142
mp 59134 59135 59143
intro 59144
mp 59126 59131 59145
intro 59146
mp 59129 59130 59147
intro 59148
mp 59120 59121 59149
+ 658 5
= 59151 386
imp 59152 89
all 59153
imp 59154 89
imp 59155 89
imp 42473 59156
imp 59157 89
imp 59158 89
all 59159
imp 59160 89
mp 396 5791 5791
intro 59162
intro 59163
mp 398 5791 59164
intro 59165
dne 59166
+ 49615 5
= 59168 648
imp 59169 89
all 59170
imp 59171 89
imp 59172 89
imp 45280 59173
imp 59174 89
imp 59175 89
all 59176
imp 59177 89
= 6 386
imp 59179 89
= 51420 648
imp 59181 89
all 59182
imp 59183 89
+ 658 183
= 59185 386
imp 59186 89
all 59187
imp 59188 89
imp 59189 89
imp 59184 59190
imp 59191 89
spec 59176 6 5791
imp 57560 89
= 51425 5
imp 59195 89
all 59196
imp 59197 89
imp 59194 59198
imp 36522 59199
spec 225 6 5791
spec 59200 386 59201
mp 53289 59202 5791
mp 59180 59203 5791
mp 59184 5791 59204
+ 391 6
= 59206 183
spec 59187 1 5791
+ 655 183
= 59209 1
s 392
s 54088
= 59212 208
refl 59211
law 59214
subst 59213 392 17 5791 59215
addS 391 5
law 59217
subst 59210 59211 183 59216 59218
mp 59207 59208 59219
intro 59220
mp 59189 59205 59221
intro 59222
mp 59192 59193 59223
intro 59224
mp 59178 5791 59225
intro 59226
+ 658 0
= 59228 386
imp 59229 89
all 59230
imp 59231 89
imp 59232 89
imp 39751 59233
imp 59234 89
spec 59176 0 5791
spec 323 127 5791
mp 39751 5791 59237
* 386 208
+ 59239 0
= 59240 183
spec 59230 208 5791
+ 54503 0
= 59243 1
+ 391 386
= 54349 1
+ 64 1
+ 64 183
= 59247 59248
= 1 648
= 1 183
refl 6
law 59252
subst 59251 6 386 5791 59253
refl 386
law 59255
subst 59250 386 6 59254 59256
+ 58 6
refl 59258
law 59259
subst 59249 6 386 59257 59260
subst 59246 59206 183 59219 59261
mulS 386 1
law 59263
add0 59239
law 59265
subst 59244 59239 59245 59264 59266
subst 59244 59245 183 59262 59267
mp 59241 59242 59268
intro 59269
mp 59232 59238 59270
intro 59271
mp 59235 59236 59272
intro 59273
mp 59178 5791 59274
intro 59275
mp 59180 59227 59276
intro 59277
dne 59278
mp 59178 5791 59279
intro 59280
gen 59281
mp 395 59167 59282
intro 59283
dne 59284
intro 59285
mp 398 5791 54241
intro 59287
dne 59288
mp 390 59286 59289
mp 59161 5791 59290
intro 59291
gen 59292
mp 401 5791 59293
intro 59294
dne 59295
intro 59296
gen 59297
mp 59110 59150 59298
gen 59299
mp 404 59098 59300
intro 59301
= 8 386
imp 59303 89
all 59304
imp 59305 89
imp 59306 371
imp 332 59307
all 59308
imp 59309 375
imp 59310 89
imp 59311 89
imp 332 59312
imp 59313 89
imp 59314 89
all 59315
imp 59316 89
imp 383 59317
all 59318
imp 2340 371
imp 332 59320
all 59321
imp 59322 215
imp 59323 89
imp 59324 89
imp 332 59325
imp 59326 89
imp 59327 89
all 59328
imp 59329 89
ind 383
= 59 183
imp 59332 89
all 59333
imp 59334 89
imp 2340 59335
imp 332 59336
all 59337
imp 117 89
imp 59338 59339
imp 59340 89
imp 59341 89
imp 323 59342
imp 59343 89
spec 59328 208 5791
= 319 0
imp 59346 89
all 59347
imp 59348 89
spec 196 0 5791
spec 29780 1 29781
spec 29779 0 59351
mp 332 59352 5791
mp 2340 59353 5791
mp 59349 59350 59354
intro 59355
dne 59356
intro 59357
intro 59358
gen 59359
mp 59338 5791 59360
mp 117 59361 53885
intro 59362
mp 59341 59131 59363
intro 59364
mp 59344 59345 59365
intro 59366
mp 59330 59331 59367
= 8 648
imp 59369 89
all 59370
imp 59371 89
imp 59372 371
imp 332 59373
all 59374
imp 722 89
imp 59375 59376
imp 59377 89
imp 59378 89
imp 332 59379
imp 59380 89
imp 59381 89
all 59382
imp 59383 89
* 5 183
= 319 59385
imp 59386 89
all 59387
imp 59388 89
* 17 386
= 59 59390
imp 59391 89
all 59392
imp 59393 89
imp 59306 59394
imp 332 59395
all 59396
= 128 59385
imp 59398 89
all 59399
imp 59400 89
imp 59401 89
imp 59397 59402
imp 59403 89
imp 59404 89
imp 59389 59405
imp 59406 89
spec 59382 58681 5791
spec 338 6 35228
mp 332 59409 5791
spec 323 5 5791
mp 43473 59410 59411
mp 59389 5791 59412
imp 59251 89
spec 41839 183 41841
imp 451 503
imp 332 59416
spec 59417 1 5791
mp 332 59418 5791
spec 354 17 42474
spec 224 183 54594
mp 59306 59421 5791
mp 59414 59422 5791
mp 390 59420 59423
mp 367 59419 59424
mp 371 59415 59425
mp 59394 5791 59426
intro 59427
= 64 59385
spec 59392 5 5791
= 2136 59390
subst 4088 1 183 5791 16663
* 1 386
= 391 59433
spec 66 183 5791
spec 59434 5 59435
subst 59431 183 1 59432 59436
mp 59429 59430 59437
intro 59438
mp 59394 5791 59439
intro 59440
mp 59414 59428 59441
intro 59442
dne 59443
intro 59444
intro 59445
gen 59446
mp 59397 5791 59447
= 8 59385
imp 59449 89
all 59450
imp 59451 89
spec 36605 1 36606
spec 54738 58681 59453
mp 136 59454 5791
spec 362 1 5791
spec 361 6 59456
mp 43473 59457 59411
mp 59452 59455 59458
mp 59401 59448 59459
intro 59460
mp 59404 59413 59461
intro 59462
mp 59407 59408 59463
intro 59464
intro 59465
mp 136 5791 5791
intro 59467
intro 59468
mp 376 5791 59469
intro 59470
dne 59471
mp 136 59466 59472
intro 59473
mp 374 5791 5791
intro 59475
intro 59476
mp 376 5791 59477
intro 59478
dne 59479
mp 374 59474 59480
intro 59481
mp 377 5791 5791
intro 59483
intro 59484
mp 379 5791 59485
intro 59486
dne 59487
mp 377 59482 59488
intro 59489
mp 379 5791 53255
intro 59491
dne 59492
mp 332 59490 59493
intro 59494
mp 380 59495 5791
mp 59384 5791 59496
intro 59497
gen 59498
mp 382 5791 59499
intro 59500
dne 59501
intro 59502
gen 59503
mp 59319 59368 59504
gen 59505
mp 385 59302 59506
intro 59507
+ 33174 1
= 59509 69
imp 59510 89
all 59511
imp 59512 89
= 25 33174
imp 59514 89
all 59515
imp 59516 89
= 128 33176
imp 59518 89
all 59519
imp 59520 89
+ 33176 1
= 59522 5
imp 59523 89
all 59524
imp 59525 89
imp 59526 136
imp 59521 59527
spec 54739 55230 54740
spec 59528 59 59529
= 5 55230
spec 54597 55230 54598
= 1 33174
refl 55230
law 59534
subst 59533 55230 5 47209 59535
mp 59531 59532 59536
mp 59517 59530 59537
= 59522 163
imp 59539 89
all 59540
imp 59541 89
imp 332 59542
imp 42358 59543
= 162 2483
imp 59545 89
all 59546
imp 59547 89
imp 123 59548
imp 54778 59549
all 59550
= 42869 163
imp 59552 89
all 59553
imp 59554 89
imp 123 59555
imp 43182 59556
all 59557
all 59558
spec 172 5 5791
spec 59559 5 59560
spec 59551 51 59561
spec 59544 1 59562
mp 42355 59563 42380
mp 332 59564 5791
mp 59513 59538 59565
intro 59566
gen 59567
gen 59568
mp 363 59508 59569
intro 59570
+ 33273 1
= 59572 50285
imp 59573 89
all 59574
imp 59575 89
= 33362 18
imp 59577 89
all 59578
imp 59579 89
imp 59580 2101
all 59581
spec 181 5 5791
spec 59582 1 59583
spec 179 51 59584
= 184 50285
imp 59586 89
all 59587
imp 59588 89
= 59572 183
imp 59590 89
all 59591
imp 59592 89
+ 32381 1
= 59594 386
imp 59595 89
all 59596
imp 59597 89
= 59594 5
imp 59599 89
all 59600
imp 59601 89
imp 36522 59602
imp 59598 59603
+ 32543 1
= 59605 17
imp 59606 89
all 59607
imp 59608 89
= 59605 5
imp 59610 89
all 59611
imp 59612 89
imp 123 59613
imp 59609 59614
all 59615
spec 140 50285 5791
spec 59616 6 59617
spec 59604 3950 59618
= 50285 6
imp 57563 59602
spec 125 50285 5791
spec 59621 6 59622
subst 59251 6 33155 57574 59253
subst 57563 33155 6 59624 57561
mp 59620 59623 59625
mp 59593 59619 59626
= 7 50285
imp 59628 89
all 59629
imp 59630 89
imp 201 36522
imp 43194 59632
spec 48150 208 48151
spec 59633 3950 59634
mp 188 59635 5791
= 208 3950
spec 50278 3950 50279
subst 50286 3950 319 50284 50298
subst 50277 319 3950 59639 50307
mp 59637 59638 59640
mp 59631 59636 59641
mp 59589 59627 59642
mp 59576 59585 59643
intro 59644
gen 59645
gen 59646
mp 356 59571 59647
intro 59648
= 1092 436
imp 59650 89
all 59651
imp 59652 89
* 127 64
= 59654 69
spec 59651 64 5791
* 142 34916
= 59657 1
* 341 5
* 2483 17
= 59660 2136
refl 59659
law 59662
subst 59661 341 17 5791 59663
= 1 59660
spec 41379 5 41385
subst 59665 59659 59654 59666 59663
subst 59658 59659 69 59664 59667
mp 59655 59656 59668
intro 59669
mp 59653 5791 59670
intro 59671
gen 59672
mp 344 5791 59673
intro 59674
dne 59675
intro 59676
gen 59677
gen 59678
gen 59679
mp 353 59649 59680
intro 59681
+ 33201 1
= 59683 69
imp 59684 89
all 59685
imp 59686 89
= 319 33201
imp 59688 89
all 59689
imp 59690 89
= 59683 5
imp 59692 89
all 59693
imp 59694 89
imp 59695 332
imp 59691 59696
spec 29780 33201 29781
spec 59697 59 59698
= 51 33201
= 51 1
imp 59701 332
spec 125 51 5791
spec 59702 33201 59703
= 1 33201
refl 33201
law 59706
subst 59705 33201 51 33215 59707
mp 59700 59704 59708
mp 59691 59699 59709
= 59683 163
imp 59711 89
all 59712
imp 59713 89
imp 332 59714
imp 580 59715
= 54785 2483
imp 59717 89
all 59718
imp 59719 89
imp 123 59720
imp 447 59721
all 59722
spec 54800 5 54801
spec 59723 51 59724
spec 59716 1 59725
mp 328 59726 5791
mp 332 59727 5791
mp 59687 59710 59728
intro 59729
intro 59730
gen 59731
gen 59732
mp 340 59682 59733
intro 59734
gen 43479
mp 324 59735 59736
intro 59737
s 34920
+ 59739 1
= 59740 288
imp 59741 89
all 59742
imp 59743 89
+ 293 34920
= 51 59745
imp 59746 89
all 59747
imp 59748 89
imp 59749 89
imp 59744 59750
imp 59751 89
imp 52032 59752
imp 266 59753
all 59754
all 59755
imp 59756 52044
imp 59757 89
imp 59758 89
imp 52025 59759
imp 59760 89
imp 59761 89
all 59762
imp 59763 89
spec 315 51 5791
+ 50873 1
= 59766 52084
imp 59767 89
all 59768
imp 59769 89
+ 52089 34926
= 51 59771
imp 59772 89
all 59773
imp 59774 89
imp 59775 89
imp 59770 59776
imp 59777 89
imp 52082 59778
imp 266 59779
all 59780
all 59781
imp 59782 52102
imp 59783 89
imp 59784 89
imp 52067 59785
imp 59786 89
spec 59762 51 5791
mp 59782 5791 52203
mp 52067 59789 52175
intro 59790
mp 59784 52176 59791
intro 59792
mp 59787 59788 59793
intro 59794
mp 59764 59765 59795
intro 59796
gen 59797
mp 318 59738 59798
intro 59799
imp 132 89
= 236 235
= 235 46705
imp 59803 42510
imp 57536 59804
= 46705 236
imp 59806 2319
imp 2101 59807
all 59808
spec 241 5 5791
spec 59809 17 59810
spec 59805 1 59811
imp 59376 451
spec 221 17 5791
spec 59813 5 59814
mp 59801 59815 5791
mp 462 59812 59816
* 127 6
= 1 59818
refl 235
law 59820
subst 59819 235 236 5791 59821
mp 59802 59817 59822
subst 1123 5 17 59823 17882
mp 37 5791 59824
intro 59825
= 46705 235
imp 59827 28321
imp 147 59828
* 142 208
= 59830 236
imp 59831 36802
imp 36602 59832
all 59833
spec 241 17 5791
spec 59834 5 59835
spec 59829 1 59836
mp 132 59837 5791
mp 237 59838 5791
mp 37 5791 59839
intro 59840
mp 59801 59826 59841
intro 59842
dne 59843
intro 59844
gen 59845
gen 59846
gen 59847
mp 245 59800 59848
intro 59849
= 58681 0
= 142 143
= 1 36419
refl 33281
law 59854
subst 59853 33281 127 42832 59855
subst 59852 0 1 26511 59856
subst 20235 128 17 5791 59857
intro 59858
= 59247 0
= 55822 0
imp 59861 206
spec 233 64 5791
spec 59862 1 59863
+ 34916 5
= 59865 1
= 1 59385
mulS 1 5
law 59868
refl 58681
law 59870
subst 59867 58681 59247 59869 59871
subst 59866 58681 0 5791 59872
mp 59860 59864 59873
mp 206 59859 59874
intro 59875
+ 59818 58681
+ 59818 0
= 59877 59878
+ 1 59385
= 59880 17889
= 59385 0
imp 59881 59882
+ 1 59390
= 59884 13
= 59390 5
imp 59885 59886
all 59887
spec 46 58681 5791
spec 59888 0 59889
spec 59883 59818 59890
* 142 183
+ 59892 59385
= 59893 1
* 128 6
* 28144 183
= 59896 1
* 17 6
* 127 183
= 59899 1
+ 59892 0
= 1 59901
add0 59818
law 59903
refl 59878
law 59905
subst 59902 59878 59818 59904 59906
= 1 59892
refl 59818
law 59909
subst 59908 59818 59898 5791 59910
subst 59900 59818 59878 59907 59911
* 1 183
= 59896 59913
refl 59895
law 59915
subst 59914 128 17 5791 59916
subst 59897 59898 59878 59912 59917
+ 34926 127
+ 64 59919
+ 1 59920
= 1 59896
* 3878 33155
* 33880 33118
= 59924 1
+ 1 64
+ 59926 59919
+ 57792 1
+ 5 55822
= 59928 59929
spec 22 64 31139
spec 59930 59919 59931
* 1 33155
* 127 33155
+ 59933 59934
* 5 33118
* 142 33118
+ 59936 59937
= 59938 1
+ 59926 59934
+ 57792 59937
= 59941 59928
= 59937 1
+ 127 34926
spec 27341 34926 27342
+ 33176 163
+ 41884 161
= 59947 1
+ 127 163
+ 142 161
= 59950 143
refl 59949
law 59952
subst 59951 163 34926 46734 59953
= 59947 51010
spec 53 127 5791
refl 59946
law 59957
subst 59955 33176 127 59956 59958
subst 59948 59949 59944 59954 59959
* 142 319
+ 41884 1092
= 59961 59962
spec 57859 51 57860
spec 59963 5 59964
subst 59943 59946 59944 59960 59965
subst 59943 59944 59919 59945 59966
refl 59940
law 59968
subst 59942 59934 59919 59967 59969
+ 1 59937
= 59938 59971
= 59936 1
+ 52 64
+ 55230 34916
+ 1 34916
= 59975 59976
refl 59974
law 59978
subst 59977 52 1 55290 59979
spec 55297 5 55298
subst 59973 59974 59926 59980 59981
refl 59935
law 59983
subst 59972 59933 59926 59982 59984
subst 59939 59940 59927 59970 59985
* 33880 1
+ 59 1092
= 59987 59988
spec 79 127 55308
spec 59989 33155 59990
subst 59925 59935 59927 59986 59991
subst 59925 59927 59921 59932 59992
* 3878 6
* 33880 183
= 59995 59987
refl 59994
law 59997
subst 59996 6 33155 57574 59998
spec 27341 1 27342
subst 59914 128 3878 60000 59916
subst 59897 59994 59923 59999 60001
subst 59897 59923 59921 59993 60002
subst 59922 59895 59921 60003 59916
+ 59919 59926
+ 2700 142
+ 60006 57792
= 60007 1
+ 64 127
+ 1 60009
+ 34926 60010
+ 34916 142
+ 5 60012
+ 2700 60013
= 60014 1
+ 34926 60009
+ 1 60016
+ 2700 60012
+ 5 60018
= 60019 8
+ 2700 55822
+ 34916 50862
= 60021 60022
spec 57962 64 57963
spec 60023 127 60024
refl 60017
law 60026
subst 60020 60016 59920 60025 60027
spec 57962 1 57963
spec 57031 60009 60029
subst 60015 60017 59921 60028 60030
+ 127 59926
+ 34926 60032
+ 142 57792
+ 2700 60034
= 60035 50862
= 60034 1
+ 127 64
+ 1 60038
+ 142 34916
+ 5 60040
= 60041 8
spec 27341 64 27342
refl 60039
law 60044
subst 60042 60038 60009 60043 60045
spec 33314 64 38219
subst 60037 60039 60010 60046 60047
refl 60033
law 60049
subst 60036 60032 60010 60048 60050
+ 60006 1
+ 2700 143
= 60052 60053
+ 884 5
+ 60055 1
= 60056 57959
all 60057
spec 23 34926 5791
spec 60058 127 60059
spec 60054 59926 60060
subst 60008 60033 60011 60051 60061
subst 60008 60011 59921 60031 60062
+ 59919 58681
+ 60006 59385
= 60065 60052
= 59385 1
= 59385 59
subst 60068 6 33155 57574 59871
subst 60067 59933 59926 59982 60069
refl 60064
law 60071
subst 60066 58681 59926 60070 60072
= 59893 59880
= 59892 1
= 59892 1092
subst 60076 6 33155 57574 59910
subst 60075 59934 59919 59967 60077
refl 59877
law 60079
subst 60074 59818 59919 60078 60080
subst 59894 60064 60005 60073 60081
subst 59894 60005 59921 60063 60082
subst 59894 59921 59895 60004 60083
subst 59894 59895 59878 59918 60084
mp 59879 59891 60085
mp 59851 59876 60086
mp 28321 5791 60087
intro 60088
gen 60089
mp 131 5791 60090
intro 60091
dne 60092
intro 60093
intro 60094
gen 60095
gen 60096
gen 60097
mp 242 59850 60098
intro 60099
+ 5 208
= 60101 0
= 208 0
imp 60102 60103
imp 232 60104
all 60105
= 17889 0
imp 60107 2185
ind 232
mp 60108 60109 36881
= 9 0
nz 8
law 60112
= 27553 1
+ 17 6
= 1 60115
addS 5 1
law 60117
refl 60101
law 60119
subst 60116 60101 9 60118 60120
subst 60114 60101 0 5791 60121
mp 60111 60113 60122
intro 60123
dne 60124
intro 60125
intro 60126
gen 60127
mp 60106 60110 60128
gen 60129
mp 234 60100 60130
intro 60131
spec 48150 1 48151
spec 36524 5 60133
spec 51693 1 51694
mp 123 60135 5791
mp 202 60136 5791
mp 201 60134 60137
mp 219 60138 5791
mp 52180 52181 60139
intro 60140
dne 60141
intro 60142
intro 60143
gen 60144
gen 60145
mp 230 60132 60146
intro 60147
mp 207 58996 5791
spec 1006 1 5791
= 28198 1
= 1 148
refl 150
law 60153
subst 60152 150 17 5791 60154
subst 1243 17 150 60155 16235
= 28198 143
+ 51 3878
+ 127 208
+ 142 6
= 1 60160
= 60160 1
+ 142 33155
= 60163 1
+ 51 28144
= 60165 319
refl 33310
law 60167
subst 60166 128 3878 60000 60168
spec 32556 1 32557
subst 60164 33310 60158 60169 60170
= 60160 143
refl 60159
law 60173
subst 60172 208 319 50307 60174
subst 60162 33309 60158 60171 60175
subst 60161 60159 60158 60176 60174
+ 32578 1
+ 32552 5
= 60179 1
+ 32552 1
= 60181 32555
spec 33158 127 33159
spec 60182 1 60183
subst 60180 33310 60158 60169 60184
= 28198 13
refl 752
law 60187
subst 60186 386 32578 51037 60188
subst 60151 60178 60158 60185 60189
subst 60151 60158 60159 60177 60190
subst 60157 208 5 45249 60191
subst 60151 150 17 60156 60192
mp 3104 60150 60193
intro 60194
mp 1008 5791 60195
intro 60196
gen 60197
mp 211 60149 60198
intro 60199
dne 60200
mp 3107 5791 60201
intro 60202
= 127 128
subst 60204 0 1 26511 47244
subst 19602 25 5 5791 60205
mp 37 5791 60206
intro 60207
dne 60208
mp 3107 5791 60209
intro 60210
mp 207 60203 60211
intro 60212
dne 60213
mp 3107 5791 60214
intro 60215
gen 60216
mp 122 5791 60217
intro 60218
dne 60219
intro 60220
intro 60221
gen 60222
gen 60223
mp 226 60148 60224
intro 60225
imp 201 89
= 8 183
imp 60228 89
all 60229
imp 60230 89
imp 60227 60231
all 60232
imp 221 60233
all 60234
imp 112 89
imp 60236 2340
all 60237
ind 221
mp 112 5791 36617
intro 60240
dne 60241
intro 60242
gen 60243
mp 60238 60239 60244
spec 190 1 5791
spec 189 17 60246
spec 59813 1 5791
imp 722 43162
spec 190 17 5791
spec 60249 1 60250
mp 136 60251 5791
subst 32368 208 5 45249 60252
mp 3107 5791 60253
intro 60254
mp 375 60248 60255
mp 367 60247 60256
subst 59372 208 5 45249 60257
mp 42389 5791 60258
intro 60259
gen 60260
mp 211 60149 60261
intro 60262
dne 60263
mp 60231 5791 60264
intro 60265
spec 112 6 5791
subst 59306 0 1 26511 60267
mp 60231 5791 60268
intro 60269
mp 207 60266 60270
intro 60271
dne 60272
intro 60273
gen 60274
intro 60275
gen 60276
mp 60235 60245 60277
mp 222 60226 60278
intro 60279
imp 60103 89
= 6 208
imp 60282 89
all 60283
imp 60284 89
imp 60281 60285
imp 213 60286
all 60287
= 0 208
imp 60289 89
all 60290
imp 60291 89
imp 2194 60292
ind 213
dne 45888
intro 60295
mp 60293 60294 60296
= 208 208
spec 60283 1 5791
refl 208
law 60300
mp 60298 60299 60301
intro 60302
intro 60303
intro 60304
gen 60305
mp 60288 60297 60306
mp 214 60280 60307
intro 60308
mp 201 60134 5791
spec 124 5 26403
subst 1123 5 1 5791 17882
mp 4088 60311 60312
mp 219 60310 60313
mp 52180 52181 60314
intro 60315
intro 60316
gen 60317
gen 60318
mp 205 60309 60319
intro 60320
nz 1
law 60322
= 60101 30087
+ 1 6
= 60325 17889
= 6 0
imp 60326 60327
= 30026 13
= 183 5
imp 60329 60330
all 60331
spec 46 208 5791
spec 60332 0 60333
spec 60328 5 60334
= 60115 1
= 1 33279
refl 30087
law 60338
subst 60337 30087 5 43875 60339
subst 57546 5 30087 60340 5791
+ 17 33155
= 60342 1
spec 31126 1 31132
subst 60343 31114 57543 57553 60344
= 60115 25
subst 60346 208 319 50307 60120
subst 60336 31113 57543 60345 60347
subst 60336 57543 7 57579 60348
subst 60336 7 30087 60341 60349
mp 60324 60335 60350
mp 60103 60323 60351
mp 89 5791 60352
intro 60353
gen 60354
mp 194 5791 60355
intro 60356
dne 60357
intro 60358
gen 60359
mp 197 60321 60360
intro 60361
spec 43192 1 5791
= 28121 208
= 1 150
refl 25
law 60366
subst 60365 25 5 5791 60367
subst 1123 5 25 60368 17882
+ 51 42
= 1 4236
= 4236 1
+ 42 51
+ 28541 51
= 60374 1
+ 1 33118
spec 31115 17 31117
+ 1 33273
+ 5 32381
= 60379 8
refl 60378
law 60381
subst 60380 33273 33118 33276 60382
+ 28541 1
= 60384 31128
spec 22 17 31139
spec 60385 51 60386
subst 60375 60378 60376 60383 60387
subst 60375 60376 60370 60377 60388
s 42
= 1 60374
+ 42 0
s 60392
+ 28541 0
s 60394
= 60395 208
add0 42
law 60397
refl 60393
law 60399
subst 60396 60392 42 60398 60400
addS 42 0
law 60402
subst 60375 60393 60390 60401 60403
refl 60373
law 60405
subst 60391 60373 60390 60404 60406
= 4236 208
refl 28245
law 60409
subst 60408 25 42 44339 60410
subst 60372 60390 60373 60407 60411
subst 60372 60373 60370 60389 60412
subst 60371 28245 60370 60413 60410
+ 32578 5
= 60415 1
+ 51 150
= 60417 319
refl 31125
law 60419
subst 60418 25 42 44339 60420
= 60178 33310
spec 33158 17 33159
spec 60422 1 60423
subst 60416 31125 60370 60421 60424
= 28121 13
refl 184
law 60427
subst 60426 183 33118 33295 60428
subst 28250 57554 60370 60425 60429
subst 28250 60370 28245 60414 60430
subst 60364 25 5 60369 60431
mp 185 60363 60432
intro 60433
mp 43194 5791 60434
intro 60435
gen 60436
mp 122 5791 60437
intro 60438
dne 60439
intro 60440
gen 60441
gen 60442
mp 191 60362 60443
intro 60444
spec 145 1 5791
+ 128 5
= 60447 18
= 33362 128
= 28144 127
imp 60449 60450
= 52827 8
= 3327 5
imp 60452 60453
all 60454
spec 40 128 5791
spec 60455 17 60456
spec 60451 5 60457
+ 28144 17
= 60459 1
+ 1 28541
+ 148 5
= 1 60462
= 60462 1
+ 28717 5
= 60465 1
+ 5 3878
spec 32 127 31222
+ 17 28144
= 60469 25
refl 31128
law 60471
subst 60470 128 3878 60000 60472
+ 28717 1
= 60474 37977
spec 31202 127 31203
spec 60475 1 60476
subst 60466 31128 60467 60473 60477
subst 60466 60467 60461 60468 60478
= 60462 13
refl 174
law 60481
subst 60480 150 28541 44611 60482
subst 60464 60384 60461 60479 60483
subst 60463 174 60461 60484 60482
+ 3878 5
+ 33880 17
= 60487 1
+ 1 150
+ 5 148
= 60490 8
refl 60489
law 60492
subst 60491 150 28541 44611 60493
+ 33880 1
= 60495 33313
spec 22 127 31139
spec 60496 5 60497
subst 60488 60489 60461 60494 60498
= 60459 42
refl 60447
law 60501
subst 60500 128 3878 60000 60502
subst 60460 60486 60461 60499 60503
subst 60460 60461 174 60485 60504
subst 60460 174 18 5791 60505
mp 60448 60458 60506
mp 129 60446 60507
intro 60508
mp 147 5791 60509
intro 60510
gen 60511
mp 177 5791 60512
intro 60513
dne 60514
intro 60515
gen 60516
gen 60517
gen 60518
mp 182 60445 60519
intro 60520
= 28341 161
imp 60522 89
all 60523
imp 60524 89
= 50956 1946
imp 60526 89
all 60527
imp 60528 89
+ 34926 1092
+ 1946 60530
= 60531 161
spec 60527 60530 5791
+ 2700 64
+ 4261 60534
= 60535 1895
= 1 33400
refl 562
law 60538
subst 60537 562 142 5791 60539
subst 3381 142 562 60540 16247
* 33400 5
+ 2700 60542
+ 4261 60543
* 33400 1
= 60544 60545
= 1 28144
refl 128
law 60548
subst 60547 128 17 5791 60549
subst 1243 17 128 60550 16235
= 60544 1
+ 34926 884
+ 35207 60553
+ 64 60554
* 562 128
* 33400 28144
= 1 60557
= 60557 1
* 30358 3878
* 30581 33880
= 60561 1
+ 64 34926
+ 35207 884
+ 60563 60564
+ 34916 2700
+ 1851 3838
+ 60566 60567
= 60568 1
+ 34926 60564
+ 64 60570
+ 2700 60567
+ 34916 60572
= 60573 55822
+ 2700 55114
+ 1851 50862
= 60575 60576
spec 57962 35207 57963
spec 60577 884 60578
refl 60571
law 60580
subst 60574 60570 60554 60579 60581
+ 60566 1
= 60583 60022
spec 55932 34926 55933
spec 60584 60564 60585
subst 60569 60571 60555 60582 60586
* 5 3878
* 282 3878
+ 60588 60589
* 17 33880
* 599 33880
+ 60591 60592
= 60593 1
+ 60563 60589
+ 60566 60592
= 60596 60583
= 60592 1
+ 2063 1946
+ 4258 4261
= 60600 1
+ 35207 1946
+ 1851 4261
= 60603 55114
spec 55657 127 55658
refl 60602
law 60606
subst 60604 1946 884 60605 60607
+ 1 4261
= 60600 60609
refl 60599
law 60611
subst 60610 2063 35207 55659 60612
subst 60601 60602 60564 60608 60613
* 599 8
+ 4258 2263
= 60615 60616
spec 45056 1 45057
spec 60617 127 60618
subst 60598 60599 60564 60614 60619
refl 60595
law 60621
subst 60597 60589 60564 60620 60622
+ 1 60592
= 60593 60624
= 60591 1
+ 59 34926
+ 69 2700
= 60628 50863
refl 60627
law 60630
subst 60629 59 64 34941 60631
spec 55246 1 55247
spec 72 127 60633
subst 60626 60627 60563 60632 60634
refl 60590
law 60636
subst 60625 60588 60563 60635 60637
subst 60594 60595 60565 60623 60638
* 30581 1
+ 70 2263
= 60640 60641
* 150 1
+ 341 59
= 60643 60644
all 60645
spec 80 5 5791
spec 60646 282 60647
spec 60642 3878 60648
subst 60562 60590 60565 60639 60649
subst 60562 60565 60555 60587 60650
* 30358 128
* 30581 28144
= 60653 60640
refl 60652
law 60655
subst 60654 128 3878 60000 60656
* 1 28144
= 60557 60658
spec 27382 5 27383
refl 60556
law 60661
subst 60659 562 30358 60660 60662
subst 60559 60652 60560 60657 60663
subst 60559 60560 60555 60651 60664
subst 60558 60556 60555 60665 60662
+ 35207 34926
+ 64 60667
+ 884 60668
+ 1851 2700
+ 34916 60670
+ 3838 60671
= 60672 1
+ 884 60667
+ 64 60674
+ 3838 60670
+ 34916 60676
= 60677 55822
= 60676 1
+ 884 34926
+ 35207 60680
+ 3838 2700
+ 1851 60682
= 60683 55114
+ 3838 1
+ 1 3838
= 60685 60686
spec 15 884 5791
spec 60687 34926 60688
refl 60681
law 60690
subst 60684 60680 60553 60689 60691
+ 3838 55114
+ 1851 60685
= 60693 60694
+ 25100 8
+ 5 27238
= 60696 60697
all 60698
spec 34 884 5791
spec 60699 35207 60700
spec 60695 34926 60701
subst 60679 60681 60554 60692 60702
refl 60675
law 60704
subst 60678 60674 60554 60703 60705
+ 3838 55822
+ 34916 60685
= 60707 60708
spec 60699 64 60700
spec 60709 60667 60710
subst 60673 60675 60555 60706 60711
* 562 1
+ 34926 60713
+ 884 60714
+ 3838 60543
= 60716 60685
= 60543 1
+ 64 35207
+ 34926 60719
+ 34916 1851
+ 2700 60721
= 60722 1
+ 34926 35207
+ 64 60724
+ 2700 1851
+ 34916 60726
= 60727 55822
spec 50864 35207 50865
refl 60725
law 60730
subst 60728 60724 60667 60729 60731
spec 60023 35207 60024
subst 60723 60725 60668 60732 60733
= 60543 50862
= 60542 1
* 30358 1
* 30581 5
= 60738 1
+ 59 2063
+ 69 4258
= 60741 1
+ 64 2063
+ 34916 4258
= 60744 55822
refl 60743
law 60746
subst 60745 2063 35207 55659 60747
= 60741 45025
refl 60740
law 60750
subst 60749 59 64 34941 60751
subst 60742 60743 60719 60748 60752
spec 60642 1 60648
subst 60739 60740 60719 60753 60754
= 60542 64
refl 60713
law 60757
subst 60756 562 30358 60660 60758
subst 60736 60737 60719 60755 60759
refl 60714
law 60761
subst 60735 60713 60719 60760 60762
subst 60718 60720 60668 60734 60763
refl 60715
law 60765
subst 60717 60714 60668 60764 60766
+ 1 60543
= 60544 60768
+ 1946 60714
refl 60770
law 60771
subst 60769 1946 884 60605 60772
subst 60552 60715 60669 60767 60773
subst 60552 60669 60555 60712 60774
subst 60552 60555 60556 60666 60775
subst 60546 128 17 60551 60776
subst 60536 562 142 60541 60777
mp 60532 60533 60778
intro 60779
mp 60529 5791 60780
intro 60781
gen 60782
mp 131 5791 60783
intro 60784
dne 60785
mp 60525 5791 60786
intro 60787
gen 60788
mp 146 5791 60789
intro 60790
dne 60791
intro 60792
intro 60793
gen 60794
gen 60795
gen 60796
gen 60797
mp 173 60521 60798
intro 60799
+ 1530 1
= 60801 148
imp 60802 89
all 60803
imp 60804 89
+ 1949 1
= 60806 1530
imp 60807 89
all 60808
imp 60809 89
+ 1530 8
= 60811 148
spec 60808 8 5791
+ 1949 18
= 60814 3878
+ 33400 1
= 60814 60816
= 60814 1
+ 5 47456
+ 1 60819
+ 562 128
+ 33400 28144
= 1 60822
= 60822 1
+ 30358 3878
+ 30581 33880
= 60826 1
+ 1 47456
+ 5 60828
spec 32 47456 31222
+ 282 3878
+ 5 60831
+ 599 33880
+ 17 60833
= 60834 25
= 60833 1
+ 1 1530
+ 5 1949
= 60838 8
spec 27382 127 27383
refl 60837
law 60841
subst 60839 1530 47456 60840 60842
spec 27692 127 38210
subst 60836 60837 60828 60843 60844
refl 60832
law 60846
subst 60835 60831 60828 60845 60847
spec 31200 3878 31204
subst 60827 60832 60829 60848 60849
subst 60827 60829 60820 60830 60850
+ 30358 128
+ 30581 28144
= 60853 31198
refl 60852
law 60855
subst 60854 128 3878 60000 60856
+ 1 28144
= 60822 60858
refl 60821
law 60860
subst 60859 562 30358 60660 60861
subst 60824 60852 60825 60857 60862
subst 60824 60825 60820 60851 60863
subst 60823 60821 60820 60864 60861
+ 47456 13
+ 142 599
+ 60867 31108
= 60868 1
+ 127 31100
+ 142 31183
= 60871 1
+ 127 30358
+ 1 60873
+ 142 30581
+ 5 60875
= 60876 8
spec 37978 282 37979
refl 60874
law 60879
subst 60877 60873 60819 60878 60880
spec 33314 30358 38219
subst 60872 60874 60820 60881 60882
+ 282 13
+ 127 60884
+ 599 31108
+ 142 60886
= 60887 143
= 60886 1
+ 1 562
+ 5 33400
= 60891 8
refl 60890
law 60893
subst 60892 562 30358 60660 60894
spec 27692 5 38210
subst 60889 60890 31100 60895 60896
refl 60885
law 60898
subst 60888 60884 31100 60897 60899
+ 60867 1
= 60901 38202
spec 27227 282 27228
spec 60902 13 60903
subst 60869 60885 60870 60900 60904
subst 60869 60870 60820 60883 60905
+ 47456 8
+ 60867 18
= 60908 60901
refl 60907
law 60910
subst 60909 8 13 31175 60911
= 60814 38460
refl 60811
law 60914
subst 60913 1530 47456 60840 60915
subst 60818 60907 60866 60912 60916
subst 60818 60866 60820 60906 60917
subst 60818 60820 60821 60865 60918
subst 60817 128 17 60551 60919
subst 60815 562 142 60541 60920
mp 60812 60813 60921
intro 60922
mp 60810 5791 60923
intro 60924
gen 60925
mp 131 5791 60926
intro 60927
dne 60928
mp 60805 5791 60929
intro 60930
gen 60931
mp 146 5791 60932
intro 60933
dne 60934
intro 60935
intro 60936
gen 60937
gen 60938
gen 60939
gen 60940
mp 160 60800 60941
intro 60942
= 33312 17
spec 43180 8 5791
+ 282 18
= 60946 1
= 60946 13
= 1 3327
subst 60949 28144 127 5791 52943
subst 3244 127 28144 60950 16651
+ 1 33880
+ 3327 5
= 1 60953
= 60953 1
+ 33945 5
= 60956 1
+ 5 27260
spec 32 142 31222
+ 17 562
= 60960 25
refl 33313
law 60962
subst 60961 143 27260 38223 60963
+ 33945 1
= 60965 37990
spec 31202 142 31203
spec 60966 1 60967
subst 60957 33313 60958 60964 60968
subst 60957 60958 60952 60959 60969
= 60953 13
spec 27832 5 27833
refl 33362
law 60973
subst 60971 28144 33880 60972 60974
subst 60955 60495 60952 60970 60975
subst 60954 33362 60952 60976 60974
+ 142 13
+ 282 31108
= 60979 1
+ 5 3327
= 60981 8
refl 60858
law 60983
subst 60982 28144 33880 60972 60984
spec 27693 1 27694
spec 27182 5 60986
subst 60980 60858 60952 60985 60987
= 60946 1625
refl 33312
law 60990
subst 60989 8 13 31175 60991
subst 60947 60978 60952 60988 60992
subst 60947 60952 33362 60977 60993
subst 60948 28144 127 60951 60994
subst 60947 128 17 60551 60995
mp 60944 60945 60996
intro 60997
mp 43182 5791 60998
intro 60999
gen 61000
mp 131 5791 61001
intro 61002
dne 61003
mp 2101 5791 61004
intro 61005
gen 61006
mp 131 5791 61007
intro 61008
dne 61009
intro 61010
intro 61011
gen 61012
gen 61013
gen 61014
mp 141 60943 61015
intro 61016
= 30087 1
spec 121 0 5791
= 33279 1
subst 61020 5 1 5791 43875
mp 61018 61019 61021
intro 61022
intro 61023
gen 61024
gen 61025
mp 126 61017 61026
intro 61027
= 3950 208
spec 115 51 5791
= 1 6
subst 61031 208 319 50307 60301
subst 50287 319 208 61032 50284
mp 61029 61030 61033
intro 61034
gen 61035
mp 118 61028 61036
intro 61037
spec 110 1 5791
mp 3 61039 43013
intro 61040
gen 61041
mp 113 61038 61042
intro 61043
= 17889 1
spec 105 0 5791
mp 61045 61046 30090
intro 61047
gen 61048
mp 108 61044 61049
intro 61050
= 39020 0
spec 100 0 5791
mul0 1
law 61054
mp 61052 61053 61055
intro 61056
gen 61057
mp 103 61051 61058
intro 61059
spec 95 1 5791
mp 56 61061 33842
intro 61062
gen 61063
mp 98 61060 61064
intro 61065
spec 90 51 5791
mp 53 61067 55290
intro 61068
gen 61069
mp 93 61066 61070
intro 61071
* 69 208
* 17 236
= 61073 61074
imp 84 61075
all 61076
* 5 39020
= 39022 61078
ind 84
= 30137 70
= 1 43440
refl 39020
law 61083
subst 61082 39020 0 61055 61084
refl 43440
law 61086
subst 61081 0 39020 61085 61087
= 1 30137
mul0 5
law 61090
subst 61089 43440 0 61091 61087
subst 15890 43440 61078 61088 61092
mul0 59
law 61094
subst 39016 0 61078 61093 61095
mp 61079 61080 61096
* 436 6
= 61098 1
+ 82 69
+ 1830 436
= 61101 1
+ 83 69
+ 58163 436
= 61104 1
+ 59 5
* 17 61106
+ 69 17
* 127 61108
= 61109 341
= 1 59898
mulS 5 1
law 61112
refl 236
law 61114
subst 61111 236 61106 61113 61115
refl 61107
law 61117
subst 61110 61106 236 61116 61118
= 1 61109
* 127 2353
+ 58163 341
= 61121 61122
spec 33190 59 33191
spec 61123 5 61124
subst 61120 61107 61103 61125 61118
subst 61105 61107 61074 61119 61126
= 61101 57357
refl 61100
law 61129
subst 61128 82 83 5791 61130
subst 61102 61103 61074 61127 61131
mulS 69 1
law 61133
subst 61099 61100 61074 61132 61134
intro 61135
gen 61136
mp 61077 61097 61137
gen 61138
gen 61139
mp 87 61072 61140
intro 61141
* 2895 5
= 61143 1
* 1 18
* 5 2895
= 61146 1
+ 2136 64
+ 34926 34916
= 61149 1
+ 70 64
+ 163 34916
= 61152 4188
spec 66 1 5791
spec 65 5 61154
refl 61151
law 61156
subst 61153 64 59 61155 61157
= 61149 59976
spec 65 17 61154
refl 61148
law 61161
subst 61159 2136 70 61160 61162
subst 61150 61151 77 61158 61163
* 5 128
+ 34926 59
= 61165 61166
spec 73 17 55282
spec 61167 5 61168
subst 61147 61148 77 61164 61169
* 2895 1
* 1 2895
= 61171 61172
spec 66 18 5791
spec 61173 1 61174
subst 61144 61145 77 61170 61175
gen 61176
gen 61177
gen 61178
mp 81 61142 61179
intro 61180
* 17 60101
+ 69 235
= 61182 61183
imp 72 61184
all 61185
* 5 17889
+ 59 43440
= 61187 61188
ind 72
* 17 30087
= 61191 1
= 69 1
+ 59 0
+ 69 0
= 61195 2353
refl 61194
law 61197
subst 61196 0 43440 61092 61198
= 1 61195
add0 59
law 61201
subst 61200 61194 59 61202 61198
subst 61193 61194 61188 61199 61203
= 61191 70
refl 61187
law 61206
subst 61205 17889 1 30090 61207
subst 61192 59 61188 61204 61208
mp 61189 61190 61209
* 127 60115
= 61211 1
* 17 9
* 127 27553
= 61214 1
+ 68 17
* 127 18
+ 61217 127
= 61218 1
+ 71 17
+ 436 163
+ 61221 127
= 61222 1
+ 70 17
+ 69 61224
+ 163 127
+ 436 61226
= 61227 2546
mulS 17 1
law 61229
subst 59819 235 61224 61230 59821
refl 61225
law 61232
subst 61228 61224 235 61231 61233
+ 61221 1
+ 436 4188
= 61235 61236
+ 28323 1
+ 2577 8
= 61238 61239
all 61240
spec 23 69 5791
spec 61241 70 61242
spec 61237 17 61243
subst 61223 61225 61183 61234 61244
= 61218 3878
refl 61216
law 61247
subst 61246 68 71 5791 61248
subst 61219 61220 61183 61245 61249
mulS 17 8
law 61251
subst 61215 61216 61183 61250 61252
= 61211 341
refl 61182
law 61255
subst 61254 60101 9 60118 61256
subst 61212 61213 61183 61253 61257
intro 61258
gen 61259
mp 61186 61210 61260
gen 61261
gen 61262
mp 75 61181 61263
intro 61264
= 236 59014
imp 65 61266
all 61267
= 39020 48
ind 65
= 43440 1
subst 26531 48 0 26529 26533
subst 61271 0 48 61272 61055
mp 61269 61270 61273
= 59898 1
= 61108 1
+ 64 5
= 1 51703
spec 62 1 5791
spec 61 5 61279
refl 59014
law 61281
subst 61278 59014 61277 61280 61282
= 61108 42
refl 61106
law 61285
subst 61284 59 64 5791 61286
subst 61276 61277 59014 61283 61287
subst 61275 61106 59014 61288 61113
intro 61289
gen 61290
mp 61268 61274 61291
gen 61292
mp 67 61265 61293
intro 61294
* 6 208
+ 236 208
= 61296 61297
imp 61 61298
all 61299
+ 39020 0
= 59132 61301
ind 61
= 59136 1
+ 43440 0
= 1 61305
add0 39020
law 61307
refl 61301
law 61309
subst 61306 61301 39020 61308 61310
subst 15890 39020 61301 61311 61085
subst 61304 0 61301 61312 59140
mp 61302 61303 61313
* 183 6
= 61315 1
+ 924 183
= 61317 1
+ 60 6
+ 69 5
+ 61320 183
= 61321 1
+ 60 5
s 61323
+ 61320 17
s 61325
= 61326 1
+ 61106 1
s 61328
+ 61108 5
s 61330
= 61331 1
+ 61106 208
+ 61108 6
= 61334 60325
refl 61333
law 61336
subst 61335 61106 236 61116 61337
= 1 61334
addS 61106 1
law 61340
subst 61339 61333 61329 61341 61337
subst 61332 61333 61297 61338 61342
= 61326 208
+ 61320 1
+ 2353 5
= 61345 61346
+ 532 1
+ 2546 5
= 61348 61349
all 61350
spec 29 59 5791
spec 61351 1 61352
spec 61347 5 61353
refl 61324
law 61355
subst 61344 61323 61328 61354 61356
subst 61327 61329 61297 61343 61357
addS 60 5
law 61359
subst 61322 61324 61297 61358 61360
= 61317 30026
subst 61362 58 60 5791 59260
subst 61318 61319 61297 61361 61363
mulS 6 1
law 61365
subst 61316 59258 61297 61364 61366
intro 61367
gen 61368
mp 61300 61314 61369
gen 61370
mp 63 61295 61371
intro 61372
* 51 208
= 61374 208
imp 56 61375
all 61376
* 51 0
= 61378 0
ind 56
mul0 51
law 61381
mp 61379 61380 61382
* 51 6
= 61384 1
+ 55 51
+ 248 51
= 61387 1
+ 55 0
s 61389
+ 248 0
s 61391
= 61392 1
subst 50300 55 1 5791 50302
= 61392 208
add0 55
law 61396
refl 61390
law 61398
subst 61395 61389 55 61397 61399
subst 61393 50273 208 61394 61400
addS 55 0
law 61402
subst 61388 61390 208 61401 61403
mulS 51 1
law 61405
subst 61385 61386 208 61404 61406
intro 61407
gen 61408
mp 61377 61383 61409
mp 57 61373 61410
intro 61411
= 55230 1
+ 39020 1
+ 43440 5
= 61415 1
= 61415 13
refl 61414
law 61418
subst 61417 39020 0 61055 61419
subst 61416 2 1 43013 61420
mulS 1 0
law 61422
subst 61413 61414 1 61421 61423
gen 61424
mp 54 61412 61425
intro 61426
* 0 208
= 61428 0
imp 49 61429
all 61430
* 0 0
= 61432 0
ind 49
mul0 0
law 61435
mp 61433 61434 61436
* 0 6
= 61438 1
+ 48 0
+ 26530 0
= 61441 1
add0 48
law 61443
subst 61442 48 0 5791 61444
mulS 0 1
law 61446
subst 61439 61440 0 61445 61447
intro 61448
gen 61449
mp 61431 61437 61450
mp 50 61427 61451
intro 61452
= 128 25
imp 61454 28321
= 143 8
imp 61456 36802
all 61457
spec 40 17 5791
spec 61458 5 61459
spec 61455 1 61460
= 150 1
= 28541 1
spec 14 5 50283
subst 61463 13 8 61464 5791
subst 61462 42 8 61465 44339
mp 36 61461 61466
intro 61467
gen 61468
gen 61469
gen 61470
mp 47 61453 61471
intro 61472
+ 17 208
= 61474 60101
imp 61475 37
imp 38 61476
all 61477
= 30087 17889
imp 61479 119
ind 38
subst 61020 17889 1 30090 5791
subst 2592 30087 1 61482 60340
intro 61483
mp 61480 61481 61484
= 28245 9
inj 25 8
law 61487
+ 127 6
= 61489 1
subst 61490 60101 9 60118 5791
= 1 61489
addS 17 1
law 61493
refl 61474
law 61495
subst 61492 61474 28245 61494 61496
subst 60372 61474 9 61491 61497
mp 61486 61488 61498
mp 36 5791 61499
intro 61500
intro 61501
gen 61502
mp 61478 61485 61503
gen 61504
gen 61505
mp 41 61473 61506
intro 61507
+ 127 18
= 61509 1
+ 2895 5
= 61511 1
+ 27273 1
= 61513 55849
spec 31202 17 31203
spec 61514 1 61515
= 61511 13
spec 33274 5 33275
refl 19
law 61519
subst 61517 18 31108 61518 61520
subst 61512 31137 31 61516 61521
= 1 61511
+ 2895 1
= 61524 55848
spec 33364 5 33365
spec 61525 1 61526
subst 61523 19 20 61527 61520
subst 61510 19 31 61522 61528
gen 61529
gen 61530
gen 61531
mp 35 61508 61532
intro 61533
+ 17 13
+ 150 17
= 1 61536
spec 33364 1 33365
spec 31201 5 61538
refl 26
law 61540
subst 61537 26 61535 61539 61541
= 61509 128
refl 20
law 61544
subst 61543 8 13 31175 61545
subst 61510 61535 26 61542 61546
subst 61512 20 26 61547 61527
gen 61548
gen 61549
gen 61550
mp 30 61534 61551
intro 61552
+ 18 208
+ 17 60101
= 61554 61555
imp 21 61556
all 61557
+ 8 0
+ 5 17889
= 61559 61560
ind 21
+ 18 0
= 61563 1
= 18 25
subst 61565 1 17889 30093 39822
add0 8
law 61567
subst 61564 8 61560 61566 61568
mp 61561 61562 61569
+ 2895 6
= 61571 1
s 19
s 61511
= 61574 1
s 20
s 61509
= 61577 1
+ 17 9
+ 127 27553
= 61580 128
refl 61579
law 61582
subst 61581 9 60101 60121 61583
= 1 61580
addS 17 8
law 61586
subst 61585 61579 61576 61587 61583
subst 61578 61579 61555 61584 61588
= 61574 208
refl 61573
law 61591
subst 61590 19 20 5791 61592
subst 61575 61576 61555 61589 61593
addS 18 1
law 61595
subst 61572 61573 61555 61594 61596
intro 61597
gen 61598
mp 61558 61570 61599
gen 61600
gen 61601
mp 24 61553 61602
intro 61603
= 60101 57538
imp 14 61605
all 61606
= 17889 2
ind 14
= 1 44784
refl 2
law 61611
subst 61610 2 1 43013 61612
subst 61018 1 2 61613 30090
mp 61608 61609 61614
s 13
= 1 57541
spec 11 1 5791
spec 10 5 61618
subst 61617 57538 61616 61619 57585
= 27553 208
refl 9
law 61622
subst 61621 8 13 5791 61623
subst 60114 61616 57538 61620 61624
subst 60336 9 57538 61625 60118
intro 61626
gen 61627
mp 61607 61615 61628
gen 61629
mp 16 61604 61630
intro 61631
+ 6 208
s 60101
= 61633 61634
imp 10 61635
all 61636
+ 208 0
= 61638 50288
ind 10
+ 6 0
= 61641 1
subst 60282 1 17889 30093 60301
add0 208
law 61644
subst 61642 208 50288 61643 61645
mp 61639 61640 61646
+ 183 6
= 61648 1
s 7
s 57544
= 61651 1
s 9
s 27553
= 61654 208
refl 61653
law 61656
subst 61655 9 60101 60121 61657
= 61651 208
refl 61650
law 61660
subst 61659 7 9 5791 61661
subst 61652 61653 61634 61658 61662
addS 6 1
law 61664
subst 61649 61650 61634 61663 61665
intro 61666
gen 61667
mp 61637 61647 61668
gen 61669
mp 12 61632 61670
intro 61671
+ 0 208
= 61673 208
imp 3 61674
all 61675
+ 0 0
= 61677 0
ind 3
mp 61678 61679 39818
+ 0 6
= 61681 1
s 2
s 44784
= 61684 208
refl 61683
law 61686
subst 61685 2 1 5791 61687
addS 0 1
law 61689
subst 61682 61683 208 61688 61690
intro 61691
gen 61692
mp 61676 61680 61693
mp 4 61672 61694"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ (n1 + n2)) + n15) = n2) → False)) → False) → (n5 = 0)) → ((((∀ n15 : Nat, (((n2 + n15) = (n1 + n2)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n2 + n15) = (n1 + n2)) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (n1 + n2)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (n1 + n2)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (n1 + n2)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n2) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n2) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n5) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → ((∀ n15 : Nat, ((((((∀ n16 : Nat, (((n0 + n16) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n5 = 0) → (n6 = 0)) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n0)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n6) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n6) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 * n15) = n5) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n0) → False)) → False) → (((n5 = 0) → False) → (((∀ n16 : Nat, (((n0 * n16) = n15) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n1) + n15) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ 0) * n8))) + n1)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n2) + n15) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ 0) * n10))) + n2)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n1 + n2)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (n1 + n2))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ n3) * n8))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ n3) * n10))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + 0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n4) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n4)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n15) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n8))) → False)) → False) → (((∀ n20 : Nat, ((n7 = ((n20 * (Nat.succ ((Nat.succ n15) * n8))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n10))) → False)) → False) → (((∀ n20 : Nat, ((n9 = ((n20 * (Nat.succ ((Nat.succ n15) * n10))) + n17)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n20 : Nat, ((n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((((n0 = 0) → (n20 = 0)) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n0) → False)) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False) → ((((n0 * n20) + n28) = n16) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 = 0) → (n21 = 0)) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n0) → False)) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False) → ((((n0 * n21) + n28) = n17) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 = 0) → (n22 = 0)) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n0) → False)) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False) → ((((n0 * n22) + n28) = n18) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = (Nat.succ n15)) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ (n31 * n0)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n24) + n30) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n29))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = n24) → False)) → False) → ((((n24 * n20) + n25) = n1) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n24) → False)) → False) → ((((n24 * n21) + n26) = n2) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n24) → False)) → False) → ((((n24 * n22) + n27) = (n1 + n2)) → False)) → False) → ((((((∀ n28 : Nat, ((((Nat.succ (n25 + n26)) + n28) = n24) → False)) → False) → (n23 = 0)) → ((((((∀ n28 : Nat, (((n24 + n28) = (n25 + n26)) → False)) → False) → (n23 = (Nat.succ 0))) → (((((((∀ n28 : Nat, ((((Nat.succ n20) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n8))) → False)) → False) → (((∀ n28 : Nat, ((n7 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n8))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n21) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n10))) → False)) → False) → (((∀ n28 : Nat, ((n9 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n10))) + n21)) → False)) → False) → False)) → False) → (((((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n28 : Nat, ((n11 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n22)) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ (n19 + n23)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n28 : Nat, ((n13 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n19 + n23))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (n6 = n4)))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → ((((∃ n15 : Nat, (((Nat.succ (n1 + n2)) + n15) = n2)) → (n5 = 0)) ∧ ((∃ n15 : Nat, ((n2 + n15) = (n1 + n2))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n2 + n15) = (n1 + n2)) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (n1 + n2))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (n1 + n2)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (n1 + n2)) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n2)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n2) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n5) = n16))))))))))) → (((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → (∃ n15 : Nat, (((∃ n16 : Nat, ((n0 + n16) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n5 = 0) → (n6 = 0)) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n0)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n0))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n6) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n6) * n18))) + n16)))))))) ∧ ((n16 * n15) = n5))) ∧ ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n0)) → (((n5 = 0) → False) → ((∃ n16 : Nat, ((n0 * n16) = n15)) → False)))))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → False) → (n6 = 0))) → (((∃ n15 : Nat, (((Nat.succ n1) + n15) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ 0) * n8))) + n1)))) → (((∃ n15 : Nat, (((Nat.succ n2) + n15) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ 0) * n10))) + n2)))) → (((∃ n15 : Nat, (((Nat.succ (n1 + n2)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (n1 + n2))))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ n3) * n8))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ n3) * n10))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + 0)))) → (((∃ n15 : Nat, (((Nat.succ n4) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n4)))) → ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n15) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n8)))) ∧ (∃ n20 : Nat, (n7 = ((n20 * (Nat.succ ((Nat.succ n15) * n8))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n10)))) ∧ (∃ n20 : Nat, (n9 = ((n20 * (Nat.succ ((Nat.succ n15) * n10))) + n17)))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n20 : Nat, (n11 = ((n20 * (Nat.succ ((Nat.succ n15) * n12))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n15) * n14))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((((n0 = 0) → (n20 = 0)) ∧ ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n0)) → (∃ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)) ∧ (((n0 * n20) + n28) = n16))))) ∧ ((((n0 = 0) → (n21 = 0)) ∧ ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n0)) → (∃ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)) ∧ (((n0 * n21) + n28) = n17))))) ∧ ((((n0 = 0) → (n22 = 0)) ∧ ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n0)) → (∃ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)) ∧ (((n0 * n22) + n28) = n18))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = (Nat.succ n15))) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ (n31 * n0)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n0))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n24) + n30) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n29))) + n24)))))))) ∧ (((∃ n28 : Nat, (((Nat.succ n25) + n28) = n24)) ∧ (((n24 * n20) + n25) = n1)) ∧ (((∃ n28 : Nat, (((Nat.succ n26) + n28) = n24)) ∧ (((n24 * n21) + n26) = n2)) ∧ (((∃ n28 : Nat, (((Nat.succ n27) + n28) = n24)) ∧ (((n24 * n22) + n27) = (n1 + n2))) ∧ (((∃ n28 : Nat, (((Nat.succ (n25 + n26)) + n28) = n24)) → (n23 = 0)) ∧ (((∃ n28 : Nat, ((n24 + n28) = (n25 + n26))) → (n23 = (Nat.succ 0))) ∧ (((∃ n28 : Nat, (((Nat.succ n20) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n8)))) ∧ (∃ n28 : Nat, (n7 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n8))) + n20)))) ∧ (((∃ n28 : Nat, (((Nat.succ n21) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n10)))) ∧ (∃ n28 : Nat, (n9 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n10))) + n21)))) ∧ (((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n28 : Nat, (n11 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + n22)))) ∧ ((∃ n28 : Nat, (((Nat.succ (n19 + n23)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n28 : Nat, (n13 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n19 + n23))))))))))))))))))))))))))))))))))) → (n6 = n4))))))))))))))))))))))))))))))) :=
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
