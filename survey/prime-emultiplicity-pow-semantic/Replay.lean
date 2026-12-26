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
= 4 25
imp 108 9
all 109
imp 110 9
* 5 3
= 112 49
imp 113 9
all 114
imp 115 9
= 3 1
imp 117 9
= 3 25
imp 118 119
imp 116 120
all 121
imp 122 9
imp 111 123
imp 124 9
v n8
= 24 126
imp 127 9
all 128
imp 129 9
v n9
* 5 131
s 132
+ 133 3
= 134 55
imp 135 9
all 136
imp 137 9
+ 60 132
= 39 139
imp 140 9
all 141
imp 142 9
imp 143 9
imp 138 144
imp 145 9
imp 48 146
imp 130 147
all 148
all 149
v n5
s 151
+ 152 3
s 25
* 154 5
s 155
= 153 156
imp 157 9
all 158
imp 159 9
* 3 156
+ 161 151
= 13 162
imp 163 9
all 164
imp 165 9
imp 166 9
imp 160 167
imp 168 9
imp 169 9
imp 150 170
imp 171 9
imp 172 9
imp 22 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 178 9
all 179
imp 180 9
= 39 0
= 5 0
imp 182 183
imp 182 9
+ 126 3
= 186 1
imp 187 9
all 188
imp 189 9
imp 190 183
= 25 0
imp 192 183
= 24 49
imp 194 9
all 195
imp 196 9
v n13
* 5 198
s 199
+ 200 3
= 201 55
imp 202 9
all 203
imp 204 9
+ 60 199
= 39 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 205 211
imp 212 9
imp 48 213
imp 197 214
all 215
all 216
* 152 5
s 218
= 74 219
imp 220 9
all 221
imp 222 9
* 3 219
+ 224 32
= 13 225
imp 226 9
all 227
imp 228 9
imp 229 9
imp 223 230
imp 231 9
imp 232 9
imp 217 233
imp 234 9
imp 235 9
imp 22 236
imp 237 9
imp 238 9
all 239
imp 240 9
imp 241 9
all 242
imp 243 9
* 3 5
= 245 49
imp 246 9
imp 244 247
imp 248 9
imp 249 9
all 250
imp 251 9
= 4 126
imp 253 9
all 254
imp 255 9
imp 192 9
* 126 3
= 258 5
imp 259 9
all 260
imp 261 9
imp 262 9
imp 257 263
imp 256 264
imp 265 9
imp 252 266
imp 267 9
imp 268 9
imp 193 269
imp 270 9
imp 271 9
imp 191 272
imp 273 9
imp 274 9
all 275
imp 276 9
s 3
= 13 278
imp 279 9
imp 277 280
imp 281 9
imp 282 9
all 283
imp 284 9
imp 185 285
imp 286 9
imp 184 287
imp 288 9
= 13 0
= 3 0
imp 290 291
imp 290 9
= 245 151
imp 294 9
imp 244 295
imp 296 9
imp 297 9
all 298
imp 299 9
imp 185 263
imp 256 301
imp 302 9
imp 300 303
imp 304 9
imp 305 9
imp 184 306
imp 307 9
imp 308 9
imp 191 309
imp 310 9
imp 311 9
all 312
imp 313 9
= 5 278
imp 315 9
imp 314 316
imp 317 9
imp 318 9
all 319
imp 320 9
imp 293 321
imp 322 9
imp 292 323
imp 324 9
= 32 0
imp 326 117
imp 326 9
imp 183 291
imp 328 329
imp 183 9
+ 3 32
* 32 5
s 333
= 332 334
imp 331 335
imp 328 336
imp 337 9
imp 330 338
imp 339 9
imp 340 9
imp 327 341
imp 342 9
imp 325 343
imp 289 344
imp 181 345
imp 125 346
all 347
all 348
all 349
all 350
all 351
all 352
imp 353 9
imp 107 354
imp 355 9"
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
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
* 5 599
s 937
+ 938 1
= 939 288
imp 940 89
all 941
imp 942 89
+ 293 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 281 951
imp 266 952
all 953
all 954
= 752 249
imp 956 89
all 957
imp 958 89
+ 254 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 262 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 262 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 606
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 288
imp 1015 89
all 1016
imp 1017 89
+ 293 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 281 1026
imp 1011 1027
all 1028
all 1029
* 650 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 262 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 649 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 262 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 288
imp 1103 89
all 1104
imp 1105 89
+ 293 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 281 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 262 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 599
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 282 127
s 1138
+ 1139 1
+ 599 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 262 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 649 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 262 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 262 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 436 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 247 282
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 288
imp 1253 89
all 1254
imp 1255 89
+ 293 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 281 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 262 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 282 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 606
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 584
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 282 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 262 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 247 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 584
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 247 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 599 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 288
imp 1515 89
all 1516
imp 1517 89
+ 293 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 281 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 262 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 282
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 247 599
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 599 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 282
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 371 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
imp 1655 206
imp 1224 1658
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1664 1433
imp 1427 1688
imp 1689 89
imp 1687 1690
imp 1691 89
imp 1692 89
imp 1656 1693
imp 1694 89
imp 1695 89
imp 1416 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 210
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1664 1706
imp 1707 89
imp 1682 1708
imp 1709 89
imp 1710 980
all 1711
all 1712
* 5 0
s 1714
+ 1715 1
= 1716 288
imp 1717 89
all 1718
imp 1719 89
+ 293 1714
= 142 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 281 1728
imp 880 1729
all 1730
all 1731
imp 1732 996
imp 1733 89
imp 1734 89
imp 262 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 206
all 1744
all 1745
imp 875 332
all 1747
all 1748
imp 332 1749
all 1750
= 649 127
imp 1752 89
all 1753
imp 1754 89
s 161
+ 1756 1
= 1757 163
imp 1758 89
all 1759
imp 1760 89
imp 123 1761
imp 328 1762
imp 1755 1763
all 1764
all 1765
all 1766
all 1767
imp 1622 89
all 1769
imp 1770 89
all 1771
all 1772
imp 1609 89
all 1774
imp 1775 89
= 1 17
imp 1776 1777
all 1778
imp 1444 1779
all 1780
all 1781
all 1782
all 1783
imp 231 89
all 1785
imp 1786 89
imp 1787 206
all 1788
imp 371 371
imp 102 1790
all 1791
imp 1792 89
imp 92 1793
imp 1794 89
imp 1795 89
imp 102 1796
imp 1797 89
all 1798
+ 69 1
= 1800 127
imp 1801 89
imp 510 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 332 1810
all 1811
all 1812
= 1 127
imp 1233 1814
+ 341 5
= 1816 142
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 510 1821
imp 1822 89
imp 580 1823
imp 1824 89
imp 1815 1825
imp 1826 89
imp 1804 1827
all 1828
all 1829
all 1830
all 1831
imp 1415 1777
+ 70 5
= 1834 127
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 466 1839
imp 1840 89
imp 328 1841
imp 1842 89
imp 1833 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
all 1848
all 1849
imp 503 371
imp 584 1851
all 1852
imp 1853 89
imp 371 1854
imp 1855 89
imp 1856 89
imp 503 1857
imp 1858 89
imp 584 371
imp 503 1860
all 1861
imp 1862 89
imp 503 1863
imp 1864 89
imp 1865 89
imp 371 1866
imp 1867 89
imp 1859 1868
all 1869
all 1870
all 1871
= 341 18
imp 1873 89
all 1874
imp 1875 89
imp 1876 931
imp 345 1877
all 1878
all 1879
all 1880
imp 1876 345
imp 931 1882
all 1883
all 1884
all 1885
+ 17 163
+ 0 341
= 1887 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 927
all 1896
all 1897
* 282 5
+ 142 1899
+ 127 1283
= 1900 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
+ 127 1899
+ 17 1283
= 1909 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 1900 1910
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1917 1924
imp 1908 1925
all 1926
all 1927
all 1928
all 1929
* 142 5
+ 127 1931
+ 17 1428
= 1932 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
+ 17 1931
+ 127 1428
= 1941 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1940 1949
all 1950
all 1951
all 1952
= 1428 127
imp 1954 89
all 1955
imp 1956 89
imp 1940 1917
imp 1957 1958
all 1959
all 1960
all 1961
all 1962
imp 927 1895
all 1964
all 1965
imp 455 371
imp 584 1967
all 1968
imp 1969 89
imp 584 1970
imp 1971 89
imp 1972 89
imp 503 1973
imp 1974 89
imp 503 1967
all 1976
imp 1977 89
imp 584 1978
imp 1979 89
imp 1980 89
imp 371 1981
imp 1982 89
imp 1975 1983
imp 1908 1984
all 1985
all 1986
all 1987
all 1988
= 7 142
imp 1990 89
all 1991
imp 1992 89
+ 436 1
= 1994 142
imp 1995 89
imp 1993 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 580 2001
imp 2002 89
imp 1417 2003
imp 2004 89
imp 1804 2005
all 2006
all 2007
all 2008
all 2009
imp 1415 206
imp 328 1807
imp 2012 89
imp 2011 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
all 2018
all 2019
= 752 282
imp 2021 89
all 2022
imp 2023 89
* 142 127
+ 2025 17
= 2026 282
imp 2027 89
imp 2024 2028
imp 2029 89
= 7 282
imp 2031 89
all 2032
imp 2033 89
+ 1931 1
= 2035 282
imp 2036 89
imp 2034 2037
imp 2038 89
= 17 1
imp 2040 89
imp 1610 2041
imp 2042 89
imp 2039 2043
imp 2030 2044
all 2045
all 2046
all 2047
all 2048
all 2049
all 2050
imp 1827 1804
imp 2005 2052
imp 580 2053
all 2054
all 2055
all 2056
all 2057
imp 1827 1801
imp 2005 2059
all 2060
all 2061
all 2062
all 2063
+ 142 341
= 1887 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1845 2072
all 2073
all 2074
all 2075
= 5 17
imp 1350 2077
= 184 142
imp 2079 89
all 2080
imp 2081 89
+ 1428 17
= 2083 127
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 447 2090
imp 2091 89
imp 2078 2092
imp 2093 89
imp 455 1860
all 2095
imp 2096 89
imp 503 2097
imp 2098 89
imp 2099 89
imp 584 2100
imp 2101 89
imp 1983 2102
imp 2094 2103
all 2104
all 2105
all 2106
all 2107
imp 1859 89
all 2109
imp 2110 89
imp 462 2111
all 2112
all 2113
all 2114
all 2111
all 2116
imp 927 1239
all 2118
all 2119
all 2120
= 341 282
imp 2122 89
all 2123
imp 2124 89
= 341 142
imp 2126 89
all 2127
imp 2128 89
= 59 599
imp 2130 89
all 2131
imp 2132 89
imp 455 584
imp 2133 2134
all 2135
imp 2136 89
imp 2129 2137
imp 2138 89
imp 2139 89
imp 2125 2140
imp 2141 89
* 17 282
= 59 2143
imp 2144 89
all 2145
imp 2146 89
* 17 142
= 59 2148
imp 2149 89
all 2150
imp 2151 89
* 17 127
= 59 2153
imp 2154 89
all 2155
imp 2156 89
imp 2152 2157
imp 2147 2158
imp 2142 2159
all 2160
all 2161
all 2162
all 2163
all 2164
imp 119 927
all 2166
all 2167
imp 371 980
imp 503 2169
all 2170
= 55 17
imp 2172 89
all 2173
imp 2174 89
imp 371 1645
imp 503 2176
all 2177
imp 2178 89
imp 97 2179
imp 2180 89
imp 2181 89
imp 2175 2182
imp 2183 89
imp 2171 2184
all 2185
all 2186
imp 503 980
imp 371 2188
all 2189
= 59 436
imp 2191 89
all 2192
imp 2193 89
imp 2194 503
imp 503 2194
imp 2196 89
imp 2195 2197
imp 2198 89
imp 2190 2199
all 2200
all 2201
all 2202
imp 584 980
imp 371 2204
all 2205
imp 2194 371
imp 371 2194
imp 2208 89
imp 2207 2209
imp 2210 89
imp 2206 2211
all 2212
all 2213
all 2214
imp 980 89
imp 2216 1814
imp 584 2217
all 2218
imp 2219 89
imp 1480 2220
imp 2221 89
imp 345 89
imp 349 89
imp 1482 2224
imp 2223 2225
imp 2222 2226
all 2227
all 2228
all 2229
= 247 606
imp 2231 89
all 2232
imp 2233 89
= 59 777
imp 2235 89
all 2236
imp 2237 89
= 1 606
imp 2216 2239
imp 2238 2240
all 2241
imp 2242 89
imp 2234 2243
imp 2244 89
= 282 0
imp 2246 89
+ 606 1
= 2248 51
imp 2249 89
all 2250
imp 2251 89
imp 2252 1350
imp 2246 1350
v n12
* 5 2255
s 2256
+ 2257 1
= 2258 288
imp 2259 89
all 2260
imp 2261 89
+ 293 2256
= 142 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 281 2270
imp 1292 2271
all 2272
all 2273
imp 2274 1312
imp 2275 89
imp 2276 89
imp 262 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
= 1379 599
imp 2286 89
imp 2285 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 606 1
= 2293 17
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2247 2298
imp 2234 2299
imp 2300 89
imp 2292 2301
imp 2302 89
imp 2303 89
imp 2254 2304
imp 2305 89
imp 2306 89
imp 2253 2307
imp 2308 89
imp 2252 1233
imp 1509 1233
imp 1180 2271
all 2312
all 2313
imp 2314 1367
imp 2315 89
imp 2316 89
imp 262 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 1588
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
= 2293 5
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 1553 2335
imp 2234 2336
imp 2337 89
imp 2330 2338
imp 2339 89
imp 2340 89
imp 2311 2341
imp 2342 89
imp 2343 89
imp 2310 2344
imp 2345 89
+ 127 17
= 2347 0
imp 2252 2348
* 282 142
= 2350 0
imp 2351 2348
+ 810 777
= 184 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 2271
all 2358
all 2359
+ 606 599
s 2361
* 2362 5
s 2363
= 752 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 127
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 89
imp 2360 2378
imp 2379 89
imp 2380 89
imp 262 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
* 1 69
* 599 282
= 2390 2391
imp 2392 89
imp 2389 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2351 89
= 2293 69
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2399 2404
imp 2234 2405
imp 2406 89
imp 2398 2407
imp 2408 89
imp 2409 89
imp 2352 2410
imp 2411 89
imp 2412 89
imp 2349 2413
imp 2414 89
imp 2346 2415
imp 2309 2416
imp 1553 2417
imp 2247 2418
imp 2245 2419
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
all 2426
imp 1415 89
imp 2351 1350
= 64 2391
imp 2430 89
imp 2285 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2399 2335
imp 2234 2437
imp 2438 89
imp 2436 2439
imp 2440 89
imp 2441 89
imp 2429 2442
imp 2443 89
imp 2444 89
imp 2253 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2246 1233
= 64 599
imp 2452 89
imp 2325 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2247 2335
imp 2234 2459
imp 2460 89
imp 2458 2461
imp 2462 89
imp 2463 89
imp 2451 2464
imp 2465 89
imp 2466 89
imp 2310 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2252 1415
imp 1011 2271
all 2474
all 2475
imp 2476 1046
imp 2477 89
imp 2478 89
imp 262 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 1588
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 2338
imp 2493 89
imp 2494 89
imp 1572 2495
imp 2496 89
imp 2497 89
imp 2473 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
= 17 8
imp 2503 2504
imp 2472 2505
imp 2450 2506
all 2507
all 2508
all 2509
imp 207 2510
imp 2428 2511
imp 2222 2512
all 2513
all 2514
all 2515
imp 1213 1082
imp 2517 89
imp 2518 89
imp 262 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2487 1418
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1234 2335
imp 2234 2533
imp 2534 89
imp 2532 2535
imp 2536 89
imp 2537 89
imp 1417 2538
imp 2539 89
imp 2540 89
imp 2473 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
= 1 2153
imp 2546 2547
imp 2527 2548
all 2549
all 2550
all 2551
imp 1622 2552
imp 2428 2553
imp 2222 2554
all 2555
all 2556
all 2557
= 59 606
imp 2559 89
all 2560
imp 2561 89
= 1 599
imp 2216 2563
imp 2562 2564
all 2565
imp 2566 89
imp 1552 2567
imp 2568 89
+ 650 1
= 2570 1185
imp 2571 89
all 2572
imp 2573 89
+ 1190 282
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 2582 89
imp 1183 2583
imp 2584 89
imp 2585 89
imp 262 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
+ 777 1
= 2595 51
imp 2596 89
all 2597
imp 2598 89
imp 2599 1415
= 599 0
imp 2601 1415
v n13
* 5 2603
s 2604
+ 2605 1
= 2606 288
imp 2607 89
all 2608
imp 2609 89
+ 293 2604
= 142 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 281 2618
imp 1011 2619
all 2620
all 2621
imp 2622 1046
imp 2623 89
imp 2624 89
imp 262 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
= 64 606
imp 2634 89
imp 2633 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
= 247 777
imp 2641 89
all 2642
imp 2643 89
imp 2601 89
* 777 1
= 2646 5
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2644 2652
imp 2653 89
imp 2640 2654
imp 2655 89
imp 2656 89
imp 2602 2657
imp 2658 89
imp 2659 89
imp 2600 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 17 208
imp 2666 89
imp 2665 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 1553 2672
imp 2673 89
imp 1572 2674
imp 2675 89
imp 1233 206
imp 2633 1588
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 1553 2651
imp 2644 2683
imp 2684 89
imp 2682 2685
imp 2686 89
imp 2687 89
imp 1572 2688
imp 2689 89
imp 2690 89
imp 2600 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 210
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 1234 2701
imp 2702 89
imp 2677 2703
imp 2704 89
imp 1350 980
imp 1387 2011
+ 1 127
s 163
= 2708 2709
imp 2428 2710
imp 1387 2711
imp 2712 89
imp 2707 2713
imp 2714 89
imp 2715 89
imp 2706 2716
imp 2717 89
imp 2705 2718
imp 2676 2719
imp 2594 2720
imp 2569 2721
all 2722
all 2723
all 2724
all 2725
all 2726
all 2727
hyp
mp 923 2729 2729
mp 2728 2730 2729
intro 2731
intro 2732
imp 2633 1658
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 1664 2651
imp 2644 2739
imp 2740 89
imp 2738 2741
imp 2742 89
imp 2743 89
imp 1656 2744
imp 2745 89
imp 2746 89
imp 2600 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 210
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 1664 2757
imp 2758 89
imp 1682 2759
imp 2760 89
+ 810 1
= 2762 51
imp 2763 89
all 2764
imp 2765 89
imp 2766 1415
v n14
* 5 2768
s 2769
+ 2770 1
= 2771 288
imp 2772 89
all 2773
imp 2774 89
+ 293 2769
= 142 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2775 2781
imp 2782 89
imp 281 2783
imp 1011 2784
all 2785
all 2786
imp 2787 1046
imp 2788 89
imp 2789 89
imp 262 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 1658
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 247 810
imp 2804 89
all 2805
imp 2806 89
* 810 1
= 2808 5
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 1664 2813
imp 2807 2814
imp 2815 89
imp 2803 2816
imp 2817 89
imp 2818 89
imp 1656 2819
imp 2820 89
imp 2821 89
imp 2767 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 210
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 1664 2832
imp 2833 89
imp 1682 2834
imp 2835 89
imp 2836 980
spec 1712 282 2729
spec 2837 1 2838
imp 206 1415
imp 2798 1418
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 1234 2813
imp 2807 2846
imp 2847 89
imp 2845 2848
imp 2849 89
imp 2850 89
imp 1417 2851
imp 2852 89
imp 2853 89
imp 2767 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 2667
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 207 2864
imp 2865 89
imp 2840 2866
imp 2867 89
imp 266 1115
all 2869
all 2870
= 2570 249
imp 2872 89
all 2873
imp 2874 89
+ 254 282
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2871 2884
imp 2885 89
imp 2886 89
imp 262 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 266 1265
all 2896
all 2897
imp 2898 968
imp 2899 89
imp 2900 89
imp 262 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 980
spec 982 142 2729
spec 2910 17 2911
imp 598 1265
all 2913
all 2914
+ 876 1
* 386 5
s 2917
= 2916 2918
imp 2919 89
all 2920
imp 2921 89
* 1 2918
+ 2923 599
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2922 2929
imp 2930 89
imp 2931 89
imp 2915 2932
imp 2933 89
imp 2934 89
imp 262 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
subst 2943 127 0 2729 2729
mp 2895 2912 2944
subst 2868 17 51 2945 2729
mp 2761 2839 2946
intro 2947
mp 2706 2729 2948
= 142 208
imp 2950 89
all 2951
spec 425 127 2729
= 0 127
imp 2954 89
= 2 142
imp 2956 89
all 2957
imp 2958 89
= 0 1
imp 2960 89
imp 2961 332
imp 112 2962
spec 225 0 2729
spec 2963 127 2964
spec 112 127 2729
mp 2959 2965 2966
refl 0
law 2968
subst 206 0 127 2729 2969
mp 1350 2729 2970
intro 2971
mp 2955 2967 2972
mp 447 2953 2973
imp 1350 1415
imp 2246 1415
imp 2798 2453
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2247 2813
imp 2807 2982
imp 2983 89
imp 2981 2984
imp 2985 89
imp 2986 89
imp 2976 2987
imp 2988 89
imp 2989 89
imp 2767 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 2667
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 1387 3000
imp 3001 89
imp 2975 3002
mp 2975 2729 2729
intro 3004
intro 3005
mp 3003 2729 3006
intro 3007
dne 3008
= 184 650
imp 3010 89
all 3011
imp 3012 89
imp 3013 1729
all 3014
all 3015
s 386
* 3017 5
s 3018
= 2916 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 599
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3016 3033
imp 3034 89
imp 3035 89
imp 262 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
spec 1745 1 2729
spec 1744 127 3045
imp 598 1729
all 3047
all 3048
+ 1296 1
= 3050 2918
imp 3051 89
all 3052
imp 3053 89
+ 2923 606
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 3049 3063
imp 3064 89
imp 3065 89
imp 262 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
= 184 1249
imp 3075 89
all 3076
imp 3077 89
imp 3078 302
all 3079
all 3080
s 777
* 3082 5
s 3083
= 3050 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 606
= 17 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 89
imp 3081 3098
imp 3099 89
imp 3100 89
imp 262 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
subst 3109 282 0 2729 2729
subst 3074 142 208 2729 3110
mp 3044 3046 3111
mp 1350 3009 3112
mp 1415 2729 3113
intro 3114
gen 3115
mp 2952 2974 3116
intro 3117
dne 3118
intro 3119
mp 2673 2729 2729
intro 3121
intro 3122
mp 2675 2729 3123
intro 3124
dne 3125
mp 1553 3126 2729
= 208 0
= 0 208
imp 332 2961
spec 204 0 2729
spec 3130 208 3131
spec 323 1 2729
mp 323 3132 3133
= 1 6
refl 208
law 3136
subst 3135 208 0 2729 3137
mp 3129 3134 3138
intro 3139
= 6 1
refl 17
law 3142
subst 1814 17 208 2729 3143
subst 3141 17 0 2729 3144
mp 3128 3140 3145
intro 3146
intro 3147
mp 2666 2729 2729
intro 3149
intro 3150
mp 2668 2729 3151
intro 3152
dne 3153
mp 2666 3148 3154
intro 3155
mp 2665 2729 2729
intro 3157
intro 3158
mp 2668 2729 3159
intro 3160
dne 3161
mp 2665 3156 3162
intro 3163
mp 2669 3164 2729
mp 1234 2729 3165
intro 3166
gen 3167
mp 2671 3127 3168
intro 3169
dne 3170
mp 1415 3171 2729
intro 3172
dne 3173
mp 1509 2729 3174
intro 3175
mp 1509 2729 2729
intro 3177
mp 1553 3176 3178
intro 3179
dne 3180
mp 1509 3120 3181
intro 3182
intro 3183
mp 2707 2729 3184
mp 1572 2729 2729
intro 3186
intro 3187
mp 2675 2729 3188
intro 3189
dne 3190
mp 1509 3191 2729
mp 1415 2729 3192
intro 3193
mp 1553 3126 3194
+ 5 142
= 3196 1756
mp 3001 2729 2729
intro 3198
intro 3199
mp 3003 2729 3200
intro 3201
dne 3202
spec 3130 127 3131
= 2916 1298
imp 3205 89
all 3206
imp 3207 89
+ 1303 599
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 3216 89
imp 1295 3217
imp 3218 89
imp 3219 89
imp 262 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3078 1527
all 3229
all 3230
= 752 3084
imp 3232 89
all 3233
imp 3234 89
+ 3089 127
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 3231 3244
imp 3245 89
imp 3246 89
imp 262 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 332
imp 770 2271
all 3257
all 3258
imp 3259 864
imp 3260 89
imp 3261 89
imp 262 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 332
all 3271
= 319 599
imp 3273 89
all 3274
imp 3275 89
spec 1750 282 2729
= 0 282
imp 3278 89
= 2 599
imp 3280 89
all 3281
imp 3282 89
spec 2963 282 2964
spec 112 282 2729
mp 3283 3284 3285
= 606 0
imp 3287 1415
= 64 777
imp 3289 89
imp 2798 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3287 89
imp 3296 2813
imp 2807 3297
imp 3298 89
imp 3295 3299
imp 3300 89
imp 3301 89
imp 3288 3302
imp 3303 89
imp 3304 89
imp 2767 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 127 208
imp 3311 89
imp 3310 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 2247 3317
imp 3318 89
imp 2451 3319
mp 2451 2729 2729
intro 3321
intro 3322
mp 3320 2729 3323
intro 3324
dne 3325
mp 2246 3326 2729
mp 1233 2729 3327
intro 3328
subst 206 0 282 2729 2969
mp 2246 3329 3330
intro 3331
mp 3279 3286 3332
mp 3276 3277 3333
spec 3272 142 3334
spec 3256 127 3335
mp 3228 3336 2729
mp 447 3204 3337
= 1 142
refl 127
law 3340
subst 3339 127 0 2729 3341
mp 2954 3338 3342
intro 3343
mp 1387 3203 3344
+ 17 282
= 3346 1139
+ 127 599
= 3348 1
+ 208 282
+ 6 599
= 3351 1
s 1899
+ 3353 282
* 599 17
s 3355
+ 3356 599
= 3357 1
* 282 6
s 3359
* 599 183
s 3361
s 1554
= 3362 3363
subst 3339 127 6 2729 3341
refl 3360
law 3366
subst 3364 6 127 3365 3367
+ 283 282
+ 51 3369
= 1 3362
= 3362 1
+ 3369 51
* 17 599
+ 3374 599
+ 3375 51
= 3376 1
+ 51 282
+ 283 3378
+ 3374 319
+ 3374 1
+ 51 3381
= 3380 3382
* 127 606
+ 3384 8
+ 3384 1
+ 5 3386
= 3385 3387
all 3388
spec 34 283 2729
spec 3389 51 3390
spec 3383 282 3391
+ 282 51
+ 283 3393
+ 599 51
+ 3374 3395
= 3396 3381
+ 1 599
= 1503 3398
spec 15 282 2729
spec 3399 51 3400
refl 3394
law 3402
subst 3397 3393 3378 3401 3403
+ 3375 1
+ 3374 1503
= 3405 3406
+ 3384 5
+ 3408 1
= 3409 3385
all 3410
spec 23 283 2729
spec 3411 282 3412
spec 3407 51 3413
subst 3377 3394 3379 3404 3414
subst 3377 3379 3370 3392 3415
s 3369
= 1 3376
+ 3369 0
s 3419
+ 3375 0
s 3421
= 3422 208
add0 3369
law 3424
refl 3420
law 3426
subst 3423 3419 3369 3425 3427
addS 3369 0
law 3429
subst 3377 3420 3417 3428 3430
refl 3373
law 3432
subst 3418 3373 3417 3431 3433
= 3362 208
= 3361 1
+ 51 5
* 282 3437
+ 51 17
* 599 3439
= 3440 1
+ 282 283
spec 3399 283 3400
* 282 51
+ 3444 1899
* 599 51
+ 3446 3355
= 3447 1
+ 282 1899
+ 599 3355
= 3450 1503
* 1 599
= 1554 3452
spec 66 282 2729
spec 3453 5 3454
refl 3449
law 3456
subst 3451 1899 283 3455 3457
+ 1 3355
= 3447 3459
spec 53 282 2729
refl 3445
law 3462
subst 3460 3444 282 3461 3463
subst 3448 3449 3442 3458 3464
* 599 319
+ 3446 1554
= 3466 3467
* 606 8
* 606 5
+ 3470 2293
= 3469 3471
all 3472
spec 74 282 2729
spec 3473 51 3474
spec 3468 5 3475
subst 3441 3445 3442 3465 3476
subst 3441 3442 3369 3443 3477
= 3361 1554
= 183 1
+ 5 51
= 25 42
spec 15 5 2729
spec 3482 51 3483
+ 17 51
= 1 3485
= 3485 1
+ 5 0
s 3488
+ 17 0
s 3490
= 3491 208
add0 5
law 3493
refl 3489
law 3495
subst 3492 3488 5 3494 3496
addS 5 0
law 3498
subst 3487 3489 6 3497 3499
refl 3481
law 3501
subst 3486 3481 6 3500 3502
subst 3480 3481 3437 3484 3503
refl 3359
law 3505
subst 3479 6 3437 3504 3506
subst 3436 3438 3369 3478 3507
subst 3435 3359 3369 3508 3367
subst 3372 3417 3373 3434 3509
subst 3372 3373 3370 3416 3510
subst 3371 3360 3370 3511 3367
+ 51 283
+ 3513 282
+ 51 3374
+ 3515 1
= 3516 3382
+ 3437 1
+ 51 8
= 3518 3519
all 3520
spec 23 51 2729
spec 3521 283 3522
spec 3517 282 3523
= 3357 3398
= 3356 1
+ 283 51
+ 1 3374
= 3381 3528
spec 15 283 2729
spec 3529 51 3530
+ 3374 51
= 1 3532
= 3532 1
+ 283 0
s 3535
+ 3374 0
s 3537
= 3538 208
add0 283
law 3540
refl 3536
law 3542
subst 3539 3535 283 3541 3543
addS 283 0
law 3545
subst 3534 3536 284 3544 3546
refl 3527
law 3548
subst 3533 3527 284 3547 3549
= 3356 208
refl 3353
law 3552
subst 3551 1899 283 3455 3553
subst 3526 284 3527 3550 3554
subst 3526 3527 3513 3531 3555
refl 3354
law 3557
subst 3525 3353 3513 3556 3558
subst 3358 3514 3370 3524 3559
subst 3358 3370 3360 3512 3560
subst 3358 3360 1139 3368 3561
+ 208 599
= 3351 3563
imp 3231 3098
imp 3565 89
imp 3566 89
imp 262 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
= 184 1511
imp 3576 89
all 3577
imp 3578 89
imp 3579 2271
all 3580
all 3581
+ 3082 1
s 810
* 3584 5
s 3585
= 3583 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 777
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
imp 3599 89
imp 3582 3600
imp 3601 89
imp 3602 89
imp 262 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
+ 1249 1
= 3612 51
imp 3613 89
all 3614
imp 3615 89
imp 3616 1415
v n15
* 5 3618
s 3619
+ 3620 1
= 3621 288
imp 3622 89
all 3623
imp 3624 89
+ 293 3619
= 142 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 281 3633
imp 1011 3634
all 3635
all 3636
imp 3637 1046
imp 3638 89
imp 3639 89
imp 262 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 2635
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
= 247 1249
imp 3654 89
all 3655
imp 3656 89
* 1249 1
= 3658 5
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 2645 3663
imp 3657 3664
imp 3665 89
imp 3653 3666
imp 3667 89
imp 3668 89
imp 2602 3669
imp 3670 89
imp 3671 89
imp 3617 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
= 1 3355
imp 3677 3678
imp 3611 3679
= 184 2255
imp 3681 89
all 3682
imp 3683 89
imp 3684 2619
all 3685
all 3686
s 1249
* 3688 5
s 3689
= 649 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 142
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 3703 89
imp 3687 3704
imp 3705 89
imp 3706 89
imp 262 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
+ 1511 1
= 3716 51
imp 3717 89
all 3718
imp 3719 89
imp 3720 1415
v n16
* 5 3722
s 3723
+ 3724 1
= 3725 288
imp 3726 89
all 3727
imp 3728 89
+ 293 3723
= 142 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3729 3735
imp 3736 89
imp 281 3737
imp 1011 3738
all 3739
all 3740
imp 3741 1046
imp 3742 89
imp 3743 89
imp 262 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 1418
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
= 247 1511
imp 3758 89
all 3759
imp 3760 89
* 1511 1
= 3762 5
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 1234 3767
imp 3761 3768
imp 3769 89
imp 3757 3770
imp 3771 89
imp 3772 89
imp 1417 3773
imp 3774 89
imp 3775 89
imp 3721 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
* 606 127
= 1 3782
imp 3781 3783
imp 3715 3784
all 3785
imp 2787 1082
imp 3787 89
imp 3788 89
imp 262 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
+ 2255 1
= 3798 51
imp 3799 89
all 3800
imp 3801 89
imp 3802 1415
v n17
* 5 3804
s 3805
+ 3806 1
= 3807 288
imp 3808 89
all 3809
imp 3810 89
+ 293 3805
= 142 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3811 3817
imp 3818 89
imp 281 3819
imp 1011 3820
all 3821
all 3822
imp 3823 1046
imp 3824 89
imp 3825 89
imp 262 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 1418
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
= 247 2255
imp 3840 89
all 3841
imp 3842 89
* 2255 1
= 3844 5
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 1234 3849
imp 3843 3850
imp 3851 89
imp 3839 3852
imp 3853 89
imp 3854 89
imp 1417 3855
imp 3856 89
imp 3857 89
imp 3803 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
= 1 2148
imp 3863 3864
imp 3797 3865
all 3866
all 3867
imp 2766 1233
imp 3287 1233
imp 1180 2784
all 3871
all 3872
imp 3873 1367
imp 3874 89
imp 3875 89
imp 262 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 3290
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 3299
imp 3890 89
imp 3891 89
imp 3870 3892
imp 3893 89
imp 3894 89
imp 3869 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
= 59 810
imp 3901 89
all 3902
imp 3903 89
= 1 777
imp 2216 3905
imp 3904 3906
all 3907
imp 3908 89
imp 2644 3909
imp 3910 89
= 59 1249
imp 3912 89
all 3913
imp 3914 89
= 1 810
imp 2216 3916
imp 3915 3917
all 3918
imp 3919 89
imp 2807 3920
imp 3921 89
= 777 0
imp 3923 1415
= 64 810
imp 3925 89
imp 3648 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3923 89
imp 3932 3663
imp 3657 3933
imp 3934 89
imp 3931 3935
imp 3936 89
imp 3937 89
imp 3924 3938
imp 3939 89
imp 3940 89
imp 3617 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3637 1082
imp 3947 89
imp 3948 89
imp 262 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
+ 2603 1
= 3958 51
imp 3959 89
all 3960
imp 3961 89
imp 3962 1415
v n18
* 5 3964
s 3965
+ 3966 1
= 3967 288
imp 3968 89
all 3969
imp 3970 89
+ 293 3965
= 142 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3971 3977
imp 3978 89
imp 281 3979
imp 1011 3980
all 3981
all 3982
imp 3983 1046
imp 3984 89
imp 3985 89
imp 262 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 1418
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
= 247 2603
imp 4000 89
all 4001
imp 4002 89
* 2603 1
= 4004 5
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 1234 4009
imp 4003 4010
imp 4011 89
imp 3999 4012
imp 4013 89
imp 4014 89
imp 1417 4015
imp 4016 89
imp 4017 89
imp 3963 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 2547
imp 3957 4024
all 4025
all 4026
all 4027
imp 3946 4028
imp 3296 4029
imp 3922 4030
= 59 1511
imp 4032 89
all 4033
imp 4034 89
= 1 1249
imp 2216 4036
imp 4035 4037
all 4038
imp 4039 89
imp 3657 4040
imp 4041 89
+ 2768 1
= 4043 51
imp 4044 89
all 4045
imp 4046 89
imp 4047 1415
v n19
* 5 4049
s 4050
+ 4051 1
= 4052 288
imp 4053 89
all 4054
imp 4055 89
+ 293 4050
= 142 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 281 4064
imp 1011 4065
all 4066
all 4067
imp 4068 1046
imp 4069 89
imp 4070 89
imp 262 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 1418
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
= 247 2768
imp 4085 89
all 4086
imp 4087 89
* 2768 1
= 4089 5
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 1234 4094
imp 4088 4095
imp 4096 89
imp 4084 4097
imp 4098 89
imp 4099 89
imp 1417 4100
imp 4101 89
imp 4102 89
imp 4048 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 2547
imp 2527 4109
all 4110
all 4111
all 4112
imp 3781 4113
imp 2428 4114
imp 4042 4115
all 4116
spec 2557 606 2729
spec 4117 599 4118
spec 4031 5 4119
mp 3911 4120 2729
imp 2601 1350
imp 3946 2951
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 2645 4127
imp 4128 89
imp 4122 4129
mp 4122 2729 2729
intro 4131
intro 4132
mp 4130 2729 4133
intro 4134
dne 4135
mp 2601 4136 2729
mp 1350 2729 4137
intro 4138
mp 2645 4121 4139
mp 3900 4140 2729
spec 3868 282 4141
spec 3786 142 4142
spec 3680 1 4143
mp 3575 4144 2729
mp 2995 4145 2729
refl 3350
law 4147
subst 3564 1 1899 4146 4148
subst 3352 3354 1139 3562 4149
= 3348 3398
refl 3346
law 4152
subst 4151 17 208 2729 4153
subst 3349 3350 1139 4150 4154
intro 4155
mp 2996 2729 3151
intro 4157
dne 4158
mp 2666 4156 4159
intro 4160
mp 2995 2729 2729
intro 4162
intro 4163
mp 2996 2729 4164
intro 4165
dne 4166
mp 2995 4161 4167
intro 4168
mp 2997 4169 2729
mp 3347 2729 4170
intro 4171
gen 4172
mp 2999 3345 4173
intro 4174
dne 4175
intro 4176
mp 2666 4177 3154
intro 4178
mp 2665 4179 3162
intro 4180
mp 2669 4181 2729
mp 3197 2729 4182
intro 4183
gen 4184
mp 2671 3195 4185
intro 4186
dne 4187
intro 4188
intro 4189
mp 2712 3185 4190
intro 4191
mp 2715 2949 4192
intro 4193
intro 4194
intro 4195
intro 4196
intro 4197
gen 4198
gen 4199
gen 4200
gen 4201
gen 4202
gen 4203
mp 2728 2733 4204
intro 4205
= 184 1296
imp 4207 89
all 4208
imp 4209 89
imp 4210 1115
all 4211
all 4212
s 650
* 4214 5
s 4215
= 649 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 142
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4229 89
imp 4213 4230
imp 4231 89
imp 4232 89
imp 262 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
= 1 267
imp 2546 4242
imp 4241 4243
all 4244
all 4245
imp 2551 4246
all 4247
imp 266 1027
all 4249
all 4250
= 649 249
imp 4252 89
all 4253
imp 4254 89
+ 254 142
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
imp 4263 89
imp 4251 4264
imp 4265 89
imp 4266 89
imp 262 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 1586 1418
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 1234 1598
imp 1552 4281
imp 4282 89
imp 4280 4283
imp 4284 89
imp 4285 89
imp 1417 4286
imp 4287 89
imp 4288 89
imp 1571 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
* 0 17
= 1 4295
imp 4294 4296
imp 4275 4297
all 4298
all 4299
ind 2551
* 0 127
= 1 4302
spec 49 17 2729
refl 4295
law 4305
subst 4303 4295 0 4304 4306
imp 1586 1658
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 1664 1598
imp 1552 4313
imp 4314 89
imp 4312 4315
imp 4316 89
imp 4317 89
imp 1656 4318
imp 4319 89
imp 4320 89
imp 1571 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 2487 1658
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 1664 2335
imp 2234 4332
imp 4333 89
imp 4331 4334
imp 4335 89
imp 4336 89
imp 1656 4337
imp 4338 89
imp 4339 89
imp 2473 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 206
spec 1680 142 2729
spec 4346 1 4347
imp 1415 1233
= 64 17
imp 4350 89
imp 2325 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 2428 2335
imp 2234 4357
imp 4358 89
imp 4356 4359
imp 4360 89
imp 4361 89
imp 4349 4362
imp 4363 89
imp 4364 89
imp 2310 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 2871 968
imp 4371 89
imp 4372 89
imp 262 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 980
spec 982 127 2729
spec 4382 5 4383
mp 4275 4384 2729
subst 4370 5 51 4385 2729
mp 4326 4348 4386
subst 119 0 4295 4307 4387
intro 4388
intro 4389
gen 4390
gen 4391
mp 4300 4301 4392
* 1 282
= 17 4394
imp 4395 89
imp 1378 4396
imp 4397 89
imp 4398 89
all 4399
= 184 3082
imp 4401 89
all 4402
imp 4403 89
imp 4404 1265
all 4405
all 4406
s 876
* 4408 5
s 4409
= 752 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 127
= 17 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
imp 4423 89
imp 4407 4424
imp 4425 89
imp 4426 89
imp 262 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
= 5 3452
imp 4436 89
imp 1541 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4435 4442
imp 880 1527
all 4444
all 4445
imp 4446 996
imp 4447 89
imp 4448 89
imp 262 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
* 1 606
= 5 4458
imp 4459 89
imp 2487 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4457 4465
all 4466
spec 1068 142 2729
spec 4467 17 4468
spec 4443 5 4469
mp 4241 4470 2729
= 5 514
imp 2859 89
all 4473
imp 3648 1418
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 1234 3663
imp 3657 4480
imp 4481 89
imp 4479 4482
imp 4483 89
imp 4484 89
imp 1417 4485
imp 4486 89
imp 4487 89
imp 3617 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
spec 1772 599 2729
spec 4496 1 4497
* 648 282
= 17 4499
= 127 1
+ 1 282
+ 5 599
= 4503 1
* 142 282
+ 4505 282
* 650 599
= 1 4507
= 4507 1
+ 51 142
* 4510 282
* 3378 599
= 4512 1
+ 282 4505
spec 3399 4505 3400
* 51 282
+ 4516 4505
* 51 599
* 282 599
+ 4518 4519
+ 1 4519
= 4520 4521
spec 56 282 2729
refl 4517
law 4524
subst 4522 4516 282 4523 4525
* 3378 1
+ 55 1283
= 4527 4528
* 3437 1
+ 55 59
= 4530 4531
all 4532
spec 80 51 2729
spec 4533 142 4534
spec 4529 282 4535
subst 4513 4517 4514 4526 4536
subst 4513 4514 4506 4515 4537
= 4507 3452
= 650 1
+ 142 51
= 1344 4502
spec 15 142 2729
spec 4542 51 4543
= 1 3393
= 3393 1
+ 142 0
s 4547
+ 282 0
s 4549
= 4550 208
add0 142
law 4552
refl 4548
law 4554
subst 4551 4547 142 4553 4555
addS 142 0
law 4557
subst 4546 4548 648 4556 4558
refl 4541
law 4560
subst 4545 4541 648 4559 4561
subst 4540 4541 4510 4544 4562
refl 4499
law 4564
subst 4539 648 4510 4563 4565
subst 4509 4511 4506 4538 4566
subst 4508 4499 4506 4567 4565
= 4503 3398
= 649 1298
imp 4570 89
all 4571
imp 4572 89
+ 1303 142
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 4581 89
imp 1530 4582
imp 4583 89
imp 4584 89
imp 262 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 3078 2271
all 4594
all 4595
= 2570 3084
imp 4597 89
all 4598
imp 4599 89
+ 3089 282
= 17 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
imp 4608 89
imp 4596 4609
imp 4610 89
imp 4611 89
imp 262 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 64 142
imp 4621 89
imp 3648 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 1387 3663
imp 3657 4628
imp 4629 89
imp 4627 4630
imp 4631 89
imp 4632 89
imp 2975 4633
imp 4634 89
imp 4635 89
imp 3617 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
= 1 4519
imp 4641 4642
imp 4620 4643
imp 3579 2619
all 4645
all 4646
= 649 3586
imp 4648 89
all 4649
imp 4650 89
+ 3591 142
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
imp 4659 89
imp 4647 4660
imp 4661 89
imp 4662 89
imp 262 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
* 599 606
= 1 4672
imp 3781 4673
imp 4671 4674
all 4675
spec 4676 5 2729
spec 4644 1 4677
mp 4593 4678 2729
mp 2859 4679 2729
refl 4502
law 4681
subst 4569 1 4505 4680 4682
subst 4504 4506 4499 4568 4683
imp 2766 2601
imp 3287 2601
imp 3684 2784
all 4687
all 4688
= 752 3690
imp 4690 89
all 4691
imp 4692 89
+ 3695 127
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
imp 4701 89
imp 4689 4702
imp 4703 89
imp 4704 89
imp 262 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 3290
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 3299
imp 4719 89
imp 4720 89
imp 4686 4721
imp 4722 89
imp 4723 89
imp 4685 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 2766 1350
* 17 606
= 4731 0
imp 4732 1350
imp 1292 2784
all 4734
all 4735
imp 4736 1312
imp 4737 89
imp 4738 89
imp 262 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
* 127 777
= 64 4748
imp 4749 89
imp 4747 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4732 89
imp 4756 2813
imp 2807 4757
imp 4758 89
imp 4755 4759
imp 4760 89
imp 4761 89
imp 4733 4762
imp 4763 89
imp 4764 89
imp 4730 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 3616 1509
= 4748 0
imp 4772 1509
imp 3078 3634
all 4774
all 4775
imp 4776 3244
imp 4777 89
imp 4778 89
imp 262 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
* 142 810
= 64 4788
imp 4789 89
imp 4787 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4772 89
imp 4796 3663
imp 3657 4797
imp 4798 89
imp 4795 4799
imp 4800 89
imp 4801 89
imp 4773 4802
imp 4803 89
imp 4804 89
imp 4771 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 3616 1233
imp 1180 3634
all 4812
all 4813
imp 4814 1367
imp 4815 89
imp 4816 89
imp 262 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 4622
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 4630
imp 4831 89
imp 4832 89
imp 1351 4833
imp 4834 89
imp 4835 89
imp 4811 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
= 127 8
imp 3946 4842
imp 4841 4843
imp 4810 4844
imp 3720 2246
= 4788 0
imp 4847 2246
imp 3579 3738
all 4849
all 4850
= 752 3586
imp 4852 89
all 4853
imp 4854 89
+ 3591 127
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4855 4861
imp 4862 89
imp 4863 89
imp 4851 4864
imp 4865 89
imp 4866 89
imp 262 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
* 282 1249
= 64 4876
imp 4877 89
imp 4875 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4847 89
imp 4884 3767
imp 3761 4885
imp 4886 89
imp 4883 4887
imp 4888 89
imp 4889 89
imp 4848 4890
imp 4891 89
imp 4892 89
imp 4846 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 3720 1233
imp 1180 3738
all 4900
all 4901
imp 4902 1367
imp 4903 89
imp 4904 89
imp 262 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 1588
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 1553 3767
imp 3761 4919
imp 4920 89
imp 4918 4921
imp 4922 89
imp 4923 89
imp 2311 4924
imp 4925 89
imp 4926 89
imp 4899 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
= 810 0
imp 4933 1415
= 64 1249
imp 4935 89
imp 3752 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4933 89
imp 4942 3767
imp 3761 4943
imp 4944 89
imp 4941 4945
imp 4946 89
imp 4947 89
imp 4934 4948
imp 4949 89
imp 4950 89
imp 3721 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
= 142 8
imp 4956 4957
imp 4932 4958
imp 4898 4959
all 4960
imp 3802 1350
= 4876 0
imp 4963 1350
imp 1292 3820
all 4965
all 4966
imp 4967 1312
imp 4968 89
imp 4969 89
imp 262 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
* 599 1511
= 64 4979
imp 4980 89
imp 4978 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4963 89
imp 4987 3849
imp 3843 4988
imp 4989 89
imp 4986 4990
imp 4991 89
imp 4992 89
imp 4964 4993
imp 4994 89
imp 4995 89
imp 4962 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 3802 1233
imp 1180 3820
all 5003
all 5004
imp 5005 1367
imp 5006 89
imp 5007 89
imp 262 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 2453
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 2247 3849
imp 3843 5022
imp 5023 89
imp 5021 5024
imp 5025 89
imp 5026 89
imp 2451 5027
imp 5028 89
imp 5029 89
imp 5002 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
= 1249 0
imp 5036 1415
= 64 1511
imp 5038 89
imp 3834 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5036 89
imp 5045 3849
imp 3843 5046
imp 5047 89
imp 5044 5048
imp 5049 89
imp 5050 89
imp 5037 5051
imp 5052 89
imp 5053 89
imp 3803 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 2504
imp 5035 5060
imp 5001 5061
all 5062
all 5063
imp 3962 1350
* 599 142
= 5066 0
imp 5067 1350
imp 1292 3980
all 5069
all 5070
imp 5071 1312
imp 5072 89
imp 5073 89
imp 262 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
* 606 282
= 64 5083
imp 5084 89
imp 5082 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5067 89
imp 5091 4009
imp 4003 5092
imp 5093 89
imp 5090 5094
imp 5095 89
imp 5096 89
imp 5068 5097
imp 5098 89
imp 5099 89
imp 5065 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 3962 1233
imp 2601 1233
imp 1180 3980
all 5108
all 5109
imp 5110 1367
imp 5111 89
imp 5112 89
imp 262 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 2635
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 2645 4009
imp 4003 5127
imp 5128 89
imp 5126 5129
imp 5130 89
imp 5131 89
imp 5107 5132
imp 5133 89
imp 5134 89
imp 5106 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 3994 1588
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 1553 4009
imp 4003 5146
imp 5147 89
imp 5145 5148
imp 5149 89
imp 5150 89
imp 1572 5151
imp 5152 89
imp 5153 89
imp 3963 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 2504
imp 5140 5160
imp 5105 5161
all 5162
all 5163
all 5164
imp 207 5165
imp 1234 5166
imp 3922 5167
imp 4047 1350
imp 1292 4065
all 5170
all 5171
imp 5172 1312
imp 5173 89
imp 5174 89
imp 262 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 2431
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 2399 4094
imp 4088 5189
imp 5190 89
imp 5188 5191
imp 5192 89
imp 5193 89
imp 2429 5194
imp 5195 89
imp 5196 89
imp 5169 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 4047 1233
imp 1180 4065
all 5204
all 5205
imp 5206 1367
imp 5207 89
imp 5208 89
imp 262 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 2453
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 2247 4094
imp 4088 5223
imp 5224 89
imp 5222 5225
imp 5226 89
imp 5227 89
imp 2451 5228
imp 5229 89
imp 5230 89
imp 5203 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 4079 1588
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 1553 4094
imp 4088 5242
imp 5243 89
imp 5241 5244
imp 5245 89
imp 5246 89
imp 1572 5247
imp 5248 89
imp 5249 89
imp 4048 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 2504
imp 5236 5256
imp 5202 5257
all 5258
all 5259
all 5260
imp 207 5261
imp 2428 5262
imp 4042 5263
all 5264
spec 2515 606 2729
spec 5265 5 5266
spec 5168 599 5267
mp 3911 5268 2729
= 0 5
spec 3130 5 3131
imp 4596 3244
imp 5272 89
imp 5273 89
imp 262 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 332
imp 770 2619
all 5284
all 5285
imp 5286 864
imp 5287 89
imp 5288 89
imp 262 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 332
all 5298
= 319 606
imp 5300 89
all 5301
imp 5302 89
spec 1750 599 2729
= 0 599
imp 5305 89
= 2 606
imp 5307 89
all 5308
imp 5309 89
spec 2963 599 2964
spec 112 599 2729
mp 5310 5311 5312
subst 206 0 599 2729 2969
mp 2601 2729 5314
intro 5315
mp 5306 5313 5316
mp 5303 5304 5317
spec 5299 142 5318
spec 5283 5 5319
mp 4593 5320 2729
mp 328 5271 5321
refl 5
law 5323
subst 1777 5 0 2729 5324
mp 5270 5322 5325
intro 5326
mp 2428 5269 5327
mp 2645 5328 2729
spec 5064 17 5329
spec 4961 1 5330
spec 4845 282 5331
imp 1415 1509
imp 4787 4351
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 2428 3663
imp 3657 5339
imp 5340 89
imp 5338 5341
imp 5342 89
imp 5343 89
imp 5333 5344
imp 5345 89
imp 5346 89
imp 4771 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
subst 5352 127 937 2729 2729
mp 4770 5332 5353
mp 2859 5354 2729
mp 4729 5355 2729
subst 4501 4502 4499 4684 5356
mp 4500 2729 5357
intro 5358
gen 5359
mp 4474 4498 5360
intro 5361
dne 5362
intro 5363
mp 4395 2729 2729
intro 5365
intro 5366
mp 4397 2729 5367
intro 5368
dne 5369
mp 4395 5364 5370
intro 5371
mp 1378 2729 2729
intro 5373
intro 5374
mp 4397 2729 5375
intro 5376
dne 5377
mp 1378 5372 5378
intro 5379
mp 4398 5380 2729
mp 4472 2729 5381
intro 5382
gen 5383
mp 4400 4471 5384
intro 5385
dne 5386
intro 5387
intro 5388
gen 5389
gen 5390
intro 5391
gen 5392
mp 4248 4393 5393
intro 5394
intro 5395
intro 5396
gen 5397
gen 5398
gen 5399
mp 2558 4206 5400
intro 5401
= 127 18
imp 2599 1233
imp 1180 2619
all 5405
all 5406
imp 5407 1367
imp 5408 89
imp 5409 89
imp 262 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 2453
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 2247 2651
imp 2644 5424
imp 5425 89
imp 5423 5426
imp 5427 89
imp 5428 89
imp 2451 5429
imp 5430 89
imp 5431 89
imp 5404 5432
imp 5433 89
imp 5434 89
all 5435
= 142 2347
imp 2766 2246
* 606 599
= 5439 0
imp 5440 2246
imp 3579 2784
all 5442
all 5443
imp 5444 4864
imp 5445 89
imp 5446 89
imp 262 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
* 777 606
= 64 5456
imp 5457 89
imp 5455 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5440 89
imp 5464 2813
imp 2807 5465
imp 5466 89
imp 5463 5467
imp 5468 89
imp 5469 89
imp 5441 5470
imp 5471 89
imp 5472 89
imp 5438 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
= 5456 0
imp 5479 1415
* 810 777
= 64 5481
imp 5482 89
imp 3648 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5479 89
imp 5489 3663
imp 3657 5490
imp 5491 89
imp 5488 5492
imp 5493 89
imp 5494 89
imp 5480 5495
imp 5496 89
imp 5497 89
imp 3617 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
+ 142 127
= 1 5504
imp 5503 5505
imp 2599 2348
= 2391 0
imp 5508 2348
imp 2357 2619
all 5510
all 5511
imp 5512 2378
imp 5513 89
imp 5514 89
imp 262 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
= 2390 5439
imp 5524 89
imp 5523 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5508 89
= 2646 69
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5531 5536
imp 2644 5537
imp 5538 89
imp 5530 5539
imp 5540 89
imp 5541 89
imp 5509 5542
imp 5543 89
imp 5544 89
imp 5507 5545
imp 5546 89
= 5504 0
imp 2766 5548
imp 5440 5548
+ 1249 810
= 184 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 2784
all 5556
all 5557
+ 777 606
s 5559
* 5560 5
s 5561
= 752 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 127
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5575 89
imp 5558 5576
imp 5577 89
imp 5578 89
imp 262 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 5458
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 5467
imp 5593 89
imp 5594 89
imp 5550 5595
imp 5596 89
imp 5597 89
imp 5549 5598
imp 5599 89
= 5481 0
imp 5601 1415
* 1249 810
= 64 5603
imp 5604 89
imp 3752 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5601 89
imp 5611 3767
imp 3761 5612
imp 5613 89
imp 5610 5614
imp 5615 89
imp 5616 89
imp 5602 5617
imp 5618 89
imp 5619 89
imp 3721 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
+ 282 142
= 1 5626
imp 5625 5627
all 5628
imp 5600 5629
= 5603 0
imp 5631 1415
* 1511 1249
= 64 5633
imp 5634 89
imp 3834 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5631 89
imp 5641 3849
imp 3843 5642
imp 5643 89
imp 5640 5644
imp 5645 89
imp 5646 89
imp 5632 5647
imp 5648 89
imp 5649 89
imp 3803 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 1777
all 5656
imp 5500 5657
all 5658
imp 5159 1777
all 5660
imp 3778 5661
all 5662
all 5663
spec 1783 606 2729
spec 5664 2391 5665
spec 5659 2347 5666
spec 5630 59 5667
imp 2599 1350
imp 1292 2619
all 5670
all 5671
imp 5672 1312
imp 5673 89
imp 5674 89
imp 262 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 1379 606
imp 5684 89
imp 5683 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
= 2646 17
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 2645 5695
imp 2644 5696
imp 5697 89
imp 5690 5698
imp 5699 89
imp 5700 89
imp 4122 5701
imp 5702 89
imp 5703 89
imp 5669 5704
imp 5705 89
imp 2766 1509
imp 3287 1509
imp 3078 2784
all 5709
all 5710
imp 5711 3244
imp 5712 89
imp 5713 89
imp 262 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
= 1058 777
imp 5723 89
imp 5722 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
= 2808 127
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 3296 5734
imp 2807 5735
imp 5736 89
imp 5729 5737
imp 5738 89
imp 5739 89
imp 5708 5740
imp 5741 89
imp 5742 89
imp 5707 5743
imp 5744 89
imp 4747 2635
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 2645 2813
imp 2807 5751
imp 5752 89
imp 5750 5753
imp 5754 89
imp 5755 89
imp 4122 5756
imp 5757 89
imp 5758 89
imp 4730 5759
imp 5760 89
* 1 163
= 5762 5456
imp 5763 89
imp 5587 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
= 2808 163
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5464 5774
imp 2807 5775
imp 5776 89
imp 5769 5777
imp 5778 89
imp 5779 89
imp 5550 5780
imp 5781 89
imp 5782 89
imp 5549 5783
imp 5784 89
imp 5761 5785
imp 5745 5786
imp 2645 5787
imp 3296 5788
imp 3922 5789
imp 3616 2246
imp 3923 2246
imp 3579 3634
all 5793
all 5794
imp 5795 4864
imp 5796 89
imp 5797 89
imp 262 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
= 1379 810
imp 5807 89
imp 5806 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
= 3658 17
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 3932 5818
imp 3657 5819
imp 5820 89
imp 5813 5821
imp 5822 89
imp 5823 89
imp 5792 5824
imp 5825 89
imp 5826 89
imp 5791 5827
imp 5828 89
imp 4787 3290
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 3296 3663
imp 3657 5835
imp 5836 89
imp 5834 5837
imp 5838 89
imp 5839 89
imp 5708 5840
imp 5841 89
imp 5842 89
imp 4771 5843
imp 5844 89
= 5626 0
imp 3616 5846
imp 5479 5846
+ 1511 1249
= 184 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 3634
all 5854
all 5855
s 2353
* 5857 5
s 5858
= 752 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 127
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 5872 89
imp 5856 5873
imp 5874 89
imp 5875 89
imp 262 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
= 2390 5481
imp 5885 89
imp 5884 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
= 3658 69
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5489 5896
imp 3657 5897
imp 5898 89
imp 5891 5899
imp 5900 89
imp 5901 89
imp 5848 5902
imp 5903 89
imp 5904 89
imp 5847 5905
imp 5906 89
imp 5845 5907
imp 5829 5908
imp 3296 5909
imp 3932 5910
imp 4042 5911
all 5912
= 59 2255
imp 5914 89
all 5915
imp 5916 89
= 1 1511
imp 2216 5918
imp 5917 5919
all 5920
imp 5921 89
imp 3761 5922
imp 5923 89
imp 3720 2601
imp 4933 2601
imp 3684 3738
all 5927
all 5928
imp 5929 4702
imp 5930 89
imp 5931 89
imp 262 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
= 1379 1249
imp 5941 89
imp 5940 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
= 3762 17
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 4942 5952
imp 3761 5953
imp 5954 89
imp 5947 5955
imp 5956 89
imp 5957 89
imp 5926 5958
imp 5959 89
imp 5960 89
imp 5925 5961
imp 5962 89
imp 3923 1233
imp 4913 3926
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 3932 3767
imp 3761 5970
imp 5971 89
imp 5969 5972
imp 5973 89
imp 5974 89
imp 5964 5975
imp 5976 89
imp 5977 89
imp 4899 5978
imp 5979 89
+ 599 17
= 5981 0
imp 3720 5982
imp 5601 5982
+ 2255 777
= 184 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 3738
all 5990
all 5991
+ 1249 599
s 5993
* 5994 5
s 5995
= 752 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 127
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 6009 89
imp 5992 6010
imp 6011 89
imp 6012 89
imp 262 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
= 2390 5603
imp 6022 89
imp 6021 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
= 3762 69
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 5611 6033
imp 3761 6034
imp 6035 89
imp 6028 6036
imp 6037 89
imp 6038 89
imp 5984 6039
imp 6040 89
imp 6041 89
imp 5983 6042
imp 6043 89
imp 5980 6044
imp 5963 6045
imp 3932 6046
imp 4942 6047
imp 5924 6048
all 6049
all 6050
= 59 2603
imp 6052 89
all 6053
imp 6054 89
= 1 2255
imp 2216 6056
imp 6055 6057
all 6058
imp 6059 89
imp 3843 6060
imp 6061 89
imp 5036 1350
= 1379 1511
imp 6064 89
imp 4978 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
= 3844 17
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 5045 6075
imp 3843 6076
imp 6077 89
imp 6070 6078
imp 6079 89
imp 6080 89
imp 6063 6081
imp 6082 89
imp 6083 89
imp 4962 6084
imp 6085 89
imp 4933 1233
imp 5016 4936
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 4942 3849
imp 3843 6093
imp 6094 89
imp 6092 6095
imp 6096 89
imp 6097 89
imp 6087 6098
imp 6099 89
imp 6100 89
imp 5002 6101
imp 6102 89
imp 3802 2348
imp 5631 2348
imp 2357 3820
all 6106
all 6107
imp 6108 2378
imp 6109 89
imp 6110 89
imp 262 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
= 2390 5633
imp 6120 89
imp 6119 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
= 3844 69
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 5641 6131
imp 3843 6132
imp 6133 89
imp 6126 6134
imp 6135 89
imp 6136 89
imp 6105 6137
imp 6138 89
imp 6139 89
imp 6104 6140
imp 6141 89
imp 6103 6142
imp 6086 6143
imp 4942 6144
imp 5045 6145
imp 6062 6146
all 6147
all 6148
all 6149
= 59 2768
imp 6151 89
all 6152
imp 6153 89
= 1 2603
imp 2216 6155
imp 6154 6156
all 6157
imp 6158 89
imp 4003 6159
imp 6160 89
= 1511 0
imp 6162 89
imp 6162 1350
= 1379 2255
imp 6165 89
imp 5082 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
= 4004 17
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6163 6176
imp 4003 6177
imp 6178 89
imp 6171 6179
imp 6180 89
imp 6181 89
imp 6164 6182
imp 6183 89
imp 6184 89
imp 5065 6185
imp 6186 89
imp 5121 1588
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 5148
imp 6193 89
imp 6194 89
imp 2311 6195
imp 6196 89
imp 6197 89
imp 5106 6198
imp 6199 89
imp 3962 2348
* 1511 142
= 6202 0
imp 6203 2348
imp 2357 3980
all 6205
all 6206
imp 6207 2378
imp 6208 89
imp 6209 89
imp 262 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
* 2255 282
= 2390 6219
imp 6220 89
imp 6218 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6203 89
= 4004 69
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6227 6232
imp 4003 6233
imp 6234 89
imp 6226 6235
imp 6236 89
imp 6237 89
imp 6204 6238
imp 6239 89
imp 6240 89
imp 6201 6241
imp 6242 89
imp 6200 6243
imp 6187 6244
imp 1553 6245
imp 6163 6246
imp 6161 6247
all 6248
all 6249
all 6250
all 6251
= 59 3618
imp 6253 89
all 6254
imp 6255 89
= 1 2768
imp 2216 6257
imp 6256 6258
all 6259
imp 6260 89
imp 4088 6261
imp 6262 89
imp 5183 2287
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
= 4089 17
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 2247 6273
imp 4088 6274
imp 6275 89
imp 6268 6276
imp 6277 89
imp 6278 89
imp 2254 6279
imp 6280 89
imp 6281 89
imp 5169 6282
imp 6283 89
imp 5217 1588
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 5244
imp 6290 89
imp 6291 89
imp 2311 6292
imp 6293 89
imp 6294 89
imp 5203 6295
imp 6296 89
imp 4047 2348
imp 2357 4065
all 6299
all 6300
imp 6301 2378
imp 6302 89
imp 6303 89
imp 262 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 2393
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
= 4089 69
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 2399 6322
imp 4088 6323
imp 6324 89
imp 6317 6325
imp 6326 89
imp 6327 89
imp 2352 6328
imp 6329 89
imp 6330 89
imp 6298 6331
imp 6332 89
imp 6297 6333
imp 6284 6334
imp 1553 6335
imp 2247 6336
imp 6263 6337
all 6338
all 6339
all 6340
all 6341
all 6342
spec 2426 606 2729
spec 6343 599 6344
spec 6252 282 6345
spec 6150 127 6346
spec 6051 17 6347
spec 5913 5 6348
spec 5790 1 6349
mp 3911 6350 2729
mp 2645 6351 2729
mp 2247 6352 2729
mp 5706 6353 2729
mp 5434 6354 2729
mp 5547 5668 6355
spec 5506 142 6356
mp 5478 6357 2729
mp 5437 2729 6358
intro 6359
gen 6360
mp 5436 2729 6361
intro 6362
dne 6363
mp 5403 2729 6364
intro 6365
gen 6366
mp 2471 2729 6367
intro 6368
dne 6369
intro 6370
intro 6371
intro 6372
gen 6373
gen 6374
gen 6375
intro 6376
intro 6377
intro 6378
gen 6379
gen 6380
gen 6381
mp 2516 5402 6382
intro 6383
imp 2599 5548
imp 5508 5548
imp 5555 2619
all 6387
all 6388
imp 6389 5576
imp 6390 89
imp 6391 89
imp 262 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
* 1 436
= 6401 5439
imp 6402 89
imp 6400 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
= 2646 436
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 5531 6413
imp 2644 6414
imp 6415 89
imp 6408 6416
imp 6417 89
imp 6418 89
imp 6386 6419
imp 6420 89
imp 6421 89
imp 6385 6422
imp 6423 89
imp 5683 2287
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 2247 5695
imp 2644 6430
imp 6431 89
imp 6429 6432
imp 6433 89
imp 6434 89
imp 2254 6435
imp 6436 89
imp 6437 89
imp 5669 6438
imp 6439 89
imp 2766 5846
imp 5440 5846
imp 5853 2784
all 6443
all 6444
imp 6445 5873
imp 6446 89
imp 6447 89
imp 262 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
* 1 2025
= 6457 5456
imp 6458 89
imp 6456 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
= 2808 2025
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 5464 6469
imp 2807 6470
imp 6471 89
imp 6464 6472
imp 6473 89
imp 6474 89
imp 6442 6475
imp 6476 89
imp 6477 89
imp 6441 6478
imp 6479 89
= 247 51
imp 6481 89
all 6482
imp 6483 89
spec 196 51 2729
= 3612 5
imp 6486 89
all 6487
imp 6488 89
= 247 5
imp 6490 89
all 6491
imp 6492 89
imp 6489 6493
imp 3657 6494
= 247 17
imp 6496 89
all 6497
imp 6498 89
imp 123 6493
imp 6499 6500
all 6501
spec 140 246 2729
spec 6502 777 6503
spec 6495 51 6504
mp 2807 2729 2729
intro 6506
intro 6507
mp 3921 2729 6508
intro 6509
dne 6510
mp 2807 6505 6511
mp 2766 6512 2729
mp 6484 6485 6513
intro 6514
dne 6515
intro 6516
mp 6441 2729 6517
= 0 5439
= 319 5456
imp 6520 89
all 6521
imp 6522 89
spec 3130 5439 3131
= 319 777
imp 6525 89
all 6526
imp 6527 89
= 319 810
imp 6529 89
all 6530
imp 6531 89
* 810 5
= 319 6533
imp 6534 89
all 6535
imp 6536 89
imp 332 6537
imp 6532 6538
spec 339 606 2729
spec 6539 599 6540
= 0 606
imp 6542 89
= 2 777
imp 6544 89
all 6545
imp 6546 89
spec 2963 606 2964
spec 112 606 2729
mp 6547 6548 6549
subst 206 0 606 2729 2969
mp 3287 2729 6551
intro 6552
mp 6543 6550 6553
mp 6528 6541 6554
mp 5303 6555 5317
mp 6523 6524 6556
= 1 5456
refl 5439
law 6559
subst 6558 5439 0 2729 6560
mp 6519 6557 6561
intro 6562
mp 5440 6563 2729
intro 6564
dne 6565
intro 6566
mp 6442 2729 6567
s 2025
+ 6569 1
= 6570 5562
imp 6571 89
all 6572
imp 6573 89
+ 5567 2025
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 89
imp 6389 6583
imp 6584 89
imp 6585 89
imp 262 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
* 59 436
= 6595 5439
imp 6596 89
imp 6594 6597
imp 6598 89
spec 6462 59 2729
= 1140 5859
imp 6601 89
all 6602
imp 6603 89
+ 5864 1138
= 17 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6604 6610
imp 6611 89
imp 6612 89
imp 6445 6613
imp 6614 89
imp 6615 89
imp 262 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 5722 6624
imp 770 3634
all 6626
all 6627
imp 6628 864
imp 6629 89
imp 6630 89
imp 262 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
+ 2255 599
= 184 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 3634
all 6645
all 6646
* 599 127
s 6648
+ 6649 1
+ 1249 142
s 6651
* 6652 5
s 6653
= 6650 6654
imp 6655 89
all 6656
imp 6657 89
* 1 6654
+ 6659 6648
= 17 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6658 6665
imp 6666 89
imp 6667 89
imp 6647 6668
imp 6669 89
imp 6670 89
imp 262 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6639 6679
all 6680
imp 3078 2619
all 6682
all 6683
= 649 3084
imp 6685 89
all 6686
imp 6687 89
+ 3089 142
= 17 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
imp 6696 89
imp 6684 6697
imp 6698 89
imp 6699 89
imp 262 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 770 3738
all 6709
all 6710
imp 6711 864
imp 6712 89
imp 6713 89
imp 262 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
+ 2603 599
= 184 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 3738
all 6728
all 6729
+ 1511 142
s 6731
* 6732 5
s 6733
= 1140 6734
imp 6735 89
all 6736
imp 6737 89
* 1 6734
+ 6739 1138
= 17 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6738 6745
imp 6746 89
imp 6747 89
imp 6730 6748
imp 6749 89
imp 6750 89
imp 262 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6722 6759
all 6760
all 6761
imp 5455 6762
imp 770 3820
all 6764
all 6765
imp 6766 864
imp 6767 89
imp 6768 89
imp 262 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 1134 3820
all 6778
all 6779
imp 6780 1158
imp 6781 89
imp 6782 89
imp 262 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6777 6791
all 6792
all 6793
imp 6639 6794
all 6795
spec 1175 777 2729
spec 6796 282 6797
spec 6763 5 6798
mp 6708 6799 2729
spec 6681 142 6800
spec 6625 1 6801
mp 5683 6802 2729
mp 6594 2729 6803
* 69 2025
= 6805 1
* 5 127
* 6807 1379
* 2148 6807
= 6809 1
* 606 1379
* 777 6807
= 6812 2646
refl 6811
law 6814
subst 6813 1379 599 2729 6815
* 1 6807
= 6809 6817
refl 6808
law 6819
subst 6818 6807 606 2729 6820
subst 6810 6811 5439 6816 6821
* 5 2153
* 1 6823
= 1 6809
* 1 2153
* 5 6826
* 127 142
* 5 6828
* 17 6829
= 6830 1
* 64 2153
* 5 17
* 6833 1
* 5 70
= 6834 6835
spec 86 1 2729
spec 85 5 6837
spec 6836 2153 6838
* 59 2153
* 69 6828
* 1 6828
= 6841 6842
= 70 1379
spec 66 5 2729
spec 6844 1 6845
refl 6840
law 6847
subst 6843 59 64 6846 6848
= 1 6841
* 163 1
* 127 59
= 6851 6852
all 6853
spec 86 5 2729
spec 6854 1 6855
spec 84 2153 6856
subst 6850 6840 6827 6857 6848
subst 6831 6840 6832 6849 6858
subst 6831 6832 6824 6839 6859
* 127 1379
* 5 6861
* 142 6807
* 17 6863
= 6864 70
= 6863 1
* 5 2025
= 6867 59
* 1 142
= 1428 6869
spec 66 127 2729
spec 6870 17 6871
refl 6401
law 6873
subst 6868 436 2153 6872 6874
* 1058 17
* 5 142
* 6877 1
* 5 1428
= 6878 6879
spec 85 127 6837
spec 6880 17 6881
* 341 17
* 1931 127
= 6884 1058
spec 6870 1 6871
refl 6883
law 6887
subst 6885 341 1058 6886 6888
= 1 6884
* 1931 1
* 142 59
= 6891 6892
* 1899 1
* 282 59
= 6894 6895
all 6896
spec 86 127 2729
spec 6897 1 6898
spec 6893 17 6899
subst 6890 6883 6861 6900 6888
subst 6866 6883 6876 6889 6901
subst 6866 6876 6401 6882 6902
subst 6866 6401 6826 6875 6903
refl 6862
law 6905
subst 6865 6861 6826 6904 6906
* 2148 1
* 17 1428
= 6908 6909
spec 6854 127 6855
spec 6910 1379 6911
subst 6810 6862 6827 6907 6912
subst 6810 6827 6824 6860 6913
subst 6825 6808 6824 6914 6820
* 64 436
* 6833 2025
= 6917 6834
refl 6916
law 6919
subst 6918 436 2153 6872 6920
= 6805 6457
refl 6595
law 6923
subst 6922 59 64 6846 6924
subst 6806 6916 6832 6921 6925
subst 6806 6832 6824 6839 6926
subst 6806 6824 6808 6915 6927
subst 6806 6808 5439 6822 6928
mp 6596 6804 6929
intro 6930
mp 6599 6600 6931
intro 6932
mp 6464 2729 6933
= 2808 142
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
= 3658 282
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
= 3658 1899
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 3663 6949
imp 6944 6950
imp 4042 6951
imp 3767 6033
imp 5952 6953
imp 5924 6954
all 6955
spec 2229 777 2729
spec 6956 127 6957
spec 6952 17 6958
mp 3922 6959 2729
imp 3287 2246
= 6869 777
imp 6962 89
imp 5455 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 3296 6939
imp 2807 6969
imp 6970 89
imp 6968 6971
imp 6972 89
imp 6973 89
imp 6961 6974
imp 6975 89
imp 6976 89
imp 5438 6977
imp 6978 89
imp 3616 2601
imp 3923 2601
imp 3684 3634
all 6982
all 6983
imp 6984 4702
imp 6985 89
imp 6986 89
imp 262 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 3926
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 3935
imp 7001 89
imp 7002 89
imp 6981 7003
imp 7004 89
imp 7005 89
imp 6980 7006
imp 7007 89
imp 7008 3934
imp 4953 4944
all 7010
imp 3860 3851
all 7012
all 7013
spec 1454 777 2729
spec 7014 606 7015
spec 7011 282 7016
spec 7009 127 7017
mp 6979 7018 2729
mp 2807 7019 6511
mp 3296 7020 2729
mp 6939 6960 7021
imp 2601 1509
= 1058 606
imp 7024 89
imp 5722 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 2645 5734
imp 2807 7031
imp 7032 89
imp 7030 7033
imp 7034 89
imp 7035 89
imp 7023 7036
imp 7037 89
imp 7038 89
imp 5707 7039
imp 7040 89
imp 5806 3290
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 5837
imp 7047 89
imp 7048 89
imp 6961 7049
imp 7050 89
imp 7051 89
imp 5791 7052
imp 7053 89
imp 7054 5836
imp 3752 3926
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 5972
imp 7061 89
imp 7062 89
imp 3924 7063
imp 7064 89
imp 7065 89
imp 3721 7066
imp 7067 89
imp 7068 5971
all 7069
spec 7014 599 7015
spec 7070 142 7071
spec 7055 17 7072
mp 7041 7073 2729
mp 2807 7074 6511
mp 2645 7075 2729
mp 5734 7022 7076
intro 7077
intro 7078
mp 6471 6934 7079
intro 7080
mp 6474 6568 7081
intro 7082
mp 6477 6518 7083
intro 7084
intro 7085
mp 2286 2729 2729
intro 7087
intro 7088
mp 6425 2729 7089
intro 7090
dne 7091
mp 2286 7086 7092
intro 7093
mp 5683 2729 2729
intro 7095
intro 7096
mp 6425 2729 7097
intro 7098
dne 7099
mp 5683 7094 7100
intro 7101
mp 6426 7102 2729
mp 6480 2729 7103
intro 7104
gen 7105
mp 6428 2729 7106
intro 7107
dne 7108
intro 7109
mp 6431 2729 2729
intro 7111
intro 7112
mp 6433 2729 7113
intro 7114
dne 7115
mp 6431 7110 7116
intro 7117
mp 6429 2729 2729
intro 7119
intro 7120
mp 6433 2729 7121
intro 7122
dne 7123
mp 6429 7118 7124
intro 7125
mp 6434 2729 2729
intro 7127
intro 7128
mp 6436 2729 7129
intro 7130
dne 7131
mp 6434 7126 7132
intro 7133
mp 2254 2729 2729
intro 7135
intro 7136
mp 6436 2729 7137
intro 7138
dne 7139
mp 2254 7134 7140
intro 7141
mp 6437 2729 2729
intro 7143
intro 7144
mp 6439 2729 7145
intro 7146
dne 7147
mp 6437 7142 7148
intro 7149
mp 5669 2729 2729
intro 7151
intro 7152
mp 6439 2729 7153
intro 7154
dne 7155
mp 5669 7150 7156
intro 7157
mp 6440 7158 2729
intro 7159
mp 2288 2729 7089
intro 7161
dne 7162
mp 2286 7160 7163
intro 7164
mp 2285 2729 2729
intro 7166
intro 7167
mp 2288 2729 7168
intro 7169
dne 7170
mp 2285 7165 7171
intro 7172
mp 2289 7173 2729
mp 6424 2729 7174
intro 7175
gen 7176
mp 2291 2729 7177
intro 7178
dne 7179
intro 7180
mp 2300 2729 2729
intro 7182
intro 7183
mp 2302 2729 7184
intro 7185
dne 7186
mp 2300 7181 7187
intro 7188
mp 2292 2729 2729
intro 7190
intro 7191
mp 2302 2729 7192
intro 7193
dne 7194
mp 2292 7189 7195
intro 7196
mp 2303 2729 2729
intro 7198
intro 7199
mp 2305 2729 7200
intro 7201
dne 7202
mp 2303 7197 7203
intro 7204
mp 2305 2729 7137
intro 7206
dne 7207
mp 2254 7205 7208
intro 7209
mp 2306 2729 2729
intro 7211
intro 7212
mp 2308 2729 7213
intro 7214
dne 7215
mp 2306 7210 7216
intro 7217
mp 2253 2729 2729
intro 7219
intro 7220
mp 2308 2729 7221
intro 7222
dne 7223
mp 2253 7218 7224
intro 7225
mp 2309 7226 2729
intro 7227
intro 7228
intro 7229
intro 7230
intro 7231
gen 7232
gen 7233
gen 7234
gen 7235
gen 7236
gen 7237
gen 7238
mp 2427 6384 7239
intro 7240
imp 349 931
imp 931 349
imp 7243 89
imp 7242 7244
imp 584 2188
all 7246
imp 455 980
imp 371 7248
all 7249
= 59 161
imp 7251 89
all 7252
imp 7253 89
imp 7254 371
imp 371 7254
imp 7256 89
imp 7255 7257
imp 7258 89
imp 7250 7259
all 7260
spec 2214 5 2729
spec 7261 1 7262
spec 2212 17 7263
imp 2216 3339
imp 455 7265
all 7266
imp 7267 89
imp 1427 7268
mp 7267 2729 2729
intro 7270
intro 7271
mp 7269 2729 7272
intro 7273
dne 7274
spec 7266 1 7275
mp 584 7276 2729
mp 2216 7277 2729
subst 584 1 127 7278 2729
mp 1957 2729 7279
intro 7280
dne 7281
intro 7282
intro 7283
gen 7284
mp 7247 7264 7285
mp 7242 2729 2729
intro 7287
intro 7288
mp 7245 7286 7289
intro 7290
dne 7291
mp 349 7292 2729
mp 931 2729 7293
intro 7294
intro 7295
intro 7296
intro 7297
gen 7298
gen 7299
gen 7300
mp 2230 7241 7301
intro 7302
imp 2157 371
imp 371 2157
imp 7305 89
imp 7304 7306
= 59 6828
imp 7308 89
all 7309
imp 7310 89
imp 7311 503
imp 503 7311
imp 7313 89
imp 7312 7314
imp 7315 89
imp 7250 7316
imp 7254 584
imp 584 7254
imp 7319 89
imp 7318 7320
imp 7321 89
imp 2190 7322
all 7323
spec 2202 5 2729
spec 7324 17 7325
spec 7317 1 7326
mp 2206 7327 2729
mp 7304 2729 2729
intro 7329
intro 7330
mp 7307 7328 7331
intro 7332
dne 7333
= 341 1058
spec 66 17 2729
spec 7335 5 7336
subst 927 69 6833 7337 2729
mp 2157 7334 7338
intro 7339
mp 2207 2729 7340
= 1 436
refl 69
law 7343
subst 7342 69 6833 7337 7344
= 70 127
imp 7346 89
all 7347
imp 7348 89
= 70 163
imp 7350 89
all 7351
imp 7352 89
imp 7349 7353
spec 352 1 2729
spec 351 5 7355
spec 7354 17 7356
mp 371 7357 2729
subst 927 6833 69 7345 7358
intro 7359
mp 2208 7341 7360
intro 7361
intro 7362
gen 7363
gen 7364
gen 7365
mp 2215 7303 7366
intro 7367
* 17 51
spec 53 17 2729
= 59 163
imp 7371 89
all 7372
imp 7373 89
imp 503 1645
imp 371 7375
all 7376
imp 7377 89
imp 2175 7378
imp 7379 89
imp 7380 89
imp 97 7381
imp 7382 89
= 55 127
imp 7384 89
all 7385
imp 7386 89
imp 584 1645
imp 503 7388
all 7389
imp 7390 89
imp 7387 7391
imp 7392 89
imp 7393 89
imp 2175 7394
imp 7395 89
= 59 2025
imp 7397 89
all 7398
imp 7399 89
* 142 51
= 59 7401
imp 7402 89
all 7403
imp 7404 89
imp 7400 7405
imp 7254 7406
imp 7396 7407
= 55 142
imp 7409 89
all 7410
imp 7411 89
imp 455 1645
imp 584 7413
all 7414
imp 7415 89
imp 7412 7416
imp 7417 89
imp 7418 89
imp 7387 7419
imp 7420 89
= 59 7369
imp 7422 89
all 7423
imp 7424 89
imp 2152 7425
imp 2157 7426
imp 7421 7427
all 7428
imp 2133 584
imp 455 7430
all 7431
imp 7432 89
imp 2125 7433
imp 7434 89
imp 7435 89
imp 2129 7436
imp 7437 89
imp 2147 2157
imp 2152 7439
imp 7438 7440
all 7441
all 7442
spec 2164 1 2729
spec 2163 5 7444
spec 7443 51 7445
spec 7429 17 7446
spec 7408 1 7447
spec 2186 1 2729
spec 2185 5 7449
mp 2190 7450 2729
mp 7383 7448 7451
= 1379 70
spec 7372 17 2729
= 1 163
spec 7335 1 7336
refl 70
law 7457
subst 7455 70 1379 7456 7458
mp 7453 7454 7459
intro 7460
mp 7374 7452 7461
mp 2194 7462 2729
subst 927 7369 17 7370 7463
intro 7464
mp 2195 2729 7465
= 70 142
imp 7467 89
all 7468
imp 7469 89
= 70 1931
imp 7471 89
all 7472
imp 7473 89
imp 7470 7474
spec 351 17 7355
spec 7475 5 7476
mp 503 7477 2729
intro 7478
mp 2196 7466 7479
intro 7480
intro 7481
gen 7482
gen 7483
gen 7484
mp 2203 7368 7485
intro 7486
spec 97 5 2729
mp 2175 2729 7488
spec 97 1 2729
mp 97 2729 7490
spec 2167 1 2729
spec 2166 51 7492
spec 7246 1 2729
mp 503 7494 2729
mp 371 7495 2729
mp 980 7493 7496
intro 7497
intro 7498
gen 7499
mp 2178 7491 7500
intro 7501
mp 2181 7489 7502
intro 7503
intro 7504
gen 7505
gen 7506
mp 2187 7487 7507
intro 7508
spec 92 5 2729
subst 931 5 1 2729 7510
intro 7511
gen 7512
gen 7513
mp 2168 7509 7514
intro 7515
* 127 599
= 59 7517
imp 7518 89
all 7519
imp 7520 89
= 59 884
imp 7522 89
all 7523
imp 7524 89
* 142 606
= 59 7526
imp 7527 89
all 7528
imp 7529 89
* 142 599
= 59 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 371
imp 7530 7536
all 7537
imp 7538 89
imp 7525 7539
imp 7540 89
imp 7541 89
imp 7521 7542
imp 7543 89
imp 7544 89
all 7545
* 282 777
= 59 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 1851
all 7552
imp 7553 89
imp 371 7554
imp 7555 89
imp 7556 89
imp 7530 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
spec 2116 6877 2729
spec 7562 6807 7563
= 70 6828
imp 7565 89
all 7566
imp 7567 89
= 341 884
imp 7569 89
all 7570
imp 7571 89
= 341 7517
imp 7573 89
all 7574
imp 7575 89
mp 7541 2729 2729
intro 7577
intro 7578
mp 7543 2729 7579
intro 7580
dne 7581
mp 7538 2729 2729
intro 7583
intro 7584
mp 7540 7582 7585
intro 7586
dne 7587
spec 7537 17 7588
= 2143 2143
spec 7574 282 2729
refl 2143
law 7592
mp 7590 7591 7593
intro 7594
mp 7576 7589 7595
= 2148 2148
spec 7570 142 2729
refl 2148
law 7599
mp 7597 7598 7600
intro 7601
mp 7572 7596 7602
= 341 4505
imp 7604 89
all 7605
imp 7606 89
= 70 4505
imp 7608 89
all 7609
imp 7610 89
imp 931 1432
imp 1957 7612
imp 927 1287
imp 1391 7614
all 7615
spec 935 17 2729
spec 7616 5 7617
spec 7613 6828 7618
= 341 7531
imp 7620 89
all 7621
imp 7622 89
= 341 7526
imp 7624 89
all 7625
imp 7626 89
* 282 606
= 59 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 503
imp 7551 7633
= 70 7531
imp 7635 89
all 7636
imp 7637 89
all 7634
imp 7639 89
imp 7638 7640
= 70 7526
imp 7642 89
all 7643
imp 7644 89
imp 7641 89
imp 7646 89
imp 7645 7647
mp 7646 2729 2729
intro 7649
intro 7650
mp 7648 2729 7651
intro 7652
dne 7653
mp 7639 2729 2729
intro 7655
intro 7656
mp 7641 7654 7657
intro 7658
dne 7659
spec 7634 17 7660
mp 7627 7661 2729
mp 7623 7662 2729
mp 345 7619 7663
= 59 4519
imp 7665 89
all 7666
imp 7667 89
* 282 17
* 7669 1
= 7670 1899
imp 7671 89
all 7672
imp 7673 89
imp 927 7674
* 3355 1
* 599 5
= 7676 7677
imp 7678 89
all 7679
imp 7680 89
imp 927 7681
all 7682
spec 2120 127 2729
spec 7683 1 7684
spec 7675 142 7685
imp 2562 2133
imp 2238 7687
= 1283 599
imp 7689 89
all 7690
imp 7691 89
all 7688
imp 7693 89
imp 7692 7694
= 1283 606
imp 7696 89
all 7697
imp 7698 89
imp 7695 89
imp 7700 89
imp 7699 7701
mp 7700 2729 2729
intro 7703
intro 7704
mp 7702 2729 7705
intro 7706
dne 7707
mp 7693 2729 2729
intro 7709
intro 7710
mp 7695 7708 7711
intro 7712
dne 7713
spec 7688 1 7714
= 6891 7526
imp 7716 89
all 7717
imp 7718 89
imp 7674 927
imp 1553 7720
imp 7681 927
imp 2247 7722
all 7723
spec 1243 127 2729
spec 7724 1 7725
spec 7721 599 7726
mp 1387 7727 2729
= 1 1931
refl 341
law 7730
subst 7729 341 5 2729 7731
mp 7645 2729 2729
intro 7733
intro 7734
mp 7648 2729 7735
intro 7736
dne 7737
subst 7551 5 341 7732 7738
mp 7719 7728 7739
mp 2562 7715 7740
= 6891 7531
imp 7742 89
all 7743
imp 7744 89
spec 7721 282 7726
mp 1387 7746 2729
mp 7638 2729 2729
intro 7748
intro 7749
mp 7641 7654 7750
intro 7751
dne 7752
subst 7632 5 341 7732 7753
mp 7745 7747 7754
mp 2133 7741 7755
mp 455 7686 7756
subst 7668 341 5 2729 7757
mp 7611 7664 7758
mp 7607 2729 7759
intro 7760
gen 7761
mp 930 7603 7762
intro 7763
dne 7764
mp 7568 2729 7765
intro 7766
gen 7767
mp 7546 7564 7768
intro 7769
dne 7770
mp 2157 2729 7771
intro 7772
= 1058 0
subst 7774 0 5 5325 4304
refl 6833
law 7776
subst 2547 6833 0 7775 7777
spec 102 1 2729
subst 927 0 6833 7778 7779
mp 2157 2729 7780
intro 7781
mp 2428 7773 7782
intro 7783
dne 7784
intro 7785
intro 7786
intro 7787
gen 7788
gen 7789
gen 7790
gen 7791
gen 7792
mp 2165 7516 7793
intro 7794
* 2025 1
= 7796 161
imp 7797 89
all 7798
imp 7799 89
spec 7798 1 2729
* 2025 5
= 7802 1
* 127 70
* 142 163
= 7805 1428
refl 7804
law 7807
subst 7806 70 5 2729 7808
= 1 7805
= 7805 1
subst 7806 70 1379 7456 7808
subst 7811 6861 6826 6904 7812
subst 7810 7804 6826 7813 7808
* 2153 1
* 6828 5
= 7816 1
* 17 1058
* 127 6877
= 7819 1
* 1379 127
* 6807 1
* 5 341
= 7822 7823
spec 85 17 6837
spec 7824 127 7825
* 70 127
* 163 142
= 7828 6869
refl 7827
law 7830
subst 7829 70 1379 7456 7831
= 1 7828
all 6893
spec 86 17 2729
spec 7834 1 7835
spec 6853 127 7836
subst 7833 7827 7818 7837 7831
subst 7820 7827 7821 7832 7838
subst 7820 7821 6826 7826 7839
* 17 341
* 127 1931
= 7842 341
refl 7841
law 7844
subst 7843 341 1058 6886 7845
* 6828 1
* 127 1428
= 7847 7848
spec 7834 127 7835
spec 7849 1 7850
subst 7817 7841 7818 7846 7851
subst 7817 7818 6826 7840 7852
= 7802 64
refl 1235
law 7855
subst 7854 436 2153 6872 7856
subst 7803 7815 6826 7853 7857
subst 7803 6826 7804 7814 7858
subst 7803 7804 163 7809 7859
mp 1236 7801 7860
intro 7861
mp 7800 2729 7862
intro 7863
gen 7864
mp 926 2729 7865
intro 7866
dne 7867
intro 7868
gen 7869
gen 7870
gen 7871
mp 2121 7795 7872
intro 7873
= 25 17
imp 7875 89
all 7876
imp 7877 89
= 128 127
imp 7879 89
all 7880
imp 7881 89
imp 455 1851
all 7883
imp 7884 89
imp 371 7885
imp 7886 89
imp 7887 89
imp 584 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7882 7893
= 25 142
imp 7895 89
all 7896
imp 7897 89
imp 7898 2111
all 7899
spec 2114 5 2729
spec 7900 5 7901
spec 7894 1 7902
spec 107 5 2729
mp 7878 7903 7904
gen 7905
gen 7906
mp 2117 7874 7907
intro 7908
= 25 386
imp 7910 89
all 7911
imp 7912 89
imp 7913 2111
all 7914
all 7915
imp 2114 7916
all 7917
= 25 0
imp 7919 89
all 7920
imp 7921 89
imp 7922 2111
all 7923
all 7924
ind 2114
imp 503 1790
all 7927
imp 7928 89
imp 92 7929
imp 7930 89
imp 7931 89
imp 371 7932
imp 7933 89
spec 2109 1 2729
= 70 17
imp 7936 89
all 7937
imp 7938 89
imp 503 503
imp 371 7940
all 7941
imp 7942 89
imp 7939 7943
imp 7944 89
imp 7945 89
imp 927 7946
imp 7947 89
spec 1788 5 2729
mp 7922 7949 2729
subst 1777 5 0 7950 5324
spec 1798 1 2729
subst 7948 0 5 7951 7952
mp 7934 7935 7953
intro 7954
intro 7955
gen 7956
gen 7957
mp 7925 7926 7958
= 1 5
imp 1233 7960
= 1816 17
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 510 7966
imp 7967 89
imp 580 7968
imp 7969 89
imp 7961 7970
imp 7971 89
imp 7972 89
all 7973
spec 1849 1 2729
spec 1848 5 7975
imp 2102 89
all 7977
imp 7978 89
imp 1983 89
all 7980
= 25 282
imp 7982 89
all 7983
imp 7984 89
imp 7985 2111
= 25 599
imp 7987 89
all 7988
imp 7989 89
imp 7990 2111
all 7991
spec 7992 1 2729
spec 7986 17 7993
= 7 648
imp 7995 89
all 7996
imp 7997 89
spec 355 1 2729
spec 354 127 7999
= 128 648
imp 8001 89
all 8002
imp 8003 89
imp 722 201
imp 2082 8005
= 752 17
imp 8007 89
all 8008
imp 8009 89
= 752 5
imp 8011 89
all 8012
imp 8013 89
imp 123 8014
imp 8010 8015
all 8016
spec 140 208 2729
spec 8017 17 8018
spec 8006 386 8019
mp 7969 2729 2729
intro 8021
intro 8022
mp 7971 2729 8023
intro 8024
dne 8025
= 0 17
imp 8027 89
= 2 127
imp 8029 89
all 8030
imp 8031 89
spec 2963 17 2964
spec 112 17 2729
mp 8032 8033 8034
subst 206 0 17 2729 2969
mp 1233 2729 8036
intro 8037
mp 8028 8035 8038
mp 580 8026 8039
mp 510 2729 2729
intro 8041
intro 8042
mp 7967 8040 8043
intro 8044
dne 8045
mp 510 8020 8046
mp 8004 8047 2729
mp 7998 8000 8048
mp 451 7994 8049
imp 2133 1967
all 8051
imp 8052 89
imp 584 8053
imp 8054 89
imp 8055 89
imp 455 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
spec 8059 1 2729
= 17 127
imp 1509 8063
= 319 282
imp 8065 89
all 8066
imp 8067 89
+ 1283 127
= 8069 142
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 2024 8074
imp 8075 89
imp 8068 8076
imp 8077 89
imp 8064 8078
imp 8079 89
imp 2133 371
imp 584 8081
all 8082
imp 8083 89
imp 455 8084
imp 8085 89
imp 8086 89
imp 503 8087
imp 8088 89
imp 8089 8058
imp 8080 8090
= 5 142
imp 2246 8092
+ 1554 17
= 8094 282
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 770 8099
imp 8100 89
imp 3276 8101
imp 8102 89
imp 8093 8103
imp 8104 89
imp 2562 371
imp 503 8106
all 8107
imp 8108 89
imp 2133 8109
imp 8110 89
imp 8111 89
imp 371 8112
imp 8113 89
imp 2562 8081
all 8115
imp 8116 89
imp 455 8117
imp 8118 89
imp 8119 89
imp 2133 8120
imp 8121 89
imp 8114 8122
imp 8105 8123
all 8124
imp 2601 2077
+ 2293 17
= 8127 127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 1011 8132
imp 8133 89
imp 5303 8134
imp 8135 89
imp 8126 8136
imp 8137 89
imp 2238 371
imp 503 8139
all 8140
imp 8141 89
imp 2562 8142
imp 8143 89
imp 8144 89
imp 371 8145
imp 8146 89
imp 2238 1860
all 8148
imp 8149 89
imp 503 8150
imp 8151 89
imp 8152 89
imp 2562 8153
imp 8154 89
imp 8147 8155
imp 8138 8156
all 8157
all 8158
spec 2107 127 2729
spec 8159 17 8160
spec 8125 5 8161
spec 8091 1 8162
mp 2094 8163 2729
mp 1983 8164 2729
mp 2102 8062 8165
intro 8166
mp 8061 2729 8167
intro 8168
gen 8169
mp 7981 8050 8170
intro 8171
dne 8172
mp 7979 2729 8173
intro 8174
gen 8175
mp 7974 7976 8176
intro 8177
dne 8178
mp 2111 2729 8179
intro 8180
subst 7948 0 5 5325 7952
mp 7934 7935 8182
intro 8183
mp 2111 2729 8184
intro 8185
mp 2428 8181 8186
intro 8187
dne 8188
intro 8189
gen 8190
gen 8191
intro 8192
gen 8193
mp 7918 7959 8194
mp 2115 7909 8195
intro 8196
imp 455 8081
all 8198
imp 8199 89
imp 455 8200
imp 8201 89
imp 8202 89
imp 584 8203
imp 8204 89
imp 8205 8058
imp 2133 1851
all 8207
imp 8208 89
imp 371 8209
imp 8210 89
imp 8211 89
imp 455 8212
imp 8213 89
imp 503 8081
all 8215
imp 8216 89
imp 455 8217
imp 8218 89
imp 8219 89
imp 371 8220
imp 8221 89
imp 8214 8222
all 8223
spec 1871 17 2729
spec 8224 127 8225
spec 8206 1 8226
+ 142 1283
= 1909 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
+ 142 7677
+ 282 1554
= 8236 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8089 8205
imp 8244 8245
+ 282 3470
+ 127 2293
= 8247 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 455 8106
all 8256
imp 8257 89
imp 2133 8258
imp 8259 89
imp 8260 89
imp 584 8261
imp 8262 89
imp 8263 8114
imp 8255 8264
all 8265
* 777 5
+ 142 8267
+ 127 2646
= 8268 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 584 8139
all 8277
imp 8278 89
imp 2562 8279
imp 8280 89
imp 8281 89
imp 503 8282
imp 8283 89
imp 8284 8147
imp 8276 8285
all 8286
all 8287
spec 1988 127 2729
spec 8288 5 8289
spec 8266 17 8290
spec 8246 1 8291
imp 1509 1814
+ 1283 5
= 8294 142
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 2034 8299
imp 8300 89
imp 8068 8301
imp 8302 89
imp 8293 8303
imp 8304 89
+ 17 7677
= 8306 8237
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8305 8313
imp 1415 3339
= 1834 282
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 466 8320
imp 8321 89
imp 328 8322
imp 8323 89
imp 8315 8324
imp 8325 89
+ 599 341
= 1887 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8326 8334
all 8335
spec 2075 17 2729
spec 8336 127 8337
spec 8314 5 8338
mp 2094 8339 2729
mp 8235 8292 8340
mp 1983 8341 2729
mp 1975 8227 8342
intro 8343
intro 8344
gen 8345
gen 8346
gen 8347
gen 8348
mp 2108 8197 8349
intro 8350
+ 163 1
= 8352 142
imp 8353 89
imp 1993 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 580 8359
imp 8360 89
imp 2677 8361
imp 8362 89
imp 8363 89
all 8364
= 1800 282
imp 8366 89
imp 510 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 328 8372
imp 8373 89
imp 2011 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
spec 2019 17 2729
spec 8379 5 8380
+ 282 1428
= 1932 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
spec 8387 1 2729
+ 5 70
* 17 0
+ 127 8392
= 8391 8393
spec 2067 0 2729
= 1887 1
+ 163 17
= 8397 1
* 127 0
+ 142 8399
= 1 8400
= 8400 1
+ 127 0
add0 127
law 8404
= 8400 143
mul0 17
law 8407
refl 8393
law 8409
subst 8406 8392 0 8408 8410
subst 8402 8403 127 8405 8411
subst 8401 8393 127 8412 8410
= 5 127
imp 1233 8414
+ 341 17
= 8416 142
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 827 8421
imp 8422 89
imp 580 8423
imp 8424 89
imp 8415 8425
imp 8426 89
= 162 282
imp 8428 89
imp 2034 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 447 8434
imp 8435 89
imp 2975 8436
imp 8437 89
imp 1350 3339
+ 1428 5
= 8440 282
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 1993 8445
imp 8446 89
imp 447 8447
imp 8448 89
imp 8439 8449
imp 8450 89
imp 8451 8353
imp 8438 8452
= 7 599
imp 8454 89
all 8455
imp 8456 89
+ 7669 1
= 8458 599
imp 8459 89
imp 8457 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8068 8465
imp 8466 89
imp 1572 8467
imp 8468 89
= 1 282
imp 1509 8470
= 8294 599
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 2034 8476
imp 8477 89
imp 8068 8478
imp 8479 89
imp 8471 8480
imp 8481 89
imp 8482 2036
imp 8469 8483
all 8484
= 1994 606
imp 8486 89
imp 1993 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 580 8492
imp 8493 89
imp 1417 8494
imp 8495 89
imp 1233 2563
= 1816 606
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 510 8502
imp 8503 89
imp 580 8504
imp 8505 89
imp 8497 8506
imp 8507 89
= 1800 599
imp 8508 8509
imp 8496 8510
all 8511
all 8512
spec 2063 127 2729
spec 8513 17 8514
spec 8485 1 8515
spec 8453 5 8516
mp 8363 8517 2729
mp 8427 8518 2729
subst 8398 127 8393 8413 8519
+ 1379 5
= 1 8397
= 8397 42
refl 1834
law 8524
subst 8523 70 1379 7456 8525
subst 8522 1834 8521 8526 8525
+ 5 1379
spec 3482 1379 3483
= 1887 25
refl 8391
law 8531
subst 8530 70 1379 7456 8532
subst 8396 8528 8521 8529 8533
subst 8396 8521 1834 8527 8534
subst 8396 1834 8393 8520 8535
mp 8394 8395 8536
intro 8537
mp 2069 8390 8538
intro 8539
mp 8389 2729 8540
intro 8541
gen 8542
mp 8365 8381 8543
intro 8544
dne 8545
intro 8546
gen 8547
gen 8548
gen 8549
mp 2076 8351 8550
intro 8551
+ 2025 1
= 8553 282
imp 8554 89
imp 2034 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 447 8560
imp 8561 89
imp 1351 8562
imp 8563 89
imp 8451 1998
imp 8564 8565
imp 447 8566
imp 8482 2039
imp 8469 8568
imp 8068 8569
all 8570
imp 8509 89
imp 510 8572
imp 8573 89
imp 8508 8574
imp 8496 8575
imp 580 8576
all 8577
all 8578
spec 2057 127 2729
spec 8579 17 8580
spec 8571 5 8581
spec 8567 1 8582
mp 580 8583 8039
mp 2005 8584 2729
mp 1827 8585 2729
mp 1801 2729 2729
intro 8587
intro 8588
mp 1803 8586 8589
intro 8590
dne 8591
mp 1801 2729 8592
intro 8593
= 532 1
mp 1815 2729 2729
intro 8596
intro 8597
mp 1826 2729 8598
intro 8599
dne 8600
mp 1233 8601 2729
spec 3 1 2729
= 532 13
= 436 1
* 0 5
spec 49 5 2729
= 436 1379
subst 8608 17 0 2729 7344
subst 8605 8606 0 8607 8609
refl 1800
law 8611
subst 8604 69 0 8610 8612
subst 8595 2 1 8603 8613
subst 8595 1 127 8602 8614
mp 1801 2729 8615
intro 8616
mp 1234 8594 8617
intro 8618
dne 8619
intro 8620
intro 8621
gen 8622
gen 8623
gen 8624
gen 8625
mp 2064 8552 8626
intro 8627
mp 2002 2729 2729
intro 8629
intro 8630
mp 2004 2729 8631
intro 8632
dne 8633
mp 580 8634 2729
= 532 142
imp 8636 89
imp 2082 8637
imp 8638 89
= 2083 282
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 2082 8644
imp 8645 89
imp 2024 8641
imp 8647 89
+ 2350 1
= 8649 599
imp 8650 89
imp 8457 8651
imp 8652 89
imp 2077 89
imp 4501 8654
+ 2025 5
= 8656 282
imp 8657 89
imp 598 8658
imp 8659 89
= 752 599
imp 8661 89
all 8662
imp 8663 89
+ 2350 17
= 8665 599
imp 8666 89
imp 8664 8667
imp 8668 89
+ 1899 1
= 8670 599
imp 8671 89
imp 8457 8672
imp 8673 89
= 142 5
imp 8675 2041
imp 8676 89
imp 8674 8677
imp 8669 8678
= 649 606
imp 8680 89
all 8681
imp 8682 89
+ 2391 127
= 8684 606
imp 8685 89
imp 8683 8686
imp 8687 89
= 7 606
imp 8689 89
all 8690
imp 8691 89
+ 7677 1
= 8693 606
imp 8694 89
imp 8692 8695
imp 8696 89
= 282 5
imp 4501 89
imp 8698 8699
imp 8700 89
imp 8697 8701
imp 8688 8702
all 8703
= 752 777
imp 8705 89
all 8706
imp 8707 89
+ 5439 17
= 8709 777
imp 8710 89
imp 8708 8711
imp 8712 89
= 7 777
imp 8714 89
all 8715
imp 8716 89
+ 3470 1
= 8718 777
imp 8719 89
imp 8717 8720
imp 8721 89
= 599 5
imp 8723 2041
imp 8724 89
imp 8722 8725
imp 8713 8726
all 8727
all 8728
= 752 810
imp 8730 89
all 8731
imp 8732 89
* 777 127
+ 8734 17
= 8735 810
imp 8736 89
imp 8733 8737
imp 8738 89
= 7 810
imp 8740 89
all 8741
imp 8742 89
+ 8267 1
= 8744 810
imp 8745 89
imp 8743 8746
imp 8747 89
imp 8748 2043
imp 8739 8749
all 8750
all 8751
all 8752
= 2026 1249
imp 8754 89
imp 2024 8755
imp 8756 89
= 2035 1249
imp 8758 89
imp 2034 8759
imp 8760 89
imp 8761 2043
imp 8757 8762
all 8763
all 8764
all 8765
all 8766
spec 2050 282 2729
spec 8767 142 8768
spec 8753 127 8769
spec 8729 5 8770
spec 8704 1 8771
spec 8679 17 8772
mp 8660 8773 2729
mp 8648 8774 2729
mp 2077 2729 2729
intro 8776
intro 8777
mp 8655 8775 8778
intro 8779
dne 8780
subst 8653 5 17 8781 2729
intro 8782
mp 2024 2729 2729
mp 8640 8784 2729
intro 8785
mp 8648 8783 8786
mp 2030 2729 8787
intro 8788
gen 8789
mp 8642 2729 8790
intro 8791
dne 8792
intro 8793
mp 8643 2729 2729
intro 8795
intro 8796
mp 8645 2729 8797
intro 8798
dne 8799
mp 8643 8794 8800
intro 8801
mp 2082 2729 2729
intro 8803
intro 8804
mp 8645 2729 8805
intro 8806
dne 8807
mp 2082 8802 8808
intro 8809
imp 1350 8092
imp 447 8646
imp 8812 89
imp 8811 8813
mp 8812 2729 2729
intro 8815
intro 8816
mp 8814 2729 8817
intro 8818
dne 8819
mp 447 8820 2729
mp 8646 8810 8821
intro 8822
mp 1995 2729 2729
intro 8824
intro 8825
mp 1997 2729 8826
intro 8827
dne 8828
mp 1995 8823 8829
intro 8830
mp 1993 2729 2729
intro 8832
intro 8833
mp 1997 2729 8834
intro 8835
dne 8836
mp 1993 8831 8837
intro 8838
mp 1998 8839 2729
mp 8639 2729 8840
intro 8841
gen 8842
mp 2000 8635 8843
intro 8844
dne 8845
intro 8846
intro 8847
intro 8848
gen 8849
gen 8850
gen 8851
gen 8852
mp 2058 8628 8853
intro 8854
= 282 208
imp 8856 89
all 8857
spec 425 142 2729
= 319 386
imp 8860 89
all 8861
imp 8862 89
= 319 648
imp 8864 89
all 8865
imp 8866 89
= 649 5
imp 8868 89
all 8869
imp 8870 89
imp 8871 332
imp 8867 8872
imp 123 332
imp 328 8874
all 8875
spec 140 51 2729
spec 8876 183 8877
spec 8873 142 8878
imp 112 323
spec 190 0 2729
spec 8880 17 8881
mp 8032 8882 8034
mp 8863 8879 8883
intro 8784
intro 8885
mp 2029 2729 8886
intro 8887
dne 8888
mp 2024 8884 8889
mp 8068 8859 8890
= 142 17
imp 1610 89
imp 8892 8893
imp 8894 89
= 649 6
imp 8896 89
all 8897
imp 8898 89
* 208 142
+ 8900 127
= 8901 599
imp 8902 89
imp 8899 8903
imp 8904 89
* 208 17
+ 8906 5
= 8907 599
imp 8908 89
imp 188 8909
imp 8910 89
= 128 282
imp 8912 89
all 8913
imp 8914 89
= 1344 127
imp 8916 89
all 8917
imp 8918 89
= 1503 5
imp 8920 89
all 8921
imp 8922 89
= 8 599
imp 8924 89
all 8925
imp 8926 89
= 282 1
imp 8927 8928
imp 8923 8929
spec 229 142 2729
spec 8930 17 8931
= 752 183
imp 8933 89
all 8934
imp 8935 89
* 6 127
+ 8937 17
= 8938 606
+ 58 142
= 8940 606
imp 8941 451
imp 8939 8942
imp 8936 8943
= 649 386
imp 8945 89
all 8946
imp 8947 89
* 183 5
+ 8949 127
= 8950 777
* 183 1
+ 8952 282
= 8953 777
imp 8954 219
imp 8951 8955
imp 8948 8956
all 8957
= 2570 648
imp 8959 89
all 8960
imp 8961 89
+ 2917 142
= 8963 810
= 674 810
imp 8965 219
imp 8964 8966
imp 8962 8967
all 8968
all 8969
= 656 1249
= 659 1249
imp 8972 219
imp 8971 8973
imp 654 8974
all 8975
all 8976
all 8977
= 656 1511
= 659 1511
imp 8980 219
imp 8979 8981
imp 654 8982
all 8983
all 8984
all 8985
all 8986
spec 668 599 2729
spec 8987 1 8988
spec 8978 5 8989
spec 8970 127 8990
spec 8958 17 8991
spec 8944 142 8992
mp 188 8993 2729
mp 8908 8994 2729
mp 8902 8995 2729
mp 8919 8932 8996
= 2570 183
imp 8998 89
all 8999
imp 9000 89
* 6 282
+ 9002 142
= 9003 606
+ 58 17
= 9005 606
imp 9006 8927
imp 9004 9007
imp 9001 9008
= 2916 386
imp 9010 89
all 9011
imp 9012 89
+ 8949 282
= 9014 777
+ 8952 127
= 9016 777
imp 9017 219
imp 9015 9018
imp 9013 9019
all 9020
= 3050 648
imp 9022 89
all 9023
imp 9024 89
+ 2917 599
= 9026 810
imp 9027 8966
imp 9025 9028
all 9029
all 9030
spec 8978 127 8989
spec 9031 5 9032
spec 9021 142 9033
spec 9009 17 9034
mp 8899 9035 2729
mp 8902 9036 2729
mp 8908 9037 2729
mp 8915 8997 9038
mp 8892 2729 9039
+ 8900 5
= 8901 9041
+ 1 142
= 9043 42
imp 9044 8892
= 4502 13
imp 9046 8698
all 9047
spec 46 127 2729
spec 9048 5 9049
spec 9045 8900 9050
= 9003 1
= 606 1
= 8938 9005
refl 142
law 9055
subst 8470 142 17 9039 9056
refl 8907
law 9058
subst 9054 17 142 9057 9059
= 1 8938
subst 9061 8907 599 2729 9059
subst 9053 8907 9041 9060 9062
subst 9052 599 9041 9063 2729
mp 9042 9051 9064
mp 1610 9040 9065
intro 9066
intro 9067
mp 8908 2729 2729
intro 9069
intro 9070
mp 8910 2729 9071
intro 9072
dne 9073
mp 8908 9068 9074
intro 9075
mp 188 2729 2729
intro 9077
intro 9078
mp 8910 2729 9079
intro 9080
dne 9081
mp 188 9076 9082
intro 9083
+ 1058 17
= 9085 606
imp 9086 89
imp 8014 9087
imp 9088 89
subst 9089 282 208 2729 2729
mp 8911 9084 9090
intro 9091
mp 8902 2729 2729
intro 9093
intro 9094
mp 8904 2729 9095
intro 9096
dne 9097
mp 8902 9092 9098
intro 9099
mp 8899 2729 2729
intro 9101
intro 9102
mp 8904 2729 9103
intro 9104
dne 9105
mp 8899 9100 9106
intro 9107
= 2570 5
imp 9109 89
all 9110
imp 9111 89
+ 4394 142
= 9113 606
imp 9114 89
imp 9112 9115
imp 9116 89
subst 9117 282 208 2729 2729
mp 8905 9108 9118
mp 8895 2729 9119
intro 9120
gen 9121
mp 8858 8891 9122
intro 9123
dne 9124
intro 9125
intro 9126
gen 9127
gen 9128
gen 9129
gen 9130
gen 9131
gen 9132
mp 2051 8855 9133
intro 9134
= 1800 142
imp 9136 89
imp 510 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 332 9145
spec 1812 5 2729
spec 9146 1 9147
spec 2963 1 2964
spec 112 1 2729
mp 112 9149 9150
subst 206 0 1 2729 2969
mp 206 2729 9152
intro 9153
mp 2961 9151 9154
mp 332 9148 9155
imp 8365 89
imp 1350 206
imp 2039 89
all 9159
imp 9160 89
imp 447 9161
imp 9162 89
imp 9158 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
spec 9166 5 2729
imp 1998 8564
imp 2039 8469
all 9171
imp 8574 8496
all 9173
all 9174
spec 2009 127 2729
spec 9175 17 9176
spec 9172 5 9177
spec 9170 1 9178
mp 1804 9179 2729
mp 2005 9169 9180
intro 9181
mp 9168 2729 9182
intro 9183
gen 9184
mp 1806 2729 9185
intro 9186
dne 9187
mp 9157 2729 9188
intro 9189
gen 9190
mp 1809 9156 9191
intro 9192
dne 9193
mp 2018 2729 9194
intro 9195
imp 206 1468
+ 1714 1
= 9198 17
imp 9199 89
imp 466 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 332 9205
imp 9206 89
imp 9197 9207
imp 9208 89
spec 2016 0 2729
intro 2969
mp 9197 2729 9211
spec 3130 1 3131
mp 332 9213 2729
refl 1
law 9215
subst 7960 1 0 2729 9216
mp 2960 9214 9217
intro 9218
dne 9219
intro 9220
mp 9206 9212 9221
intro 9222
mp 9209 9210 9223
intro 9224
mp 2018 2729 9225
intro 9226
mp 207 9196 9227
intro 9228
dne 9229
gen 9230
gen 9231
mp 2020 9135 9232
intro 9233
spec 3130 17 3131
= 319 183
imp 9236 89
all 9237
imp 9238 89
imp 201 332
imp 9239 9240
spec 8876 208 8877
spec 9241 17 9242
spec 8880 1 8881
mp 112 9244 9150
mp 323 9243 9245
mp 1803 2729 8043
intro 9247
dne 9248
mp 510 9246 9249
mp 580 9235 9250
subst 1814 17 0 2729 3143
mp 8027 9251 9252
intro 9253
dne 9254
intro 9255
mp 1417 2729 9256
spec 1999 1 2729
mp 1804 9258 2729
intro 9259
intro 9260
mp 2002 9257 9261
intro 9262
intro 9263
gen 9264
gen 9265
gen 9266
gen 9267
mp 2010 9234 9268
intro 9269
+ 127 69
+ 0 70
= 9271 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
spec 1897 1 2729
spec 1896 5 9280
+ 142 69
= 9282 9272
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
+ 142 70
= 9271 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
+ 142 163
+ 282 341
= 9298 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
+ 282 163
+ 17 341
= 9307 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
= 9298 9308
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9315 9322
imp 9306 9323
+ 282 1931
= 9325 1942
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
= 9325 1933
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 1940 9339
imp 9332 9340
all 9341
spec 1929 1 2729
spec 1928 5 9343
spec 9342 17 9344
spec 9324 0 9345
+ 127 70
= 9282 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
= 1887 9299
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9315 9361
spec 1952 1 2729
spec 1951 17 9363
spec 9362 5 9364
= 70 282
imp 9366 89
all 9367
imp 9368 89
+ 282 7677
+ 17 1554
= 9370 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 9315
imp 9369 9379
= 341 599
imp 9381 89
all 9382
imp 9383 89
+ 127 3470
+ 17 2293
= 9385 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 1940
imp 9384 9394
all 9395
spec 1962 1 2729
spec 1961 127 9397
spec 9396 17 9398
spec 9380 5 9399
mp 1972 2729 2729
intro 9401
intro 9402
mp 1974 2729 9403
intro 9404
dne 9405
mp 584 2729 2729
intro 9407
intro 9408
mp 1971 9406 9409
intro 9410
dne 9411
mp 584 9400 9412
mp 1908 9413 2729
mp 9354 9365 9414
mp 9297 9346 9415
spec 1965 1 2729
spec 1964 17 9417
mp 503 2729 2729
intro 9419
intro 9420
mp 1974 2729 9421
intro 9422
dne 9423
mp 503 9418 9424
mp 9289 9416 9425
mp 9279 9281 9426
mp 371 2729 9427
mp 584 2729 9412
imp 2133 503
imp 455 9430
all 9431
imp 9432 89
imp 9369 9433
imp 9434 89
imp 9435 89
imp 7470 9436
mp 9435 2729 2729
intro 9438
intro 9439
mp 9437 2729 9440
intro 9441
dne 9442
mp 9432 2729 2729
intro 9444
intro 9445
mp 9434 9443 9446
intro 9447
dne 9448
spec 9431 1 9449
+ 282 69
= 9451 9272
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
spec 1896 127 9280
= 9451 9290
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
+ 599 163
= 9467 9299
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
= 9467 9308
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9315 9481
imp 9474 9482
+ 606 1931
= 9484 1942
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
= 9484 1933
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 1940 9498
imp 9491 9499
all 9500
spec 1928 127 9343
spec 9501 17 9502
spec 9483 0 9503
+ 282 70
= 9282 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
spec 9362 127 9364
= 70 599
imp 9514 89
all 9515
imp 9516 89
= 8247 9386
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 9315
imp 9517 9525
= 341 606
imp 9527 89
all 9528
imp 9529 89
+ 127 8267
+ 17 2646
= 9531 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 1940
imp 9530 9540
all 9541
spec 1961 142 9397
spec 9542 17 9543
spec 9526 127 9544
mp 455 9545 2729
+ 142 1554
= 9370 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
+ 599 3470
= 9555 9386
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
+ 17 3470
+ 599 2293
= 9563 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9562 9571
+ 17 8267
= 9573 8269
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9539 9580
all 9581
spec 1952 142 2729
spec 9582 127 9583
spec 9572 17 9584
mp 9554 9585 2729
mp 8244 9546 9586
mp 9512 9513 9587
mp 9466 9504 9588
mp 503 9418 2729
mp 9289 9589 9590
mp 9458 9459 9591
mp 584 9450 9592
mp 455 9593 2729
intro 9594
intro 9595
gen 9596
mp 1977 9429 9597
intro 9598
mp 1980 9428 9599
intro 9600
intro 9601
intro 9602
gen 9603
gen 9604
gen 9605
gen 9606
mp 1989 9270 9607
intro 9608
+ 0 1428
= 1932 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
+ 17 8399
= 9618 1888
imp 9619 89
all 9620
imp 9621 89
spec 9615 0 2729
+ 5 8392
= 9624 9272
spec 9620 1 2729
= 9618 1
= 163 1
+ 0 163
= 1 9629
= 9629 1
+ 0 1379
spec 3 1379 2729
= 9629 2
refl 9272
law 9635
subst 9634 70 1379 7456 9636
subst 9631 9632 1379 9633 9637
subst 9630 9272 1379 9638 9636
subst 9628 1379 9272 9639 7456
subst 7455 70 5 2729 7458
subst 2040 70 9272 9640 9641
= 9618 25
refl 9624
law 9644
subst 9643 8392 0 8408 9645
subst 9627 3488 5 3494 9646
subst 9627 5 9272 9642 9647
mp 9625 9626 9648
intro 9649
mp 9622 9623 9650
intro 9651
mp 9617 2729 9652
intro 9653
gen 9654
mp 926 2729 9655
intro 9656
dne 9657
intro 9658
gen 9659
gen 9660
mp 1966 9609 9661
intro 9662
+ 127 1554
= 8236 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
+ 142 2293
= 8247 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
+ 599 8267
+ 282 2646
= 9680 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
* 606 436
+ 282 9689
= 9690 9672
imp 9691 89
all 9692
imp 9693 89
spec 9686 69 2729
* 599 69
+ 142 9696
* 599 70
+ 127 9698
= 9697 9699
spec 9692 70 2729
= 9690 1
* 3355 5
+ 142 9703
* 3782 17
+ 282 9705
= 9706 1
+ 282 3355
= 9708 1
= 8236 1
+ 127 7676
* 3782 5
+ 142 9712
= 9713 1
* 1 3374
+ 9715 127
* 606 163
+ 142 9717
= 1 9718
= 9718 1
+ 127 9715
= 143 9043
spec 15 127 2729
spec 9722 9715 9723
= 9718 143
= 9717 1
* 599 1379
* 606 6807
= 9728 1
* 1 3355
* 5 3782
= 9731 59
= 2293 4458
spec 66 599 2729
spec 9733 17 9734
refl 9730
law 9736
subst 9732 3355 3374 9735 9737
* 3452 17
* 845 1
* 5 2293
= 9740 9741
spec 85 599 6837
spec 9742 17 9743
* 1554 17
* 3470 127
= 9746 1058
spec 9733 1 9734
refl 9745
law 9749
subst 9747 1554 3452 9748 9750
= 1 9746
* 3470 1
* 606 59
= 9753 9754
* 8267 1
* 777 59
= 9756 9757
all 9758
spec 86 599 2729
spec 9759 1 9760
spec 9755 17 9761
subst 9752 9745 9727 9762 9750
subst 9729 9745 9739 9751 9763
subst 9729 9739 9730 9744 9764
subst 9729 9730 9715 9738 9765
= 9717 2293
refl 9698
law 9768
subst 9767 70 1379 7456 9769
subst 9726 9727 9715 9766 9770
refl 9699
law 9772
subst 9725 9698 9715 9771 9773
subst 9720 9721 9716 9724 9774
subst 9719 9699 9716 9775 9773
= 9713 143
= 9712 1
* 3374 1
* 3384 5
= 9780 1
* 17 3452
* 127 845
= 9783 1
* 1379 599
spec 7824 599 7825
* 70 599
* 163 606
= 9788 4458
refl 9787
law 9790
subst 9789 70 1379 7456 9791
= 1 9788
spec 6853 599 7836
subst 9793 9787 9782 9794 9791
subst 9784 9787 9785 9792 9795
subst 9784 9785 9715 9786 9796
* 17 1554
* 127 3470
= 9799 341
refl 9798
law 9801
subst 9800 1554 3452 9748 9802
* 3384 1
* 127 2293
= 9804 9805
spec 7834 599 7835
spec 9806 1 9807
subst 9781 9798 9782 9803 9808
subst 9781 9782 9715 9797 9809
= 9712 64
refl 7676
law 9812
subst 9811 3355 3374 9735 9813
subst 9778 9779 9715 9810 9814
refl 9711
law 9816
subst 9777 7676 9715 9815 9817
subst 9714 9721 9716 9724 9818
subst 9714 9716 9699 9776 9819
+ 142 64
= 8236 9821
refl 3355
law 9823
subst 3783 3355 282 2729 9824
refl 1901
law 9826
subst 9822 282 3355 9825 9827
subst 9710 9711 9699 9820 9828
subst 9709 1901 9699 9829 2729
+ 282 1379
= 9706 9831
refl 9704
law 9833
subst 9832 3355 282 2729 9834
subst 9707 1900 9699 9830 9835
* 5 3374
+ 9837 142
= 1 9706
+ 142 9837
spec 4542 9837 4543
= 9706 1344
= 9705 1
* 3374 5
* 3384 17
= 9845 1
* 17 937
* 127 4731
= 9848 1
* 6833 599
= 7815 7841
spec 6854 17 6855
spec 9851 599 9852
* 69 599
* 436 606
= 9855 4458
refl 9854
law 9857
subst 9856 69 6833 7337 9858
= 1 9855
= 1235 7804
spec 7834 5 7835
spec 9861 599 9862
subst 9860 9854 9847 9863 9858
subst 9849 9854 9850 9859 9864
subst 9849 9850 9837 9853 9865
* 17 7677
* 606 17
* 127 9868
= 9869 341
spec 9733 5 9734
refl 9867
law 9872
subst 9870 7677 937 9871 9873
spec 9806 5 9807
subst 9846 9867 9847 9874 9875
subst 9846 9847 9837 9866 9876
= 9705 1379
refl 9703
law 9879
subst 9878 3355 3374 9735 9880
subst 9843 9844 9837 9877 9881
subst 9842 9703 9837 9882 9834
subst 9707 9840 9838 9841 9883
subst 9839 9704 9838 9884 9834
= 9690 1344
= 9689 1
* 599 6833
* 606 2153
= 9889 1
* 5 3355
* 17 3782
= 9892 70
refl 9891
law 9894
subst 9893 3355 3374 9735 9895
* 937 17
* 4731 1
* 17 2293
= 9898 9899
spec 6854 599 6855
spec 9900 17 9901
* 7677 17
* 9868 127
= 9904 1058
refl 9903
law 9906
subst 9905 7677 937 9871 9907
= 1 9904
* 9868 1
* 606 70
= 9910 9911
spec 9759 5 9760
spec 9912 17 9913
subst 9909 9903 9888 9914 9907
subst 9890 9903 9897 9908 9915
subst 9890 9897 9891 9902 9916
subst 9890 9891 9837 9896 9917
= 9689 2293
refl 9696
law 9920
subst 9919 69 6833 7337 9921
subst 9887 9888 9837 9918 9922
refl 9697
law 9924
subst 9886 9696 9837 9923 9925
subst 9702 9840 9838 9841 9926
subst 9702 9838 9704 9885 9927
subst 9702 9704 9699 9836 9928
mp 9700 9701 9929
intro 9930
mp 9694 9695 9931
intro 9932
mp 9688 2729 9933
intro 9934
gen 9935
mp 1904 2729 9936
intro 9937
dne 9938
mp 9679 2729 9939
intro 9940
gen 9941
mp 1907 2729 9942
intro 9943
dne 9944
mp 9671 2729 9945
intro 9946
gen 9947
mp 1956 2729 9948
intro 9949
dne 9950
intro 9951
intro 9952
gen 9953
gen 9954
gen 9955
gen 9956
mp 1963 9663 9957
intro 9958
spec 8242 1 2729
= 1933 1932
spec 8230 5 2729
+ 142 7669
= 1 9963
refl 1932
law 9965
subst 9964 1932 1933 2729 9966
mp 9961 9962 9967
intro 9968
mp 8232 9960 9969
intro 9970
mp 8244 2729 9971
intro 9972
gen 9973
mp 1936 2729 9974
intro 9975
dne 9976
mp 8235 2729 9977
intro 9978
gen 9979
mp 1939 2729 9980
intro 9981
dne 9982
intro 9983
gen 9984
gen 9985
gen 9986
mp 1953 9959 9987
intro 9988
= 9370 9664
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
= 9555 9672
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
+ 606 8267
= 10004 9681
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
+ 777 6533
+ 599 2808
= 10012 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
* 777 148
+ 606 10021
= 10022 9681
imp 10023 89
all 10024
imp 10025 89
spec 10018 150 2729
* 606 150
+ 599 10028
* 606 25
+ 142 10030
= 10029 10031
spec 10024 25 2729
= 10022 1
+ 599 3782
+ 10035 3470
* 777 142
+ 606 10037
* 777 17
+ 10038 10039
= 10040 1
+ 282 9868
+ 10042 3470
+ 599 8734
+ 10044 10039
= 10045 1
+ 8247 9868
+ 599 10039
+ 10048 8734
= 10049 1
+ 9672 9868
+ 282 8267
+ 10052 8734
= 10053 1
+ 4731 142
+ 4458 10055
* 777 150
+ 282 10057
= 1 10058
= 10058 1
+ 4458 4731
+ 142 10061
+ 1012 4748
+ 282 10063
= 10064 1
+ 142 4731
+ 4458 10066
+ 282 4748
+ 1012 10068
+ 1012 1
= 10069 10070
spec 4542 4731 4543
refl 10067
law 10073
subst 10071 10066 10055 10072 10074
+ 282 10070
+ 1012 1344
= 10076 10077
+ 599 8
+ 5 1503
= 10079 10080
all 10081
spec 34 142 2729
spec 10082 4458 10083
spec 10078 4731 10084
subst 10065 10067 10056 10075 10085
= 10058 1344
= 10057 1
* 606 42
+ 5 127
* 777 10090
= 10091 1
+ 2293 9868
+ 8267 8734
= 10094 1
+ 4458 9868
+ 1012 8734
= 10097 10070
* 1 777
= 2646 10099
spec 66 606 2729
spec 10100 17 10101
refl 10096
law 10103
subst 10098 9868 4731 10102 10104
+ 1 8734
= 10094 10106
spec 10100 1 10101
refl 10093
law 10109
subst 10107 2293 4458 10108 10110
subst 10095 10096 10061 10105 10111
* 777 8
+ 8267 2646
= 10113 10114
* 810 8
+ 6533 2808
= 10116 10117
all 10118
spec 74 606 2729
spec 10119 1 10120
spec 10115 17 10121
subst 10092 10093 10061 10112 10122
= 10057 2646
= 128 2708
spec 15 17 2729
spec 10125 1 10126
refl 10030
law 10128
subst 10124 25 42 10127 10129
subst 10088 10089 10061 10123 10130
refl 10031
law 10132
subst 10087 10030 10061 10131 10133
subst 10060 10062 10056 10086 10134
subst 10059 10031 10056 10135 10133
+ 4458 142
+ 10137 4731
+ 1012 282
+ 10139 4748
= 10140 1
+ 10139 1
= 10142 10077
* 17 810
+ 10144 5
+ 10145 1
+ 10144 8
= 10146 10147
all 10148
spec 23 4458 2729
spec 10149 142 10150
spec 10143 4731 10151
subst 10141 10067 10056 10075 10152
+ 10137 9868
+ 10139 8734
= 10155 10142
refl 10154
law 10157
subst 10156 9868 4731 10102 10158
= 10053 10106
= 10052 1
+ 142 4458
spec 4542 4458 4543
= 10052 1344
refl 9672
law 10165
subst 10164 2293 4458 10108 10166
subst 10161 10162 10137 10163 10167
refl 10051
law 10169
subst 10160 9672 10137 10168 10170
subst 10054 10154 10138 10159 10171
subst 10054 10138 10056 10153 10172
subst 10054 10056 10031 10136 10173
= 10049 10106
refl 10047
law 10176
subst 10175 8247 9672 2729 10177
subst 10050 10051 10031 10174 10178
+ 4731 282
+ 845 10180
= 1 10049
+ 845 282
+ 10183 4731
* 17 777
+ 10185 599
+ 10186 4748
= 10187 1
+ 282 4731
+ 845 10189
+ 599 4748
+ 10185 10191
+ 10185 1
= 10192 10193
spec 3399 4731 3400
refl 10190
law 10196
subst 10194 10189 10180 10195 10197
+ 10186 1
+ 10185 1503
= 10199 10200
* 127 810
+ 10202 5
+ 10203 1
+ 10202 8
= 10204 10205
all 10206
spec 23 845 2729
spec 10207 282 10208
spec 10201 4731 10209
subst 10188 10190 10181 10198 10210
+ 10183 9868
+ 10186 8734
= 10213 10199
refl 10212
law 10215
subst 10214 9868 4731 10102 10216
= 10048 1
+ 282 845
spec 3399 845 3400
= 10048 1503
spec 10100 5 10101
refl 8247
law 10223
subst 10221 3470 845 10222 10224
subst 10218 10219 10183 10220 10225
subst 10175 8247 10183 10226 10177
subst 10050 10212 10184 10217 10227
subst 10050 10184 10181 10211 10228
subst 10182 10047 10181 10229 10177
+ 10180 845
+ 4748 599
+ 10232 10185
= 10233 1
+ 4731 10183
+ 4748 10193
+ 4748 1
+ 10185 10237
= 10236 10238
+ 4788 8
+ 4788 1
+ 5 10241
= 10240 10242
all 10243
spec 34 4731 2729
spec 10244 845 10245
spec 10239 282 10246
+ 4731 10219
+ 599 10185
+ 4748 10249
= 10250 10237
refl 10248
law 10252
subst 10251 10219 10183 10220 10253
+ 10232 1
+ 4748 1503
= 10255 10256
+ 4788 5
+ 10258 1
= 10259 10240
all 10260
spec 23 4731 2729
spec 10261 282 10262
spec 10257 845 10263
subst 10234 10248 10235 10254 10264
subst 10234 10235 10181 10247 10265
+ 10180 3470
+ 10232 10039
= 10268 10255
refl 10267
law 10270
subst 10269 3470 845 10222 10271
+ 1 10039
= 10045 10273
= 10044 1
= 10044 1503
refl 10042
law 10277
subst 10276 9868 4731 10102 10278
subst 10275 10189 10180 10195 10279
refl 10043
law 10281
subst 10274 10042 10180 10280 10282
subst 10046 10267 10231 10272 10283
subst 10046 10231 10181 10266 10284
subst 10046 10181 10047 10230 10285
subst 10046 10047 10031 10179 10286
= 10040 10273
refl 10036
law 10289
subst 10288 10035 10042 2729 10290
subst 10041 10043 10031 10287 10291
+ 3384 599
+ 845 10293
= 1 10040
+ 10293 845
* 142 777
+ 10297 606
+ 10298 10185
= 10299 1
+ 845 599
+ 3384 10301
+ 10297 10193
+ 10297 1
+ 10185 10304
= 10303 10305
* 282 810
+ 10307 8
+ 10307 1
+ 5 10309
= 10308 10310
all 10311
spec 34 3384 2729
spec 10312 845 10313
spec 10306 599 10314
+ 599 845
+ 3384 10316
+ 606 10185
+ 10297 10318
= 10319 10304
+ 1 606
= 2248 10321
spec 15 599 2729
spec 10322 845 10323
refl 10317
law 10325
subst 10320 10316 10301 10324 10326
+ 10298 1
+ 10297 2248
= 10328 10329
+ 10307 5
+ 10331 1
= 10332 10308
all 10333
spec 23 3384 2729
spec 10334 599 10335
spec 10330 845 10336
subst 10300 10317 10302 10327 10337
subst 10300 10302 10294 10315 10338
+ 10293 3470
+ 10298 10039
= 10341 10328
refl 10340
law 10343
subst 10342 3470 845 10222 10344
= 10038 1
+ 599 3384
spec 10322 3384 10323
= 10038 2248
spec 10100 127 10101
refl 10035
law 10351
subst 10349 3782 3384 10350 10352
subst 10346 10347 10293 10348 10353
subst 10288 10035 10293 10354 10290
subst 10041 10340 10296 10345 10355
subst 10041 10296 10294 10339 10356
subst 10295 10036 10294 10357 10290
+ 845 3384
+ 599 10359
+ 10185 10297
+ 606 10361
= 10362 1
+ 845 10347
+ 606 10297
+ 10185 10365
= 10366 10193
refl 10364
law 10368
subst 10367 10347 10293 10348 10369
+ 606 10193
+ 10185 2248
= 10371 10372
+ 777 8
+ 5 2595
= 10374 10375
all 10376
spec 34 599 2729
spec 10377 845 10378
spec 10373 3384 10379
subst 10363 10364 10294 10370 10380
= 10022 2248
= 10021 1
* 606 10090
+ 17 142
* 777 10385
= 10386 1
+ 3470 3782
+ 10039 10037
= 10389 1
+ 845 3782
+ 10185 10037
= 10392 10193
refl 10391
law 10394
subst 10393 3782 3384 10350 10395
+ 1 10037
= 10389 10397
refl 10388
law 10399
subst 10398 3470 845 10222 10400
subst 10390 10391 10359 10396 10401
* 777 25
+ 10039 2646
= 10403 10404
spec 10119 5 10120
spec 10405 127 10406
subst 10387 10388 10359 10402 10407
= 10021 2646
spec 9722 5 9723
refl 10028
law 10411
subst 10409 150 10090 10410 10412
subst 10383 10384 10359 10408 10413
refl 10029
law 10415
subst 10382 10028 10359 10414 10416
subst 10034 10360 10294 10381 10417
subst 10034 10294 10036 10358 10418
subst 10034 10036 10031 10292 10419
mp 10032 10033 10420
intro 10421
mp 10026 10027 10422
intro 10423
mp 10020 2729 10424
intro 10425
gen 10426
mp 9675 2729 10427
intro 10428
dne 10429
mp 10011 2729 10430
intro 10431
gen 10432
mp 9678 2729 10433
intro 10434
dne 10435
mp 10003 2729 10436
intro 10437
gen 10438
mp 1904 2729 10439
intro 10440
dne 10441
mp 9996 2729 10442
intro 10443
gen 10444
mp 1907 2729 10445
intro 10446
dne 10447
intro 10448
intro 10449
gen 10450
gen 10451
gen 10452
gen 10453
mp 1930 9989 10454
intro 10455
+ 127 161
= 1428 10457
imp 10458 89
all 10459
imp 10460 89
= 1428 161
imp 10462 89
all 10463
imp 10464 89
+ 142 5
= 1283 10466
imp 10467 89
all 10468
imp 10469 89
= 1283 142
imp 10471 89
all 10472
imp 10473 89
imp 10470 10474
imp 1287 10475
= 1554 18
imp 10477 89
all 10478
imp 10479 89
= 1554 17
imp 10481 89
all 10482
imp 10483 89
imp 10480 10484
imp 1597 10485
all 10486
spec 1885 127 2729
spec 10487 17 10488
spec 10476 163 10489
= 163 163
spec 10463 5 2729
refl 163
law 10493
mp 10491 10492 10494
intro 10495
mp 10465 10490 10496
= 341 1887
spec 10459 1 2729
= 1931 1
= 1 10457
refl 1887
law 10502
subst 10501 1887 1888 2729 10503
+ 0 1931
= 1 10505
= 10505 1
+ 0 1058
spec 3 1058 2729
= 10505 2
refl 1888
law 10511
subst 10510 341 1058 6886 10512
subst 10507 10508 1058 10509 10513
subst 10506 1888 1058 10514 10512
subst 10500 1058 1888 10515 6886
subst 10500 1888 1887 10504 10516
mp 10498 10499 10517
intro 10518
mp 10461 10497 10519
mp 1957 2729 10520
intro 10521
gen 10522
mp 1891 2729 10523
intro 10524
dne 10525
mp 345 2729 10526
intro 10527
gen 10528
mp 1894 2729 10529
intro 10530
dne 10531
intro 10532
gen 10533
gen 10534
mp 1898 10456 10535
intro 10536
+ 5 17
= 341 10538
imp 10539 89
all 10540
imp 10541 89
= 1428 17
imp 10543 89
all 10544
imp 10545 89
= 1428 18
imp 10547 89
all 10548
imp 10549 89
imp 10550 1432
imp 10546 10551
= 1283 18
imp 10553 89
all 10554
imp 10555 89
imp 10556 1287
imp 1391 10557
all 10558
spec 1880 17 2729
spec 10559 1 10560
spec 10552 5 10561
mp 931 10562 2729
spec 3482 1 3483
subst 1432 8 13 10564 2729
mp 10542 10563 10565
intro 10566
intro 10567
gen 10568
gen 10569
gen 10570
mp 1886 10537 10571
intro 10572
= 1428 2347
imp 10574 89
all 10575
= 1283 127
imp 10577 89
all 10578
imp 10579 89
+ 5504 1
= 10581 142
imp 10582 89
all 10583
imp 10584 89
spec 102 142 2729
subst 1597 0 17 9252 10586
intro 10587
= 128 0
imp 10589 89
all 10590
imp 10591 89
spec 1788 17 2729
+ 127 142
+ 10594 1
+ 0 142
= 10595 10596
imp 10597 89
all 10598
imp 10599 89
+ 10466 1
+ 0 5
= 10601 10602
imp 10603 89
all 10604
imp 10605 89
= 143 0
imp 10607 89
all 10608
imp 10609 89
imp 10606 10610
+ 562 1
= 10612 18
imp 10613 89
all 10614
imp 10615 89
= 1344 17
imp 10617 89
all 10618
imp 10619 89
imp 10616 10620
all 10621
spec 181 17 2729
spec 10622 0 10623
spec 10611 127 10624
= 10581 10596
imp 10626 89
all 10627
imp 10628 89
= 10595 5504
imp 10630 89
all 10631
imp 10632 89
+ 142 282
+ 10634 1
= 10635 5626
imp 10636 89
all 10637
imp 10638 89
+ 5626 1
= 10640 5
imp 10641 89
all 10642
imp 10643 89
= 10635 5
imp 10645 89
all 10646
imp 10647 89
imp 10644 10648
imp 10639 10649
+ 0 127
+ 282 599
+ 10652 1
= 10653 17
imp 10654 89
all 10655
imp 10656 89
= 10653 5
imp 10658 89
all 10659
imp 10660 89
imp 123 10661
imp 10657 10662
all 10663
+ 17 127
spec 140 10665 2729
spec 10664 2347 10666
spec 10650 10651 10667
= 10665 2347
= 10594 1
imp 10670 10648
spec 125 10665 2729
spec 10671 2347 10672
spec 9722 17 9723
refl 2347
law 10675
subst 5505 2347 10665 10674 10676
mp 10669 10673 10677
mp 10633 10668 10678
= 143 10596
imp 10680 89
all 10681
imp 10682 89
= 10640 282
imp 10684 89
all 10685
imp 10686 89
= 1344 5
imp 10688 89
all 10689
imp 10690 89
imp 10691 10644
imp 10687 10692
+ 599 282
+ 10694 1
= 10695 17
imp 10696 89
all 10697
imp 10698 89
= 10695 5
imp 10700 89
all 10701
imp 10702 89
imp 123 10703
imp 10699 10704
all 10705
spec 140 2347 2729
spec 10706 127 10707
spec 10693 10651 10708
mp 10585 10709 2729
= 127 10651
= 142 1
imp 10712 10691
spec 125 127 2729
spec 10713 10651 10714
= 1 10596
spec 3 127 2729
refl 10651
law 10718
subst 10716 10651 127 10717 10719
mp 10711 10715 10720
mp 10683 10710 10721
mp 10629 10679 10722
mp 10600 10625 10723
mp 10592 10593 10724
mp 1233 10588 10725
intro 10726
= 8670 142
imp 10728 89
all 10729
imp 10730 89
= 10581 1899
imp 10732 89
all 10733
imp 10734 89
= 10640 3355
imp 10736 89
all 10737
imp 10738 89
+ 3355 1
= 10740 5
imp 10741 89
all 10742
imp 10743 89
imp 10744 10644
imp 10739 10745
spec 10706 1428 10707
spec 10746 127 10747
= 2347 1428
= 5504 1
imp 10750 10644
spec 125 2347 2729
spec 10751 1428 10752
= 1 1899
refl 1428
law 10755
subst 10754 1428 2347 2729 10756
mp 10749 10753 10757
mp 10735 10748 10758
= 8458 142
imp 10760 89
all 10761
imp 10762 89
= 8670 7669
imp 10764 89
all 10765
imp 10766 89
= 10740 6648
imp 10768 89
all 10769
imp 10770 89
+ 6648 1
= 10772 5
imp 10773 89
all 10774
imp 10775 89
imp 10776 10744
imp 10771 10777
+ 3782 1
= 10779 17
imp 10780 89
all 10781
imp 10782 89
= 10779 5
imp 10784 89
all 10785
imp 10786 89
imp 123 10787
imp 10783 10788
all 10789
spec 140 1428 2729
spec 10790 1931 10791
spec 10778 127 10792
= 1344 282
imp 10794 89
all 10795
imp 10796 89
= 1503 599
imp 10798 89
all 10799
imp 10800 89
= 10740 7677
imp 10802 89
all 10803
imp 10804 89
imp 123 10805
imp 10801 10806
= 2248 606
imp 10808 89
all 10809
imp 10810 89
+ 9868 1
= 10812 3470
imp 10813 89
all 10814
imp 10815 89
imp 123 10816
imp 10811 10817
all 10818
= 2595 127
imp 10820 89
all 10821
imp 10822 89
+ 10039 1
= 10824 163
imp 10825 89
all 10826
imp 10827 89
imp 123 10828
imp 10823 10829
all 10830
all 10831
spec 172 142 2729
spec 10832 142 10833
spec 10819 1 10834
spec 10807 5 10835
spec 107 142 2729
mp 10797 10836 10837
imp 375 367
spec 221 5 2729
spec 10839 1 10840
mp 215 10841 2729
mp 219 10838 10842
mp 10767 10793 10843
= 1931 127
= 7669 1
imp 10846 10776
spec 125 1931 2729
spec 10847 127 10848
mp 10845 10849 2729
mp 10763 10844 10850
mp 10731 10759 10851
mp 10585 10727 10852
mp 10580 2729 10853
intro 10854
= 1554 142
imp 10856 89
all 10857
imp 10858 89
spec 10857 1 2729
= 8228 5504
+ 1 7677
= 10862 9043
= 7677 142
imp 10863 10864
+ 1 9868
= 10866 13
= 9868 5
imp 10867 10868
all 10869
spec 46 1283 2729
spec 10870 127 10871
spec 10865 142 10872
= 9370 1
+ 7669 1283
+ 6648 7677
= 10876 1
* 282 25
* 599 150
= 10879 1
= 10879 1554
refl 10878
law 10882
subst 10881 25 5 2729 10883
subst 10880 1899 5504 2729 10884
= 1 10879
* 599 128
+ 6648 1554
= 10887 10888
spec 3473 17 3474
spec 10889 1 10890
subst 10886 10878 10875 10891 10883
subst 10877 10878 5504 10885 10892
= 9370 10862
= 1 6648
refl 7669
law 10896
subst 10895 7669 142 2729 10897
refl 8228
law 10899
subst 10894 142 7669 10898 10900
subst 10874 10875 5504 10893 10901
mp 10861 10873 10902
mp 10577 10860 10903
intro 10904
mp 10859 2729 10905
intro 10906
gen 10907
mp 122 2729 10908
intro 10909
dne 10910
mp 10580 2729 10911
intro 10912
mp 215 10855 10913
intro 10914
dne 10915
mp 10580 2729 10916
intro 10917
gen 10918
mp 10576 2729 10919
intro 10920
dne 10921
mp 10546 2729 10922
intro 10923
gen 10924
mp 344 2729 10925
intro 10926
dne 10927
intro 10928
intro 10929
gen 10930
gen 10931
gen 10932
mp 1881 10573 10933
intro 10934
mp 1856 2729 2729
intro 10936
intro 10937
mp 1858 2729 10938
intro 10939
dne 10940
mp 371 2729 2729
intro 10942
intro 10943
mp 1855 10941 10944
intro 10945
dne 10946
mp 371 2729 10947
mp 1858 2729 9421
intro 10949
dne 10950
mp 503 2729 10951
imp 584 503
imp 455 10953
all 10954
imp 10955 89
imp 7349 10956
imp 10957 89
imp 10958 89
imp 7470 10959
mp 10958 2729 2729
intro 10961
intro 10962
mp 10960 2729 10963
intro 10964
dne 10965
mp 10955 2729 2729
intro 10967
intro 10968
mp 10957 10966 10969
intro 10970
dne 10971
spec 10954 1 10972
mp 584 10973 2729
mp 503 10974 2729
intro 10975
intro 10976
gen 10977
mp 1862 10952 10978
intro 10979
mp 1865 10948 10980
intro 10981
intro 10982
gen 10983
gen 10984
gen 10985
mp 1872 10935 10986
intro 10987
imp 1827 89
all 10989
imp 10990 89
imp 8451 89
all 10992
imp 10993 89
spec 10992 1 2729
imp 1998 8451
imp 2039 8482
all 10997
imp 8574 8508
all 10999
all 11000
spec 1831 127 2729
spec 11001 17 11002
spec 10998 5 11003
spec 10996 1 11004
mp 1804 11005 2729
mp 1827 10995 11006
intro 11007
mp 10994 2729 11008
intro 11009
gen 11010
mp 1806 2729 11011
intro 11012
dne 11013
mp 10991 2729 11014
intro 11015
gen 11016
mp 1809 9156 11017
intro 11018
dne 11019
mp 1848 2729 11020
intro 11021
= 5 5
imp 206 11023
+ 59 17
= 11025 17
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 201 11030
imp 11031 89
imp 332 11032
imp 11033 89
imp 11024 11034
imp 11035 89
spec 1846 5 2729
intro 5324
mp 11024 2729 11038
mp 11033 11039 9221
intro 11040
mp 11036 11037 11041
intro 11042
mp 1848 2729 11043
intro 11044
mp 207 11022 11045
intro 11046
dne 11047
gen 11048
gen 11049
mp 1850 10988 11050
intro 11051
mp 1815 2729 9256
mp 510 2729 9249
spec 1818 5 2729
mp 1803 2729 8589
intro 11056
dne 11057
mp 1801 11055 11058
intro 11059
mp 1820 11054 11060
intro 11061
intro 11062
mp 1824 11053 11063
intro 11064
intro 11065
gen 11066
gen 11067
gen 11068
gen 11069
mp 1832 11052 11070
intro 11071
spec 425 1 2729
mp 332 11073 2729
imp 8359 89
all 11075
imp 11076 89
imp 8372 89
all 11078
imp 11079 89
subst 1777 5 208 2729 5324
= 7 183
imp 11082 89
all 11083
imp 11084 89
+ 8952 5
= 11086 142
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11085 11091
imp 11092 89
imp 11093 89
all 11094
spec 403 1 2729
spec 402 17 11096
+ 2917 1
= 11098 282
imp 11099 89
imp 7998 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
= 7 650
imp 11109 89
all 11110
imp 11111 89
+ 655 1
= 11113 599
imp 11114 89
imp 11112 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
spec 11121 1 2729
imp 673 11088
imp 11125 89
spec 11103 5 2729
mp 673 2729 2729
mp 11087 11128 2729
intro 11129
mp 11126 11127 11130
intro 11131
mp 11105 11124 11132
intro 11133
mp 11123 2729 11134
intro 11135
gen 11136
mp 11089 2729 11137
intro 11138
dne 11139
intro 11140
mp 11090 2729 2729
intro 11142
intro 11143
mp 11092 2729 11144
intro 11145
dne 11146
mp 11090 11141 11147
intro 11148
mp 11085 2729 2729
intro 11150
intro 11151
mp 11092 2729 11152
intro 11153
dne 11154
mp 11085 11149 11155
intro 11156
mp 11093 11157 2729
mp 11108 2729 11158
intro 11159
gen 11160
mp 11095 11097 11161
intro 11162
dne 11163
subst 11080 208 5 11081 11164
mp 11077 2729 11165
intro 11166
gen 11167
mp 211 11074 11168
intro 11169
dne 11170
intro 11171
gen 11172
gen 11173
mp 1813 11072 11174
intro 11175
mp 102 2729 7779
spec 92 1 2729
mp 92 2729 11178
intro 2729
intro 11180
gen 11181
mp 1792 11179 11182
intro 11183
mp 1795 11177 11184
intro 11185
gen 11186
mp 1799 11176 11187
intro 11188
spec 229 1 2729
spec 228 0 11190
mp 1787 11191 2729
mp 112 11192 9150
intro 11193
gen 11194
mp 1789 11189 11195
intro 11196
imp 2325 2287
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 2301
imp 11203 89
imp 11204 89
imp 2451 11205
imp 11206 89
imp 11207 89
imp 2310 11208
imp 11209 89
imp 2252 1509
imp 2246 1509
imp 5282 2453
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 2461
imp 11218 89
imp 11219 89
imp 11212 11220
imp 11221 89
imp 11222 89
imp 11211 11223
imp 11224 89
= 17 142
imp 11225 11226
imp 11210 11227
imp 5683 7025
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
= 2646 127
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 2645 11238
imp 2644 11239
imp 11240 89
imp 11233 11241
imp 11242 89
imp 11243 89
imp 4122 11244
imp 11245 89
imp 11246 89
imp 5669 11247
imp 11248 89
imp 2662 1610
imp 11249 11250
all 11251
imp 3307 8675
imp 5745 11253
all 11254
all 11255
imp 3616 1350
imp 3923 1350
imp 1292 3634
all 11259
all 11260
imp 11261 1312
imp 11262 89
imp 11263 89
imp 262 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
= 1058 810
imp 11273 89
imp 11272 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
= 3658 127
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 3932 11284
imp 3657 11285
imp 11286 89
imp 11279 11287
imp 11288 89
imp 11289 89
imp 11258 11290
imp 11291 89
imp 11292 89
imp 11257 11293
imp 11294 89
imp 3943 1610
imp 11295 11296
all 11297
all 11298
all 11299
imp 3720 1350
imp 1292 3738
all 11302
all 11303
imp 11304 1312
imp 11305 89
imp 11306 89
imp 262 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 1543
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
= 3762 127
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 1553 11325
imp 3761 11326
imp 11327 89
imp 11320 11328
imp 11329 89
imp 11330 89
imp 1510 11331
imp 11332 89
imp 11333 89
imp 11301 11334
imp 11335 89
imp 3752 1588
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 4921
imp 11342 89
imp 11343 89
imp 1572 11344
imp 11345 89
imp 11346 89
imp 3721 11347
imp 11348 89
imp 11349 1610
imp 11336 11350
all 11351
all 11352
all 11353
all 11354
spec 1617 282 2729
spec 11355 142 11356
spec 11300 5 11357
spec 11256 1 11358
spec 11252 127 11359
spec 11228 17 11360
mp 1609 11361 2729
mp 1570 11362 2729
mp 8414 2729 11363
intro 11364
gen 11365
mp 1775 2729 11366
intro 11367
dne 11368
intro 11369
gen 11370
intro 11371
gen 11372
gen 11373
gen 11374
gen 11375
mp 1784 11197 11376
intro 11377
imp 1348 1415
imp 1279 1418
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 1234 1288
imp 1248 11385
imp 11386 89
imp 11384 11387
imp 11388 89
imp 11389 89
imp 1417 11390
imp 11391 89
imp 11392 89
imp 11379 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
spec 1772 5 2729
spec 11401 1 11402
imp 1279 4622
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 1387 1288
imp 1248 11409
imp 11410 89
imp 11408 11411
imp 11412 89
imp 11413 89
imp 2975 11414
imp 11415 89
imp 11416 89
imp 11379 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 1776 89
all 11426
imp 11427 89
imp 1378 4622
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 11411
imp 11434 89
imp 11435 89
imp 1351 11436
imp 11437 89
imp 11438 89
imp 1349 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
spec 11426 5 2729
spec 11442 1 2729
mp 1444 11446 2729
intro 11447
mp 11444 11445 11448
intro 11449
mp 11428 2729 11450
intro 11451
gen 11452
mp 1621 2729 11453
intro 11454
dne 11455
mp 11425 2729 11456
intro 11457
gen 11458
mp 1770 11403 11459
intro 11460
dne 11461
gen 11462
gen 11463
mp 1773 11378 11464
intro 11465
imp 466 11401
all 11467
all 11468
= 7 6
imp 11470 89
all 11471
imp 11472 89
imp 11085 11401
imp 4294 89
all 11475
imp 11476 89
imp 466 11477
all 11478
spec 11479 208 2729
spec 11474 1 11480
spec 107 208 2729
mp 11473 11481 11482
gen 11483
intro 11484
all 11474
imp 11468 11486
all 11487
= 7 0
imp 11489 89
all 11490
imp 11491 89
imp 11492 1771
all 11493
ind 11468
spec 196 1 2729
imp 112 201
imp 266 11497
spec 8017 0 8018
spec 11498 1 11499
mp 11492 11500 2729
mp 112 11501 9150
mp 195 11496 11502
intro 11503
dne 11504
intro 11505
gen 11506
mp 11494 11495 11507
imp 1466 89
imp 1414 1468
imp 1415 1468
imp 4381 4351
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 2428 1433
imp 1427 11517
imp 11518 89
imp 11516 11519
imp 11520 89
imp 11521 89
imp 11511 11522
imp 11523 89
imp 11524 89
imp 11510 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
spec 11399 0 2729
imp 1466 1468
imp 4251 968
imp 11533 89
imp 11534 89
imp 262 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
= 64 5
imp 11544 89
imp 11543 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 207 1482
imp 1480 11551
imp 11552 89
imp 11550 11553
imp 11554 89
imp 11555 89
imp 9197 11556
imp 11557 89
imp 11558 89
imp 11532 11559
imp 11560 89
spec 11528 1 2729
mp 11532 2729 9211
imp 266 860
all 11564
all 11565
imp 11566 306
imp 11567 89
imp 11568 89
imp 262 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 56 89
imp 11577 11578
imp 11579 89
spec 11548 51 2729
spec 317 17 2729
mp 11577 2729 11582
spec 56 1 2729
mp 56 11583 11584
intro 11585
mp 11580 11581 11586
intro 11587
mp 11550 2729 11588
mp 11552 11589 11181
intro 11590
mp 11555 9212 11591
intro 11592
mp 11558 11563 11593
intro 11594
mp 11561 11562 11595
intro 11596
mp 11530 11531 11597
intro 11598
mp 11401 2729 11599
intro 11600
imp 1586 4622
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 1387 1598
imp 1552 11607
imp 11608 89
imp 11606 11609
imp 11610 89
imp 11611 89
imp 2975 11612
imp 11613 89
imp 11614 89
imp 1571 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 2546 89
all 11624
imp 11625 89
imp 510 11626
spec 11627 1 2729
+ 249 1
= 11629 17
imp 11630 89
all 11631
imp 11632 89
= 7 249
imp 11634 89
all 11635
imp 11636 89
* 51 17
s 11638
= 184 11639
imp 11640 89
all 11641
imp 11642 89
+ 11639 1
= 11644 5
imp 11645 89
all 11646
imp 11647 89
imp 11648 201
imp 11643 11649
s 55
spec 8017 11651 8018
spec 11650 5 11652
= 208 11651
imp 3141 201
spec 125 208 2729
spec 11655 11651 11656
= 1 249
= 249 1
+ 1 51
spec 15 1 2729
spec 14 51 11661
= 1 3481
= 3481 1
+ 1 0
s 11665
= 3489 208
add0 1
law 11668
refl 11666
law 11670
subst 11667 11665 1 11669 11671
addS 1 0
law 11673
subst 11664 11666 208 11672 11674
refl 11660
law 11676
subst 11663 11660 208 11675 11677
= 249 208
refl 11651
law 11680
subst 11679 55 1 11584 11681
subst 11659 208 11660 11678 11682
subst 11659 11660 319 11662 11683
subst 11658 11651 319 11684 11681
subst 3141 11660 319 11662 11678
subst 3141 319 11651 11685 11686
mp 11654 11657 11687
mp 11637 11653 11688
= 2035 17
imp 11690 89
all 11691
imp 11692 89
= 11629 1931
imp 11694 89
all 11695
imp 11696 89
= 11644 7669
imp 11698 89
all 11699
imp 11700 89
= 8458 5
imp 11702 89
all 11703
imp 11704 89
imp 11705 11648
imp 11701 11706
* 51 127
s 11708
+ 11709 1
= 11710 17
imp 11711 89
all 11712
imp 11713 89
= 11710 5
imp 11715 89
all 11716
imp 11717 89
imp 123 11718
imp 11714 11719
all 11720
spec 140 11651 2729
spec 11721 341 11722
spec 11707 5 11723
= 11644 1899
imp 11725 89
all 11726
imp 11727 89
imp 123 11728
imp 328 11729
imp 1248 11730
= 11644 7677
imp 11732 89
all 11733
imp 11734 89
imp 123 11735
imp 328 11736
imp 1552 11737
all 11738
= 11644 163
imp 11740 89
all 11741
imp 11742 89
imp 123 11743
imp 328 11744
imp 1480 11745
all 11746
all 11747
spec 1767 51 2729
spec 11748 127 11749
spec 11739 1 11750
spec 11731 1 11751
imp 1414 89
imp 10691 89
imp 11754 2034
spec 646 127 2729
spec 11755 51 11756
mp 11753 11757 2729
mp 1427 11752 11758
= 1428 0
mul0 127
law 11761
subst 11760 0 1 9217 11762
subst 2040 341 0 11763 7732
mp 1415 2729 11764
intro 11765
mp 206 11766 9152
intro 11767
mp 2961 9151 11768
mp 332 11759 11769
spec 107 1 2729
mp 107 11770 11771
mp 11697 11724 11772
imp 10500 11705
spec 125 341 2729
spec 11774 5 11775
mp 928 11776 2729
mp 11693 11773 11777
mp 11633 11689 11778
mp 466 11628 11779
imp 2503 89
all 11781
imp 11782 89
imp 2633 2453
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 5426
imp 11789 89
imp 11790 89
imp 2976 11791
imp 11792 89
imp 11793 89
imp 2600 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 2798 2635
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 5753
imp 11808 89
imp 11809 89
imp 2602 11810
imp 11811 89
imp 11812 89
imp 2767 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
= 386 0
imp 2599 11822
imp 2246 11822
= 184 3584
imp 11825 89
all 11826
imp 11827 89
imp 11828 2619
all 11829
all 11830
s 1296
* 11832 5
s 11833
= 752 11834
imp 11835 89
all 11836
imp 11837 89
* 1 11834
+ 11839 127
= 17 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 11838 11845
imp 11846 89
imp 11847 89
imp 11831 11848
imp 11849 89
imp 11850 89
imp 262 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 2453
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 5426
imp 11865 89
imp 11866 89
imp 11824 11867
imp 11868 89
imp 11869 89
imp 11823 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
spec 11819 183 2729
= 183 0
imp 2252 11877
imp 1509 11877
imp 4404 2271
all 11880
all 11881
imp 11882 4424
imp 11883 89
imp 11884 89
imp 262 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
= 1379 282
imp 11894 89
imp 11893 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 1553 2298
imp 2234 11901
imp 11902 89
imp 11900 11903
imp 11904 89
imp 11905 89
imp 11879 11906
imp 11907 89
imp 11908 89
imp 11878 11909
imp 11910 89
spec 11873 5 2729
mp 2252 2729 2729
intro 11913
dne 11914
intro 11915
mp 11878 2729 11916
dne 3178
intro 11918
mp 11879 2729 11919
imp 4210 1527
all 11921
all 11922
s 10202
+ 11924 1
= 11925 4216
imp 11926 89
all 11927
imp 11928 89
+ 4221 10202
= 17 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 11929 11935
imp 11936 89
imp 11937 89
imp 11923 11938
imp 11939 89
imp 11940 89
imp 262 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
* 3452 5
= 11950 142
imp 11951 89
imp 11949 11952
imp 11953 89
spec 11898 3452 2729
* 127 1249
s 11956
+ 11957 1
= 11958 4410
imp 11959 89
all 11960
imp 11961 89
+ 4415 11956
= 17 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11962 11968
imp 11969 89
imp 11970 89
imp 11882 11971
imp 11972 89
imp 11973 89
imp 262 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 2325 11982
imp 880 2619
all 11984
all 11985
* 127 1511
s 11987
+ 11988 1
= 11989 889
imp 11990 89
all 11991
imp 11992 89
+ 894 11987
= 17 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11993 11999
imp 12000 89
imp 12001 89
imp 11986 12002
imp 12003 89
imp 12004 89
imp 262 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 5297 12013
all 12014
spec 917 599 2729
spec 12015 17 12016
spec 11983 1 12017
mp 1586 12018 2729
mp 11949 2729 12019
* 845 17
= 12021 1
* 599 64
* 606 6833
= 12024 1
= 12024 2293
refl 12023
law 12027
subst 12026 64 127 2729 12028
subst 12025 6648 142 2729 12029
* 1 937
= 1 12024
* 1 7677
* 5 9868
= 12034 59
refl 12033
law 12036
subst 12035 7677 937 9871 12037
spec 9742 5 9743
* 1554 5
* 3470 17
= 12041 1379
refl 12040
law 12043
subst 12042 1554 3452 9748 12044
= 1 12041
spec 9755 5 9761
subst 12046 12040 12023 12047 12044
subst 12025 12040 11950 12045 12048
subst 12025 11950 12033 12039 12049
subst 12025 12033 12031 12038 12050
subst 12032 12023 12031 12051 12028
subst 12022 12033 12031 12038 12039
subst 12022 12031 12023 12052 12053
subst 12022 12023 142 12030 12054
mp 11951 12020 12055
intro 12056
mp 11954 11955 12057
intro 12058
mp 11900 2729 12059
mp 2234 2729 2729
= 2293 0
mul0 599
law 12063
subst 12062 0 127 3342 12064
* 606 142
= 1 12066
refl 6648
law 12068
subst 12067 6648 142 2729 12069
subst 8928 6648 0 12065 12070
mp 1509 2729 12071
intro 12072
mp 1387 12061 12073
intro 12074
intro 12075
mp 11902 12060 12076
intro 12077
mp 11905 11920 12078
intro 12079
mp 11908 11917 12080
intro 12081
mp 11911 11912 12082
intro 12083
mp 11875 11876 12084
intro 12085
intro 12086
mp 1280 2729 2729
intro 12088
intro 12089
mp 4276 2729 12090
intro 12091
dne 12092
mp 1280 12087 12093
intro 12094
mp 1586 2729 2729
intro 12096
intro 12097
mp 4276 2729 12098
intro 12099
dne 12100
mp 1586 12095 12101
intro 12102
mp 4277 12103 2729
mp 11821 2729 12104
intro 12105
gen 12106
mp 4279 2729 12107
intro 12108
dne 12109
intro 12110
mp 4282 2729 2729
intro 12112
intro 12113
mp 4284 2729 12114
intro 12115
dne 12116
mp 4282 12111 12117
intro 12118
mp 4280 2729 2729
intro 12120
intro 12121
mp 4284 2729 12122
intro 12123
dne 12124
mp 4280 12119 12125
intro 12126
mp 4285 2729 2729
intro 12128
intro 12129
mp 4287 2729 12130
intro 12131
dne 12132
mp 4285 12127 12133
intro 12134
mp 1417 2729 2729
intro 12136
intro 12137
mp 4287 2729 12138
intro 12139
dne 12140
mp 1417 12135 12141
intro 12142
mp 4288 2729 2729
intro 12144
intro 12145
mp 4290 2729 12146
intro 12147
dne 12148
mp 4288 12143 12149
intro 12150
mp 1571 2729 2729
intro 12152
intro 12153
mp 4290 2729 12154
intro 12155
dne 12156
mp 1571 12151 12157
intro 12158
mp 4291 12159 2729
mp 11802 2729 12160
intro 12161
gen 12162
mp 4293 2729 12163
intro 12164
dne 12165
mp 11783 2729 12166
intro 12167
gen 12168
mp 11476 11780 12169
intro 12170
dne 12171
mp 11623 2729 12172
intro 12173
gen 12174
mp 930 2729 12175
intro 12176
dne 12177
mp 11401 2729 12178
intro 12179
mp 1482 11601 12180
intro 12181
dne 12182
mp 11401 2729 12183
intro 12184
mp 206 2729 2729
intro 12186
dne 12187
intro 12188
intro 12189
mp 11552 11589 12190
intro 12191
mp 11555 9212 12192
intro 12193
mp 11558 11563 12194
intro 12195
mp 11561 11562 12196
intro 12197
mp 11530 11531 12198
intro 12199
mp 11401 2729 12200
intro 12201
mp 207 12185 12202
intro 12203
dne 12204
mp 11401 2729 12205
intro 12206
imp 722 6493
imp 1427 12208
spec 6502 17 6503
spec 12209 51 12210
mp 1480 12211 2729
mp 1466 12212 2729
mp 6484 6485 12213
intro 12214
dne 12215
intro 12216
intro 12217
mp 11552 11589 12218
intro 12219
mp 11555 9212 12220
intro 12221
mp 11558 11563 12222
intro 12223
mp 11561 11562 12224
intro 12225
mp 11530 11531 12226
intro 12227
mp 11401 2729 12228
intro 12229
mp 11509 12207 12230
intro 12231
dne 12232
intro 12233
imp 1993 11626
spec 12235 1 2729
imp 136 201
imp 827 12237
spec 8017 5 8018
spec 12238 17 12239
mp 466 12240 2729
= 752 6
imp 12242 89
all 12243
imp 12244 89
imp 12245 136
spec 355 5 2729
spec 12246 17 12247
mp 673 12248 2729
mp 462 12241 12249
mp 510 12236 12250
intro 12251
gen 12252
mp 11479 12234 12253
intro 12254
gen 12255
intro 12256
gen 12257
mp 11488 11508 12258
mp 11469 11485 12259
gen 12260
mp 1773 11466 12261
intro 12262
* 648 17
+ 12264 1
= 12265 163
imp 12266 89
all 12267
imp 12268 89
= 1757 12264
imp 12270 89
all 12271
imp 12272 89
* 650 127
= 1140 12274
imp 12275 89
all 12276
imp 12277 89
+ 12274 1
= 12279 5
imp 12280 89
all 12281
imp 12282 89
= 1140 5
imp 12284 89
all 12285
imp 12286 89
imp 12283 12287
imp 12278 12288
s 5066
+ 12290 1
= 12291 17
imp 12292 89
all 12293
imp 12294 89
= 12291 5
imp 12296 89
all 12297
imp 12298 89
imp 123 12299
imp 12295 12300
all 12301
spec 140 2709 2729
spec 12302 2917 12303
spec 12289 70 12304
+ 161 51
+ 12306 1
= 12307 12264
imp 12308 89
all 12309
imp 12310 89
= 1757 12306
imp 12312 89
all 12313
imp 12314 89
+ 1138 51
= 1140 12316
imp 12317 89
all 12318
imp 12319 89
+ 12316 1
= 12321 5
imp 12322 89
all 12323
imp 12324 89
imp 12325 12287
imp 12320 12326
+ 163 51
spec 12302 12328 12303
spec 12327 2917 12329
= 2709 12328
= 1756 1
imp 12332 12287
spec 125 2709 2729
spec 12333 12328 12334
+ 51 6807
= 1 12306
= 12306 1
+ 6807 51
+ 2148 1
+ 1 2148
= 12340 12341
spec 15 6807 2729
spec 12342 51 12343
= 12306 11660
spec 6870 5 6871
refl 12328
law 12347
subst 12345 163 6807 12346 12348
subst 12338 12339 12336 12344 12349
subst 12337 12328 12336 12350 12348
s 6807
+ 2148 51
= 1 12353
= 12353 1
+ 6807 0
s 12356
+ 2148 0
s 12358
= 12359 208
add0 6807
law 12361
refl 12357
law 12363
subst 12360 12356 6807 12362 12364
addS 6807 0
law 12366
subst 12355 12357 12352 12365 12367
refl 12339
law 12369
subst 12354 12339 12352 12368 12370
= 1756 208
refl 2709
law 12373
subst 12372 163 6807 12346 12374
subst 12332 12352 12339 12371 12375
subst 12332 12339 12336 12344 12376
subst 12332 12336 12328 12351 12377
mp 12331 12335 12378
mp 12315 12330 12379
+ 161 17
+ 12381 1
= 12382 12264
imp 12383 89
all 12384
imp 12385 89
= 12307 12381
imp 12387 89
all 12388
imp 12389 89
+ 1138 127
= 12321 12391
imp 12392 89
all 12393
imp 12394 89
+ 12391 1
= 12396 5
imp 12397 89
all 12398
imp 12399 89
imp 12400 12325
imp 12395 12401
+ 5066 51
+ 12403 1
= 12404 17
imp 12405 89
all 12406
imp 12407 89
= 12404 5
imp 12409 89
all 12410
imp 12411 89
imp 123 12412
imp 12408 12413
all 12414
+ 163 5
spec 140 12328 2729
spec 12415 12416 12417
spec 12402 2917 12418
= 162 161
imp 12420 89
all 12421
imp 12422 89
+ 1138 1
= 12424 1138
imp 12425 89
all 12426
imp 12427 89
+ 1138 5
= 12321 12429
imp 12430 89
all 12431
imp 12432 89
imp 332 12433
imp 12428 12434
+ 5066 1
= 12436 5066
imp 12437 89
all 12438
imp 12439 89
+ 5066 17
+ 12441 1
+ 5066 5
= 12442 12443
imp 12444 89
all 12445
imp 12446 89
imp 123 12447
imp 12440 12448
all 12449
+ 5083 1
= 12451 127
imp 12452 89
all 12453
imp 12454 89
+ 5083 17
+ 12456 1
= 12457 150
imp 12458 89
all 12459
imp 12460 89
imp 123 12461
imp 12455 12462
all 12463
all 12464
spec 159 163 2729
spec 12465 163 12466
spec 12450 51 12467
spec 12435 5 12468
spec 107 163 2729
mp 12423 12469 12470
mp 328 12471 2729
mp 12390 12419 12472
= 12416 2917
= 12381 1
imp 12475 12400
spec 125 12416 2729
spec 12476 2917 12477
+ 5 6807
= 1 12264
= 12264 1
+ 51 127
* 12482 5
* 4510 17
= 12484 1
+ 248 163
+ 11638 161
= 12487 1
+ 5 163
+ 17 161
= 12490 25
refl 12489
law 12492
subst 12491 163 6807 12346 12493
+ 1 161
= 12487 12495
spec 56 5 2729
refl 12486
law 12498
subst 12496 248 5 12497 12499
subst 12488 12489 12479 12494 12500
* 4510 1
+ 55 1428
= 12502 12503
spec 4533 127 4534
spec 12504 5 12505
subst 12485 12486 12479 12501 12506
= 12264 1379
= 648 1
+ 127 51
spec 9722 51 9723
= 1 4541
= 4541 1
s 8403
= 4548 208
refl 12514
law 12516
subst 12515 8403 127 8405 12517
addS 127 0
law 12519
subst 12513 12514 386 12518 12520
refl 12510
law 12522
subst 12512 12510 386 12521 12523
subst 12509 12510 12482 12511 12524
refl 2917
law 12526
subst 12508 386 12482 12525 12527
subst 12481 12483 12479 12507 12528
subst 12480 2917 12479 12529 12527
+ 6807 5
spec 12342 5 12343
= 12381 42
refl 12416
law 12534
subst 12533 163 6807 12346 12535
subst 12475 12531 12479 12532 12536
subst 12475 12479 2917 12530 12537
mp 12474 12478 12538
mp 12386 12473 12539
mp 12311 12380 12540
mp 12273 12305 12541
= 2570 142
imp 12543 89
all 12544
imp 12545 89
= 12279 1931
imp 12547 89
all 12548
imp 12549 89
imp 136 12550
imp 12546 12551
= 2916 282
imp 12553 89
all 12554
imp 12555 89
* 876 17
+ 12557 1
= 12558 1899
imp 12559 89
all 12560
imp 12561 89
imp 123 12562
imp 12556 12563
all 12564
= 3050 127
imp 12566 89
all 12567
imp 12568 89
* 1296 17
+ 12570 1
= 12571 163
imp 12572 89
all 12573
imp 12574 89
imp 123 12575
imp 12569 12576
all 12577
all 12578
spec 172 386 2729
spec 12579 17 12580
spec 12565 5 12581
spec 12552 1 12582
mp 1755 12583 2729
mp 123 12584 2729
mp 12269 12542 12585
intro 12586
intro 12587
intro 12588
gen 12589
gen 12590
gen 12591
gen 12592
mp 1768 12263 12593
intro 12594
imp 1007 332
all 12596
imp 1748 12597
all 12598
imp 979 332
all 12600
ind 1748
imp 11566 968
imp 12603 89
imp 12604 89
imp 262 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 980
spec 982 5 2729
spec 12614 1 12615
mp 979 12616 2729
subst 7960 1 51 12617 9216
spec 107 51 2729
subst 332 51 1 12618 12619
intro 12620
gen 12621
mp 12601 12602 12622
imp 4210 1027
all 12624
all 12625
= 752 4216
imp 12627 89
all 12628
imp 12629 89
+ 4221 127
= 17 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12630 12636
imp 12637 89
imp 12638 89
imp 12626 12639
imp 12640 89
imp 12641 89
imp 262 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 1183 1367
imp 12651 89
imp 12652 89
imp 262 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
= 5 6869
imp 12662 89
imp 12661 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12650 12668
imp 880 1115
all 12670
all 12671
imp 12672 996
imp 12673 89
imp 12674 89
imp 262 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
= 5 4394
imp 12684 89
imp 1279 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12683 12690
all 12691
spec 1068 17 2729
spec 12692 5 12693
spec 12669 1 12694
mp 1007 12695 2729
mp 1059 2729 2729
intro 12697
intro 12698
mp 1061 2729 12699
intro 12700
dne 12701
subst 1777 5 1058 12702 5324
spec 339 1 2729
spec 338 127 12704
imp 12661 332
spec 12706 1 2729
mp 1057 2729 2729
intro 12708
intro 12709
mp 1061 2729 12710
intro 12711
dne 12712
mp 1057 12707 12713
mp 332 12705 12714
mp 447 12715 2729
subst 332 1058 5 12703 12716
mp 328 2729 12717
intro 12718
gen 12719
mp 1064 12696 12720
intro 12721
dne 12722
intro 12723
gen 12724
intro 12725
gen 12726
mp 12599 12623 12727
intro 12728
gen 12729
mp 1751 12595 12730
intro 12731
imp 1011 1729
all 12733
all 12734
imp 12735 1046
imp 12736 89
imp 12737 89
imp 262 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
* 1 0
= 5 12747
imp 12748 89
imp 12746 12749
imp 12750 89
imp 12751 89
all 12752
imp 4210 1729
all 12754
all 12755
imp 12756 12639
imp 12757 89
imp 12758 89
imp 262 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 1180 1729
all 12768
all 12769
imp 12770 1367
imp 12771 89
imp 12772 89
imp 262 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 12749
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12767 12786
imp 12753 89
imp 1743 12788
all 12789
spec 1068 0 2729
spec 12790 5 12791
spec 12787 1 12792
mp 1743 12793 2729
mul0 1
law 12795
subst 2040 12747 0 12796 2729
intro 12797
mp 12748 2729 2729
intro 12799
intro 12800
mp 12750 2729 12801
intro 12802
dne 12803
mp 12748 12798 12804
intro 12805
mp 12746 2729 2729
intro 12807
intro 12808
mp 12750 2729 12809
intro 12810
dne 12811
mp 12746 12806 12812
intro 12813
mp 12751 12814 2729
mp 1415 2729 12815
intro 12816
gen 12817
mp 12753 12794 12818
intro 12819
dne 12820
intro 12821
gen 12822
gen 12823
mp 1746 12732 12824
intro 12825
mp 1707 2729 2729
intro 12827
intro 12828
mp 1709 2729 12829
intro 12830
dne 12831
= 0 51
= 319 51
imp 12834 89
all 12835
imp 12836 89
spec 3130 51 3131
spec 323 0 2729
mp 12837 12838 12839
refl 51
law 12841
subst 980 51 0 2729 12842
mp 12833 12840 12843
intro 12844
mp 1664 12832 12845
= 5 51
= 6 208
imp 1279 1658
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 1664 1288
imp 1248 12854
imp 12855 89
imp 12853 12856
imp 12857 89
imp 12858 89
imp 1656 12859
imp 12860 89
imp 12861 89
imp 11379 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 206
spec 1680 17 2729
spec 12868 1 12869
mp 1701 12870 2729
subst 12848 1 0 12871 3137
subst 2040 208 51 12872 2729
intro 12873
mp 209 2729 2729
intro 12875
intro 12876
mp 1702 2729 12877
intro 12878
dne 12879
mp 209 12874 12880
intro 12881
mp 1701 2729 2729
intro 12883
intro 12884
mp 1702 2729 12885
intro 12886
dne 12887
mp 1701 12882 12888
intro 12889
mp 1703 12890 2729
mp 12847 2729 12891
intro 12892
gen 12893
mp 1705 12846 12894
intro 12895
dne 12896
intro 12897
gen 12898
gen 12899
mp 1713 12826 12900
intro 12901
= 8 51
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 1645 89
spec 1626 1 2729
spec 1625 51 12909
spec 125 1 2729
spec 124 51 12911
spec 1646 1 2729
mp 1645 12913 2729
mp 980 12912 12914
mp 12906 2729 12915
intro 12916
mp 12908 12910 12917
mp 1680 2729 12918
intro 12919
spec 1653 1 2729
spec 1652 51 12921
mp 12906 12922 2729
mp 1680 2729 12923
intro 12924
mp 12907 12920 12925
intro 12926
dne 12927
gen 12928
mp 1681 12902 12929
intro 12930
imp 11441 1349
imp 1609 1571
all 12933
imp 2543 2473
all 12935
all 12936
spec 1501 127 2729
spec 12937 17 12938
spec 12934 5 12939
spec 12932 1 12940
mp 1444 12941 2729
mp 1414 12942 2729
mp 1415 2729 12943
intro 12944
gen 12945
mp 1621 2729 12946
intro 12947
dne 12948
intro 12949
gen 12950
intro 12951
gen 12952
gen 12953
mp 1654 12931 12954
intro 12955
spec 1640 1 2729
spec 1639 51 12957
mp 1645 12958 2729
mp 97 12959 7490
intro 12960
gen 12961
mp 1647 12956 12962
intro 12963
imp 367 2040
imp 136 12965
spec 229 5 2729
spec 12966 1 12967
imp 207 136
imp 931 12969
spec 1630 5 2729
spec 12970 1 12971
mp 927 12972 2729
mp 207 12973 2729
mp 123 12968 12974
spec 1630 1 2729
spec 1629 5 12976
mp 371 12977 2729
mp 2428 12978 2729
mp 219 12975 12979
mp 119 2729 12980
intro 12981
subst 119 0 5 5325 2729
intro 12983
= 48 17
imp 12985 89
all 12986
imp 12987 89
spec 1636 5 2729
subst 503 1 0 2729 2729
mp 12988 12989 12990
mp 1415 12984 12991
subst 7960 1 5 12992 9216
mp 119 2729 12993
intro 12994
mp 207 12982 12995
intro 12996
dne 12997
mp 119 2729 12998
intro 12999
subst 2040 0 1 9217 2729
intro 13001
spec 1636 1 2729
subst 371 5 0 2729 2729
mp 1635 13003 13004
mp 206 13002 13005
mp 119 2729 13006
intro 13007
mp 2428 13000 13008
intro 13009
dne 13010
intro 13011
intro 13012
gen 13013
gen 13014
mp 1641 12964 13015
intro 13016
spec 49 1 2729
= 1 8606
refl 48
law 13020
subst 13019 48 5 2729 13021
subst 2040 48 0 13018 13022
mp 1415 2729 13023
intro 13024
gen 13025
mp 1634 2729 13026
intro 13027
dne 13028
intro 13029
gen 13030
mp 1637 13017 13031
intro 13032
= 8352 17
imp 13034 89
all 13035
imp 13036 89
= 128 163
imp 13038 89
all 13039
imp 13040 89
= 143 161
imp 13042 89
all 13043
imp 13044 89
= 162 5
imp 13046 89
all 13047
imp 13048 89
imp 13049 722
imp 13045 13050
imp 123 10691
imp 10620 13052
all 13053
spec 140 17 2729
spec 13054 70 13055
spec 13051 5 13056
= 143 1931
imp 13058 89
all 13059
imp 13060 89
imp 332 13061
spec 362 17 2729
spec 13062 1 13063
mp 332 13064 9155
mp 13041 13057 13065
imp 9628 13049
spec 125 70 2729
spec 13067 5 13068
mp 924 13069 2729
mp 13037 13066 13070
intro 13071
= 163 341
subst 13073 1 0 2729 7458
subst 9628 8392 0 8408 13074
subst 2040 70 0 13075 9641
mp 1415 2729 13076
intro 13077
mp 207 13072 13078
mp 132 2729 13079
intro 13080
gen 13081
mp 926 2729 13082
intro 13083
dne 13084
intro 13085
intro 13086
gen 13087
gen 13088
mp 1631 13033 13089
intro 13090
imp 1233 1468
= 1058 127
imp 13093 89
imp 4381 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 1957 89
imp 1234 13100
imp 1427 13101
imp 13102 89
imp 13099 13103
imp 13104 89
imp 13105 89
imp 13092 13106
imp 13107 89
imp 13108 89
imp 11510 13109
imp 13110 89
imp 1348 1468
imp 1350 1468
imp 2909 4622
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 11411
imp 13119 89
imp 13120 89
imp 13113 13121
imp 13122 89
imp 13123 89
imp 13112 13124
imp 13125 89
imp 13126 1233
imp 1403 13127
= 1058 599
imp 13129 89
imp 5282 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
= 2293 127
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 2247 13140
imp 2234 13141
imp 13142 89
imp 13135 13143
imp 13144 89
imp 13145 89
imp 11212 13146
imp 13147 89
imp 13148 89
imp 11211 13149
imp 13150 89
imp 2487 2453
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 2461
imp 13157 89
imp 13158 89
imp 2976 13159
imp 13160 89
imp 13161 89
imp 2473 13162
imp 13163 89
imp 13164 8675
imp 13151 13165
all 13166
all 13167
all 11252
all 13169
imp 4747 1543
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 1553 5734
imp 2807 13176
imp 13177 89
imp 13175 13178
imp 13179 89
imp 13180 89
imp 1510 13181
imp 13182 89
imp 13183 89
imp 4730 13184
imp 13185 89
imp 2798 1588
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 1553 2813
imp 2807 13192
imp 13193 89
imp 13191 13194
imp 13195 89
imp 13196 89
imp 1572 13197
imp 13198 89
imp 13199 89
imp 2767 13200
imp 13201 89
imp 13202 1610
imp 13186 13203
all 13204
all 13205
all 13206
all 13207
spec 1617 127 2729
spec 13208 17 13209
spec 13170 5 13210
spec 13168 1 13211
spec 1613 0 13212
spec 13128 17 13213
mp 1444 13214 2729
mp 11510 2729 9211
mp 13092 2729 9211
imp 4251 306
imp 13218 89
imp 13219 89
imp 262 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
= 11638 17
imp 13229 89
imp 13228 13230
imp 13231 89
spec 13097 51 2729
spec 317 127 2729
mp 13228 2729 13234
spec 56 17 2729
mp 13229 13235 13236
intro 13237
mp 13232 13233 13238
intro 13239
mp 13099 2729 13240
mp 13102 13241 11181
intro 13242
mp 13105 13217 13243
intro 13244
mp 13108 13216 13245
intro 13246
mp 13111 13215 13247
mp 1415 2729 13248
intro 13249
gen 13250
mp 1621 2729 13251
intro 13252
dne 13253
intro 13254
gen 13255
intro 13256
gen 13257
gen 13258
mp 1627 13091 13259
intro 13260
imp 1507 89
= 8 282
imp 13263 89
all 13264
imp 13265 89
imp 13266 10712
imp 10691 13267
spec 229 127 2729
spec 13268 5 13269
imp 1541 2133
all 13271
imp 13272 1329
imp 1329 13272
imp 13274 89
imp 13273 13275
imp 1586 1587
all 13277
imp 2325 2452
all 13279
imp 5282 2562
all 13281
imp 13282 8919
imp 8919 13282
imp 13284 89
imp 13283 13285
imp 13286 89
imp 2335 13287
imp 13280 13288
imp 2247 13289
imp 2234 13290
imp 2633 2634
all 13292
imp 4647 4864
imp 13294 89
imp 13295 89
imp 262 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 2238
all 13305
= 1503 17
imp 13307 89
all 13308
imp 13309 89
imp 13306 13310
imp 13310 13306
imp 13312 89
imp 13311 13313
imp 13314 89
imp 2651 13315
imp 13293 13316
imp 2645 13317
imp 2644 13318
all 13319
imp 2798 1280
all 13321
imp 4713 584
all 13323
= 2248 17
imp 13325 89
all 13326
imp 13327 89
imp 13324 13328
imp 13328 13324
imp 13330 89
imp 13329 13331
imp 13332 89
imp 2813 13333
imp 13322 13334
imp 1234 13335
imp 2807 13336
all 13337
all 13338
imp 3648 1280
all 13340
imp 11272 584
all 13342
imp 13343 1329
imp 1329 13343
imp 13345 89
imp 13344 13346
imp 13347 89
imp 3663 13348
imp 13341 13349
imp 1234 13350
imp 3657 13351
all 13352
all 13353
all 13354
spec 1342 282 2729
spec 13355 127 13356
spec 13339 142 13357
spec 13320 5 13358
spec 13291 1 13359
= 2248 5
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13365 8692
spec 646 282 2729
spec 13366 51 13367
mp 13262 13368 2729
mp 1552 13360 13369
mp 1553 13370 2729
imp 2469 13280
imp 2662 13293
all 13373
imp 2856 13322
all 13375
all 13376
spec 1449 282 2729
spec 13377 142 13378
spec 13374 5 13379
spec 13372 1 13380
mp 1609 13381 2729
mp 13278 13371 13382
imp 2469 2460
imp 2662 2653
all 13385
imp 2856 2847
all 13387
all 13388
spec 1454 282 2729
spec 13389 142 13390
spec 13386 5 13391
spec 13384 1 13392
mp 1609 13393 2729
mp 1552 13394 13369
mp 1553 13395 2729
mp 1598 13383 13396
mp 13273 2729 2729
intro 13398
intro 13399
mp 13276 13397 13400
intro 13401
dne 13402
imp 11225 13282
imp 2633 2238
all 13405
imp 2662 13406
all 13407
imp 2798 584
all 13409
imp 2856 13410
all 13411
all 13412
spec 1461 282 2729
spec 13413 142 13414
spec 13408 127 13415
spec 13404 17 13416
mp 1570 13417 2729
mp 13272 13403 13418
mp 1329 13270 13419
imp 1586 2133
all 13421
imp 13422 7898
imp 7898 13422
imp 13424 89
imp 13423 13425
imp 1541 1542
all 13427
imp 5282 2452
all 13429
imp 2325 2562
all 13431
imp 13432 8915
imp 8915 13432
imp 13434 89
imp 13433 13435
imp 13436 89
imp 2335 13437
imp 13430 13438
imp 2247 13439
imp 2234 13440
imp 5683 2238
all 13442
imp 13443 1329
imp 1329 13443
imp 13445 89
imp 13444 13446
imp 13447 89
imp 2651 13448
imp 13293 13449
imp 2645 13450
imp 2644 13451
all 13452
imp 5722 584
all 13454
imp 13455 10620
imp 10620 13455
imp 13457 89
imp 13456 13458
imp 13459 89
imp 2813 13460
imp 13322 13461
imp 1234 13462
imp 2807 13463
all 13464
all 13465
spec 13355 5 13356
spec 13466 142 13467
spec 13453 127 13468
spec 13441 17 13469
mp 1552 13470 13369
mp 1553 13471 2729
imp 11225 13430
spec 13374 127 13379
spec 13473 17 13474
mp 1570 13475 2729
mp 13428 13472 13476
imp 11225 2460
spec 13386 127 13391
spec 13478 17 13479
mp 1570 13480 2729
mp 1552 13481 13369
mp 1553 13482 2729
mp 1559 13477 13483
mp 13423 2729 2729
intro 13485
intro 13486
mp 13426 13484 13487
intro 13488
dne 13489
imp 2469 13432
spec 13408 5 13415
spec 13491 1 13492
mp 1609 13493 2729
mp 13422 13490 13494
mp 7898 13420 13495
mp 1610 2729 13496
intro 13497
imp 1586 1471
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 1481 1598
imp 1552 13504
imp 13505 89
imp 13503 13506
imp 13507 89
imp 13508 89
imp 1469 13509
imp 13510 89
imp 13511 89
imp 1571 13512
imp 13513 89
imp 1468 1233
imp 2325 1471
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 1481 2335
imp 2234 13521
imp 13522 89
imp 13520 13523
imp 13524 89
imp 13525 89
imp 13515 13526
imp 13527 89
imp 13528 89
imp 2310 13529
imp 13530 89
imp 13531 1233
imp 2633 1471
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 1481 2651
imp 2644 13538
imp 13539 89
imp 13537 13540
imp 13541 89
imp 13542 89
imp 1469 13543
imp 13544 89
imp 13545 89
imp 2600 13546
imp 13547 89
imp 13548 1415
all 13549
spec 1496 282 2729
spec 13550 5 13551
spec 13532 1 13552
imp 206 1233
= 1379 5
imp 13555 89
imp 2325 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 207 2298
imp 2234 13562
imp 13563 89
imp 13561 13564
imp 13565 89
imp 13566 89
imp 13554 13567
imp 13568 89
imp 13569 89
imp 2310 13570
imp 13571 89
subst 13572 142 0 2729 2729
mp 13514 13553 13573
subst 1777 5 0 13574 5324
imp 1468 1350
imp 7774 89
imp 1541 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 1481 1559
imp 1552 13583
imp 13584 89
imp 13582 13585
imp 13586 89
imp 13587 89
imp 13576 13588
imp 13589 89
imp 13590 89
imp 1508 13591
imp 13592 89
imp 1468 1509
imp 5282 1471
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 13523
imp 13600 89
imp 13601 89
imp 13594 13602
imp 13603 89
imp 13604 89
imp 11211 13605
imp 13606 89
imp 13607 1509
spec 13550 127 13551
spec 13608 17 13609
imp 206 1509
= 6869 5
imp 13612 89
imp 5282 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
= 2293 142
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 207 13623
imp 2234 13624
imp 13625 89
imp 13618 13626
imp 13627 89
imp 13628 89
imp 13611 13629
imp 13630 89
imp 13631 89
imp 11211 13632
imp 13633 89
subst 13634 142 0 2729 2729
mp 13593 13610 13635
subst 10712 0 5 13575 13636
mp 1610 2729 13637
intro 13638
mp 1553 13498 13639
intro 13640
dne 13641
mp 1610 2729 13642
intro 13643
imp 2469 2310
imp 2662 2600
all 13646
imp 2856 2767
all 13648
all 13649
spec 1501 282 2729
spec 13650 142 13651
spec 13647 5 13652
spec 13645 1 13653
mp 1609 13654 2729
mp 1507 13655 2729
subst 1777 5 0 13656 5324
imp 11225 11211
spec 13647 127 13652
spec 13658 17 13659
mp 1570 13660 2729
mp 1507 13661 2729
subst 10712 0 5 13657 13662
mp 1610 2729 13663
intro 13664
mp 13262 13644 13665
intro 13666
dne 13667
intro 13668
intro 13669
gen 13670
gen 13671
gen 13672
gen 13673
gen 13674
gen 13675
mp 1618 13261 13676
intro 13677
mp 1414 2729 2729
intro 13679
mp 1435 2729 2729
intro 13681
intro 13682
mp 1437 2729 13683
intro 13684
dne 13685
mp 1435 13680 13686
intro 13687
mp 1423 2729 2729
intro 13689
intro 13690
mp 1437 2729 13691
intro 13692
dne 13693
mp 1423 13688 13694
intro 13695
mp 1438 2729 2729
intro 13697
intro 13698
mp 1440 2729 13699
intro 13700
dne 13701
mp 1438 13696 13702
intro 13703
mp 1440 2729 12138
intro 13705
dne 13706
mp 1417 13704 13707
intro 13708
mp 1441 2729 2729
intro 13710
intro 13711
mp 1443 2729 13712
intro 13713
dne 13714
mp 1441 13709 13715
intro 13716
mp 1416 2729 2729
intro 13718
intro 13719
mp 1443 2729 13720
intro 13721
dne 13722
mp 1416 13717 13723
intro 13724
mp 1444 13725 2729
intro 13726
intro 13727
gen 13728
gen 13729
gen 13730
gen 13731
mp 1502 13678 13732
intro 13733
mp 1468 2729 2969
intro 13735
mp 1484 2729 2729
intro 13737
intro 13738
mp 1486 2729 13739
intro 13740
dne 13741
mp 1484 13736 13742
intro 13743
mp 1476 2729 2729
intro 13745
intro 13746
mp 1486 2729 13747
intro 13748
dne 13749
mp 1476 13744 13750
intro 13751
mp 1487 2729 2729
intro 13753
intro 13754
mp 1489 2729 13755
intro 13756
dne 13757
mp 1487 13752 13758
intro 13759
mp 1469 2729 2729
intro 13761
intro 13762
mp 1489 2729 13763
intro 13764
dne 13765
mp 1469 13760 13766
intro 13767
mp 1490 2729 2729
intro 13769
intro 13770
mp 1492 2729 13771
intro 13772
dne 13773
mp 1490 13768 13774
intro 13775
mp 1467 2729 2729
intro 13777
intro 13778
mp 1492 2729 13779
intro 13780
dne 13781
mp 1467 13776 13782
intro 13783
mp 1493 13784 2729
intro 13785
gen 13786
gen 13787
gen 13788
mp 1497 13734 13789
intro 13790
spec 582 5 2729
imp 1378 1380
imp 1570 13793
imp 5282 2287
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 2301
imp 13800 89
imp 13801 89
imp 11212 13802
imp 13803 89
imp 13804 89
imp 11211 13805
imp 13806 89
imp 1541 1587
imp 13807 13808
all 13809
imp 5418 5685
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 5698
imp 13816 89
imp 13817 89
imp 5107 13818
imp 13819 89
imp 13820 89
imp 5404 13821
imp 13822 89
imp 2487 2452
imp 13823 13824
all 13825
all 13826
imp 3884 1381
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
= 2808 17
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 1387 13837
imp 2807 13838
imp 13839 89
imp 13832 13840
imp 13841 89
imp 13842 89
imp 1351 13843
imp 13844 89
imp 13845 89
imp 3869 13846
imp 13847 89
imp 2633 1280
imp 13848 13849
all 13850
all 13851
all 13852
spec 1409 142 2729
spec 13853 127 13854
spec 13827 17 13855
spec 13810 5 13856
spec 13794 1 13857
mp 1403 13858 2729
mp 1224 13859 2729
mp 1280 13792 13860
intro 13861
intro 13862
gen 13863
intro 13864
gen 13865
gen 13866
gen 13867
gen 13868
mp 1462 13791 13869
intro 13870
mp 1427 2729 2729
mp 1234 13872 2729
intro 13873
mp 1435 13874 13686
intro 13875
mp 1423 13876 13694
intro 13877
mp 1438 13878 13702
intro 13879
mp 1417 13880 13707
intro 13881
mp 1441 13882 13715
intro 13883
mp 1416 13884 13723
intro 13885
mp 1444 13886 2729
intro 13887
intro 13888
intro 13889
gen 13890
gen 13891
gen 13892
gen 13893
mp 1455 13871 13894
intro 13895
intro 13860
gen 13897
intro 13898
gen 13899
gen 13900
gen 13901
gen 13902
mp 1450 13896 13903
intro 13904
= 6833 142
imp 1354 1199
imp 13907 89
imp 13908 89
imp 262 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 1541 119
imp 4593 13918
imp 4596 6697
imp 13920 89
imp 13921 89
imp 262 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 5282 119
imp 13930 13931
all 13932
imp 2622 1082
imp 13934 89
imp 13935 89
imp 262 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 2633 119
imp 13944 13945
all 13946
all 13947
spec 1098 282 2729
spec 13948 127 13949
spec 13933 1 13950
spec 13919 5 13951
mp 1378 13952 2729
mp 13917 13953 2729
subst 1542 1 5 13954 2729
intro 13955
mp 1380 2729 2729
intro 13957
intro 13958
mp 1382 2729 13959
intro 13960
dne 13961
mp 1380 13956 13962
intro 13963
mp 1382 2729 5375
intro 13965
dne 13966
mp 1378 13964 13967
intro 13968
mp 1383 13969 2729
mp 13906 2729 13970
intro 13971
gen 13972
mp 1385 2729 13973
intro 13974
dne 13975
intro 13976
mp 1394 2729 2729
intro 13978
intro 13979
mp 1396 2729 13980
intro 13981
dne 13982
mp 1394 13977 13983
intro 13984
mp 1386 2729 2729
intro 13986
intro 13987
mp 1396 2729 13988
intro 13989
dne 13990
mp 1386 13985 13991
intro 13992
mp 1397 2729 2729
intro 13994
intro 13995
mp 1399 2729 13996
intro 13997
dne 13998
mp 1397 13993 13999
intro 14000
mp 1351 2729 2729
intro 14002
intro 14003
mp 1399 2729 14004
intro 14005
dne 14006
mp 1351 14001 14007
intro 14008
mp 1400 2729 2729
intro 14010
intro 14011
mp 1402 2729 14012
intro 14013
dne 14014
mp 1400 14009 14015
intro 14016
mp 1349 2729 2729
intro 14018
intro 14019
mp 1402 2729 14020
intro 14021
dne 14022
mp 1349 14017 14023
intro 14024
mp 1403 14025 2729
intro 14026
intro 14027
gen 14028
gen 14029
gen 14030
gen 14031
gen 14032
mp 1410 13905 14033
intro 14034
imp 1279 89
all 14036
imp 770 1527
all 14038
all 14039
imp 14040 864
imp 14041 89
imp 14042 89
imp 262 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
spec 922 142 2729
spec 14054 5 14055
imp 3255 89
all 14057
imp 3270 89
all 14059
imp 14060 89
spec 922 282 2729
spec 14061 142 14062
= 9898 282
imp 14064 89
all 14065
imp 14066 89
= 9898 2153
imp 14068 89
all 14069
imp 14070 89
* 4748 1
= 14072 163
imp 14073 89
all 14074
imp 14075 89
imp 14076 2650
imp 1234 14077
* 161 1
= 14079 1931
imp 14080 89
all 14081
imp 14082 89
imp 14083 927
imp 1387 14084
all 14085
spec 1243 5 2729
spec 14086 599 14087
spec 14078 17 14088
subst 2547 6833 142 2729 7777
subst 8928 6833 0 7775 14090
mp 1509 2729 14091
intro 14092
mp 2428 14089 14093
= 14072 5
imp 14095 89
all 14096
imp 14097 89
subst 14098 142 6833 14090 2729
mp 14071 14094 14099
mp 13139 2729 14100
intro 14101
= 9898 5
imp 14103 89
all 14104
imp 14105 89
= 14072 17
imp 14107 89
all 14108
imp 14109 89
imp 927 14098
imp 14110 14111
* 4788 1
= 14113 17
imp 14114 89
all 14115
imp 14116 89
= 14113 5
imp 14118 89
all 14119
imp 14120 89
imp 927 14121
imp 14117 14122
all 14123
spec 935 937 2729
spec 14124 1 14125
spec 14112 142 14126
imp 4404 1527
all 14128
all 14129
s 4788
+ 14131 1
= 14132 4410
imp 14133 89
all 14134
imp 14135 89
+ 4415 4788
= 17 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14136 14142
imp 14143 89
imp 14144 89
imp 14130 14145
imp 14146 89
imp 14147 89
imp 262 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
= 649 599
imp 14157 89
all 14158
imp 14159 89
= 2570 606
imp 14161 89
all 14162
imp 14163 89
imp 11828 2271
all 14165
all 14166
s 4876
+ 14168 1
= 14169 11834
imp 14170 89
all 14171
imp 14172 89
+ 11839 4876
= 17 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14173 14179
imp 14180 89
imp 14181 89
imp 14167 14182
imp 14183 89
imp 14184 89
imp 262 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 3582 4864
imp 14194 89
imp 14195 89
imp 262 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 14098
imp 14193 14205
imp 14164 14206
= 2916 777
imp 14208 89
all 14209
imp 14210 89
= 184 3688
imp 14212 89
all 14213
imp 14214 89
imp 14215 2619
all 14216
all 14217
s 3082
* 14219 5
s 14220
= 649 14221
imp 14222 89
all 14223
imp 14224 89
* 1 14221
+ 14226 142
= 17 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14225 14232
imp 14233 89
imp 14234 89
imp 14218 14235
imp 14236 89
imp 14237 89
imp 262 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 3687 4702
imp 14247 89
imp 14248 89
imp 262 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 927
imp 14246 14258
imp 14211 14259
all 14260
s 1511
= 184 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 2784
all 14267
all 14268
s 3584
* 14270 5
s 14271
= 649 14272
imp 14273 89
all 14274
imp 14275 89
* 1 14272
+ 14277 142
= 17 14278
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14276 14283
imp 14284 89
imp 14285 89
imp 14269 14286
imp 14287 89
imp 14288 89
imp 262 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 2798 927
imp 14297 14298
imp 12569 14299
all 14300
all 14301
imp 4814 1199
imp 14303 89
imp 14304 89
imp 262 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 3648 927
imp 14313 14314
imp 147 14315
all 14316
all 14317
all 14318
spec 1231 599 2729
spec 14319 386 14320
spec 14302 282 14321
spec 14261 937 14322
spec 14207 1 14323
= 1503 142
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
spec 13366 127 13367
mp 14329 14330 2729
mp 14160 14324 14331
imp 1180 1527
all 14333
all 14334
imp 14335 1199
imp 14336 89
imp 14337 89
imp 262 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
= 11958 11834
imp 14347 89
all 14348
imp 14349 89
+ 11839 11956
= 17 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14350 14356
imp 14357 89
imp 14358 89
imp 14167 14359
imp 14360 89
imp 14361 89
imp 262 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 2285 14370
spec 12015 127 12016
spec 14371 5 14372
mp 14346 14373 2729
mp 14156 14332 14374
mp 3255 14375 2729
mp 14106 14127 14376
imp 14204 2133
spec 14378 1 2729
mp 3255 14379 2729
mp 455 14377 14380
mp 14067 14102 14381
intro 14382
imp 2285 1542
spec 14384 5 2729
mp 14346 14385 2729
mp 13906 14383 14386
mp 89 2729 14387
intro 14388
gen 14389
mp 14058 14063 14390
intro 14391
dne 14392
mp 89 2729 14393
intro 14394
gen 14395
mp 14037 14056 14396
intro 14397
dne 14398
intro 14399
dne 14400
intro 14401
mp 1330 2729 14402
imp 14335 1367
imp 14404 89
imp 14405 89
imp 262 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
spec 14061 17 14062
imp 927 1432
imp 10546 14418
all 14419
spec 935 5 2729
spec 14420 1 14421
spec 933 142 14422
imp 3231 6697
imp 14424 89
imp 14425 89
imp 262 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
= 2248 282
imp 14435 89
all 14436
imp 14437 89
= 2570 3586
imp 14439 89
all 14440
imp 14441 89
+ 3591 282
= 17 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14442 14448
imp 14449 89
imp 14450 89
imp 3582 14451
imp 14452 89
imp 14453 89
imp 262 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 2285 931
imp 14462 14463
imp 14438 14464
= 2595 599
imp 14466 89
all 14467
imp 14468 89
imp 6684 3244
imp 14470 89
imp 14471 89
imp 262 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 927
imp 3715 14481
imp 14469 14482
all 14483
= 2762 127
imp 14485 89
all 14486
imp 14487 89
= 184 2603
imp 14489 89
all 14490
imp 14491 89
imp 14492 2784
all 14493
all 14494
* 14262 5
s 14496
= 649 14497
imp 14498 89
all 14499
imp 14500 89
* 1 14497
+ 14502 142
= 17 14503
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 14501 14508
imp 14509 89
imp 14510 89
imp 14495 14511
imp 14512 89
imp 14513 89
imp 262 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 14298
imp 14488 14523
all 14524
all 14525
spec 14319 282 14320
spec 14526 127 14527
spec 14484 5 14528
spec 14465 1 14529
mp 14328 14530 2729
mp 14434 14531 2729
mp 14414 14532 2729
mp 927 14423 14533
spec 453 17 2729
spec 14384 1 2729
mp 14414 14536 2729
mp 1380 14535 14537
intro 14538
mp 455 14534 14539
mp 9369 2729 14540
intro 14541
gen 14542
mp 14416 14417 14543
intro 14544
dne 14545
intro 14546
gen 14547
intro 14548
mp 1331 14403 14549
intro 14550
intro 14551
intro 14552
intro 14553
intro 14554
gen 14555
gen 14556
gen 14557
gen 14558
gen 14559
mp 1343 14035 14560
intro 14561
spec 343 1 2729
spec 213 127 2729
mp 1387 14564 2729
= 163 17
* 163 208
= 14567 235
* 161 208
* 127 208
= 14569 14570
= 161 127
imp 14571 14572
* 1138 208
= 14574 236
= 1138 5
imp 14575 14576
all 14577
spec 244 163 2729
spec 14578 17 14579
spec 14573 1 14580
= 14079 341
* 161 282
= 14583 1
* 2350 17
= 14585 1
= 1283 4394
spec 66 142 2729
spec 14587 17 14588
subst 14586 161 2148 14589 2729
= 1 14585
* 4505 17
= 14592 1
* 142 2143
= 14594 1
* 6807 142
spec 6910 142 6911
= 14583 4394
refl 7828
law 14599
subst 14598 163 6807 12346 14600
= 1 14583
* 142 70
= 14079 14603
spec 6897 5 6898
spec 14604 142 14605
subst 14602 7828 7819 14606 14600
subst 14595 7828 14596 14601 14607
subst 14595 14596 6829 14597 14608
* 142 7669
= 14610 1428
spec 14587 5 14588
refl 7842
law 14613
subst 14611 1931 6877 14612 14614
* 4505 1
* 142 1283
= 14616 14617
spec 6897 142 6898
spec 14618 5 14619
subst 14593 7842 7819 14615 14620
subst 14593 7819 6829 14609 14621
= 14585 1379
spec 14587 127 14588
refl 7802
law 14625
subst 14623 2025 6828 14624 14626
subst 14586 7816 6829 14622 14627
subst 14591 7802 6829 14628 14626
subst 14584 14596 6829 14597 14601
subst 14584 6829 7802 14629 14630
subst 14584 7802 2148 14590 14631
subst 14582 142 208 2729 14632
mp 14568 14581 14633
mp 14566 2729 14634
intro 14635
gen 14636
mp 2952 14565 14637
intro 14638
dne 14639
mp 924 14563 14640
intro 14641
mp 345 2729 14642
intro 14643
gen 14644
mp 1238 2729 14645
intro 14646
dne 14647
intro 14648
intro 14649
gen 14650
gen 14651
gen 14652
mp 1244 14562 14653
intro 14654
spec 14061 1 14062
= 2570 1298
imp 14657 89
all 14658
imp 14659 89
+ 1303 282
= 17 14661
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 14660 14666
imp 14667 89
imp 14668 89
imp 1530 14669
imp 14670 89
imp 14671 89
imp 262 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
= 6650 1298
imp 14681 89
all 14682
imp 14683 89
+ 1303 6648
= 17 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14684 14690
imp 14691 89
imp 14692 89
imp 1530 14693
imp 14694 89
imp 14695 89
imp 262 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
s 12066
+ 14705 1
= 14706 3084
imp 14707 89
all 14708
imp 14709 89
+ 3089 12066
= 17 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14710 14716
imp 14717 89
imp 14718 89
imp 4596 14719
imp 14720 89
imp 14721 89
imp 262 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 5282 10500
imp 14730 14731
imp 13304 119
imp 4671 14733
all 14734
imp 2798 119
imp 3797 14736
all 14737
all 14738
spec 1098 599 2729
spec 14739 142 14740
spec 14735 341 14741
spec 14732 17 14742
imp 598 2271
all 14744
all 14745
= 14706 2918
imp 14747 89
all 14748
imp 14749 89
+ 2923 12066
= 17 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14750 14756
imp 14757 89
imp 14758 89
imp 14746 14759
imp 14760 89
imp 14761 89
imp 262 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
+ 1511 606
= 184 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 2271
all 14776
all 14777
s 3782
+ 14779 1
+ 810 282
s 14781
* 14782 5
s 14783
= 14780 14784
imp 14785 89
all 14786
imp 14787 89
* 1 14784
+ 14789 3782
= 17 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14788 14795
imp 14796 89
imp 14797 89
imp 14778 14798
imp 14799 89
imp 14800 89
imp 262 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 2487 14809
imp 6644 2619
all 14811
all 14812
s 8734
+ 14814 1
= 14815 6654
imp 14816 89
all 14817
imp 14818 89
+ 6659 8734
= 17 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14819 14825
imp 14826 89
imp 14827 89
imp 14813 14828
imp 14829 89
imp 14830 89
imp 262 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 5297 14839
all 14840
= 2916 3084
imp 14842 89
all 14843
imp 14844 89
+ 3089 599
= 17 14846
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 14845 14851
imp 14852 89
imp 14853 89
imp 3231 14854
imp 14855 89
imp 14856 89
imp 262 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 770 2784
all 14866
all 14867
imp 14868 864
imp 14869 89
imp 14870 89
imp 262 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 6727 2784
all 14880
all 14881
imp 14882 6748
imp 14883 89
imp 14884 89
imp 262 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14879 14893
all 14894
all 14895
imp 14204 14896
imp 1134 3634
all 14898
all 14899
imp 14900 1158
imp 14901 89
imp 14902 89
imp 262 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 6639 14911
all 14912
all 14913
imp 5297 14914
all 14915
spec 1175 599 2729
spec 14916 282 14917
spec 14897 127 14918
mp 14865 14919 2729
spec 14841 5 14920
spec 14810 1 14921
mp 14051 14922 2729
subst 14770 562 142 2729 14923
mp 14704 14743 14924
mp 14680 14925 2729
= 341 341
= 1428 1931
imp 14928 89
spec 14929 1 2729
mp 14927 14930 7731
intro 14931
subst 1287 341 17 14926 14932
mp 1957 2729 14933
intro 14934
gen 14935
mp 14053 14656 14936
intro 14937
dne 14938
mp 345 2729 14939
intro 14940
gen 14941
mp 146 2729 14942
intro 14943
dne 14944
intro 14945
intro 14946
intro 14947
gen 14948
gen 14949
gen 14950
gen 14951
gen 14952
mp 1232 14655 14953
intro 14954
+ 777 876
= 184 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 1115
all 14961
all 14962
+ 599 648
s 14964
* 14965 5
s 14966
= 1140 14967
imp 14968 89
all 14969
imp 14970 89
* 1 14967
+ 14972 1138
= 17 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14971 14978
imp 14979 89
imp 14980 89
imp 14963 14981
imp 14982 89
imp 14983 89
imp 262 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 12683 14992
all 14993
imp 1171 14994
all 14995
+ 606 0
= 184 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 1027
all 15002
all 15003
* 4550 5
s 15005
= 6570 15006
imp 15007 89
all 15008
imp 15009 89
* 1 15006
+ 15011 2025
= 17 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15010 15017
imp 15018 89
imp 15019 89
imp 15004 15020
imp 15021 89
imp 15022 89
imp 262 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 11543 15031
all 15032
ind 1171
+ 777 0
= 184 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 1115
all 15040
all 15041
+ 599 0
s 15043
* 15044 5
s 15045
= 752 15046
imp 15047 89
all 15048
imp 15049 89
* 1 15046
+ 15051 127
= 17 15052
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 15050 15057
imp 15058 89
imp 15059 89
imp 15042 15060
imp 15061 89
imp 15062 89
imp 262 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
= 1 69
spec 4382 1 4383
mp 11543 15073 2729
subst 7960 1 51 15074 9216
spec 53 5 2729
subst 7936 51 1 15075 15076
refl 59
law 15078
subst 15072 59 5 15077 15079
imp 598 1115
all 15081
all 15082
= 2570 2918
imp 15084 89
all 15085
imp 15086 89
+ 2923 282
= 17 15088
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
imp 15087 15093
imp 15094 89
imp 15095 89
imp 15083 15096
imp 15097 89
imp 15098 89
imp 262 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
= 1 8403
add0 17
law 15109
refl 3490
law 15111
subst 15108 3490 17 15110 15112
subst 15107 17 3490 15113 2729
subst 15071 5 59 15080 15114
intro 15115
gen 15116
mp 15033 15034 15117
imp 4210 1265
all 15119
all 15120
imp 15121 12639
imp 15122 89
imp 15123 89
imp 262 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 14414 4437
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15132 15137
spec 4467 5 4468
spec 15138 1 15139
mp 12683 15140 2729
+ 810 1296
= 184 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 1265
all 15147
all 15148
+ 606 650
s 15150
* 15151 5
s 15152
= 12291 15153
imp 15154 89
all 15155
imp 15156 89
* 1 15153
+ 15158 5066
= 17 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15157 15164
imp 15165 89
imp 15166 89
imp 15149 15167
imp 15168 89
imp 15169 89
imp 262 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
+ 1249 3082
= 184 15179
imp 15180 89
all 15181
imp 15182 89
imp 15183 1527
all 15184
all 15185
s 14956
* 15187 5
s 15188
= 752 15189
imp 15190 89
all 15191
imp 15192 89
* 1 15189
+ 15194 127
= 17 15195
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 15193 15200
imp 15201 89
imp 15202 89
imp 15186 15203
imp 15204 89
imp 15205 89
imp 262 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
* 341 282
* 1931 599
= 15216 1
* 127 4394
* 142 937
= 15219 1428
subst 1777 5 4394 2729 5324
refl 15218
law 15222
subst 15220 4394 5 15221 15223
* 1 884
= 1 15219
= 15219 1
* 1058 282
spec 6880 282 6881
= 15216 3452
refl 15215
law 15231
subst 15230 341 1058 6886 15232
= 1 15216
spec 6893 282 6899
subst 15234 15215 15218 15235 15232
subst 15227 15215 15228 15233 15236
subst 15227 15228 15225 15229 15237
subst 15226 15218 15225 15238 15223
subst 15217 15228 15225 15229 15233
subst 15217 15225 15218 15239 15240
subst 15217 15218 163 15224 15241
imp 598 1527
all 15243
all 15244
* 12066 810
s 15246
+ 15247 1
= 15248 2918
imp 15249 89
all 15250
imp 15251 89
+ 2923 15246
= 17 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 89
imp 15245 15261
imp 15262 89
imp 15263 89
imp 262 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
s 148
+ 142 183
+ 282 127
s 15275
= 15276 1
+ 51 10385
+ 282 386
= 1 15279
= 15279 1
+ 142 3439
+ 282 12482
= 15283 1
+ 51 148
+ 51 15275
= 15286 319
spec 4542 17 4543
refl 15285
law 15289
subst 15287 148 10385 15288 15290
+ 282 319
+ 51 1344
= 15292 15293
spec 10082 51 10083
spec 15294 17 15295
subst 15284 15285 15278 15291 15296
= 15279 1344
= 386 1
spec 10125 51 10126
= 1 12510
= 12510 1
= 12514 208
refl 3491
law 15304
subst 15303 3490 17 15110 15305
addS 17 0
law 15307
subst 15302 3491 183 15306 15308
refl 3485
law 15310
subst 15301 3485 183 15309 15311
subst 15299 3485 3439 15300 15312
refl 15274
law 15314
subst 15298 183 3439 15313 15315
subst 15281 15282 15278 15297 15316
subst 15280 15274 15278 15317 15315
+ 10385 51
+ 127 282
+ 15320 51
= 15321 1
+ 17 4510
+ 127 319
+ 51 128
= 15324 15325
+ 142 8
+ 5 143
= 15327 15328
all 15329
spec 34 17 2729
spec 15330 51 15331
spec 15326 142 15332
+ 17 4541
+ 127 3393
= 15335 128
refl 15334
law 15337
subst 15336 4541 4510 4544 15338
+ 15320 1
+ 127 1344
= 15340 15341
= 10601 15327
all 15343
spec 23 17 2729
spec 15344 142 15345
spec 15342 51 15346
subst 15322 15334 15323 15339 15347
subst 15322 15323 15278 15333 15348
s 10385
= 1 15321
+ 10385 0
s 15352
+ 15320 0
s 15354
= 15355 208
add0 10385
law 15357
refl 15353
law 15359
subst 15356 15352 10385 15358 15360
addS 10385 0
law 15362
subst 15322 15353 15350 15361 15363
refl 15319
law 15365
subst 15351 15319 15350 15364 15366
= 15276 208
refl 15273
law 15369
subst 15368 148 10385 15288 15370
subst 15277 15350 15319 15367 15371
subst 15277 15319 15278 15349 15372
subst 15277 15278 15274 15318 15373
+ 810 606
= 184 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 1265
all 15380
all 15381
+ 606 282
s 15383
* 15384 5
s 15385
= 6650 15386
imp 15387 89
all 15388
imp 15389 89
* 1 15386
+ 15391 6648
= 17 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 15390 15397
imp 15398 89
imp 15399 89
imp 15382 15400
imp 15401 89
imp 15402 89
imp 262 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
+ 1249 777
= 184 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 1527
all 15417
all 15418
s 1130
* 15420 5
s 15421
= 752 15422
imp 15423 89
all 15424
imp 15425 89
* 1 15422
+ 15427 127
= 17 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 15426 15433
imp 15434 89
imp 15435 89
imp 15419 15436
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
s 15412
= 184 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 1527
all 15453
all 15454
s 15420
* 15456 5
s 15457
= 11925 15458
imp 15459 89
all 15460
imp 15461 89
* 1 15458
+ 15463 10202
= 17 15464
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 15462 15469
imp 15470 89
imp 15471 89
imp 15455 15472
imp 15473 89
imp 15474 89
imp 262 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15447 15483
imp 880 2271
all 15485
all 15486
= 11958 889
imp 15488 89
all 15489
imp 15490 89
+ 894 11956
= 17 15492
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15491 15497
imp 15498 89
imp 15499 89
imp 15487 15500
imp 15501 89
imp 15502 89
imp 262 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 3270 15511
all 15512
spec 917 282 2729
spec 15513 148 15514
spec 15484 341 15515
= 14780 15422
imp 15517 89
all 15518
imp 15519 89
+ 15427 3782
= 17 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15520 15526
imp 15527 89
imp 15528 89
imp 15419 15529
imp 15530 89
imp 15531 89
imp 262 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 14414 15540
spec 15541 1 2729
mp 1279 15542 2729
mp 15411 15516 15543
subst 15272 15273 15274 15374 15544
subst 15214 15215 163 15242 15545
intro 15546
mp 12684 2729 2729
intro 15548
intro 15549
mp 12686 2729 15550
intro 15551
dne 15552
mp 12684 15547 15553
intro 15554
mp 1279 2729 2729
intro 15556
intro 15557
mp 12686 2729 15558
intro 15559
dne 15560
mp 1279 15555 15561
intro 15562
mp 12687 15563 2729
mp 15178 2729 15564
intro 15565
gen 15566
mp 12689 15141 15567
intro 15568
dne 15569
intro 15570
gen 15571
intro 15572
gen 15573
mp 14996 15118 15574
intro 15575
gen 15576
gen 15577
gen 15578
mp 1176 14955 15579
intro 15580
imp 12626 4230
imp 15582 89
imp 15583 89
imp 262 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 12650 119
imp 15592 15593
all 15594
all 15595
imp 1097 15596
all 15597
imp 11566 4264
imp 15599 89
imp 15600 89
imp 262 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 12613 119
imp 15609 15610
all 15611
all 15612
ind 1097
imp 11543 980
spec 982 17 2729
spec 15615 1 15616
mp 12613 15617 2729
subst 7960 1 51 15618 9216
spec 15615 5 15616
mp 15609 15620 2729
subst 2040 51 1 15619 15621
intro 15622
intro 15623
gen 15624
gen 15625
mp 15613 15614 15626
= 17 6869
imp 15628 89
imp 12661 15629
imp 15630 89
imp 15631 89
all 15632
imp 4404 1115
all 15634
all 15635
imp 15636 4424
imp 15637 89
imp 15638 89
imp 262 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 1323 12685
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15647 15652
imp 880 1265
all 15654
all 15655
imp 15656 996
imp 15657 89
imp 15658 89
imp 262 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 1586 4437
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15667 15672
all 15673
spec 1068 127 2729
spec 15674 17 15675
spec 15653 5 15676
mp 15592 15677 2729
imp 1323 4396
imp 15679 89
imp 15680 89
all 15681
= 649 4410
imp 15683 89
all 15684
imp 15685 89
+ 4415 142
= 17 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15686 15692
imp 15693 89
imp 15694 89
imp 15636 15695
imp 15696 89
imp 15697 89
imp 262 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 11828 1265
all 15707
all 15708
imp 15709 11848
imp 15710 89
imp 15711 89
imp 262 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 3255 4437
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
imp 15720 15725
spec 4467 127 4468
spec 15726 5 15727
mp 15706 15728 2729
= 127 17
= 3374 1
mp 15679 2729 5367
intro 15732
dne 15733
subst 1814 17 4394 15734 3143
= 3374 3452
imp 1295 4582
imp 15737 89
imp 15738 89
imp 262 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 3231 4609
imp 15748 89
imp 15749 89
imp 262 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 3255 2040
imp 15758 15759
imp 3582 4660
imp 15761 89
imp 15762 89
imp 262 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 14204 119
imp 15771 15772
all 15773
spec 15774 5 2729
spec 15760 1 15775
= 127 283
imp 15777 89
imp 15747 15778
mp 15747 2729 2729
intro 15780
intro 15781
mp 15779 2729 15782
intro 15783
dne 15784
mp 15747 15776 15785
mp 1323 2729 2729
intro 15787
intro 15788
mp 15679 2729 15789
intro 15790
dne 15791
mp 1323 15786 15792
refl 283
law 15794
subst 15736 5 1 15793 15795
subst 15731 4394 17 15735 15796
mp 15777 2729 2729
intro 15798
intro 15799
mp 15779 2729 15800
intro 15801
dne 15802
subst 10712 283 17 15797 15803
mp 15730 2729 15804
intro 15805
gen 15806
mp 15682 15729 15807
intro 15808
dne 15809
mp 37 2729 15810
intro 15811
gen 15812
mp 15633 15678 15813
intro 15814
dne 15815
intro 15816
intro 15817
gen 15818
gen 15819
intro 15820
gen 15821
mp 15598 15627 15822
gen 15823
mp 1099 15581 15824
intro 15825
imp 15633 89
= 127 4394
imp 15828 89
imp 1323 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
* 650 17
s 15835
= 7 15836
imp 15837 89
all 15838
imp 15839 89
* 1 15836
+ 15841 5
= 127 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15840 15847
imp 15848 89
imp 15849 89
all 15850
= 282 274
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 272 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
all 15861
spec 423 5 2729
spec 15862 1 15863
spec 421 127 15864
= 142 3452
imp 15866 89
imp 3255 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
spec 15870 1 2729
= 142 255
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 253 15878
imp 15879 89
= 599 274
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 272 15885
imp 15886 89
= 599 1107
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 1106 15892
imp 15893 89
imp 15887 15894
imp 1180 15895
all 15896
all 15897
= 184 1185
imp 15899 89
all 15900
imp 15901 89
+ 1190 17
= 142 15903
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15902 15908
imp 15909 89
imp 15910 89
imp 15898 15911
imp 15912 89
imp 15913 89
imp 15880 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
spec 1321 17 2729
= 247 11639
imp 15921 89
all 15922
imp 15923 89
* 1 11639
+ 15925 51
= 127 15926
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 15924 15931
imp 15932 89
* 286 142
s 15934
= 1014 15935
imp 15936 89
all 15937
imp 15938 89
* 1 15935
+ 15940 1012
= 282 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15939 15946
imp 15947 89
imp 834 15948
imp 1011 15949
all 15950
all 15951
imp 15952 15850
imp 15953 89
imp 15954 89
imp 15933 15955
imp 15956 89
spec 15917 5 2729
mp 15933 2729 2729
= 752 3082
imp 15960 89
all 15961
imp 15962 89
= 7 471
imp 15964 89
all 15965
imp 15966 89
* 1 471
+ 15968 5
= 599 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15967 15974
imp 15975 89
* 3017 282
s 15977
= 1102 15978
imp 15979 89
all 15980
imp 15981 89
* 1 15978
+ 15983 1100
= 599 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15982 15989
imp 15990 89
imp 15976 15991
imp 15963 15992
* 286 599
s 15994
= 1252 15995
imp 15996 89
all 15997
imp 15998 89
* 1 15995
+ 16000 1250
= 606 16001
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 15999 16006
imp 16007 89
imp 615 16008
imp 11828 16009
all 16010
spec 16011 5 2729
spec 15993 1 16012
= 2248 1296
imp 16014 89
all 16015
imp 16016 89
= 2595 5
imp 16018 89
all 16019
imp 16020 89
imp 16021 8014
imp 8708 16022
= 649 17
imp 16024 89
all 16025
imp 16026 89
imp 123 8871
imp 16027 16028
all 16029
spec 140 6 2729
spec 16030 599 16031
spec 16023 876 16032
mp 1011 16033 2729
spec 117 599 2729
mp 16017 16034 16035
mp 4210 16013 16036
mp 834 16037 2729
intro 16038
intro 16039
gen 16040
gen 16041
mp 15952 2729 16042
mp 15849 16043 2729
intro 16044
mp 15954 15959 16045
intro 16046
mp 15957 15958 16047
intro 16048
mp 15919 15920 16049
intro 16050
mp 1323 2729 16051
* 4214 17
s 16053
= 939 16054
imp 16055 89
all 16056
imp 16057 89
* 1 16054
+ 16059 937
= 127 16060
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 16058 16065
imp 16066 89
= 649 16054
imp 16068 89
all 16069
imp 16070 89
+ 16059 142
= 127 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 16071 16077
imp 16078 89
* 4408 127
s 16080
= 2570 16081
imp 16082 89
all 16083
imp 16084 89
* 1 16081
+ 16086 282
= 142 16087
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 16085 16092
imp 16093 89
= 7 16081
imp 16095 89
all 16096
imp 16097 89
+ 16086 5
= 142 16099
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 16098 16104
imp 16105 89
imp 16106 10712
imp 16094 16107
* 11832 142
s 16109
= 184 16110
imp 16111 89
all 16112
imp 16113 89
* 1 16110
+ 16115 17
= 282 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16114 16121
imp 16122 89
= 7 16110
imp 16124 89
all 16125
imp 16126 89
+ 16115 5
= 282 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 16135 119
imp 16123 16136
all 16137
= 184 471
imp 16139 89
all 16140
imp 16141 89
+ 15968 17
= 599 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16142 16148
imp 16149 89
imp 15976 119
imp 16150 16151
all 16152
all 16153
= 606 549
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 547 16159
imp 16160 89
= 606 704
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 703 16166
imp 16167 89
imp 16168 119
imp 16161 16169
all 16170
all 16171
all 16172
spec 717 17 2729
spec 16173 5 16174
spec 16154 648 16175
spec 16138 127 16176
spec 16108 4394 16177
mp 16079 16178 2729
= 2570 650
imp 16180 89
all 16181
imp 16182 89
= 2916 876
imp 16184 89
all 16185
imp 16186 89
* 876 127
s 16188
= 7 16189
imp 16190 89
all 16191
imp 16192 89
* 1 16189
+ 16194 5
= 142 16195
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 16193 16200
imp 16201 89
= 847 16081
imp 16203 89
all 16204
imp 16205 89
+ 16086 845
= 142 16207
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16206 16212
imp 16213 89
imp 16202 16214
imp 16187 16215
imp 4210 15949
all 16217
spec 16218 142 2729
spec 16216 1 16219
spec 107 648 2729
mp 16183 16220 16221
mp 15849 16222 2729
mp 16067 16179 16223
mp 15828 16052 16224
intro 16225
mp 15831 15873 16226
intro 16227
mp 15872 2729 16228
intro 16229
gen 16230
mp 15851 15865 16231
intro 16232
dne 16233
intro 16234
mp 995 2729 2729
intro 16236
intro 16237
mp 997 2729 16238
intro 16239
dne 16240
mp 995 16235 16241
intro 16242
mp 883 2729 2729
intro 16244
intro 16245
mp 997 2729 16246
intro 16247
dne 16248
mp 883 16243 16249
intro 16250
mp 998 2729 2729
intro 16252
intro 16253
mp 1000 2729 16254
intro 16255
dne 16256
mp 998 16251 16257
intro 16258
mp 262 2729 2729
intro 16260
intro 16261
mp 1000 2729 16262
intro 16263
dne 16264
mp 262 16259 16265
intro 16266
mp 1001 16267 2729
mp 15834 2729 16268
intro 16269
gen 16270
mp 1003 2729 16271
intro 16272
dne 16273
mp 15827 2729 16274
intro 16275
gen 16276
mp 1006 2729 16277
intro 16278
dne 16279
intro 16280
gen 16281
gen 16282
gen 16283
mp 1069 15826 16284
intro 16285
= 17 51
= 649 11639
imp 16288 89
all 16289
imp 16290 89
+ 15925 142
= 127 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16291 16297
imp 16298 89
= 7 11639
imp 16300 89
all 16301
imp 16302 89
+ 15925 5
= 127 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
imp 16311 4501
imp 16299 16312
= 184 11709
imp 16314 89
all 16315
imp 16316 89
* 1 11709
+ 16318 17
= 142 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16317 16324
imp 16325 89
= 7 11709
imp 16327 89
all 16328
imp 16329 89
+ 16318 5
= 142 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16330 16336
imp 16337 89
imp 16338 119
imp 16326 16339
all 16340
= 599 549
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 547 16346
imp 16347 89
= 599 704
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 703 16353
imp 16354 89
imp 16355 119
imp 16348 16356
all 16357
all 16358
all 16359
spec 717 5 2729
spec 16360 1 16361
spec 715 0 16362
spec 16341 17 16363
spec 16313 51 16364
mp 967 16365 2729
mp 262 16366 2729
intro 16367
mp 967 2729 2729
intro 16369
intro 16370
mp 969 2729 16371
intro 16372
dne 16373
mp 967 16368 16374
intro 16375
mp 955 2729 2729
intro 16377
intro 16378
mp 969 2729 16379
intro 16380
dne 16381
mp 955 16376 16382
intro 16383
mp 970 2729 2729
intro 16385
intro 16386
mp 972 2729 16387
intro 16388
dne 16389
mp 970 16384 16390
intro 16391
mp 972 2729 16262
intro 16393
dne 16394
mp 262 16392 16395
intro 16396
mp 973 16397 2729
mp 16287 2729 16398
intro 16399
gen 16400
mp 975 2729 16401
intro 16402
dne 16403
mp 12847 2729 16404
intro 16405
gen 16406
mp 978 2729 16407
intro 16408
dne 16409
intro 16410
gen 16411
gen 16412
mp 983 16286 16413
intro 16414
= 6892 17
spec 10578 59 2729
* 282 69
= 16418 1
* 7669 5
= 16420 1
= 16420 64
refl 6891
law 16423
subst 16422 1931 127 2729 16424
subst 16421 341 17 2729 16425
= 1 16420
* 282 70
= 7670 16428
* 7677 1
* 599 59
= 16430 16431
all 16432
spec 86 142 2729
spec 16433 5 16434
spec 16429 1 16435
subst 16427 6891 6892 16436 16424
subst 16419 6891 17 16426 16437
mp 16416 16417 16438
intro 16439
mp 10580 2729 16440
intro 16441
gen 16442
mp 344 2729 16443
intro 16444
dne 16445
mp 10546 2729 16446
intro 16447
gen 16448
mp 344 2729 16449
intro 16450
dne 16451
intro 16452
intro 16453
gen 16454
gen 16455
gen 16456
mp 936 16415 16457
intro 16458
imp 1007 89
all 16460
imp 16461 89
imp 921 16462
all 16463
imp 979 89
all 16465
imp 16466 89
ind 921
spec 16465 51 2729
spec 317 1 2729
mp 317 16469 16470
intro 16471
mp 16467 16468 16472
imp 12650 89
all 16474
imp 16475 89
spec 16474 1379 2729
s 7517
+ 16478 1
= 16479 4216
imp 16480 89
all 16481
imp 16482 89
+ 4221 7517
= 17 16484
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 16483 16489
imp 16490 89
imp 16491 89
imp 12626 16492
imp 16493 89
imp 16494 89
imp 262 16495
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 1057 16503
s 3384
+ 16505 1
= 16506 889
imp 16507 89
all 16508
imp 16509 89
+ 894 3384
= 17 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16510 16516
imp 16517 89
imp 16518 89
imp 12672 16519
imp 16520 89
imp 16521 89
imp 262 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 1129 16530
all 16531
spec 917 17 2729
spec 16532 5 16533
spec 16504 1 16534
mp 875 16535 2729
mp 914 16477 16536
intro 16537
mp 16476 2729 16538
intro 16539
gen 16540
mp 920 2729 16541
intro 16542
dne 16543
intro 16544
gen 16545
mp 16464 16473 16546
gen 16547
mp 923 16459 16548
intro 16549
s 7531
+ 16551 1
= 16552 4216
imp 16553 89
all 16554
imp 16555 89
+ 4221 7531
= 17 16557
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 16556 16562
imp 16563 89
imp 16564 89
imp 12626 16565
imp 16566 89
imp 16567 89
imp 262 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
s 7628
+ 16577 1
= 16578 4410
imp 16579 89
all 16580
imp 16581 89
+ 4415 7628
= 17 16583
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 16582 16588
imp 16589 89
imp 16590 89
imp 15636 16591
imp 16592 89
imp 16593 89
imp 262 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
= 7 468
imp 16603 89
all 16604
imp 16605 89
* 1 468
+ 16607 5
= 599 16608
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 16606 16613
imp 16614 89
imp 16615 281
imp 4404 16616
all 16617
all 16618
imp 16619 89
imp 16590 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
all 16626
imp 615 281
imp 11828 16628
all 16629
all 16630
imp 16631 89
imp 11847 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
= 810 779
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 776 16645
imp 16646 89
imp 16647 281
imp 770 16648
all 16649
all 16650
imp 16651 89
imp 766 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
all 16660
all 16661
spec 802 5 2729
spec 16662 1 16663
spec 800 386 16664
spec 16640 2148 16665
* 599 777
s 16667
+ 16668 1
= 16669 11834
imp 16670 89
all 16671
imp 16672 89
+ 11839 16667
= 17 16674
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 16673 16679
imp 16680 89
imp 16681 89
imp 15709 16682
imp 16683 89
imp 16684 89
imp 262 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 14215 1527
all 16694
all 16695
* 606 810
s 16697
+ 16698 1
= 16699 14221
imp 16700 89
all 16701
imp 16702 89
+ 14226 16697
= 17 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16703 16709
imp 16710 89
imp 16711 89
imp 16696 16712
imp 16713 89
imp 16714 89
imp 262 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
= 127 255
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 253 16728
imp 16729 89
= 282 1257
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 1256 16735
imp 16736 89
imp 15858 16737
imp 11828 16738
all 16739
all 16740
= 127 16674
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16673 16746
imp 16747 89
imp 16748 89
imp 16741 16749
imp 16750 89
imp 16751 89
imp 16730 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
spec 16721 5 2729
spec 16755 1 2729
= 247 11709
imp 16760 89
all 16761
imp 16762 89
+ 16318 51
= 142 16764
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16763 16769
imp 16770 89
= 319 876
imp 16772 89
all 16773
imp 16774 89
= 319 1296
imp 16776 89
all 16777
imp 16778 89
* 51 142
s 16780
= 7 16781
imp 16782 89
all 16783
imp 16784 89
* 1 16781
+ 16786 5
= 282 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16785 16792
imp 16793 89
imp 16794 16311
imp 16779 16795
spec 16618 0 2729
spec 16796 51 16797
spec 323 282 2729
mp 16775 16798 16799
mp 16771 16800 2729
mp 262 2729 16801
= 5 606
imp 16803 89
* 286 282
s 16805
= 1102 16806
imp 16807 89
all 16808
imp 16809 89
* 1 16806
+ 16811 1100
= 599 16812
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 16810 16817
imp 16818 89
+ 286 1
= 16820 3082
imp 16821 89
all 16822
imp 16823 89
+ 3017 1
= 16825 3584
imp 16826 89
all 16827
imp 16828 89
* 3017 599
s 16830
= 7 16831
imp 16832 89
all 16833
imp 16834 89
* 1 16831
+ 16836 5
= 606 16837
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 16835 16842
imp 16843 89
* 3017 142
s 16845
= 7 16846
imp 16847 89
all 16848
imp 16849 89
* 1 16846
+ 16851 5
= 282 16852
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 16850 16857
imp 16858 89
imp 16844 16859
imp 16829 16860
imp 786 16615
imp 14215 16862
all 16863
spec 16864 6 2729
spec 16861 10099 16865
= 16825 6
imp 16867 89
all 16868
imp 16869 89
imp 8014 16870
spec 190 6 2729
spec 16871 606 16872
mp 1180 16873 2729
mp 16824 16866 16874
* 386 599
s 16876
= 7 16877
imp 16878 89
all 16879
imp 16880 89
* 1 16877
+ 16882 5
= 606 16883
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16881 16888
imp 16889 89
= 1252 16831
imp 16891 89
all 16892
imp 16893 89
+ 16836 1250
= 606 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16894 16900
imp 16901 89
imp 16890 16902
imp 8733 16903
* 286 606
s 16905
= 1514 16906
imp 16907 89
all 16908
imp 16909 89
* 1 16906
+ 16911 1512
= 777 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16910 16917
imp 16918 89
imp 786 16919
imp 3078 16920
all 16921
spec 16922 5 2729
spec 16904 1 16923
mp 1180 16924 2729
all 16864
imp 14266 820
all 16927
all 16928
= 752 3584
imp 16930 89
all 16931
imp 16932 89
imp 711 16890
imp 16933 16934
imp 16929 16935
s 2255
= 184 16937
imp 16938 89
all 16939
imp 16940 89
* 183 810
s 16942
= 7 16943
imp 16944 89
all 16945
imp 16946 89
* 1 16943
+ 16948 5
= 1249 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16947 16954
imp 16955 89
imp 16956 786
imp 16941 16957
all 16958
all 16959
imp 16615 786
imp 14215 16961
imp 16960 16962
all 16963
* 183 1249
s 16965
= 7 16966
imp 16967 89
all 16968
imp 16969 89
* 1 16966
+ 16971 5
= 1511 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16970 16977
imp 16978 89
imp 16979 819
imp 598 16980
all 16981
all 16982
imp 615 819
imp 827 16984
imp 16983 16985
all 16986
all 16987
* 183 1511
s 16989
= 7 16990
imp 16991 89
all 16992
imp 16993 89
* 1 16990
+ 16995 5
= 2255 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16994 17001
imp 17002 89
= 1249 608
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 605 17008
imp 17009 89
imp 17003 17010
imp 598 17011
all 17012
all 17013
= 777 730
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 728 17019
imp 17020 89
imp 17021 16956
imp 827 17022
imp 17014 17023
all 17024
all 17025
all 17026
* 183 2255
s 17028
= 7 17029
imp 17030 89
all 17031
imp 17032 89
* 1 17029
+ 17034 5
= 2603 17035
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
imp 17033 17040
imp 17041 89
imp 17042 615
imp 598 17043
all 17044
all 17045
imp 834 16979
imp 827 17047
imp 17046 17048
all 17049
all 17050
all 17051
all 17052
= 2768 812
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 809 17058
imp 17059 89
imp 17060 615
imp 598 17061
all 17062
all 17063
= 2255 608
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 605 17069
imp 17070 89
imp 834 17071
imp 827 17072
imp 17064 17073
all 17074
all 17075
all 17076
all 17077
all 17078
spec 843 282 2729
spec 17079 142 17080
spec 17053 127 17081
spec 17027 17 17082
spec 16988 1296 17083
spec 16964 5 17084
spec 16936 1 17085
mp 16926 17086 2729
mp 4404 17087 2729
mp 281 17088 2729
mp 16615 16925 17089
mp 16819 16875 17090
intro 17091
= 25 777
imp 17093 89
all 17094
imp 17095 89
imp 2041 8014
imp 136 17097
spec 225 5 2729
spec 17098 606 17099
spec 12246 606 12247
mp 4404 17101 2729
mp 17096 17100 17102
mp 16804 17103 2729
mp 1180 17092 17104
mp 1114 2729 17105
intro 17106
* 17 1249
s 17108
+ 17109 1
s 6
* 17111 142
s 17112
= 17110 17113
imp 17114 89
all 17115
imp 17116 89
* 1 17113
+ 17118 17108
= 282 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17117 17124
imp 17125 89
subst 1777 5 606 2729 5324
* 14270 142
s 17128
= 1252 17129
imp 17130 89
all 17131
imp 17132 89
* 1 17129
+ 17134 1250
= 282 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17133 17140
imp 17141 89
* 3082 127
s 17143
= 7 17144
imp 17145 89
all 17146
imp 17147 89
* 1 17144
+ 17149 5
= 142 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17148 17155
imp 17156 89
= 3050 17144
imp 17158 89
all 17159
imp 17160 89
+ 17149 606
= 142 17162
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 17161 17167
imp 17168 89
* 3584 142
s 17170
= 3583 17171
imp 17172 89
all 17173
imp 17174 89
* 1 17171
+ 17176 777
= 282 17177
imp 17178 89
all 17179
imp 17180 89
imp 17181 89
imp 17175 17182
imp 17183 89
= 7 17171
imp 17185 89
all 17186
imp 17187 89
+ 17176 5
= 282 17189
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 17188 17194
imp 17195 89
imp 17196 9053
imp 17184 17197
* 3688 282
s 17199
= 184 17200
imp 17201 89
all 17202
imp 17203 89
* 1 17200
+ 17205 17
= 599 17206
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
imp 17204 17211
imp 17212 89
= 7 17200
imp 17214 89
all 17215
imp 17216 89
+ 17205 5
= 599 17218
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
imp 17217 17223
imp 17224 89
imp 17225 119
imp 17213 17226
all 17227
= 184 16877
imp 17229 89
all 17230
imp 17231 89
+ 16882 17
= 606 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17232 17238
imp 17239 89
imp 16890 119
imp 17240 17241
all 17242
all 17243
= 777 549
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 547 17249
imp 17250 89
= 777 704
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 703 17256
imp 17257 89
imp 17258 119
imp 17251 17259
all 17260
all 17261
all 17262
spec 717 127 2729
spec 17263 17 17264
spec 17244 606 17265
spec 17228 599 17266
spec 17198 1 17267
* 3082 282
s 17269
= 3050 17270
imp 17271 89
all 17272
imp 17273 89
* 1 17270
+ 17275 606
= 599 17276
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 17274 17281
imp 17282 89
= 3583 3082
imp 17284 89
all 17285
imp 17286 89
+ 3584 1
= 17288 3584
imp 17289 89
all 17290
imp 17291 89
* 3584 599
s 17293
= 7 17294
imp 17295 89
all 17296
imp 17297 89
* 1 17294
+ 17299 5
= 606 17300
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
imp 17298 17305
imp 17306 89
imp 17307 17196
imp 17292 17308
spec 16864 606 2729
spec 17309 599 17310
spec 107 1296 2729
mp 17287 17311 17312
mp 17283 17313 2729
mp 17169 17268 17314
= 184 512
imp 17316 89
all 17317
imp 17318 89
* 1 512
+ 17320 17
= 282 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17319 17326
imp 17327 89
subst 17328 5 606 2729 2729
mp 17157 17315 17329
subst 17142 599 1 17330 2729
subst 17126 606 5 17127 17331
mp 1114 2729 17332
intro 17333
mp 16804 17107 17334
intro 17335
dne 17336
intro 17337
intro 17338
gen 17339
gen 17340
mp 15636 2729 17341
mp 16590 17342 2729
intro 17343
mp 16593 16802 17344
intro 17345
mp 16596 16759 17346
intro 17347
mp 16757 16758 17348
intro 17349
intro 17350
mp 16619 2729 2729
intro 17352
intro 17353
mp 16621 2729 17354
intro 17355
dne 17356
mp 16619 17351 17357
intro 17358
mp 16590 2729 2729
intro 17360
intro 17361
mp 16621 2729 17362
intro 17363
dne 17364
mp 16590 17359 17365
intro 17366
mp 16622 17367 2729
mp 16723 2729 17368
intro 17369
gen 17370
mp 16624 2729 17371
intro 17372
dne 17373
mp 16693 2729 17374
intro 17375
gen 17376
mp 16627 16666 17377
intro 17378
dne 17379
intro 17380
mp 766 2729 2729
intro 17382
intro 17383
mp 865 2729 17384
intro 17385
dne 17386
mp 766 17381 17387
intro 17388
mp 863 2729 2729
intro 17390
intro 17391
mp 865 2729 17392
intro 17393
dne 17394
mp 863 17389 17395
intro 17396
mp 866 2729 2729
intro 17398
intro 17399
mp 868 2729 17400
intro 17401
dne 17402
mp 866 17397 17403
intro 17404
mp 868 2729 16262
intro 17406
dne 17407
mp 262 17405 17408
intro 17409
mp 869 17410 2729
mp 16602 2729 17411
intro 17412
gen 17413
mp 871 2729 17414
intro 17415
dne 17416
mp 16576 2729 17417
intro 17418
gen 17419
mp 874 2729 17420
intro 17421
dne 17422
intro 17423
gen 17424
gen 17425
gen 17426
mp 918 16550 17427
intro 17428
* 386 606
s 17430
= 7 17431
imp 17432 89
all 17433
imp 17434 89
* 1 17431
+ 17436 5
= 777 17437
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
imp 17435 17442
imp 17443 89
imp 17444 89
all 17445
imp 819 89
all 17447
imp 17448 89
= 1249 274
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 272 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
all 17459
spec 423 599 2729
spec 17460 282 17461
spec 17449 5 17462
= 184 17431
imp 17464 89
all 17465
imp 17466 89
+ 17436 17
= 777 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17467 17473
imp 17474 89
* 648 777
s 17476
= 7 17477
imp 17478 89
all 17479
imp 17480 89
* 1 17477
+ 17482 5
= 810 17483
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
imp 17481 17488
imp 17489 89
* 648 599
s 17491
= 184 17492
imp 17493 89
all 17494
imp 17495 89
* 1 17492
+ 17497 17
= 606 17498
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
imp 17496 17503
imp 17504 89
= 7 17492
imp 17506 89
all 17507
imp 17508 89
+ 17497 5
= 606 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 17509 17515
imp 17516 89
imp 17517 119
imp 17505 17518
* 650 606
s 17520
= 184 17521
imp 17522 89
all 17523
imp 17524 89
* 1 17521
+ 17526 17
= 777 17527
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 17525 17532
imp 17533 89
= 7 17521
imp 17535 89
all 17536
imp 17537 89
+ 17526 5
= 777 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17538 17544
imp 17545 89
imp 17546 119
imp 17534 17547
all 17548
* 386 777
s 17550
= 184 17551
imp 17552 89
all 17553
imp 17554 89
* 1 17551
+ 17556 17
= 810 17557
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 17555 17562
imp 17563 89
= 7 17551
imp 17565 89
all 17566
imp 17567 89
+ 17556 5
= 810 17569
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 17568 17574
imp 17575 89
imp 17576 119
imp 17564 17577
all 17578
all 17579
= 1249 549
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 547 17585
imp 17586 89
= 1249 704
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 703 17592
imp 17593 89
imp 17594 119
imp 17587 17595
all 17596
all 17597
all 17598
spec 717 282 2729
spec 17599 142 17600
spec 17580 17 17601
spec 17549 1 17602
spec 17519 5 17603
= 752 142
imp 17605 89
all 17606
imp 17607 89
= 649 282
imp 17609 89
all 17610
imp 17611 89
imp 17490 17517
imp 17612 17613
imp 770 16957
all 17615
spec 17616 17 2729
spec 17614 1 17617
mp 17608 17618 2729
mp 17444 17619 2729
mp 15976 17604 17620
mp 16150 17621 2729
subst 17490 1 5 17622 2729
mp 17475 2729 17623
intro 17624
gen 17625
mp 17446 17463 17626
intro 17627
dne 17628
intro 17629
intro 17630
intro 17631
gen 17632
gen 17633
gen 17634
gen 17635
gen 17636
gen 17637
gen 17638
mp 844 17429 17639
intro 17640
imp 451 371
imp 332 17642
all 17643
+ 282 17
+ 17645 1
= 17646 5
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 17644 17651
imp 17652 89
imp 17653 89
imp 332 17654
imp 17655 89
imp 17656 89
all 17657
+ 599 127
+ 17659 1
= 17660 5
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
imp 374 17665
imp 17666 89
imp 17667 89
imp 332 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
spec 384 128 2729
spec 17673 5 17674
imp 819 281
imp 1011 17676
all 17677
all 17678
imp 17679 89
imp 1081 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 786 737
imp 770 17689
all 17690
all 17691
imp 17692 89
all 17693
imp 13266 371
imp 332 17695
all 17696
imp 819 737
imp 1011 17698
all 17699
all 17700
imp 17701 89
all 17702
imp 17703 89
imp 8923 17704
imp 17697 17705
imp 332 17706
imp 16956 737
imp 598 17708
all 17709
all 17710
imp 17711 89
all 17712
imp 17713 89
imp 13364 17714
imp 374 17715
imp 332 17716
all 17717
= 1511 608
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 605 17723
imp 17724 89
imp 17725 737
imp 598 17726
all 17727
all 17728
imp 17729 89
all 17730
imp 17731 89
imp 16021 17732
imp 374 17733
imp 332 17734
all 17735
all 17736
spec 750 142 2729
spec 17737 127 17738
spec 17718 17 17739
spec 17707 1 17740
mp 332 17741 2729
mp 17644 17742 2729
= 1344 17645
imp 17744 89
all 17745
imp 17746 89
= 1503 17659
imp 17748 89
all 17749
imp 17750 89
imp 17664 8923
imp 17751 17752
imp 123 13364
imp 13328 17754
all 17755
spec 140 142 2729
spec 17756 10466 17757
spec 17753 1 17758
= 10466 10466
spec 17745 5 2729
refl 10466
law 17762
mp 17760 17761 17763
intro 17764
mp 17747 17759 17765
mp 17650 17766 2729
mp 10691 17743 17767
imp 16956 281
imp 1180 17769
all 17770
all 17771
imp 17772 89
imp 2582 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
s 12274
= 649 17782
imp 17783 89
all 17784
imp 17785 89
* 1 17782
+ 17787 142
= 5 17788
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17786 17793
imp 17794 89
= 142 16608
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
imp 16606 17800
imp 17801 89
= 127 16608
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
imp 16606 17807
imp 17808 89
imp 17802 17809
imp 1011 17810
all 17811
all 17812
imp 17813 89
imp 17795 17814
imp 17815 89
imp 17816 89
all 17817
imp 13266 503
imp 332 17819
all 17820
imp 8927 584
imp 332 17822
all 17823
* 876 142
s 17825
= 184 17826
imp 17827 89
all 17828
imp 17829 89
* 1 17826
+ 17831 17
= 5 17832
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17830 17837
imp 17838 89
= 282 608
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 605 17844
imp 17845 89
imp 17846 622
imp 1180 17847
all 17848
all 17849
imp 17850 89
imp 17839 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 367 17856
imp 17824 17857
imp 580 17858
imp 367 455
imp 332 17860
all 17861
= 5 16143
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 16142 17867
imp 17868 89
= 599 779
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 776 17874
imp 17875 89
= 127 779
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 776 17881
imp 17882 89
imp 17876 17883
imp 598 17884
all 17885
all 17886
imp 17887 89
imp 17869 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 451 17893
imp 17862 17894
imp 447 17895
all 17896
spec 638 1 2729
spec 637 5 17898
spec 17897 127 17899
spec 17859 17 17900
mp 328 17901 2729
mp 17821 17902 2729
= 17660 17
imp 17904 89
all 17905
imp 17906 89
= 128 17659
imp 17908 89
all 17909
imp 17910 89
+ 606 142
= 143 17912
imp 17913 89
all 17914
imp 17915 89
+ 17912 1
= 17917 5
imp 17918 89
all 17919
imp 17920 89
imp 17921 722
imp 17916 17922
spec 13054 17645 13055
spec 17923 5 17924
= 3346 17645
spec 17909 282 2729
spec 10125 282 10126
mp 17926 17927 17928
intro 17929
mp 17911 17925 17930
mp 17907 17931 2729
mp 132 17903 17932
imp 16979 281
imp 1292 17934
all 17935
all 17936
imp 17937 89
imp 3216 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
spec 17944 1 2729
imp 819 17809
imp 1011 17948
all 17949
all 17950
imp 17951 89
imp 17795 17952
imp 17953 89
spec 17776 17 2729
mp 17795 2729 2729
= 282 16883
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
imp 16881 17961
imp 17962 89
= 142 16883
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
imp 16881 17968
imp 17969 89
imp 17963 17970
imp 8708 17971
= 282 779
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 776 17977
imp 17978 89
imp 17876 17979
imp 1292 17980
all 17981
spec 17982 5 2729
spec 17972 1 17983
mp 1011 17984 2729
* 386 810
s 17986
= 7 17987
imp 17988 89
all 17989
imp 17990 89
* 1 17987
+ 17992 5
= 1249 17993
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17991 17998
imp 17999 89
imp 18000 17963
imp 8708 18001
imp 16979 17876
imp 1292 18003
all 18004
spec 18005 5 2729
spec 18002 1 18006
mp 1011 18007 2729
mp 819 18008 2729
mp 17802 17985 18009
intro 18010
intro 18011
gen 18012
gen 18013
mp 17951 17956 18014
intro 18015
mp 17954 17955 18016
intro 18017
mp 17778 17947 18018
intro 18019
intro 18020
mp 17813 2729 2729
intro 18022
intro 18023
mp 17815 2729 18024
intro 18025
dne 18026
mp 17813 18021 18027
intro 18028
intro 17956
intro 18030
mp 17815 2729 18031
intro 18032
dne 18033
mp 17795 18029 18034
intro 18035
mp 17816 18036 2729
mp 17946 2729 18037
intro 18038
gen 18039
mp 17818 17933 18040
intro 18041
dne 18042
mp 17781 2729 18043
intro 18044
gen 18045
mp 17694 17768 18046
intro 18047
dne 18048
intro 18049
mp 17650 2729 2729
intro 18051
intro 18052
mp 17652 2729 18053
intro 18054
dne 18055
mp 17650 18050 18056
intro 18057
mp 17644 2729 2729
intro 18059
intro 18060
mp 17652 2729 18061
intro 18062
dne 18063
mp 17644 18058 18064
intro 18065
mp 17653 2729 2729
intro 18067
intro 18068
mp 17655 2729 18069
intro 18070
dne 18071
mp 17653 18066 18072
intro 18073
mp 332 2729 2729
intro 18075
intro 18076
mp 17655 2729 18077
intro 18078
dne 18079
mp 332 18074 18080
intro 18081
mp 17656 18082 2729
mp 17688 2729 18083
intro 18084
gen 18085
mp 17658 17675 18086
intro 18087
dne 18088
gen 18089
gen 18090
gen 18091
gen 18092
mp 803 17641 18093
intro 18094
imp 786 17809
imp 2082 18096
all 18097
all 18098
imp 18099 89
all 18100
imp 18101 89
imp 367 18102
all 18103
spec 18103 5 2729
mp 7878 18105 7904
intro 18106
= 184 648
imp 18108 89
all 18109
imp 18110 89
imp 18111 18096
all 18112
all 18113
imp 18114 89
all 18115
imp 18116 89
imp 510 18117
imp 18103 18118
all 18119
= 2 17
imp 18121 89
all 18122
imp 18123 89
imp 266 738
all 18125
all 18126
imp 18127 89
all 18128
imp 18129 89
imp 18124 18130
ind 18103
= 0 274
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 272 18137
imp 18138 89
imp 16615 18139
imp 266 18140
all 18141
all 18142
spec 18128 0 2729
= 184 17
imp 18145 89
all 18146
imp 18147 89
spec 196 5 2729
= 752 0
imp 18150 89
all 18151
imp 18152 89
imp 112 8014
imp 18153 18154
spec 16030 0 16031
spec 18155 5 18156
mp 266 18157 2729
spec 112 5 2729
mp 18124 18158 18159
mp 18148 18149 18160
intro 18161
dne 18162
intro 18163
intro 18164
gen 18165
gen 18166
mp 18143 18144 18167
intro 18168
intro 18169
mp 18131 18132 18170
mp 367 2729 2729
imp 819 622
imp 3013 18173
all 18174
all 18175
imp 18176 89
all 18177
imp 18178 89
imp 16890 89
all 18180
imp 786 89
all 18182
imp 18183 89
= 810 274
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
imp 272 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
all 18194
spec 423 282 2729
spec 18195 142 18196
spec 18184 5 18197
imp 16956 17883
imp 880 18199
all 18200
all 18201
imp 18202 89
all 18203
imp 18204 89
s 4499
= 184 18206
imp 18207 89
all 18208
imp 18209 89
* 1 18206
+ 18211 17
= 5 18212
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 18210 18217
imp 18218 89
imp 17979 17883
imp 770 18220
all 18221
all 18222
imp 18223 89
imp 18219 18224
imp 18225 89
imp 18226 89
all 18227
imp 13266 2133
imp 332 18229
all 18230
s 4507
= 184 18232
imp 18233 89
all 18234
imp 18235 89
* 1 18232
+ 18237 17
= 5 18238
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
imp 18236 18243
imp 18244 89
= 599 812
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
imp 809 18250
imp 18251 89
= 127 812
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 809 18257
imp 18258 89
imp 18252 18259
imp 1011 18260
all 18261
all 18262
imp 18263 89
imp 18245 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 13266 18269
imp 18231 18270
imp 8068 18271
imp 367 2562
imp 332 18273
all 18274
= 5 17468
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 17467 18280
imp 18281 89
= 606 16949
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 16947 18287
imp 18288 89
= 127 16949
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 16947 18294
imp 18295 89
imp 18289 18296
imp 598 18297
all 18298
all 18299
imp 18300 89
imp 18282 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 8927 18306
imp 18275 18307
imp 3276 18308
all 18309
= 777 608
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 605 18315
imp 18316 89
imp 18317 622
imp 598 18318
all 18319
all 18320
imp 18321 89
imp 594 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 367 18327
imp 587 18328
imp 580 18329
all 18330
all 18331
spec 638 5 2729
spec 18332 127 18333
spec 18310 17 18334
spec 18272 1 18335
mp 447 18336 2729
= 8 606
imp 18338 89
all 18339
imp 18340 89
imp 18341 2133
imp 332 18342
spec 18343 1 2729
mp 332 18344 2729
= 143 599
imp 18346 89
all 18347
imp 18348 89
imp 10691 123
imp 7985 18350
spec 140 1 2729
spec 139 127 18352
spec 18351 282 18353
mp 451 18354 2729
mp 18349 18355 2729
mp 8927 18345 18356
intro 18357
intro 18358
gen 18359
mp 458 18337 18360
= 2248 142
imp 18362 89
all 18363
imp 18364 89
imp 16021 123
imp 17096 18366
spec 139 599 18352
spec 18367 127 18368
* 648 606
s 18370
= 7 18371
imp 18372 89
all 18373
imp 18374 89
* 1 18371
+ 18376 5
= 777 18377
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
imp 18375 18382
imp 18383 89
= 8 777
imp 18385 89
all 18386
imp 18387 89
imp 18384 18388
= 8 810
imp 18390 89
all 18391
imp 18392 89
imp 819 18393
all 18394
= 8 1249
imp 18396 89
all 18397
imp 18398 89
imp 17456 18399
all 18400
all 18401
spec 643 599 2729
spec 18402 282 18403
spec 18395 17 18404
spec 18389 1 18405
mp 16890 18406 2729
mp 18341 18369 18407
mp 18365 18408 2729
mp 451 18361 18409
imp 16979 18259
imp 4210 18411
all 18412
all 18413
imp 18414 89
all 18415
imp 18416 89
spec 18415 1 2729
= 5 282
imp 18419 89
= 752 606
imp 18421 89
all 18422
imp 18423 89
= 599 17569
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 17568 18429
imp 18430 89
= 142 17569
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 17568 18436
imp 18437 89
imp 18431 18438
imp 18424 18439
= 282 16949
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
imp 16947 18445
imp 18446 89
imp 18289 18447
imp 1180 18448
all 18449
spec 18450 5 2729
spec 18440 1 18451
mp 770 18452 2729
* 386 1249
s 18454
= 7 18455
imp 18456 89
all 18457
imp 18458 89
* 1 18455
+ 18460 5
= 1511 18461
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 18459 18466
imp 18467 89
imp 18468 18431
imp 18424 18469
imp 17003 18289
imp 1180 18471
all 18472
spec 18473 5 2729
spec 18470 1 18474
mp 770 18475 2729
mp 16956 18476 2729
mp 17979 18453 18477
intro 18478
spec 17098 282 17099
spec 12246 282 12247
mp 880 18481 2729
mp 7990 18480 18482
mp 18420 18483 2729
mp 770 18479 18484
mp 17883 2729 18485
intro 18486
* 6 777
s 18488
= 184 18489
imp 18490 89
all 18491
imp 18492 89
* 1 18489
+ 18494 17
= 142 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18493 18500
imp 18501 89
subst 1777 5 282 2729 5324
* 876 810
s 18504
= 7 18505
imp 18506 89
all 18507
imp 18508 89
* 1 18505
+ 18510 5
= 1249 18511
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 18509 18516
imp 18517 89
* 1296 777
s 18519
= 7 18520
imp 18521 89
all 18522
imp 18523 89
* 1 18520
+ 18525 5
= 142 18526
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
imp 18524 18531
imp 18532 89
= 649 18505
imp 18534 89
all 18535
imp 18536 89
+ 18510 142
= 1249 18538
imp 18539 89
all 18540
imp 18541 89
imp 18542 89
imp 18537 18543
imp 18544 89
* 1296 1249
s 18546
= 2570 18547
imp 18548 89
all 18549
imp 18550 89
* 1 18547
+ 18552 282
= 1511 18553
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 18551 18558
imp 18559 89
= 7 18547
imp 18561 89
all 18562
imp 18563 89
+ 18552 5
= 1511 18565
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
imp 18564 18570
imp 18571 89
imp 18572 10712
imp 18560 18573
* 3082 1511
s 18575
= 184 18576
imp 18577 89
all 18578
imp 18579 89
* 1 18576
+ 18581 17
= 2255 18582
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
imp 18580 18587
imp 18588 89
= 7 18576
imp 18590 89
all 18591
imp 18592 89
+ 18581 5
= 2255 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18593 18599
imp 18600 89
imp 18601 119
imp 18589 18602
all 18603
* 386 2255
s 18605
= 184 18606
imp 18607 89
all 18608
imp 18609 89
* 1 18606
+ 18611 17
= 2603 18612
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 18610 18617
imp 18618 89
= 7 18606
imp 18620 89
all 18621
imp 18622 89
+ 18611 5
= 2603 18624
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 18623 18629
imp 18630 89
imp 18631 119
imp 18619 18632
all 18633
all 18634
= 2768 549
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 547 18640
imp 18641 89
= 2768 704
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
imp 703 18647
imp 18648 89
imp 18649 119
imp 18642 18650
all 18651
all 18652
all 18653
spec 717 810 2729
spec 18654 777 18655
spec 18635 282 18656
spec 18604 127 18657
spec 18574 1 18658
mp 18545 18659 2729
mp 18518 18660 2729
subst 18533 127 1 18661 2729
intro 18662
* 6 1249
s 18664
= 184 18665
imp 18666 89
all 18667
imp 18668 89
* 1 18665
+ 18670 17
= 1511 18671
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 18669 18676
imp 18677 89
refl 282
law 18679
subst 2563 282 5 18503 18680
subst 18678 5 282 18681 2729
mp 18518 18663 18682
subst 18502 282 5 18503 18683
mp 17883 2729 18684
intro 18685
mp 18420 18487 18686
intro 18687
dne 18688
intro 18689
intro 18690
gen 18691
gen 18692
mp 18202 18418 18693
intro 18694
intro 18695
mp 18223 2729 2729
intro 18697
intro 18698
mp 18225 2729 18699
intro 18700
dne 18701
mp 18223 18696 18702
intro 18703
mp 18219 2729 2729
intro 18705
intro 18706
mp 18225 2729 18707
intro 18708
dne 18709
mp 18219 18704 18710
intro 18711
mp 18226 18712 2729
mp 18417 2729 18713
intro 18714
gen 18715
mp 18228 18410 18716
intro 18717
dne 18718
mp 18205 2729 18719
intro 18720
gen 18721
mp 18181 18198 18722
intro 18723
dne 18724
mp 18179 2729 18725
intro 18726
gen 18727
mp 18101 18172 18728
intro 18729
dne 18730
intro 18731
= 25 183
imp 18733 89
all 18734
imp 18735 89
imp 201 123
imp 18736 18737
spec 139 208 18352
spec 18738 17 18739
spec 117 1 2729
mp 117 18740 18741
mp 510 18742 2729
mp 367 18732 18743
intro 18744
intro 18745
gen 18746
mp 18120 18171 18747
mp 18104 18107 18748
intro 18749
intro 18750
intro 18751
gen 18752
gen 18753
gen 18754
gen 18755
mp 751 18095 18756
intro 18757
+ 557 5
= 18759 282
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
imp 703 18764
imp 18765 89
+ 557 17
= 18767 282
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
imp 547 18772
imp 18773 89
= 752 18206
imp 18775 89
all 18776
imp 18777 89
* 18206 1
+ 18779 127
= 18780 599
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
imp 18778 18785
imp 18786 89
= 7 18206
imp 18788 89
all 18789
imp 18790 89
+ 18779 5
= 18792 599
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
imp 18791 18797
imp 18798 89
imp 18799 2040
imp 18787 18800
* 18232 1
+ 18802 17
= 18803 606
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
imp 18236 18808
imp 18809 89
= 7 18232
imp 18811 89
all 18812
imp 18813 89
+ 18802 5
= 18815 606
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
imp 18814 18820
imp 18821 89
imp 18822 119
imp 18810 18823
all 18824
= 674 777
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 673 18830
imp 18831 89
= 392 777
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 390 18837
imp 18838 89
imp 18839 119
imp 18832 18840
all 18841
all 18842
spec 693 142 2729
spec 18843 267 18844
spec 18825 5 18845
spec 18801 1 18846
+ 18211 5
= 599 18848
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 18791 18853
imp 18854 89
imp 18855 18799
* 601 1
+ 18857 5
= 18858 606
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 605 18863
imp 18864 89
imp 615 18865
all 18866
= 777 274
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
imp 272 18872
imp 18873 89
= 406 777
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 272 18879
imp 18880 89
imp 18874 18881
all 18882
all 18883
spec 698 142 2729
spec 18884 127 18885
spec 18867 17 18886
spec 18856 5 18887
mp 556 18888 2729
mp 18774 18847 18889
spec 18856 1 18887
mp 711 18891 2729
mp 18766 18890 18892
intro 18893
intro 18894
gen 18895
gen 18896
gen 18897
gen 18898
gen 18899
mp 718 18758 18900
intro 18901
mp 272 2729 2729
intro 18903
intro 18904
mp 280 2729 18905
intro 18906
dne 18907
mp 272 2729 18908
mp 278 2729 2729
intro 18910
intro 18911
mp 280 2729 18912
intro 18913
dne 18914
spec 18769 1 2729
* 515 5
+ 18917 17
= 18918 1
subst 8470 142 274 2729 9056
= 18918 42
= 557 548
spec 66 268 2729
spec 18922 1 18923
refl 406
law 18925
subst 18921 405 273 18924 18926
subst 18919 274 142 18920 18927
mp 407 18916 18928
intro 18929
mp 18771 2729 18930
intro 18931
gen 18932
mp 277 18915 18933
intro 18934
dne 18935
mp 410 18909 18936
intro 18937
intro 18938
gen 18939
gen 18940
gen 18941
gen 18942
mp 699 18902 18943
intro 18944
imp 660 89
all 18946
+ 655 17
= 656 18948
= 9043 2708
= 142 127
imp 18950 18951
spec 9048 17 9049
spec 18952 655 18953
+ 15835 142
= 18955 1
= 599 1
* 650 1
+ 18958 127
+ 15835 127
= 18959 18960
= 752 650
imp 18962 89
all 18963
imp 18964 89
= 649 876
imp 18966 89
all 18967
imp 18968 89
+ 1031 127
= 18970 599
+ 18958 142
= 18972 599
imp 18973 219
imp 18971 18974
imp 18969 18975
= 2570 1296
imp 18977 89
all 18978
imp 18979 89
+ 1184 142
= 18981 606
* 876 1
+ 18983 282
= 18984 606
imp 18985 219
imp 18982 18986
imp 18980 18987
all 18988
= 2916 3082
imp 18990 89
all 18991
imp 18992 89
+ 1297 282
= 18994 777
* 1296 1
+ 18996 17
= 18997 777
imp 18998 219
imp 18995 18999
imp 18993 19000
all 19001
all 19002
= 649 3584
imp 19004 89
all 19005
imp 19006 89
+ 3083 127
= 19008 810
* 3082 1
+ 19010 17
= 19011 810
imp 19012 219
imp 19009 19013
imp 19007 19014
all 19015
all 19016
all 19017
all 8978
spec 668 282 2729
spec 19019 142 19020
spec 19018 17 19021
spec 19003 127 19022
spec 18989 1 19023
spec 18976 5 19024
mp 18965 19025 2729
mp 660 19026 2729
mp 657 19027 2729
mp 123 12968 19028
= 2570 876
imp 19030 89
all 19031
imp 19032 89
= 18955 599
= 18959 599
imp 19035 367
imp 19034 19036
imp 19033 19037
= 2916 1296
imp 19039 89
all 19040
imp 19041 89
+ 1184 282
= 19043 606
+ 18983 142
= 19045 606
imp 19046 219
imp 19044 19047
imp 19042 19048
all 19049
= 3050 3082
imp 19051 89
all 19052
imp 19053 89
+ 1297 599
= 19055 777
imp 19056 18999
imp 19054 19057
all 19058
all 19059
spec 19018 127 19021
spec 19060 17 19061
spec 19050 5 19062
spec 19038 1 19063
mp 654 19064 2729
mp 657 19065 2729
mp 660 19066 2729
mp 219 19029 19067
subst 1777 5 1 19068 5324
subst 7960 1 5 19069 9216
refl 18948
law 19071
subst 18961 5 1 19070 19072
= 1 18970
refl 659
law 19075
subst 19074 659 282 2729 19076
subst 18957 659 18948 19073 19077
subst 18956 282 18948 19078 2729
mp 18949 18954 19079
mp 15730 2729 19080
intro 19081
gen 19082
mp 18947 2729 19083
intro 19084
dne 19085
mp 37 2729 19086
intro 19087
gen 19088
mp 677 2729 19089
intro 19090
dne 19091
intro 19092
mp 685 2729 2729
intro 19094
intro 19095
mp 687 2729 19096
intro 19097
dne 19098
mp 685 19093 19099
intro 19100
mp 390 2729 2729
intro 19102
intro 19103
mp 687 2729 19104
intro 19105
dne 19106
mp 390 19101 19107
intro 19108
mp 688 19109 2729
intro 19110
mp 678 2729 2729
intro 19112
intro 19113
mp 680 2729 19114
intro 19115
dne 19116
mp 678 19111 19117
intro 19118
intro 11128
intro 19120
mp 680 2729 19121
intro 19122
dne 19123
mp 673 19119 19124
intro 19125
mp 681 19126 2729
intro 19127
intro 19128
gen 19129
gen 19130
gen 19131
gen 19132
mp 694 18945 19133
intro 19134
s 18955
+ 19136 1
= 19137 18955
imp 19138 89
all 19139
imp 19140 89
spec 196 656 2729
+ 18970 1
= 19143 18955
imp 19144 89
all 19145
imp 19146 89
= 19137 18970
imp 19148 89
all 19149
imp 19150 89
+ 16188 282
s 19152
+ 19153 1
+ 12557 142
= 19154 19155
imp 19156 89
all 19157
imp 19158 89
+ 19155 1
= 19160 5
imp 19161 89
all 19162
imp 19163 89
= 19154 5
imp 19165 89
all 19166
imp 19167 89
imp 19164 19168
imp 19159 19169
* 1296 142
+ 19171 599
s 19172
+ 19173 1
= 19174 17
imp 19175 89
all 19176
imp 19177 89
= 19174 5
imp 19179 89
all 19180
imp 19181 89
imp 123 19182
imp 19178 19183
all 19184
s 656
spec 140 19186 2729
spec 19185 659 19187
spec 19170 656 19188
+ 15835 650
+ 19190 1
= 19191 18970
imp 19192 89
all 19193
imp 19194 89
= 19137 19190
imp 19196 89
all 19197
imp 19198 89
+ 16188 876
= 19154 19200
imp 19201 89
all 19202
imp 19203 89
+ 19200 1
= 19205 5
imp 19206 89
all 19207
imp 19208 89
imp 19209 19168
imp 19204 19210
+ 655 648
spec 19185 19212 19187
spec 19211 659 19213
+ 15835 648
+ 19215 1
= 19216 19190
imp 19217 89
all 19218
imp 19219 89
= 19137 19215
imp 19221 89
all 19222
imp 19223 89
+ 16188 650
= 19154 19225
imp 19226 89
all 19227
imp 19228 89
+ 19225 1
= 19230 5
imp 19231 89
all 19232
imp 19233 89
imp 19234 19168
imp 19229 19235
+ 655 386
spec 19185 19237 19187
spec 19236 19212 19238
= 19186 19237
= 19136 1
imp 19241 19168
spec 125 19186 2729
spec 19242 19237 19243
= 1 19215
addS 655 127
law 19246
refl 19237
law 19248
subst 19245 19237 19186 19247 19249
mp 19240 19244 19250
mp 19224 19239 19251
+ 15835 1
= 19253 15835
imp 19254 89
all 19255
imp 19256 89
+ 16188 1
= 19258 16188
imp 19259 89
all 19260
imp 19261 89
+ 16188 5
= 19230 19263
imp 19264 89
all 19265
imp 19266 89
imp 9112 19267
imp 19262 19268
+ 19171 1
= 19270 19171
imp 19271 89
all 19272
imp 19273 89
+ 19171 17
+ 19275 1
+ 19171 5
= 19276 19277
imp 19278 89
all 19279
imp 19280 89
imp 123 19281
imp 19274 19282
all 19283
+ 17269 1
= 19285 127
imp 19286 89
all 19287
imp 19288 89
+ 17269 17
+ 19290 1
= 19291 150
imp 19292 89
all 19293
imp 19294 89
imp 123 19295
imp 19289 19296
all 19297
all 19298
spec 159 655 2729
spec 19299 655 19300
spec 19284 386 19301
spec 19269 648 19302
spec 107 655 2729
mp 19257 19303 19304
mp 654 19305 2729
mp 19220 19252 19306
mp 19199 19214 19307
+ 1031 1
= 19309 18970
imp 19310 89
all 19311
imp 19312 89
= 19191 1031
imp 19314 89
all 19315
imp 19316 89
= 19205 12557
imp 19318 89
all 19319
imp 19320 89
= 12558 5
imp 19322 89
all 19323
imp 19324 89
imp 19325 19209
imp 19321 19326
+ 19171 1296
+ 19328 1
= 19329 17
imp 19330 89
all 19331
imp 19332 89
= 19329 5
imp 19334 89
all 19335
imp 19336 89
imp 123 19337
imp 19333 19338
all 19339
spec 140 19212 2729
spec 19340 658 19341
spec 19327 659 19342
* 650 183
+ 19344 1
= 19345 1031
imp 19346 89
all 19347
imp 19348 89
= 19191 19344
imp 19350 89
all 19351
imp 19352 89
* 876 386
= 19205 19354
imp 19355 89
all 19356
imp 19357 89
+ 19354 1
= 19359 5
imp 19360 89
all 19361
imp 19362 89
imp 19363 19209
imp 19358 19364
* 648 6
spec 19340 19366 19341
spec 19365 658 19367
= 19212 19366
= 19190 1
imp 19370 19209
spec 125 19212 2729
spec 19371 19366 19372
= 1 19344
mulS 648 5
law 19375
refl 19366
law 19377
subst 19374 19366 19212 19376 19378
mp 19369 19373 19379
mp 19353 19368 19380
= 19359 1184
imp 19382 89
all 19383
imp 19384 89
imp 8014 19385
imp 16187 19386
= 3050 1296
imp 19388 89
all 19389
imp 19390 89
= 12571 1297
imp 19392 89
all 19393
imp 19394 89
imp 123 19395
imp 19391 19396
all 19397
= 3583 127
imp 19399 89
all 19400
imp 19401 89
* 3082 17
+ 19403 1
= 19404 163
imp 19405 89
all 19406
imp 19407 89
imp 123 19408
imp 19402 19409
all 19410
all 19411
spec 172 648 2729
spec 19412 648 19413
spec 19398 6 19414
spec 19387 1 19415
mp 16183 19416 16221
mp 201 19417 2729
mp 19349 19381 19418
mp 19317 19343 19419
= 659 659
spec 19311 17 2729
mp 19421 19422 19076
intro 19423
mp 19313 19420 19424
mp 19195 19308 19425
mp 19151 19189 19426
= 659 656
= 18970 1
imp 19429 19164
spec 125 659 2729
spec 19430 656 19431
= 1 18955
refl 656
law 19434
subst 19433 656 282 2729 19435
subst 19429 282 656 19436 2729
mp 19428 19432 19437
mp 19147 19427 19438
mp 19141 19142 19439
intro 19440
imp 219 89
spec 646 1 2729
spec 645 5 19443
mp 19442 19444 2729
mp 201 19441 19445
intro 19446
dne 19447
intro 19448
intro 19449
intro 19450
gen 19451
gen 19452
gen 19453
gen 19454
gen 19455
gen 19456
mp 669 19135 19457
intro 19458
imp 7960 89
spec 225 1 2729
spec 224 5 19461
mp 219 19462 10842
imp 2040 136
spec 125 5 2729
spec 19464 1 19465
subst 7960 1 5 2729 9216
mp 119 19466 19467
mp 123 2729 19468
intro 19469
mp 19460 19463 19470
intro 19471
gen 19472
gen 19473
mp 647 19459 19474
intro 19475
+ 5 273
= 19477 142
spec 7983 273 2729
* 5 515
+ 17 19480
= 19481 1
spec 3482 273 3483
subst 19482 274 142 18920 19483
mp 19478 19479 19484
intro 19485
mp 7985 2729 19486
intro 19487
gen 19488
mp 277 18915 19489
intro 19490
dne 19491
intro 19492
gen 19493
gen 19494
gen 19495
gen 19496
mp 644 19476 19497
intro 19498
s 9002
* 19500 1
* 18206 17
s 19502
= 19501 19503
imp 19504 89
all 19505
imp 19506 89
imp 1993 19507
all 19508
imp 19509 89
all 19510
imp 219 455
imp 332 19512
all 19513
* 6 599
s 19515
* 19516 1
* 16877 17
s 19518
= 19517 19519
imp 19520 89
all 19521
imp 19522 89
imp 510 19523
all 19524
imp 19525 89
all 19526
imp 19527 89
imp 19514 19528
imp 447 19529
spec 529 17 2729
spec 19530 5 19531
mp 580 19532 2729
mp 587 19533 2729
+ 18211 127
= 5 19535
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 18778 19540
imp 19541 89
imp 786 17883
imp 770 19543
all 19544
all 19545
imp 19546 89
imp 19542 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
s 18917
* 514 282
+ 19554 17
* 19553 19555
+ 282 19556
= 19557 549
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 547 19562
imp 19563 89
* 18232 127
s 19565
* 4507 606
+ 19567 142
* 19566 19568
+ 606 19569
= 19570 608
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 605 19575
imp 19576 89
imp 615 19577
imp 598 19578
all 19579
all 19580
imp 19581 89
imp 19564 19582
imp 19583 89
s 405
* 267 142
+ 19586 5
* 19585 19587
+ 142 19588
spec 19550 19589 2729
= 25 514
imp 19591 89
all 19592
imp 19593 89
imp 136 12245
spec 190 5 2729
spec 19595 267 19596
= 143 514
imp 19598 89
all 19599
imp 19600 89
imp 10691 136
imp 8915 19602
imp 123 722
imp 1329 19604
all 19605
spec 140 5 2729
spec 19606 127 19607
spec 19603 267 19608
mp 7898 19609 2729
+ 16780 1
= 19611 514
imp 19612 89
all 19613
imp 19614 89
= 143 16780
imp 19616 89
all 19617
imp 19618 89
= 1344 4516
imp 19620 89
all 19621
imp 19622 89
+ 4516 1
= 19624 5
imp 19625 89
all 19626
imp 19627 89
imp 19628 10691
imp 19623 19629
imp 123 8923
imp 13310 19631
all 19632
spec 140 127 2729
spec 19633 11708 19634
spec 19630 267 19635
= 127 11708
spec 10713 11708 10714
= 1 16780
spec 56 127 2729
refl 11708
law 19641
subst 19639 11708 127 19640 19642
mp 19637 19638 19643
mp 19619 19636 19644
= 143 142
imp 19646 89
all 19647
imp 19648 89
= 19624 655
imp 19650 89
all 19651
imp 19652 89
imp 10691 19653
imp 8867 19654
= 319 650
imp 19656 89
all 19657
imp 19658 89
+ 11638 1
= 19660 1031
imp 19661 89
all 19662
imp 19663 89
imp 123 19664
imp 19659 19665
all 19666
= 19660 163
imp 19668 89
all 19669
imp 19670 89
imp 123 19671
imp 580 19672
all 19673
all 19674
spec 172 51 2729
spec 19675 183 19676
spec 19667 127 19677
spec 19655 127 19678
spec 323 17 2729
mp 8863 19679 19680
spec 107 127 2729
mp 19649 19681 19682
mp 19615 19645 19683
mp 19601 19610 19684
mp 19594 19597 19685
mp 547 2729 19686
* 1 19587
+ 19688 142
* 19689 268
+ 19690 5
= 19589 19691
spec 19559 19689 2729
s 557
* 19694 19555
+ 282 19695
* 1 19555
+ 19697 282
* 19698 515
+ 19699 17
= 19696 19700
s 18779
* 4499 599
+ 19703 5
* 19702 19704
+ 599 19705
* 1 19704
+ 19707 599
* 19708 18206
+ 19709 5
= 19706 19710
all 19711
s 18802
* 4507 17
+ 19714 5
* 19713 19715
+ 17 19716
* 1 19715
+ 19718 17
* 19719 18232
+ 19720 5
= 19717 19721
all 19722
all 19723
spec 542 267 2729
spec 19724 142 19725
spec 19712 5 19726
spec 19701 1 19727
mp 19692 19693 19728
intro 19729
mp 19561 19687 19730
intro 19731
mp 19564 2729 19732
= 18857 19569
imp 19734 89
all 19735
imp 19736 89
* 17431 1
= 19738 5
imp 19739 89
all 19740
imp 19741 89
+ 777 5
= 19743 17468
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
imp 17467 19748
imp 19749 89
imp 19742 19750
imp 17475 19751
+ 19703 127
* 19503 19753
= 184 17477
imp 19755 89
all 19756
imp 19757 89
+ 17482 17
= 810 19759
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19758 19764
imp 19765 89
* 17477 1
= 19767 5
imp 19768 89
all 19769
imp 19770 89
+ 810 5
= 19772 19759
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19758 19777
imp 19778 89
imp 19771 19779
imp 19766 19780
all 19781
= 184 17987
imp 19783 89
all 19784
imp 19785 89
+ 17992 17
= 1249 19787
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 19786 19792
imp 19793 89
* 17987 1
= 19795 5
imp 19796 89
all 19797
imp 19798 89
+ 1249 5
= 19800 19787
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 19786 19805
imp 19806 89
imp 19799 19807
imp 19794 19808
all 19809
all 19810
= 1511 549
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
imp 547 19816
imp 19817 89
+ 1511 5
= 19819 549
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 547 19824
imp 19825 89
imp 561 19826
imp 19818 19827
all 19828
all 19829
all 19830
spec 575 599 2729
spec 19831 282 19832
spec 19811 5 19833
spec 19782 1 19834
spec 19752 19754 19835
mp 615 19836 2729
= 18857 19566
imp 19838 89
all 19839
imp 19840 89
* 876 606
s 19842
* 19843 142
s 19844
= 19738 19845
imp 19846 89
all 19847
imp 19848 89
* 19845 5
= 19738 19850
imp 19851 89
all 19852
imp 19853 89
imp 19849 19854
= 19767 17
imp 19856 89
all 19857
imp 19858 89
= 19767 69
imp 19860 89
all 19861
imp 19862 89
imp 19859 19863
all 19864
spec 352 19500 2729
spec 19865 19503 19866
spec 19855 19753 19867
* 6 606
s 19869
* 19870 1
= 19871 19845
imp 19872 89
all 19873
imp 19874 89
imp 8457 19875
spec 19876 5 2729
mp 598 19877 2729
mp 19841 19868 19878
mp 19737 19837 19879
intro 19880
intro 19881
gen 19882
gen 19883
mp 19581 19733 19884
intro 19885
mp 19584 19590 19886
intro 19887
mp 19552 2729 19888
intro 19889
gen 19890
mp 19511 19534 19891
intro 19892
dne 19893
intro 19894
intro 19895
intro 19896
gen 19897
gen 19898
gen 19899
gen 19900
mp 639 19499 19901
intro 19902
mp 547 2729 2729
intro 19904
intro 19905
mp 555 2729 19906
intro 19907
dne 19908
mp 547 2729 19909
mp 553 2729 2729
intro 19911
intro 19912
mp 555 2729 19913
intro 19914
dne 19915
= 5981 19535
imp 19917 89
all 19918
imp 19919 89
= 18779 17
imp 19921 89
all 19922
+ 606 127
+ 18237 142
= 19924 19925
imp 19926 89
all 19927
imp 19928 89
* 8 18206
+ 19930 127
= 5981 19931
spec 19927 8 2729
* 18 18232
+ 19934 142
= 2708 19935
* 5 18206
+ 19937 127
refl 599
law 19939
subst 2239 599 19938 2729 19940
* 17 18232
+ 19942 142
+ 19943 1
= 19944 19935
* 18232 5
= 1 19946
refl 18779
law 19948
subst 19947 18779 17 2729 19949
subst 1814 17 18779 19950 3143
+ 19943 19946
= 19952 1
* 1 4505
* 5 4505
+ 283 127
+ 19955 19956
+ 5 19957
+ 4394 19958
+ 19954 19959
+ 1 19960
= 1 19935
= 19935 1
+ 19955 283
+ 5 19964
+ 4394 19965
+ 19954 19966
+ 1 19967
+ 19968 127
* 5 4519
* 17 4519
+ 19971 3374
+ 17 19972
+ 937 19973
+ 19970 19974
+ 5 19975
+ 19976 142
= 19977 1
+ 19967 127
+ 1 19979
+ 19975 142
+ 5 19981
= 19982 8
= 19981 1
+ 19966 127
+ 19954 19985
+ 19974 142
+ 19970 19987
+ 19970 1
= 19988 19989
= 19987 1
+ 19965 127
+ 4394 19992
+ 19973 142
+ 937 19994
+ 937 1
= 19995 19996
= 19994 1
+ 19964 127
+ 5 19999
+ 19972 142
+ 17 20001
= 20002 25
+ 19972 1
+ 19971 3381
= 20004 20005
* 127 4672
+ 20007 5
+ 20008 1
+ 20007 8
= 20009 20010
all 20011
spec 23 19955 2729
spec 20012 283 20013
spec 20006 127 20014
refl 20000
law 20016
subst 20003 19999 19957 20015 20017
+ 19973 1
+ 17 20004
= 20019 20020
+ 127 8
= 174 20022
all 20023
spec 23 5 2729
spec 20024 19964 20025
spec 20021 127 20026
subst 19998 20000 19958 20018 20027
refl 19993
law 20029
subst 19997 19992 19958 20028 20030
+ 19974 1
+ 937 20019
= 20032 20033
+ 4731 5
+ 20035 1
+ 4731 8
= 20036 20037
all 20038
spec 23 4394 2729
spec 20039 19965 20040
spec 20034 127 20041
subst 19991 19993 19959 20031 20042
refl 19986
law 20044
subst 19990 19985 19959 20043 20045
+ 19975 1
+ 19970 20032
= 20047 20048
* 17 4672
+ 20050 5
+ 20051 1
+ 20050 8
= 20052 20053
all 20054
spec 23 19954 2729
spec 20055 19966 20056
spec 20049 127 20057
subst 19984 19986 19960 20046 20058
refl 19980
law 20060
subst 19983 19979 19960 20059 20061
+ 19976 1
+ 5 20047
= 20063 20064
spec 23 1 2729
spec 22 19967 20066
spec 20065 127 20067
subst 19978 19980 19961 20062 20068
= 19935 9043
= 19934 1
+ 51 4506
* 13 20072
+ 4519 599
+ 51 20074
* 10538 20075
= 20076 1
+ 19954 4394
+ 1 20078
+ 20079 19965
+ 19970 937
+ 5 20081
+ 20082 19973
= 20083 1
+ 20078 19965
+ 1 20085
+ 20081 19973
+ 5 20087
= 20088 8
+ 20081 1
+ 19970 19996
= 20090 20091
spec 20055 4394 20056
spec 20092 19965 20093
refl 20086
law 20095
subst 20089 20085 19967 20094 20096
+ 20082 1
+ 5 20090
= 20098 20099
spec 22 20078 20066
spec 20100 19965 20101
subst 20084 20086 19968 20097 20102
* 1 20072
* 5 20072
+ 20104 20105
* 5 20075
* 17 20075
+ 20107 20108
= 20109 1
+ 20079 20105
+ 20082 20108
= 20112 20098
= 20108 1
* 5 51
* 5 4506
+ 20115 20116
* 17 20074
+ 7369 20118
= 20119 1
+ 5 20116
+ 17 20118
= 20122 25
+ 4519 1
* 17 20124
+ 19971 70
= 20125 20126
* 127 8
+ 163 341
= 20128 20129
all 20130
spec 74 5 2729
spec 20131 4505 20132
spec 20127 282 20133
refl 20121
law 20135
subst 20123 20116 19964 20134 20136
+ 1 20118
= 20119 20138
refl 20117
law 20140
subst 20139 20115 5 15076 20141
subst 20120 20121 19965 20137 20142
* 17 319
+ 7369 70
= 20144 20145
spec 20131 51 20132
spec 20146 4506 20147
subst 20114 20117 19965 20143 20148
refl 20111
law 20150
subst 20113 20105 19965 20149 20151
+ 1 20108
= 20109 20153
= 20107 1
* 1 4506
+ 52 20156
* 5 20074
+ 20115 20158
= 20159 1
+ 1 20156
+ 5 20158
= 20162 8
* 5 20124
+ 19970 59
= 20164 20165
spec 74 1 2729
spec 73 4505 20167
spec 20166 282 20168
refl 20161
law 20170
subst 20163 20156 20078 20169 20171
+ 1 20158
= 20159 20173
spec 53 1 2729
refl 20157
law 20176
subst 20174 52 1 20175 20177
subst 20160 20161 20079 20172 20178
* 5 319
+ 20115 59
= 20180 20181
spec 73 51 20167
spec 20182 4506 20183
subst 20155 20157 20079 20179 20184
refl 20106
law 20186
subst 20154 20104 20079 20185 20187
subst 20110 20111 20080 20152 20188
* 10538 1
+ 59 70
= 20190 20191
spec 80 1 2729
spec 79 5 20193
spec 20192 20072 20194
subst 20077 20106 20080 20189 20195
subst 20077 20080 19968 20103 20196
* 13 18206
* 10538 18232
= 20199 20190
= 18232 1
+ 4506 51
+ 20074 51
= 20203 1
+ 4505 3378
+ 4519 319
+ 51 20124
= 20206 20207
+ 4672 8
+ 4672 1
+ 5 20210
= 20209 20211
all 20212
spec 34 4505 2729
spec 20213 51 20214
spec 20208 282 20215
+ 4505 3393
+ 4519 3395
= 20218 20124
refl 20217
law 20220
subst 20219 3393 3378 3401 20221
+ 20074 1
+ 4519 1503
= 20223 20224
+ 4672 5
+ 20226 1
= 20227 20209
all 20228
spec 23 4505 2729
spec 20229 282 20230
spec 20225 51 20231
subst 20204 20217 20205 20222 20232
subst 20204 20205 20072 20216 20233
s 4506
= 1 20203
+ 4506 0
s 20237
+ 20074 0
s 20239
= 20240 208
add0 4506
law 20242
refl 20238
law 20244
subst 20241 20237 4506 20243 20245
addS 4506 0
law 20247
subst 20204 20238 20235 20246 20248
refl 20202
law 20250
subst 20236 20202 20235 20249 20251
= 18232 208
refl 18206
law 20254
subst 20253 4499 4506 4567 20255
subst 20201 20235 20202 20252 20256
subst 20201 20202 20072 20234 20257
refl 20198
law 20259
subst 20200 18206 20072 20258 20260
= 19934 18237
refl 19930
law 20263
subst 20262 8 13 10564 20264
subst 20071 20198 20073 20261 20265
subst 20071 20073 19968 20197 20266
refl 19931
law 20268
subst 20070 19930 19968 20267 20269
subst 19963 19969 19961 20069 20270
subst 19962 19931 19961 20271 20269
+ 19958 20079
+ 3374 142
+ 19971 20274
+ 17 20275
+ 20276 20082
= 20277 1
+ 4394 19957
+ 19954 20279
+ 1 20280
+ 5 20281
+ 937 20275
+ 19970 20283
+ 5 20284
+ 17 20285
= 20286 1
+ 5 20280
+ 1 20288
+ 17 20284
+ 5 20290
= 20291 8
= 20290 1
+ 5 20279
+ 19954 20294
+ 17 20283
+ 19970 20296
= 20297 19989
+ 17 19996
+ 937 25
= 20299 20300
+ 5 128
= 20022 20302
all 20303
spec 34 5 2729
spec 20304 4394 20305
spec 20301 19957 20306
refl 20295
law 20308
subst 20298 20294 19959 20307 20309
+ 17 19989
+ 19970 25
= 20311 20312
spec 20304 19954 20305
spec 20313 20279 20314
subst 20293 20295 19960 20310 20315
refl 20289
law 20317
subst 20292 20288 19960 20316 20318
spec 20304 1 20305
spec 32 20280 20320
subst 20287 20289 19961 20319 20321
+ 19957 20079
+ 5 20323
+ 20275 20082
+ 17 20325
= 20326 25
= 20325 1
+ 4394 19956
+ 19954 20329
+ 1 20330
+ 19955 20331
+ 937 20274
+ 19970 20333
+ 5 20334
+ 19971 20335
= 20336 1
+ 19955 20330
+ 1 20338
+ 19971 20334
+ 5 20340
= 20341 8
= 20340 1
+ 19955 20329
+ 19954 20344
+ 19971 20333
+ 19970 20346
= 20347 19989
+ 19971 19996
+ 19971 1
+ 937 20350
= 20349 20351
+ 20007 1
+ 5 20353
= 20010 20354
all 20355
spec 34 19955 2729
spec 20356 4394 20357
spec 20352 19956 20358
refl 20345
law 20360
subst 20348 20344 20279 20359 20361
+ 19971 19989
+ 19970 20350
= 20363 20364
spec 20356 19954 20357
spec 20365 20329 20366
subst 20343 20345 20280 20362 20367
refl 20339
law 20369
subst 20342 20338 20280 20368 20370
+ 19971 8
+ 5 20350
= 20372 20373
spec 20356 1 20357
spec 20374 20330 20375
subst 20337 20339 20281 20371 20376
+ 19956 20079
+ 19955 20378
+ 20274 20082
+ 19971 20380
= 20381 20350
= 20380 1
+ 4394 127
+ 19954 20384
+ 1 20385
+ 283 20386
+ 937 142
+ 19970 20388
+ 5 20389
+ 3374 20390
= 20391 1
+ 283 20385
+ 1 20393
+ 3374 20389
+ 5 20395
= 20396 8
= 20395 1
+ 283 20384
+ 19954 20399
+ 3374 20388
+ 19970 20401
= 20402 19989
+ 3374 19996
+ 937 3381
= 20404 20405
spec 3389 4394 3390
spec 20406 127 20407
refl 20400
law 20409
subst 20403 20399 20329 20408 20410
+ 3374 19989
+ 19970 3381
= 20412 20413
spec 3389 19954 3390
spec 20414 20384 20415
subst 20398 20400 20330 20411 20416
refl 20394
law 20418
subst 20397 20393 20330 20417 20419
+ 3374 8
+ 5 3381
= 20421 20422
spec 3389 1 3390
spec 20423 20385 20424
subst 20392 20394 20331 20420 20425
+ 127 20079
+ 283 20427
+ 142 20082
+ 3374 20429
= 20430 3381
= 20429 1
+ 127 20078
+ 1 20433
+ 142 20081
+ 5 20435
= 20436 8
= 20435 1
+ 127 4394
+ 19954 20439
+ 142 937
+ 19970 20441
= 20442 19989
spec 9722 4394 9723
refl 20440
law 20445
subst 20443 20439 20384 20444 20446
+ 142 19989
+ 19970 143
= 20448 20449
+ 282 8
+ 5 1344
= 20451 20452
all 20453
spec 34 127 2729
spec 20454 19954 20455
spec 20450 4394 20456
subst 20438 20440 20385 20447 20457
refl 20434
law 20459
subst 20437 20433 20385 20458 20460
spec 20454 1 20455
spec 15329 20078 20462
subst 20432 20434 20386 20461 20463
refl 20428
law 20465
subst 20431 20427 20386 20464 20466
+ 20274 1
+ 3374 143
= 20468 20469
spec 3411 127 3412
spec 20470 20079 20471
subst 20383 20428 20387 20467 20472
subst 20383 20387 20331 20426 20473
refl 20379
law 20475
subst 20382 20378 20331 20474 20476
+ 20275 1
+ 19971 20468
= 20478 20479
spec 20012 19956 20013
spec 20480 20079 20481
subst 20328 20379 20332 20477 20482
subst 20328 20332 20281 20377 20483
refl 20324
law 20485
subst 20327 20323 20281 20484 20486
+ 20276 1
+ 17 20478
= 20488 20489
spec 20024 19957 20025
spec 20490 20079 20491
subst 20278 20324 20282 20487 20492
subst 20278 20282 19961 20322 20493
+ 19958 18779
+ 20276 19946
= 20496 20488
= 19946 1
* 20072 1
* 20075 5
= 20500 1
* 4506 1
+ 55 20502
* 20074 5
+ 248 20504
= 20505 1
+ 1 20502
+ 5 20504
= 20508 8
= 20504 1
+ 14616 1283
* 4519 5
+ 20512 7677
= 20513 1
+ 19954 1283
+ 19970 7677
= 20516 19989
spec 3453 1 3454
refl 20515
law 20519
subst 20517 1283 4394 20518 20520
= 20513 10862
= 20512 1
* 142 4394
* 282 937
= 20525 1
* 6869 282
* 283 1
* 5 1283
= 20528 20529
spec 85 142 6837
spec 20530 282 20531
* 1428 282
* 1899 599
= 20534 3452
spec 14587 1 14588
refl 20533
law 20537
subst 20535 1428 6869 20536 20538
= 1 20534
spec 16433 1 16434
spec 6896 282 20541
subst 20540 20533 20524 20542 20538
subst 20526 20533 20527 20539 20543
subst 20526 20527 19954 20532 20544
* 282 7677
= 20546 1283
refl 14617
law 20548
subst 20547 1283 4394 20518 20549
* 4519 1
* 282 1554
= 20551 20552
spec 16433 282 16434
spec 20553 1 20554
subst 20523 14617 20524 20550 20555
subst 20523 20524 19954 20545 20556
refl 20511
law 20558
subst 20522 14616 19954 20557 20559
subst 20514 20515 20078 20521 20560
* 20074 1
+ 20551 1554
= 20562 20563
* 20226 1
* 4672 1
+ 20566 59
= 20565 20567
all 20568
spec 80 4505 2729
spec 20569 282 20570
spec 20564 1 20571
subst 20510 20511 20078 20561 20572
refl 20507
law 20574
subst 20509 20502 20078 20573 20575
+ 1 20504
= 20505 20577
refl 20503
law 20579
subst 20578 55 1 11584 20580
subst 20506 20507 20079 20576 20581
* 20075 1
+ 55 20562
= 20583 20584
spec 4533 4506 4534
spec 20585 1 20586
subst 20501 20503 20079 20582 20587
= 19946 64
subst 20589 18206 20072 20258 19949
subst 20498 20499 20079 20588 20590
refl 20495
law 20592
subst 20497 18779 20079 20591 20593
+ 1 19946
= 19952 20595
= 19943 1
= 19943 9043
= 19942 1
= 19942 70
refl 19937
law 20601
subst 20600 18206 20072 20258 20602
subst 20599 20105 19965 20149 20603
refl 19938
law 20605
subst 20598 19937 19965 20604 20606
subst 20597 19992 19958 20028 20607
+ 19938 18779
refl 20609
law 20610
subst 20596 19938 19958 20608 20611
subst 19953 20495 20273 20594 20612
subst 19953 20273 19961 20494 20613
subst 19953 19961 19931 20272 20614
subst 19945 18779 17 19951 20615
subst 19936 19938 599 19941 20616
mp 19932 19933 20617
intro 20618
mp 19929 2729 20619
intro 20620
gen 20621
mp 19923 2729 20622
intro 20623
dne 20624
mp 19920 2729 20625
intro 20626
gen 20627
mp 552 19916 20628
intro 20629
dne 20630
mp 566 19910 20631
intro 20632
intro 20633
intro 20634
gen 20635
gen 20636
gen 20637
gen 20638
gen 20639
mp 576 19903 20640
intro 20641
* 753 2026
+ 127 20643
= 20644 1
* 127 127
* 17 20646
* 1 20647
+ 17 2153
+ 5 20649
+ 20648 20650
+ 6826 20651
+ 6817 20652
+ 64 20653
* 5 2026
+ 20655 127
* 20656 648
+ 20657 17
= 1 20658
= 20658 1
+ 20648 20649
+ 6826 20661
+ 6817 20662
+ 64 20663
+ 20664 5
* 5 2148
* 142 142
* 127 20667
* 5 20668
+ 127 6828
+ 20669 20670
+ 6829 20671
+ 20666 20672
+ 6833 20673
+ 20674 17
= 20675 1
+ 20663 5
+ 64 20677
+ 20673 17
+ 6833 20679
+ 6833 1
= 20680 20681
= 20679 1
+ 20662 5
+ 6817 20684
+ 20672 17
+ 20666 20686
+ 20666 1
= 20687 20688
= 20686 1
+ 20661 5
+ 6826 20691
+ 20671 17
+ 6829 20693
+ 6829 1
= 20694 20695
= 20693 1
+ 20649 5
+ 20648 20698
+ 20670 17
+ 20669 20700
+ 20669 1
= 20701 20702
= 20700 1
+ 5 2153
+ 17 20705
+ 127 25
+ 17 128
= 20707 20708
spec 15330 5 15331
spec 20709 2153 20710
+ 2153 5
+ 17 20712
+ 6828 17
+ 127 20714
= 20715 128
+ 6828 1
+ 1 6828
= 20717 20718
spec 15 2153 2729
spec 20719 5 20720
refl 20713
law 20722
subst 20716 20712 20705 20721 20723
+ 20670 1
+ 127 20717
= 20725 20726
spec 15344 2153 15345
spec 20727 5 20728
subst 20704 20713 20706 20724 20729
subst 20704 20706 20650 20711 20730
refl 20699
law 20732
subst 20703 20698 20650 20731 20733
+ 20671 1
+ 20669 20725
= 20735 20736
* 282 282
* 142 20738
* 17 20739
+ 20740 5
+ 20741 1
+ 20740 8
= 20742 20743
all 20744
spec 23 20648 2729
spec 20745 20649 20746
spec 20737 5 20747
subst 20697 20699 20651 20734 20748
refl 20692
law 20750
subst 20696 20691 20651 20749 20751
+ 20672 1
+ 6829 20735
= 20753 20754
* 17 4505
+ 20756 5
+ 20757 1
+ 20756 8
= 20758 20759
all 20760
spec 23 6826 2729
spec 20761 20661 20762
spec 20755 5 20763
subst 20690 20692 20652 20752 20764
refl 20685
law 20766
subst 20689 20684 20652 20765 20767
+ 20673 1
+ 20666 20753
= 20769 20770
* 17 884
+ 20772 5
+ 20773 1
+ 20772 8
= 20774 20775
all 20776
spec 23 6817 2729
spec 20777 20662 20778
spec 20771 5 20779
subst 20683 20685 20653 20768 20780
refl 20678
law 20782
subst 20682 20677 20653 20781 20783
+ 20674 1
+ 6833 20769
= 20785 20786
+ 20712 1
+ 2153 8
= 20788 20789
all 20790
spec 23 64 2729
spec 20791 20663 20792
spec 20787 5 20793
subst 20676 20678 20654 20784 20794
= 20658 42
= 20657 1
+ 6826 17
+ 64 20798
* 20799 12482
+ 6829 127
+ 6833 20801
* 20802 4510
= 20803 1
+ 64 6817
+ 20805 20662
+ 6833 20666
+ 20807 1
+ 6833 20688
= 20808 20809
spec 20791 6817 20792
spec 20810 20662 20811
* 64 12482
* 20798 12482
+ 20813 20814
* 6833 4510
* 20801 4510
+ 20816 20817
= 20818 1
+ 20805 20814
+ 20807 20817
= 20821 20808
= 20817 1
+ 6826 20648
+ 20824 20649
+ 6829 20669
+ 20826 1
+ 6829 20702
= 20827 20828
spec 20761 20648 20762
spec 20829 20649 20830
* 6826 12482
* 17 12482
+ 20832 20833
* 6829 4510
* 127 4510
+ 20835 20836
= 20837 1
+ 20824 20833
+ 20826 20836
= 20840 20827
= 20836 1
+ 7369 2153
* 127 51
+ 20844 6828
= 20845 20718
refl 20843
law 20847
subst 20846 7369 17 7370 20848
* 127 319
+ 20844 341
= 20850 20851
* 142 8
+ 1931 1428
= 20853 20854
all 20855
spec 74 17 2729
spec 20856 51 20857
spec 20852 127 20858
subst 20842 20843 20649 20849 20859
refl 20839
law 20861
subst 20841 20833 20649 20860 20862
+ 1 20836
= 20837 20864
= 20835 1
* 6826 51
* 6826 127
+ 20867 20868
* 6829 51
* 6829 142
+ 20870 20871
= 20872 1
+ 6826 20868
+ 6829 20871
= 20875 20695
= 20871 1
* 2153 127
* 1 20878
* 6828 142
* 5 20880
= 20881 59
spec 7849 127 7850
refl 20879
law 20884
subst 20882 20878 20647 20883 20885
* 6829 1
* 5 7847
= 20887 20888
spec 85 2153 6837
spec 20889 127 20890
subst 20877 20879 20648 20886 20891
refl 20874
law 20893
subst 20876 20868 20648 20892 20894
+ 1 20871
= 20872 20896
spec 53 6826 2729
refl 20869
law 20899
subst 20897 20867 6826 20898 20900
subst 20873 20874 20824 20895 20901
* 6829 319
+ 20870 20887
= 20903 20904
* 20756 8
* 20756 5
* 20756 1
+ 20907 20908
= 20906 20909
all 20910
spec 74 6826 2729
spec 20911 51 20912
spec 20905 127 20913
subst 20866 20869 20824 20902 20914
refl 20834
law 20916
subst 20865 20832 20824 20915 20917
subst 20838 20839 20825 20863 20918
* 20801 1
+ 20887 341
= 20920 20921
* 20757 1
+ 20908 59
= 20923 20924
all 20925
spec 80 6826 2729
spec 20926 17 20927
spec 20922 12482 20928
subst 20823 20834 20825 20919 20929
subst 20823 20825 20662 20831 20930
refl 20820
law 20932
subst 20822 20814 20662 20931 20933
+ 1 20817
= 20818 20935
= 20816 1
* 64 51
* 64 127
+ 20938 20939
* 6833 51
* 6833 142
+ 20941 20942
= 20943 1
+ 64 20939
+ 6833 20942
= 20946 20681
spec 6836 127 6838
refl 20945
law 20949
subst 20947 20939 6817 20948 20950
+ 1 20942
= 20943 20952
spec 53 64 2729
refl 20940
law 20955
subst 20953 20938 64 20954 20956
subst 20944 20945 20805 20951 20957
* 6833 319
+ 20941 6834
= 20959 20960
* 2153 8
* 2153 5
+ 20963 7815
= 20962 20964
all 20965
spec 74 64 2729
spec 20966 51 20967
spec 20961 127 20968
subst 20937 20940 20805 20958 20969
refl 20815
law 20971
subst 20936 20813 20805 20970 20972
subst 20819 20820 20806 20934 20973
* 20802 1
+ 6834 20920
= 20975 20976
* 20712 1
+ 7815 59
= 20978 20979
all 20980
spec 80 64 2729
spec 20981 20798 20982
spec 20977 12482 20983
subst 20804 20815 20806 20974 20984
subst 20804 20806 20664 20812 20985
* 20799 386
* 20802 648
= 20988 20975
refl 20987
law 20990
subst 20989 386 12482 12525 20991
* 1 648
= 20657 20993
= 20656 1
+ 64 6826
+ 20996 17
+ 6833 6829
+ 20998 1
+ 6833 20695
= 20999 21000
spec 20791 6826 20792
spec 21001 17 21002
= 20656 2708
= 20655 1
* 1 20705
* 5 25
+ 6833 59
= 21007 21008
spec 73 5 20167
spec 21009 2153 21010
= 20655 59
= 2026 1
= 2026 42
refl 532
law 21015
subst 21014 436 2153 6872 21016
subst 21013 20712 20705 20721 21017
refl 535
law 21019
subst 21012 532 20705 21018 21020
subst 21005 21006 20996 21011 21021
refl 536
law 21023
subst 21004 535 20996 21022 21024
subst 20995 20997 20799 21003 21025
refl 537
law 21027
subst 20994 536 20799 21026 21028
subst 20797 20987 20800 20992 21029
subst 20797 20800 20664 20986 21030
refl 538
law 21032
subst 20796 537 20664 21031 21033
subst 20660 20665 20654 20795 21034
subst 20659 538 20654 21035 21033
+ 20648 20705
+ 6826 21037
+ 6817 21038
+ 64 21039
+ 17 21040
+ 17 6828
+ 20669 21042
+ 6829 21043
+ 20666 21044
+ 6833 21045
+ 127 21046
= 21047 1
+ 17 21039
+ 64 21049
+ 127 21045
+ 6833 21051
= 21052 20681
= 21051 1
+ 17 21038
+ 6817 21055
+ 127 21044
+ 20666 21057
= 21058 20688
= 21057 1
+ 17 21037
+ 6826 21061
+ 127 21043
+ 6829 21063
= 21064 20695
= 21063 1
+ 20648 20706
+ 127 21042
+ 20669 21068
= 21069 20702
refl 21067
law 21071
subst 21070 20706 20650 20711 21072
+ 127 20702
+ 20669 128
= 21074 21075
spec 15330 20648 15331
spec 21076 20705 21077
subst 21066 21067 20651 21073 21078
refl 21062
law 21080
subst 21065 21061 20651 21079 21081
+ 127 20695
+ 6829 128
= 21083 21084
spec 15330 6826 15331
spec 21085 21037 21086
subst 21060 21062 20652 21082 21087
refl 21056
law 21089
subst 21059 21055 20652 21088 21090
+ 127 20688
+ 20666 128
= 21092 21093
spec 15330 6817 15331
spec 21094 21038 21095
subst 21054 21056 20653 21091 21096
refl 21050
law 21098
subst 21053 21049 20653 21097 21099
+ 127 20681
+ 6833 128
= 21101 21102
spec 15330 64 15331
spec 21103 21039 21104
subst 21048 21050 20654 21100 21105
= 20644 128
= 20643 1
+ 1 1058
+ 51 21109
* 21110 20705
+ 5 6877
+ 51 21112
* 21113 21042
= 21114 1
+ 6817 20824
+ 64 21116
+ 20705 21117
+ 20666 20826
+ 6833 21119
+ 21042 21120
= 21121 1
+ 20648 2153
+ 6826 21123
+ 6817 21124
+ 64 21125
+ 5 21126
+ 20669 6828
+ 6829 21128
+ 20666 21129
+ 6833 21130
+ 17 21131
= 21132 1
+ 5 21125
+ 64 21134
+ 17 21130
+ 6833 21136
= 21137 20681
= 21136 1
+ 5 21124
+ 6817 21140
+ 17 21129
+ 20666 21142
= 21143 20688
= 21142 1
+ 5 21123
+ 6826 21146
+ 17 21128
+ 6829 21148
= 21149 20695
+ 17 20702
+ 20669 25
= 21151 21152
spec 20304 20648 20305
spec 21153 2153 21154
refl 21147
law 21156
subst 21150 21146 21037 21155 21157
+ 17 20695
+ 6829 25
= 21159 21160
spec 20304 6826 20305
spec 21161 21123 21162
subst 21145 21147 21038 21158 21163
refl 21141
law 21165
subst 21144 21140 21038 21164 21166
+ 17 20688
+ 20666 25
= 21168 21169
spec 20304 6817 20305
spec 21170 21124 21171
subst 21139 21141 21039 21167 21172
refl 21135
law 21174
subst 21138 21134 21039 21173 21175
+ 17 20681
+ 6833 25
= 21177 21178
spec 20304 64 20305
spec 21179 21125 21180
subst 21133 21135 21040 21176 21181
+ 2153 21117
+ 5 21183
+ 6828 21120
+ 17 21185
= 21186 25
= 21185 1
+ 2153 21116
+ 64 21189
+ 6828 21119
+ 6833 21191
= 21192 20681
= 21191 1
+ 2153 20824
+ 6817 21195
+ 6828 20826
+ 20666 21197
= 21198 20688
= 21197 1
+ 2153 20648
+ 6826 21201
+ 6828 20669
+ 6829 21203
= 21204 20695
spec 20719 20648 20720
refl 21202
law 21207
subst 21205 21201 21123 21206 21208
+ 6828 20695
+ 6829 20717
= 21210 21211
+ 4505 8
+ 4505 1
+ 5 21214
= 21213 21215
all 21216
spec 34 2153 2729
spec 21217 6826 21218
spec 21212 20648 21219
subst 21200 21202 21124 21209 21220
refl 21196
law 21222
subst 21199 21195 21124 21221 21223
+ 6828 20688
+ 20666 20717
= 21225 21226
spec 21217 6817 21218
spec 21227 20824 21228
subst 21194 21196 21125 21224 21229
refl 21190
law 21231
subst 21193 21189 21125 21230 21232
+ 6828 20681
+ 6833 20717
= 21234 21235
spec 21217 64 21218
spec 21236 21116 21237
subst 21188 21190 21126 21233 21238
refl 21184
law 21240
subst 21187 21183 21126 21239 21241
+ 21042 1
+ 17 20717
= 21243 21244
spec 20024 2153 20025
spec 21245 21117 21246
subst 21122 21184 21127 21242 21247
subst 21122 21127 21040 21182 21248
* 51 20705
* 21109 20705
+ 21250 21251
* 51 21042
* 21112 21042
+ 21253 21254
= 21255 1
+ 20705 21251
+ 21042 21254
= 21258 21243
= 21254 1
+ 6817 20648
+ 20996 21261
+ 20666 20669
+ 20998 21263
= 21264 1
+ 6826 21261
+ 64 21266
+ 6829 21263
+ 6833 21268
= 21269 20681
+ 6829 20688
+ 20666 20695
= 21271 21272
+ 20756 1
+ 5 21274
= 20759 21275
all 21276
spec 34 6826 2729
spec 21277 6817 21278
spec 21273 20648 21279
refl 21267
law 21281
subst 21270 21266 21116 21280 21282
spec 21001 21261 21002
subst 21265 21267 21117 21283 21284
* 1058 20705
+ 21006 21286
* 5 21042
* 6877 21042
+ 21288 21289
= 21290 1
+ 20996 21286
+ 20998 21289
= 21293 20999
= 21289 1
* 1058 5
* 1058 2153
+ 21296 21297
* 6877 17
* 6877 6828
+ 21299 21300
= 21301 1
+ 6817 21297
+ 20666 21300
= 21304 20688
= 21300 1
* 127 2153
* 1 21307
* 142 6828
* 5 21309
= 21310 59
= 21309 1
* 436 127
* 2025 142
= 21314 6869
refl 21313
law 21316
subst 21315 436 2153 6872 21317
= 1 21314
* 142 341
= 7796 21320
spec 6897 17 6898
spec 21321 127 21322
subst 21319 21313 21307 21323 21317
subst 21312 21313 20878 21318 21324
subst 21312 20878 20647 20883 21325
refl 21308
law 21327
subst 21311 21307 20647 21326 21328
spec 6880 2153 6881
subst 21306 21308 20648 21329 21330
refl 21303
law 21332
subst 21305 21297 20648 21331 21333
+ 1 21300
= 21301 21335
= 21299 1
* 5 161
= 21338 59
refl 5762
law 21340
subst 21339 163 6807 12346 21341
spec 6880 5 6881
subst 21337 5762 6817 21342 21343
refl 21298
law 21345
subst 21336 21296 6817 21344 21346
subst 21302 21303 21261 21334 21347
* 6877 25
+ 21299 6878
= 21349 21350
* 2143 8
* 2143 5
* 2143 1
+ 21353 21354
= 21352 21355
all 21356
spec 74 1058 2729
spec 21357 5 21358
spec 21351 2153 21359
subst 21295 21298 21261 21348 21360
refl 21292
law 21362
subst 21294 21286 21261 21361 21363
+ 1 21289
= 21290 21365
refl 21287
law 21367
subst 21366 21006 20996 21011 21368
subst 21291 21292 21262 21364 21369
* 21112 1
+ 59 6878
= 21371 21372
spec 79 1058 20193
spec 21373 20705 21374
subst 21260 21287 21262 21370 21375
subst 21260 21262 21117 21285 21376
refl 21257
law 21378
subst 21259 21251 21117 21377 21379
+ 1 21254
= 21255 21381
= 21253 1
* 51 2153
+ 248 21384
* 51 6828
+ 11638 21386
= 21387 1
+ 5 21384
+ 17 21386
= 21390 25
spec 56 2153 2729
refl 21389
law 21393
subst 21391 21384 2153 21392 21394
+ 1 21386
= 21387 21396
refl 21385
law 21398
subst 21397 248 5 12497 21399
subst 21388 21389 20705 21395 21400
* 51 25
+ 11638 55
= 21402 21403
* 51 8
+ 248 55
= 21405 21406
all 21407
spec 74 51 2729
spec 21408 5 21409
spec 21404 2153 21410
subst 21383 21385 20705 21401 21411
refl 21252
law 21413
subst 21382 21250 20705 21412 21414
subst 21256 21257 21118 21380 21415
* 21113 1
+ 55 21371
= 21417 21418
spec 4533 21109 4534
spec 21419 20705 21420
subst 21115 21252 21118 21416 21421
subst 21115 21118 21040 21249 21422
* 21110 532
* 21113 2026
= 21425 21417
refl 21424
law 21427
subst 21426 532 20705 21018 21428
* 1 2026
= 20643 21430
= 753 1
+ 21109 51
+ 21112 51
= 21434 1
+ 51 1058
+ 1 21436
+ 5 319
= 21438 3519
spec 34 1 2729
spec 33 51 21440
spec 21439 1058 21441
+ 1058 51
+ 1 21443
+ 6877 51
+ 5 21445
= 21446 8
+ 6877 1
+ 1 6877
= 21448 21449
spec 15 1058 2729
spec 21450 51 21451
refl 21444
law 21453
subst 21447 21443 21436 21452 21454
+ 21112 1
+ 5 21448
= 21456 21457
spec 22 1058 20066
spec 21458 51 21459
subst 21435 21444 21437 21455 21460
subst 21435 21437 21110 21442 21461
s 21109
= 1 21434
+ 21109 0
s 21465
+ 21112 0
s 21467
= 21468 208
add0 21109
law 21470
refl 21466
law 21472
subst 21469 21465 21109 21471 21473
addS 21109 0
law 21475
subst 21435 21466 21463 21474 21476
refl 21433
law 21478
subst 21464 21433 21463 21477 21479
= 753 208
= 655 1
* 12482 1
* 4510 5
= 21484 1
+ 55 341
+ 248 1931
= 21487 1
+ 1 341
+ 5 1931
= 21490 8
refl 21489
law 21492
subst 21491 341 1058 6886 21493
+ 1 1931
= 21487 21495
refl 21486
law 21497
subst 21496 55 1 11584 21498
subst 21488 21489 21109 21494 21499
spec 12504 1 12505
subst 21485 21486 21109 21500 21501
= 655 64
refl 391
law 21504
subst 21503 386 12482 12525 21505
subst 21482 21483 21109 21502 21506
refl 531
law 21508
subst 21481 391 21109 21507 21509
subst 21432 21463 21433 21480 21510
subst 21432 21433 21110 21462 21511
refl 533
law 21513
subst 21431 531 21110 21512 21514
subst 21108 21424 21111 21429 21515
subst 21108 21111 21040 21423 21516
refl 534
law 21518
subst 21107 533 21040 21517 21519
subst 20645 21041 20654 21106 21520
subst 20645 20654 538 21036 21521
gen 21522
gen 21523
gen 21524
gen 21525
mp 543 20642 21526
intro 21527
imp 510 19507
all 21529
imp 21530 89
all 21531
imp 21532 89
imp 219 21533
all 21534
spec 21534 1 2729
mp 107 21536 11771
intro 21537
imp 390 19507
all 21539
imp 21540 89
all 21541
imp 21542 89
imp 466 21543
imp 21534 21544
all 21545
imp 11492 521
all 21547
imp 21548 89
all 21549
imp 21550 89
imp 112 21551
ind 21534
s 8937
* 21554 1
* 268 0
s 21556
= 21555 21557
imp 21558 89
all 21559
imp 21560 89
imp 11492 21561
all 21562
spec 21549 0 2729
mp 21563 21564 11507
intro 21565
intro 21566
mp 21552 21553 21567
spec 18738 5 18739
mp 117 21569 18741
mp 466 21570 2729
mp 219 2729 21571
* 18232 17
s 21573
= 19517 21574
imp 21575 89
all 21576
imp 21577 89
imp 7998 21578
all 21579
imp 21580 89
all 21581
imp 21582 89
* 471 5
= 21584 19702
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
all 21589
* 601 5
= 21591 19713
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
imp 1993 21598
imp 19649 21599
imp 18231 21600
imp 8068 21601
imp 8927 2562
imp 332 21603
all 21604
* 772 5
s 19738
= 21606 21607
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 466 21614
imp 7985 21615
imp 21605 21616
imp 3276 21617
all 21618
imp 451 2238
imp 332 21620
all 21621
* 805 5
* 17551 1
s 21624
= 21623 21625
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 466 21632
imp 462 21633
imp 21622 21634
imp 5303 21635
all 21636
all 21637
spec 487 127 2729
spec 21638 17 21639
spec 21619 17 21640
spec 21602 5 21641
mp 447 21642 2729
mp 458 21643 2729
spec 107 17 2729
mp 7882 21644 21645
mp 827 21646 2729
* 19843 17
s 21648
= 19871 21649
imp 21650 89
all 21651
imp 21652 89
imp 11112 21653
all 21654
imp 21655 89
all 21656
imp 21657 89
= 7 876
imp 21659 89
all 21660
imp 21661 89
* 18489 1
* 18520 17
s 21664
= 21663 21665
imp 21666 89
all 21667
imp 21668 89
imp 21662 21669
all 21670
imp 21671 89
all 21672
imp 21673 89
* 142 21649
+ 21675 17
* 19843 21676
s 21677
= 19871 21678
imp 21679 89
all 21680
imp 21681 89
imp 11112 21682
all 21683
* 17 19702
+ 21685 1
spec 21672 21686 2729
* 805 1
= 21688 5
imp 21689 89
all 21690
imp 21691 89
s 19946
* 19566 21693
* 127 21693
+ 21695 5
* 18232 21696
s 21697
= 1 21678
* 19843 1
s 21700
* 142 21701
+ 21702 1
* 19843 21703
s 21704
* 19845 21701
= 21705 21706
* 18520 1
s 21708
* 5 21709
+ 21710 1
* 18520 21711
s 21712
* 18520 5
s 21714
* 21715 21709
= 21713 21716
all 21717
spec 498 18232 2729
spec 21718 127 21719
spec 21707 5 21720
refl 21698
law 21722
subst 21699 21698 21694 21721 21723
imp 3339 89
* 19845 21649
= 19871 21726
imp 21727 89
all 21728
imp 21729 89
* 18520 282
s 21731
= 21688 21732
imp 21733 89
all 21734
imp 21735 89
* 21732 5
= 21688 21737
imp 21738 89
all 21739
imp 21740 89
imp 21736 21741
= 19795 17
imp 21743 89
all 21744
imp 21745 89
= 19795 69
imp 21747 89
all 21748
imp 21749 89
imp 21746 21750
all 21751
* 208 599
s 21753
spec 352 21754 2729
spec 21752 19566 21755
spec 21742 21693 21756
= 21663 21732
imp 21758 89
all 21759
imp 21760 89
imp 8457 21761
spec 21762 1 2729
spec 224 142 19461
spec 354 142 7999
mp 11112 21765 2729
mp 13266 21764 21766
mp 21725 21767 2729
mp 2034 21763 21768
mp 19875 21757 21769
mp 21730 2729 21770
intro 21771
* 18520 127
s 21773
* 21732 21774
= 21663 21775
imp 21776 89
all 21777
imp 21778 89
subst 7960 1 142 2729 9216
* 876 777
s 21781
* 21782 1
= 21783 5
imp 21784 89
all 21785
imp 21786 89
* 21693 19566
= 1 21726
* 19845 1
* 1 19845
= 21790 21791
spec 66 19566 2729
spec 21792 21693 21793
refl 21694
law 21795
subst 21789 21694 21788 21794 21796
* 17521 1
= 21798 21649
imp 21799 89
all 21800
imp 21801 89
= 21783 21774
imp 21803 89
all 21804
imp 21805 89
* 21774 5
= 21783 21807
imp 21808 89
all 21809
imp 21810 89
imp 21806 21811
* 1296 810
s 21813
* 21814 1
= 21815 17
imp 21816 89
all 21817
imp 21818 89
= 21815 69
imp 21820 89
all 21821
imp 21822 89
imp 21819 21823
all 21824
spec 352 17492 2729
spec 21825 21693 21826
spec 21812 19566 21827
* 17492 17
= 21829 21693
spec 21800 17 2729
mp 21830 21831 2729
intro 21832
mp 21802 21828 21833
subst 21787 21788 21694 21797 21834
subst 21779 142 1 21780 21835
mp 21730 2729 21836
intro 21837
mp 21725 21772 21838
intro 21839
dne 21840
subst 21692 21694 21698 21724 21841
intro 21842
gen 21843
mp 21684 21687 21844
intro 21845
mp 21674 2729 21846
intro 21847
gen 21848
mp 21587 2729 21849
intro 21850
dne 21851
mp 21658 2729 21852
intro 21853
gen 21854
mp 21590 21647 21855
intro 21856
dne 21857
mp 21583 2729 21858
intro 21859
gen 21860
mp 21532 21572 21861
intro 21862
dne 21863
intro 21864
intro 21865
gen 21866
mp 21546 21568 21867
mp 21535 21538 21868
intro 21869
intro 21870
gen 21871
gen 21872
mp 530 21528 21873
intro 21874
* 17 2709
+ 21876 5
* 127 21877
s 21878
= 21879 1
* 17 17
* 5 21881
* 1 21882
+ 1379 6833
+ 21883 21884
+ 51 21885
s 436
* 21887 2709
= 1 21888
= 21888 1
+ 51 6833
+ 51 1379
* 21891 21892
+ 51 2153
* 21894 12336
= 21895 1
+ 21883 6833
+ 21892 21897
* 5 20647
+ 21899 2153
+ 12336 21900
= 21901 1
+ 1379 21897
+ 51 21903
+ 6807 21900
+ 51 21905
= 21906 319
+ 21899 1
+ 6807 21908
+ 6807 1
+ 21899 21910
= 21909 21911
+ 2148 8
+ 5 12340
= 21913 21914
all 21915
spec 34 1379 2729
spec 21916 21883 21917
spec 21912 6833 21918
refl 21904
law 21920
subst 21907 21903 21885 21919 21921
+ 12336 1
+ 51 21910
= 21923 21924
spec 3521 1379 3522
spec 21925 21897 21926
subst 21902 21904 21886 21922 21927
* 51 21892
* 6833 21892
+ 21929 21930
* 51 12336
* 2153 12336
+ 21932 21933
= 21934 1
+ 21892 21930
+ 12336 21933
= 21937 21923
= 21933 1
+ 6833 21883
+ 2153 1
+ 1 2153
= 21941 21942
spec 15 6833 2729
spec 21943 21883 21944
* 6833 1379
+ 20941 21946
* 2153 51
* 2153 6807
+ 21948 21949
= 21950 1
+ 6833 21946
+ 2153 21949
= 21953 21941
= 21949 1
* 1 21881
* 5 21956
* 5 20646
* 17 21958
= 21959 1
* 64 21881
spec 6836 21881 6838
* 59 21881
* 69 20646
* 1 20646
= 21964 21965
refl 21963
law 21967
subst 21966 59 64 6846 21968
= 1 21964
spec 84 21881 6856
subst 21970 21963 21957 21971 21968
subst 21960 21963 21961 21969 21972
subst 21960 21961 21883 21962 21973
* 17 1379
* 5 21975
* 127 6807
* 17 21977
= 21978 70
= 21977 1
* 1379 17
spec 7824 17 7825
* 70 17
* 163 127
= 21984 1058
refl 21983
law 21986
subst 21985 70 1379 7456 21987
= 1 21984
spec 6853 17 7836
subst 21989 21983 21975 21990 21987
subst 21980 21983 21981 21988 21991
subst 21980 21981 21956 21982 21992
refl 21976
law 21994
subst 21979 21975 21956 21993 21995
spec 9851 1379 9852
subst 21955 21976 21957 21996 21997
subst 21955 21957 21883 21974 21998
refl 21952
law 22000
subst 21954 21946 21883 21999 22001
+ 1 21949
= 21950 22003
spec 53 6833 2729
refl 21947
law 22006
subst 22004 20941 6833 22005 22007
subst 21951 21952 21940 22002 22008
* 2153 319
+ 21948 7815
= 22010 22011
* 6828 8
+ 7816 7847
= 22013 22014
all 22015
spec 74 6833 2729
spec 22016 51 22017
spec 22012 1379 22018
subst 21939 21947 21940 22009 22019
subst 21939 21940 21897 21945 22020
refl 21936
law 22022
subst 21938 21930 21897 22021 22023
+ 1 21933
= 21934 22025
= 21932 1
* 51 51
* 51 1379
+ 22028 22029
* 51 6807
+ 22028 22031
= 22032 1
+ 51 22029
+ 51 22031
= 22035 319
spec 56 1379 2729
refl 22034
law 22038
subst 22036 22029 1379 22037 22039
+ 1 22031
= 22032 22041
spec 56 51 2729
refl 22030
law 22044
subst 22042 22028 51 22043 22045
subst 22033 22034 21892 22040 22046
* 51 319
+ 22028 55
= 22048 22049
spec 21408 51 21409
spec 22050 1379 22051
subst 22027 22030 21892 22047 22052
refl 21931
law 22054
subst 22026 21929 21892 22053 22055
subst 21935 21936 21898 22024 22056
* 21894 1
+ 55 7815
= 22058 22059
spec 4533 6833 4534
spec 22060 21892 22061
subst 21896 21931 21898 22057 22062
subst 21896 21898 21886 21928 22063
* 21891 489
* 21894 2709
= 22066 22058
= 2709 1
+ 1379 51
+ 1 6807
= 21910 22070
spec 15 1379 2729
spec 22071 51 22072
s 1379
= 1 12339
= 12339 1
+ 1379 0
s 22077
= 12357 208
add0 1379
law 22080
refl 22078
law 22082
subst 22079 22077 1379 22081 22083
addS 1379 0
law 22085
subst 22076 22078 22074 22084 22086
refl 22069
law 22088
subst 22075 22069 22074 22087 22089
= 2709 208
refl 489
law 22092
subst 22091 70 1379 7456 22093
subst 22068 22074 22069 22090 22094
subst 22068 22069 21892 22073 22095
refl 22065
law 22097
subst 22067 489 21892 22096 22098
* 1 2709
= 21888 22100
= 21887 1
+ 6833 51
spec 21943 51 21944
s 6833
+ 2153 51
= 1 22106
= 22106 1
+ 6833 0
s 22109
+ 2153 0
s 22111
= 22112 208
add0 6833
law 22114
refl 22110
law 22116
subst 22113 22109 6833 22115 22117
addS 6833 0
law 22119
subst 22108 22110 22105 22118 22120
refl 22103
law 22122
subst 22107 22103 22105 22121 22123
= 21887 208
refl 494
law 22126
subst 22125 69 6833 7337 22127
subst 22102 22105 22103 22124 22128
subst 22102 22103 21891 22104 22129
refl 495
law 22131
subst 22101 494 21891 22130 22132
subst 21890 22065 21893 22099 22133
subst 21890 21893 21886 22064 22134
subst 21889 495 21886 22135 22132
+ 21885 51
+ 6807 2153
+ 21899 22138
+ 22139 51
= 22140 1
+ 51 21884
+ 21883 22142
+ 21899 319
+ 51 21908
= 22144 22145
* 17 20668
+ 22147 8
+ 22147 1
+ 5 22149
= 22148 22150
all 22151
spec 34 21883 2729
spec 22152 51 22153
spec 22146 21884 22154
+ 21884 51
+ 21883 22156
+ 22138 51
+ 21899 22158
= 22159 21908
= 22158 1
+ 1379 21891
+ 6807 319
= 22163 21924
spec 21916 51 21917
spec 22164 6833 22165
+ 1379 22103
+ 6807 22106
= 22168 21910
refl 22167
law 22170
subst 22169 22103 21891 22104 22171
+ 22138 1
+ 6807 21941
= 22173 22174
+ 2148 5
+ 22176 1
= 22177 21913
all 22178
spec 23 1379 2729
spec 22179 6833 22180
spec 22175 51 22181
subst 22161 22167 22162 22172 22182
subst 22161 22162 22142 22166 22183
refl 22157
law 22185
subst 22160 22156 22142 22184 22186
+ 22139 1
+ 21899 22173
= 22188 22189
+ 22147 5
+ 22191 1
= 22192 22148
all 22193
spec 23 21883 2729
spec 22194 21884 22195
spec 22190 51 22196
subst 22141 22157 22143 22187 22197
subst 22141 22143 21886 22155 22198
s 21885
= 1 22140
+ 21885 0
s 22202
+ 22139 0
s 22204
= 22205 208
add0 21885
law 22207
refl 22203
law 22209
subst 22206 22202 21885 22208 22210
addS 21885 0
law 22212
subst 22141 22203 22200 22211 22213
refl 22137
law 22215
subst 22201 22137 22200 22214 22216
= 21879 208
= 21878 1
* 1 6833
+ 22220 5
+ 1 22221
* 17 22222
+ 6823 17
+ 5 22224
* 127 22225
= 22226 1
* 17 22221
+ 70 22228
* 127 22224
+ 163 22230
= 22231 1
+ 1379 22228
+ 6807 22230
= 22234 21910
= 22230 1
* 17 22220
+ 22237 69
* 127 6823
+ 22239 436
= 22240 1
+ 21883 69
+ 21899 436
= 22243 21908
refl 22242
law 22245
subst 22244 69 6833 7337 22246
+ 1 436
= 22240 22248
= 22239 1
* 17 6833
* 1 22251
* 5 21307
= 22253 59
= 21307 1
* 6833 17
spec 9851 17 9852
* 69 17
= 21313 1058
refl 22258
law 22260
subst 22259 69 6833 7337 22261
= 1 21313
spec 9861 17 9862
subst 22263 22258 22251 22264 22261
subst 22255 22258 22256 22262 22265
subst 22255 22256 21882 22257 22266
refl 22252
law 22268
subst 22254 22251 21882 22267 22269
* 1379 6833
spec 7824 6833 7825
* 70 6833
* 163 2153
= 22274 6826
refl 22273
law 22276
subst 22275 70 1379 7456 22277
= 1 22274
spec 6853 6833 7836
subst 22279 22273 22237 22280 22277
subst 22250 22273 22271 22278 22281
subst 22250 22271 22252 22272 22282
subst 22250 22252 21883 22270 22283
refl 22238
law 22285
subst 22249 22237 21883 22284 22286
subst 22241 22242 21897 22247 22287
+ 6823 1
* 127 22289
+ 22239 341
= 22290 22291
spec 20856 22220 20857
spec 22292 5 22293
subst 22236 22238 21897 22288 22294
refl 22233
law 22296
subst 22235 22228 21897 22295 22297
+ 1 22230
= 22231 22299
refl 22229
law 22301
subst 22300 70 1379 7456 22302
subst 22232 22233 21903 22298 22303
spec 20856 1 20857
spec 20130 22221 22305
subst 22227 22229 21903 22304 22306
subst 22227 21903 21885 21919 22307
= 21878 341
= 21877 1
+ 22221 1
+ 22224 5
= 22312 1
+ 22220 13
+ 6823 8
+ 5 22289
= 22315 22316
* 17 6828
+ 22318 8
+ 22318 1
+ 5 22320
= 22319 22321
all 22322
spec 34 22220 2729
spec 22323 1 22324
spec 22317 5 22325
+ 22220 8
+ 6823 18
= 22328 22289
refl 22327
law 22330
subst 22329 8 13 10564 22331
+ 22224 1
+ 6823 25
= 22333 22334
+ 22318 5
+ 22336 1
= 22337 22319
all 22338
spec 23 22220 2729
spec 22339 5 22340
spec 22335 1 22341
subst 22313 22327 22314 22332 22342
subst 22313 22314 22222 22326 22343
= 21877 13
= 21876 1
* 5 21892
* 17 12336
= 22348 1
+ 5 22220
spec 3482 22220 3483
* 5 1379
+ 20115 22352
* 17 6807
+ 7369 22354
= 22355 1
+ 5 22352
+ 17 22354
= 22358 25
= 22354 1
* 64 17
spec 6836 17 6838
* 59 17
* 69 127
= 22364 1058
refl 22363
law 22366
subst 22365 59 64 6846 22367
= 1 22364
spec 84 17 6856
subst 22369 22363 22352 22370 22367
subst 22360 22363 22361 22368 22371
subst 22360 22361 22220 22362 22372
refl 22357
law 22374
subst 22359 22352 22220 22373 22375
+ 1 22354
= 22355 22377
refl 22353
law 22379
subst 22378 20115 5 15076 22380
subst 22356 22357 22350 22376 22381
spec 20146 1379 20147
subst 22349 22353 22350 22382 22383
subst 22349 22350 22221 22351 22384
= 21876 70
refl 490
law 22387
subst 22386 489 21892 22096 22388
subst 22346 22347 22221 22385 22389
refl 491
law 22391
subst 22345 490 22221 22390 22392
subst 22310 22311 22222 22344 22393
refl 492
law 22395
subst 22309 491 22222 22394 22396
subst 22219 22223 21885 22308 22397
refl 493
law 22399
subst 22218 492 21885 22398 22400
subst 21880 22200 22137 22217 22401
subst 21880 22137 21886 22199 22402
subst 21880 21886 495 22136 22403
gen 22404
gen 22405
gen 22406
mp 499 21875 22407
intro 22408
* 16877 5
* 17492 1
s 22411
= 22410 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
= 58 282
imp 22420 89
all 22421
spec 18230 208 2729
mp 323 22423 3133
= 128 142
imp 22425 89
all 22426
imp 22427 89
spec 8006 127 8019
+ 208 5
= 22430 17
spec 508 5 2729
+ 6 17
= 22433 1
+ 51 13
+ 183 5
= 1 22436
= 22436 1
+ 3439 5
= 22439 1
+ 51 18
= 22441 319
refl 3519
law 22443
subst 22442 8 13 10564 22444
+ 3439 1
+ 51 25
= 22446 22447
spec 3521 5 3522
spec 22448 1 22449
subst 22440 3519 22435 22445 22450
= 22436 13
refl 7
law 22453
subst 22452 6 3437 3504 22454
subst 22438 3518 22435 22451 22455
subst 22437 7 22435 22456 22454
+ 319 5
spec 3521 1 3522
spec 3520 5 22459
= 22433 42
refl 22430
law 22462
subst 22461 208 319 11686 22463
subst 22434 22458 22435 22460 22464
subst 22434 22435 7 22457 22465
subst 22434 7 17 2729 22466
mp 22431 22432 22467
intro 22468
mp 510 22429 22469
mp 22428 22470 2729
mp 1993 22424 22471
* 18371 5
s 21798
= 22473 22474
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
* 16877 1
* 16876 16876
* 16876 22483
s 22484
= 22482 22485
imp 22486 89
all 22487
= 319 16876
imp 22489 89
all 22490
imp 22491 89
spec 434 467 2729
= 319 655
imp 22494 89
all 22495
imp 22496 89
imp 332 22497
imp 8867 22498
spec 339 183 2729
spec 22499 282 22500
mp 8863 22501 19680
mp 3276 22502 2729
mp 22492 22493 22503
* 650 777
s 22505
* 22506 5
s 21783
= 22507 22508
imp 22509 89
all 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
* 648 18370
* 12264 22516
+ 22517 5
* 18371 22518
= 22519 22474
imp 22520 89
all 22521
imp 22522 89
* 386 16876
* 2917 22524
+ 22525 1
spec 22513 22526 2729
* 16877 22526
* 17492 22525
s 22529
= 22528 22530
spec 22521 22525 2729
= 22519 1
* 16877 22525
+ 22534 22482
* 18371 22517
+ 22536 22473
= 22537 1
+ 22534 22485
* 18370 18370
* 18370 22540
s 22541
+ 22536 22542
= 22543 1
* 600 22525
s 22545
+ 22534 22546
* 17430 22517
s 22548
+ 22536 22549
= 22550 1
+ 16877 600
* 22552 22525
s 22553
+ 18371 17430
* 22555 22517
s 22556
* 1 22517
s 22558
= 22557 22559
= 1 17521
= 17521 1
+ 386 183
* 22563 599
s 22564
+ 648 386
* 22566 606
s 22567
= 22568 1
+ 16876 600
s 22570
= 1 22555
+ 18371 1
+ 18370 1
s 22574
= 22573 22575
spec 11 16876 2729
spec 22576 600 22577
refl 22552
law 22579
subst 22572 22552 22571 22578 22580
= 22568 208
* 22566 1
+ 658 391
= 22583 22584
+ 650 5
* 22586 1
+ 18958 59
= 22587 22588
all 22589
spec 80 386 2729
spec 22590 183 22591
spec 22585 599 22592
refl 22565
law 22594
subst 22582 22564 22570 22593 22595
subst 22569 22571 22552 22581 22596
s 4458
= 17521 22598
+ 386 17
s 22600
= 1 22566
addS 386 17
law 22603
refl 22563
law 22605
subst 22602 22563 22601 22604 22606
= 650 208
+ 648 127
= 1 22609
refl 22600
law 22611
subst 22610 22600 142 2729 22612
refl 648
law 22614
subst 22608 142 22600 22613 22615
subst 4540 22601 22563 22607 22616
refl 17492
law 22618
subst 22599 648 22563 22617 22619
subst 22562 22565 22552 22597 22620
subst 22561 17492 22552 22621 22619
refl 22554
law 22623
subst 22560 22552 17492 22622 22624
+ 22534 22545
s 22626
+ 22536 22548
s 22628
= 22629 208
= 1 22556
* 22555 1
* 18371 1
* 17430 1
+ 22633 22634
= 22632 22635
+ 22506 5
* 22637 1
* 22506 1
+ 22639 59
= 22638 22640
all 22641
spec 80 16877 2729
spec 22642 600 22643
spec 22636 22525 22644
refl 22553
law 22646
subst 22631 22553 22626 22645 22647
refl 22627
law 22649
subst 22630 22626 22553 22648 22650
addS 22534 22545
law 22652
subst 22551 22627 22554 22651 22653
subst 22551 22554 22530 22625 22654
+ 22536 208
= 22543 22656
= 1 22548
= 22548 1
* 183 2917
* 599 22524
* 22660 22661
* 606 22516
* 1 22663
= 22664 22541
* 386 12264
= 1 22666
= 22666 1
* 386 8949
* 386 17
* 648 22670
= 22671 658
refl 22669
law 22673
subst 22672 8949 599 2729 22674
+ 6823 6807
+ 6833 22676
+ 5 22677
= 1 22671
= 22671 1
+ 5 6833
* 12482 22681
* 4510 20649
= 22683 1
+ 22681 22676
+ 20649 1
+ 17 21941
= 22686 22687
spec 20024 6833 20025
spec 22688 22676 22689
* 51 22681
* 127 22681
+ 22691 22692
* 51 20649
* 142 20649
+ 22694 22695
= 22696 1
+ 22681 22692
+ 20649 22695
= 22699 22686
= 22695 1
+ 6807 6823
spec 12342 6823 12343
* 127 6833
+ 163 22704
* 142 2153
+ 161 22706
= 22707 1
+ 6807 22704
+ 2148 22706
= 22710 12340
= 22706 1
* 5 436
* 17 2025
= 22714 70
refl 22713
law 22716
subst 22715 436 2153 6872 22717
* 6807 17
spec 6910 17 6911
* 163 17
* 161 127
= 22722 1058
refl 22721
law 22724
subst 22723 163 6807 12346 22725
= 1 22722
spec 14604 17 14605
subst 22727 22721 22704 22728 22725
subst 22712 22721 22719 22726 22729
subst 22712 22719 22713 22720 22730
subst 22712 22713 6823 22718 22731
refl 22709
law 22733
subst 22711 22704 6823 22732 22734
+ 1 22706
= 22707 22736
refl 22705
law 22738
subst 22737 163 6807 12346 22739
subst 22708 22709 22702 22735 22740
* 142 25
+ 161 1428
= 22742 22743
* 282 8
+ 1899 1283
= 22745 22746
all 22747
spec 74 127 2729
spec 22748 5 22749
spec 22744 6833 22750
subst 22701 22705 22702 22741 22751
subst 22701 22702 22676 22703 22752
refl 22698
law 22754
subst 22700 22692 22676 22753 22755
+ 1 22695
= 22696 22757
= 22694 1
* 51 6833
+ 248 22760
+ 11638 21384
= 22762 1
+ 5 22760
+ 17 21384
= 22765 25
spec 56 6833 2729
refl 22764
law 22768
subst 22766 22760 6833 22767 22769
+ 1 21384
= 22762 22771
refl 22761
law 22773
subst 22772 248 5 12497 22774
subst 22763 22764 22681 22770 22775
spec 21404 6833 21410
subst 22759 22761 22681 22776 22777
refl 22693
law 22779
subst 22758 22691 22681 22778 22780
subst 22697 22698 22685 22756 22781
spec 12504 22681 12505
subst 22684 22693 22685 22782 22783
subst 22684 22685 22678 22690 22784
* 12482 8949
* 4510 22670
= 22787 12502
= 22670 1
* 3439 5
* 12482 17
= 22791 1
+ 248 69
+ 11638 436
= 22794 1
+ 5 69
+ 17 436
= 22797 25
refl 22796
law 22799
subst 22798 69 6833 7337 22800
= 22794 22248
refl 22793
law 22803
subst 22802 248 5 12497 22804
subst 22795 22796 22681 22801 22805
= 21483 21486
spec 4533 17 4534
spec 22807 5 22808
subst 22792 22793 22681 22806 22809
= 22670 1379
refl 8949
law 22812
subst 22811 183 3439 15313 22813
subst 22789 22790 22681 22810 22814
refl 22786
law 22816
subst 22788 8949 22681 22815 22817
* 1 22670
= 22671 22819
subst 22820 386 12482 12525 22674
subst 22680 22786 22682 22818 22821
subst 22680 22682 22678 22785 22822
subst 22679 22669 22678 22823 22674
* 3439 12479
+ 17 2148
* 12482 22826
= 22827 1
+ 6833 6823
+ 12479 22829
+ 2153 22318
+ 22826 22831
= 22832 1
+ 6807 22829
+ 5 22834
+ 2148 22831
+ 17 22836
= 22837 25
= 22836 1
+ 6833 22702
+ 2148 22318
+ 2153 22841
= 22842 21941
refl 22840
law 22844
subst 22843 22702 22676 22703 22845
+ 2148 21941
+ 2153 12340
= 22847 22848
+ 884 8
+ 884 1
+ 5 22851
= 22850 22852
all 22853
spec 34 6807 2729
spec 22854 6833 22855
spec 22849 6823 22856
subst 22839 22840 22677 22846 22857
refl 22835
law 22859
subst 22838 22834 22677 22858 22860
+ 22826 1
+ 17 12340
= 22862 22863
spec 20024 6807 20025
spec 22864 22829 22865
subst 22833 22835 22678 22861 22866
* 51 12479
* 17 12479
+ 22868 22869
* 51 22826
* 127 22826
+ 22871 22872
= 22873 1
+ 12479 22869
+ 22826 22872
= 22876 22862
= 22872 1
+ 69 22354
* 127 2148
+ 436 22880
= 22881 1
+ 6833 22354
+ 2153 22880
= 22884 21941
= 22880 1
* 6833 127
spec 9851 127 9852
* 436 142
= 22889 6869
refl 22364
law 22891
subst 22890 69 6833 7337 22892
= 1 22889
spec 9861 127 9862
subst 22894 22364 22354 22895 22892
subst 22886 22364 22887 22893 22896
subst 22886 22887 6823 22888 22897
refl 22883
law 22899
subst 22885 22354 6823 22898 22900
+ 1 22880
= 22881 22902
refl 22879
law 22904
subst 22903 69 6833 7337 22905
subst 22882 22883 22829 22901 22906
* 127 25
+ 436 341
= 22908 22909
spec 20856 5 20857
spec 22910 6807 22911
subst 22878 22879 22829 22907 22912
refl 22875
law 22914
subst 22877 22869 22829 22913 22915
+ 1 22872
= 22873 22917
= 22871 1
+ 248 22031
* 51 2148
+ 11638 22921
= 22922 1
+ 5 22031
+ 17 22921
= 22925 25
spec 56 6807 2729
refl 22924
law 22928
subst 22926 22031 6807 22927 22929
+ 1 22921
= 22922 22931
refl 22920
law 22933
subst 22932 248 5 12497 22934
subst 22923 22924 12479 22930 22935
spec 21404 6807 21410
subst 22919 22920 12479 22936 22937
refl 22870
law 22939
subst 22918 22868 12479 22938 22940
subst 22874 22875 22830 22916 22941
spec 22807 12479 22808
subst 22828 22870 22830 22942 22943
subst 22828 22830 22678 22867 22944
* 3439 2917
* 12482 12264
= 22947 21483
refl 22946
law 22949
subst 22948 2917 12479 12529 22950
* 1 12264
= 22666 22952
refl 22660
law 22954
subst 22953 183 3439 15313 22955
subst 22668 22946 22825 22951 22956
subst 22668 22825 22678 22945 22957
subst 22668 22678 22669 22824 22958
subst 22668 22669 16876 22675 22959
subst 22667 22660 16876 22960 22955
* 18370 1
= 22962 22541
= 1 22663
= 22663 1
* 599 386
* 22966 16876
* 606 648
* 22968 18370
* 1 18370
= 22969 22970
spec 9733 386 9734
refl 22967
law 22973
subst 22971 22966 16876 22972 22974
= 1 22969
* 22968 1
* 606 658
= 22977 22978
spec 9759 386 9760
spec 22979 16876 22980
subst 22976 22967 22661 22981 22974
subst 22965 22967 22483 22975 22982
refl 22661
law 22984
subst 22964 22661 22483 22983 22985
refl 22484
law 22987
subst 22963 22483 22661 22986 22988
subst 22665 16876 22660 22961 22989
* 12264 1
* 17430 22991
* 22666 2293
= 22992 22993
* 17476 59
* 655 2646
= 22995 22996
all 22997
* 15835 59
* 1031 70
= 22999 23000
all 23001
all 23002
spec 442 183 2729
spec 23003 599 23004
spec 22998 2917 23005
spec 22994 22524 23006
subst 22659 22662 22484 22990 23007
refl 22545
law 23009
subst 22658 22545 22484 23008 23010
refl 22539
law 23012
subst 22657 22484 22545 23011 23013
subst 22544 22547 22530 22655 23014
+ 22536 1
= 22537 23016
refl 22535
law 23018
subst 23017 22482 22485 2729 23019
subst 22538 22539 22530 23015 23020
+ 22517 1
* 18371 23022
+ 22536 22633
= 23023 23024
* 22506 8
+ 22507 22639
= 23026 23027
all 23028
spec 74 16877 2729
spec 23029 22525 23030
spec 23025 1 23031
subst 22533 22535 22530 23021 23032
mp 22531 22532 23033
intro 23034
mp 22523 22527 23035
intro 23036
mp 22515 2729 23037
intro 23038
gen 23039
mp 22488 22504 23040
intro 23041
dne 23042
mp 22481 2729 23043
intro 23044
gen 23045
mp 22422 22472 23046
intro 23047
dne 23048
mp 22419 2729 23049
intro 23050
gen 23051
mp 465 2729 23052
intro 23053
dne 23054
intro 23055
intro 23056
intro 23057
intro 23058
gen 23059
gen 23060
gen 23061
gen 23062
mp 488 22409 23063
intro 23064
* 2025 69
= 23066 1
* 127 83
* 127 69
* 142 23069
= 23070 1
* 127 6835
* 161 163
= 1 23073
spec 14604 70 14605
refl 438
law 23076
subst 23074 438 23072 23075 23077
= 23070 1428
= 23069 1
* 17 163
= 1 23081
= 23081 1
= 23081 70
refl 6835
law 23085
subst 23084 70 1379 7456 23086
subst 23083 22352 22220 22373 23087
subst 23082 6835 22220 23088 23086
* 17 64
= 22704 1
= 22713 59
refl 2390
law 23093
subst 23092 69 6833 7337 23094
* 1379 5
spec 7824 5 7825
* 70 5
= 22721 1379
refl 23098
law 23100
subst 23099 70 1379 7456 23101
= 1 22721
spec 6853 5 7836
subst 23103 23098 23090 23104 23101
subst 23091 23098 23096 23102 23105
subst 23091 23096 2390 23097 23106
subst 23091 2390 22220 23095 23107
= 23069 341
refl 83
law 23110
subst 23109 59 64 6846 23111
subst 23080 23090 22220 23108 23112
subst 23080 22220 6835 23089 23113
refl 23068
law 23115
subst 23079 83 6835 23114 23116
subst 23071 23072 438 23078 23117
spec 21321 59 21322
subst 23067 23068 438 23118 23119
gen 23120
gen 23121
gen 23122
gen 23123
mp 443 23065 23124
intro 23125
* 17 21881
s 23127
= 8952 23128
imp 23129 89
all 23130
imp 23131 89
s 59
* 6 23133
= 23134 429
spec 23130 23133 2729
s 64
* 208 23137
* 1 1
* 1 23139
s 23140
= 23138 23141
* 6 5
s 23143
* 17111 23144
= 23145 1
+ 23139 23140
+ 23139 23147
+ 23139 23148
+ 1 23149
+ 1 23150
+ 1 23151
+ 51 23152
+ 51 23153
* 208 208
* 208 23155
s 23156
* 6 6
* 6 23158
s 23159
= 1 23160
= 23160 1
+ 23153 51
+ 427 428
+ 427 23164
+ 427 23165
+ 5 23166
+ 5 23167
+ 5 23168
+ 51 23169
+ 23170 51
= 23171 1
+ 23152 51
+ 51 23173
+ 23169 51
+ 51 23175
= 23176 319
= 23175 1
+ 51 23151
+ 1 23179
spec 21439 23151 21441
+ 23151 51
+ 1 23182
+ 23168 51
+ 5 23184
= 23185 8
= 23184 1
+ 51 23150
+ 1 23188
spec 21439 23150 21441
+ 23150 51
+ 1 23191
+ 23167 51
+ 5 23193
= 23194 8
= 23193 1
+ 51 23149
+ 1 23197
spec 21439 23149 21441
+ 23149 51
+ 1 23200
+ 23166 51
+ 5 23202
= 23203 8
= 23202 1
+ 51 23148
+ 23139 23206
+ 427 319
+ 427 1
+ 51 23209
= 23208 23210
+ 21881 8
+ 21881 1
+ 5 23213
= 23212 23214
all 23215
spec 34 23139 2729
spec 23216 51 23217
spec 23211 23148 23218
+ 23148 51
+ 23139 23220
+ 23165 51
+ 427 23222
= 23223 23209
= 23222 1
+ 51 23147
+ 23139 23226
spec 23211 23147 23218
+ 23147 51
+ 23139 23229
+ 23164 51
+ 427 23231
= 23232 23209
= 23231 1
+ 51 23140
+ 23139 23235
spec 23211 23140 23218
+ 23140 51
+ 23139 23238
+ 428 51
+ 427 23240
= 23241 23209
+ 428 1
+ 1 428
= 23243 23244
spec 15 23140 2729
spec 23245 51 23246
refl 23239
law 23248
subst 23242 23238 23235 23247 23249
+ 23164 1
+ 427 23243
= 23251 23252
+ 21881 5
+ 23254 1
= 23255 23212
all 23256
spec 23 23139 2729
spec 23257 23140 23258
spec 23253 51 23259
subst 23234 23239 23236 23250 23260
subst 23234 23236 23226 23237 23261
refl 23230
law 23263
subst 23233 23229 23226 23262 23264
+ 23165 1
+ 427 23251
= 23266 23267
spec 23257 23147 23258
spec 23268 51 23269
subst 23225 23230 23227 23265 23270
subst 23225 23227 23206 23228 23271
refl 23221
law 23273
subst 23224 23220 23206 23272 23274
+ 23166 1
+ 427 23266
= 23276 23277
spec 23257 23148 23258
spec 23278 51 23279
subst 23205 23221 23207 23275 23280
subst 23205 23207 23197 23219 23281
refl 23201
law 23283
subst 23204 23200 23197 23282 23284
+ 23167 1
+ 5 23276
= 23286 23287
spec 22 23149 20066
spec 23288 51 23289
subst 23196 23201 23198 23285 23290
subst 23196 23198 23188 23199 23291
refl 23192
law 23293
subst 23195 23191 23188 23292 23294
+ 23168 1
+ 5 23286
= 23296 23297
spec 22 23150 20066
spec 23298 51 23299
subst 23187 23192 23189 23295 23300
subst 23187 23189 23179 23190 23301
refl 23183
law 23303
subst 23186 23182 23179 23302 23304
+ 23169 1
+ 5 23296
= 23306 23307
spec 22 23151 20066
spec 23308 51 23309
subst 23178 23183 23180 23305 23310
subst 23178 23180 23153 23181 23311
refl 23174
law 23313
subst 23177 23173 23153 23312 23314
+ 23170 1
+ 51 23306
= 23316 23317
spec 3521 23152 3522
spec 23318 51 23319
subst 23172 23174 23154 23315 23320
s 23153
= 1 23171
+ 23153 0
s 23324
+ 23170 0
s 23326
= 23327 208
add0 23153
law 23329
refl 23325
law 23331
subst 23328 23324 23153 23330 23332
addS 23153 0
law 23334
subst 23172 23325 23322 23333 23335
refl 23163
law 23337
subst 23323 23163 23322 23336 23338
= 23160 208
= 23159 1
+ 1 23139
+ 1 23342
+ 51 23343
* 319 23344
+ 5 427
+ 5 23346
+ 51 23347
* 3437 23348
= 23349 1
+ 1 23148
+ 23344 23351
+ 5 23165
+ 23348 23353
= 23354 1
+ 23343 23351
+ 51 23356
+ 23347 23353
+ 51 23358
= 23359 319
= 23358 1
+ 23342 23351
+ 1 23362
+ 23346 23353
+ 5 23364
= 23365 8
= 23364 1
+ 23139 23351
+ 1 23368
+ 427 23353
+ 5 23370
= 23371 8
+ 427 8
+ 5 23209
= 23373 23374
spec 23216 1 23217
spec 23375 23148 23376
refl 23369
law 23378
subst 23372 23368 23150 23377 23379
+ 23346 1
= 23381 23374
spec 22 23139 20066
spec 23382 23351 23383
subst 23367 23369 23151 23380 23384
refl 23363
law 23386
subst 23366 23362 23151 23385 23387
+ 23347 1
+ 5 23381
= 23389 23390
spec 22 23342 20066
spec 23391 23351 23392
subst 23361 23363 23152 23388 23393
refl 23357
law 23395
subst 23360 23356 23152 23394 23396
+ 23348 1
+ 51 23389
= 23398 23399
spec 3521 23343 3522
spec 23400 23351 23401
subst 23355 23357 23153 23397 23402
* 51 23344
* 1 23344
+ 23404 23405
* 51 23348
* 5 23348
+ 23407 23408
= 23409 1
+ 23344 23405
+ 23348 23408
= 23412 23398
= 23408 1
* 1 23343
+ 52 23415
* 5 23347
+ 20115 23417
= 23418 1
+ 1 23415
+ 5 23417
= 23421 8
= 23417 1
* 1 23342
+ 23139 23424
* 5 23346
+ 427 23426
= 23427 23209
* 5 8
+ 427 59
= 23429 23430
spec 73 1 20167
spec 23431 23139 23432
refl 23425
law 23434
subst 23428 23424 23147 23433 23435
spec 23431 23342 23432
subst 23423 23425 23148 23436 23437
refl 23420
law 23439
subst 23422 23415 23148 23438 23440
+ 1 23417
= 23418 23442
refl 23416
law 23444
subst 23443 52 1 20175 23445
subst 23419 23420 23351 23441 23446
spec 20182 23343 20183
subst 23414 23416 23351 23447 23448
refl 23411
law 23450
subst 23413 23405 23351 23449 23451
+ 1 23408
= 23409 23453
= 23407 1
* 51 23343
+ 22028 23456
* 51 23347
+ 22028 23458
= 23459 1
+ 51 23456
+ 51 23458
= 23462 319
= 23458 1
* 51 23342
+ 55 23465
* 51 23346
+ 248 23467
= 23468 1
+ 1 23465
+ 5 23467
= 23471 8
= 23467 1
* 51 23139
+ 55 23474
* 51 427
+ 248 23476
= 23477 1
+ 1 23474
+ 5 23476
= 23480 8
spec 56 23139 2729
refl 23479
law 23483
subst 23481 23474 23139 23482 23484
+ 1 23476
= 23477 23486
refl 23475
law 23488
subst 23487 55 1 11584 23489
subst 23478 23479 23342 23485 23490
spec 21408 1 21409
spec 21407 23139 23492
subst 23473 23475 23342 23491 23493
refl 23470
law 23495
subst 23472 23465 23342 23494 23496
+ 1 23467
= 23468 23498
refl 23466
law 23500
subst 23499 55 1 11584 23501
subst 23469 23470 23343 23497 23502
spec 21407 23342 23492
subst 23464 23466 23343 23503 23504
refl 23461
law 23506
subst 23463 23456 23343 23505 23507
+ 1 23458
= 23459 23509
refl 23457
law 23511
subst 23510 22028 51 22043 23512
subst 23460 23461 23344 23508 23513
spec 22050 23343 22051
subst 23455 23457 23344 23514 23515
refl 23406
law 23517
subst 23454 23404 23344 23516 23518
subst 23410 23411 23352 23452 23519
spec 4533 1 4534
spec 4532 23344 23521
subst 23350 23406 23352 23520 23522
subst 23350 23352 23153 23403 23523
* 319 23155
* 3437 23158
= 23526 4530
= 23158 1
* 319 319
* 3437 3437
= 23530 1
+ 319 23342
spec 3520 23342 22459
* 1 319
+ 22048 23534
* 51 3437
* 5 3437
+ 23536 23537
= 23538 1
+ 319 23534
+ 3437 23537
= 23541 3518
= 23537 1
+ 52 23139
+ 20115 427
+ 1 427
= 23545 23546
refl 23544
law 23548
subst 23547 52 1 20175 23549
spec 20182 1 20183
subst 23543 23544 23342 23550 23551
refl 23540
law 23553
subst 23542 23534 23342 23552 23554
+ 1 23537
= 23538 23556
= 23536 1
+ 22028 248
= 23559 1
+ 51 55
+ 51 248
= 23562 319
refl 23561
law 23564
subst 23563 55 1 11584 23565
+ 1 248
= 23559 23567
refl 22049
law 23569
subst 23568 22028 51 22043 23570
subst 23560 23561 319 23566 23571
spec 22050 1 22051
subst 23558 22049 319 23572 23573
refl 23535
law 23575
subst 23557 22048 319 23574 23576
subst 23539 23540 23532 23555 23577
spec 4532 319 23521
subst 23531 23535 23532 23578 23579
subst 23531 23532 23344 23533 23580
* 319 208
* 3437 6
= 23583 4530
refl 23582
law 23585
subst 23584 208 319 11686 23586
* 1 6
= 23158 23588
refl 23155
law 23590
subst 23589 208 319 11686 23591
subst 23528 23582 23529 23587 23592
subst 23528 23529 23344 23581 23593
refl 23525
law 23595
subst 23527 23155 23344 23594 23596
* 1 23158
= 23159 23598
refl 23156
law 23600
subst 23599 208 319 11686 23601
subst 23341 23525 23345 23597 23602
subst 23341 23345 23153 23524 23603
refl 23157
law 23605
subst 23340 23156 23153 23604 23606
subst 23162 23322 23163 23339 23607
subst 23162 23163 23154 23321 23608
subst 23161 23157 23154 23609 23606
+ 51 319
+ 51 23342
* 23611 23612
+ 51 3437
+ 51 23346
* 23614 23615
= 23616 1
+ 1 23351
+ 51 23618
+ 23612 23619
+ 5 23353
+ 51 23621
+ 23615 23622
= 23623 1
+ 23342 23619
+ 51 23625
+ 23346 23622
+ 51 23627
= 23628 319
= 23627 1
+ 23139 23619
+ 1 23631
+ 427 23622
+ 5 23633
= 23634 8
= 23633 1
+ 23139 23618
+ 51 23637
+ 427 23621
+ 51 23639
= 23640 319
= 23639 1
spec 23375 23351 23376
subst 23642 23369 23151 23380 23643
refl 23638
law 23645
subst 23641 23637 23151 23644 23646
spec 23211 23618 23218
subst 23636 23638 23179 23647 23648
refl 23632
law 23650
subst 23635 23631 23179 23649 23651
spec 23382 23619 23383
subst 23630 23632 23180 23652 23653
subst 23630 23180 23153 23181 23654
refl 23626
law 23656
subst 23629 23625 23153 23655 23657
+ 23615 1
+ 51 23381
= 23659 23660
spec 3521 23342 3522
spec 23661 23619 23662
subst 23624 23626 23154 23658 23663
* 51 23612
* 319 23612
+ 23665 23666
* 51 23615
* 3437 23615
+ 23668 23669
= 23670 1
+ 23612 23666
+ 23615 23669
= 23673 23659
= 23669 1
+ 1 23147
+ 23612 23676
+ 5 23164
+ 23615 23678
= 23679 1
+ 23342 23676
+ 51 23681
+ 23346 23678
+ 51 23683
= 23684 319
= 23683 1
+ 23139 23676
+ 1 23687
+ 427 23678
+ 5 23689
= 23690 8
spec 23375 23147 23376
refl 23688
law 23693
subst 23691 23687 23351 23692 23694
spec 23382 23676 23383
subst 23686 23688 23618 23695 23696
refl 23682
law 23698
subst 23685 23681 23618 23697 23699
spec 23661 23676 23662
subst 23680 23682 23619 23700 23701
* 1 23612
+ 23665 23703
* 5 23615
+ 23668 23705
= 23706 1
+ 23612 23703
+ 23615 23705
= 23709 23659
= 23705 1
+ 52 23424
+ 20115 23426
= 23713 1
+ 1 23424
+ 5 23426
= 23716 8
refl 23715
law 23718
subst 23717 23424 23147 23433 23719
+ 1 23426
= 23713 23721
refl 23712
law 23723
subst 23722 52 1 20175 23724
subst 23714 23715 23676 23720 23725
spec 20182 23342 20183
subst 23711 23712 23676 23726 23727
refl 23708
law 23729
subst 23710 23703 23676 23728 23730
+ 1 23705
= 23706 23732
= 23668 1
+ 22028 23465
+ 22028 23467
= 23736 1
+ 51 23465
+ 51 23467
= 23739 319
refl 23738
law 23741
subst 23740 23465 23342 23494 23742
= 23736 23498
refl 23735
law 23745
subst 23744 22028 51 22043 23746
subst 23737 23738 23612 23743 23747
spec 22050 23342 22051
subst 23734 23735 23612 23748 23749
refl 23704
law 23751
subst 23733 23665 23612 23750 23752
subst 23707 23708 23677 23731 23753
spec 4532 23612 23521
subst 23675 23704 23677 23754 23755
subst 23675 23677 23619 23702 23756
refl 23672
law 23758
subst 23674 23666 23619 23757 23759
+ 1 23669
= 23670 23761
refl 23667
law 23763
subst 23762 23665 23612 23750 23764
subst 23671 23672 23620 23760 23765
* 23614 1
+ 55 4530
= 23767 23768
spec 4533 319 4534
spec 23769 23612 23770
subst 23617 23667 23620 23766 23771
subst 23617 23620 23154 23664 23772
* 208 1
s 23774
* 23611 23775
* 23614 23144
= 23777 23767
= 23144 1
+ 23342 51
+ 23346 51
= 23781 1
+ 51 23139
+ 1 23783
spec 21439 23139 21441
+ 23139 51
+ 1 23786
+ 427 51
+ 5 23788
= 23789 8
= 23209 23546
spec 15 23139 2729
spec 23791 51 23792
refl 23787
law 23794
subst 23790 23786 23783 23793 23795
spec 23382 51 23383
subst 23782 23787 23784 23796 23797
subst 23782 23784 23612 23785 23798
s 23342
= 1 23781
+ 23342 0
s 23802
+ 23346 0
s 23804
= 23805 208
add0 23342
law 23807
refl 23803
law 23809
subst 23806 23802 23342 23808 23810
addS 23342 0
law 23812
subst 23782 23803 23800 23811 23813
refl 23780
law 23815
subst 23801 23780 23800 23814 23816
= 23144 208
= 23143 1
* 319 1
* 3437 5
= 23821 1
+ 55 23139
+ 248 427
= 23824 23546
refl 23823
law 23826
subst 23825 55 1 11584 23827
spec 4532 1 23521
subst 23822 23823 23342 23828 23829
= 23143 64
refl 23774
law 23832
subst 23831 208 319 11686 23833
subst 23819 23820 23342 23830 23834
refl 23775
law 23836
subst 23818 23774 23342 23835 23837
subst 23779 23800 23780 23817 23838
subst 23779 23780 23612 23799 23839
refl 23776
law 23841
subst 23778 23775 23612 23840 23842
* 1 23144
= 23145 23844
s 208
= 17111 1
+ 319 51
+ 3437 51
= 23849 1
+ 51 11660
+ 51 3481
= 23852 319
refl 23851
law 23854
subst 23853 11660 319 11662 23855
spec 3520 51 22459
subst 23850 23851 23611 23856 23857
s 319
= 1 23849
+ 319 0
s 23861
+ 3437 0
s 23863
= 23864 208
add0 319
law 23866
refl 23862
law 23868
subst 23865 23861 319 23867 23869
addS 319 0
law 23871
subst 23850 23862 23859 23870 23872
refl 23848
law 23874
subst 23860 23848 23859 23873 23875
= 17111 208
refl 23846
law 23878
subst 23877 208 319 11686 23879
subst 23847 23859 23848 23876 23880
subst 23847 23848 23611 23858 23881
* 23846 23775
refl 23883
law 23884
subst 23845 23846 23611 23882 23885
subst 23146 23776 23613 23843 23886
subst 23146 23613 23154 23773 23887
subst 23146 23154 23157 23610 23888
subst 23142 208 5 11081 23889
mp 23135 23136 23890
intro 23891
mp 23132 2729 23892
intro 23893
gen 23894
mp 211 11074 23895
intro 23896
dne 23897
intro 23898
gen 23899
mp 435 23126 23900
intro 23901
spec 213 1 2729
mp 207 23903 9219
intro 23904
gen 23905
mp 426 23902 23906
intro 23907
imp 413 89
all 23909
= 18759 17
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
imp 703 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
* 208 5
spec 403 23921 2729
spec 23920 17 23922
imp 711 89
all 23924
imp 23925 89
spec 23924 1 2729
imp 18766 711
* 468 1
+ 23929 5
= 23930 599
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 16606 23935
imp 23936 89
imp 23937 16615
all 23938
= 406 606
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
imp 272 23944
imp 23945 89
= 606 274
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 272 23951
imp 23952 89
imp 23946 23953
all 23954
all 23955
spec 417 127 2729
spec 23956 17 23957
spec 23939 5 23958
spec 23928 1 23959
mp 413 23960 2729
mp 281 23927 23961
intro 23962
mp 23926 2729 23963
intro 23964
gen 23965
mp 23910 23923 23966
intro 23967
dne 23968
gen 23969
gen 23970
gen 23971
mp 424 23908 23972
intro 23973
mp 412 2729 18905
intro 23975
dne 23976
mp 272 2729 23977
mp 410 2729 2729
intro 23979
intro 23980
mp 412 2729 23981
intro 23982
dne 23983
spec 551 1 2729
= 1 18918
subst 23986 406 142 2729 18926
subst 8928 406 274 18927 23987
mp 275 23985 23988
intro 23989
mp 553 2729 23990
intro 23991
gen 23992
mp 409 23984 23993
intro 23994
dne 23995
mp 278 23978 23996
intro 23997
intro 23998
gen 23999
gen 24000
gen 24001
gen 24002
mp 418 23974 24003
intro 24004
= 392 183
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
imp 390 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
imp 402 24015
all 24016
= 11086 0
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 11085 24022
imp 24023 89
imp 24024 89
all 24025
imp 24026 89
ind 402
+ 58 0
= 24029 0
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 323 24034
imp 24035 89
spec 24025 0 2729
mp 323 2729 3133
* 208 0
+ 24039 0
= 24040 0
spec 24031 0 2729
* 6 0
+ 24043 0
= 24044 1
mul0 208
law 24046
add0 24039
law 24048
subst 24045 24039 0 24047 24049
mp 24041 24042 24050
intro 24051
mp 24033 24038 24052
intro 24053
mp 24036 24037 24054
intro 24055
mp 24027 24028 24056
+ 658 5
= 24058 386
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
imp 7998 24063
imp 24064 89
imp 24065 89
all 24066
imp 24067 89
mp 396 2729 2729
intro 24069
intro 24070
mp 398 2729 24071
intro 24072
dne 24073
+ 18958 5
= 24075 648
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
imp 11112 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
= 6 386
imp 24086 89
= 16820 648
imp 24088 89
all 24089
imp 24090 89
+ 658 183
= 24092 386
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
imp 24091 24097
imp 24098 89
spec 24083 6 2729
imp 3480 89
= 16825 5
imp 24102 89
all 24103
imp 24104 89
imp 24101 24105
imp 8014 24106
spec 225 6 2729
spec 24107 386 24108
mp 18111 24109 2729
mp 24087 24110 2729
mp 24091 2729 24111
+ 391 6
= 24113 183
spec 24094 1 2729
+ 655 183
= 24116 1
s 392
s 18948
= 24119 208
refl 24118
law 24121
subst 24120 392 17 2729 24122
addS 391 5
law 24124
subst 24117 24118 183 24123 24125
mp 24114 24115 24126
intro 24127
mp 24096 24112 24128
intro 24129
mp 24099 24100 24130
intro 24131
mp 24085 2729 24132
intro 24133
+ 658 0
= 24135 386
imp 24136 89
all 24137
imp 24138 89
imp 24139 89
imp 8867 24140
imp 24141 89
spec 24083 0 2729
spec 323 127 2729
mp 8867 2729 24144
* 386 208
+ 24146 0
= 24147 183
spec 24137 208 2729
+ 19366 0
= 24150 1
+ 391 386
= 19212 1
+ 64 1
+ 64 183
= 24154 24155
= 1 648
= 1 183
refl 6
law 24159
subst 24158 6 386 2729 24160
refl 386
law 24162
subst 24157 386 6 24161 24163
+ 58 6
refl 24165
law 24166
subst 24156 6 386 24164 24167
subst 24153 24113 183 24126 24168
mulS 386 1
law 24170
add0 24146
law 24172
subst 24151 24146 24152 24171 24173
subst 24151 24152 183 24169 24174
mp 24148 24149 24175
intro 24176
mp 24139 24145 24177
intro 24178
mp 24142 24143 24179
intro 24180
mp 24085 2729 24181
intro 24182
mp 24087 24134 24183
intro 24184
dne 24185
mp 24085 2729 24186
intro 24187
gen 24188
mp 395 24074 24189
intro 24190
dne 24191
intro 24192
mp 398 2729 19104
intro 24194
dne 24195
mp 390 24193 24196
mp 24068 2729 24197
intro 24198
gen 24199
mp 401 2729 24200
intro 24201
dne 24202
intro 24203
gen 24204
mp 24017 24057 24205
gen 24206
mp 404 24005 24207
intro 24208
= 8 386
imp 24210 89
all 24211
imp 24212 89
imp 24213 371
imp 332 24214
all 24215
imp 24216 375
imp 24217 89
imp 24218 89
imp 332 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
imp 383 24224
all 24225
imp 1787 371
imp 332 24227
all 24228
imp 24229 215
imp 24230 89
imp 24231 89
imp 332 24232
imp 24233 89
imp 24234 89
all 24235
imp 24236 89
ind 383
= 59 183
imp 24239 89
all 24240
imp 24241 89
imp 1787 24242
imp 332 24243
all 24244
imp 117 89
imp 24245 24246
imp 24247 89
imp 24248 89
imp 323 24249
imp 24250 89
spec 24235 208 2729
= 319 0
imp 24253 89
all 24254
imp 24255 89
spec 196 0 2729
spec 8876 1 8877
spec 8875 0 24258
mp 332 24259 2729
mp 1787 24260 2729
mp 24256 24257 24261
intro 24262
dne 24263
intro 24264
intro 24265
gen 24266
mp 24245 2729 24267
mp 117 24268 18741
intro 24269
mp 24248 24038 24270
intro 24271
mp 24251 24252 24272
intro 24273
mp 24237 24238 24274
= 8 648
imp 24276 89
all 24277
imp 24278 89
imp 24279 371
imp 332 24280
all 24281
imp 722 89
imp 24282 24283
imp 24284 89
imp 24285 89
imp 332 24286
imp 24287 89
imp 24288 89
all 24289
imp 24290 89
* 5 183
= 319 24292
imp 24293 89
all 24294
imp 24295 89
* 17 386
= 59 24297
imp 24298 89
all 24299
imp 24300 89
imp 24213 24301
imp 332 24302
all 24303
= 128 24292
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 24304 24309
imp 24310 89
imp 24311 89
imp 24296 24312
imp 24313 89
spec 24289 23588 2729
spec 338 6 12704
mp 332 24316 2729
spec 323 5 2729
mp 9239 24317 24318
mp 24296 2729 24319
imp 24158 89
spec 7354 183 7356
imp 451 503
imp 332 24323
spec 24324 1 2729
mp 332 24325 2729
spec 354 17 7999
spec 224 183 19461
mp 24213 24328 2729
mp 24321 24329 2729
mp 390 24327 24330
mp 367 24326 24331
mp 371 24322 24332
mp 24301 2729 24333
intro 24334
= 64 24292
spec 24299 5 2729
= 1379 24297
subst 7960 1 183 2729 9216
* 1 386
= 391 24340
spec 66 183 2729
spec 24341 5 24342
subst 24338 183 1 24339 24343
mp 24336 24337 24344
intro 24345
mp 24301 2729 24346
intro 24347
mp 24321 24335 24348
intro 24349
dne 24350
intro 24351
intro 24352
gen 24353
mp 24304 2729 24354
= 8 24292
imp 24356 89
all 24357
imp 24358 89
spec 13054 1 13055
spec 19605 23588 24360
mp 136 24361 2729
spec 362 1 2729
spec 361 6 24363
mp 9239 24364 24318
mp 24359 24362 24365
mp 24308 24355 24366
intro 24367
mp 24311 24320 24368
intro 24369
mp 24314 24315 24370
intro 24371
intro 24372
mp 136 2729 2729
intro 24374
intro 24375
mp 376 2729 24376
intro 24377
dne 24378
mp 136 24373 24379
intro 24380
mp 374 2729 2729
intro 24382
intro 24383
mp 376 2729 24384
intro 24385
dne 24386
mp 374 24381 24387
intro 24388
mp 377 2729 2729
intro 24390
intro 24391
mp 379 2729 24392
intro 24393
dne 24394
mp 377 24389 24395
intro 24396
mp 379 2729 18077
intro 24398
dne 24399
mp 332 24397 24400
intro 24401
mp 380 24402 2729
mp 24291 2729 24403
intro 24404
gen 24405
mp 382 2729 24406
intro 24407
dne 24408
intro 24409
gen 24410
mp 24226 24275 24411
gen 24412
mp 385 24209 24413
intro 24414
+ 7369 1
= 24416 69
imp 24417 89
all 24418
imp 24419 89
= 25 7369
imp 24421 89
all 24422
imp 24423 89
= 128 20844
imp 24425 89
all 24426
imp 24427 89
+ 20844 1
= 24429 5
imp 24430 89
all 24431
imp 24432 89
imp 24433 136
imp 24428 24434
spec 19606 20115 19607
spec 24435 59 24436
= 5 20115
spec 19464 20115 19465
= 1 7369
refl 20115
law 24441
subst 24440 20115 5 15076 24442
mp 24438 24439 24443
mp 24424 24437 24444
= 24429 163
imp 24446 89
all 24447
imp 24448 89
imp 332 24449
imp 7882 24450
= 162 1931
imp 24452 89
all 24453
imp 24454 89
imp 123 24455
imp 19649 24456
all 24457
= 8458 163
imp 24459 89
all 24460
imp 24461 89
imp 123 24462
imp 8919 24463
all 24464
all 24465
spec 172 5 2729
spec 24466 5 24467
spec 24458 51 24468
spec 24451 1 24469
mp 7878 24470 7904
mp 332 24471 2729
mp 24420 24445 24472
intro 24473
gen 24474
gen 24475
mp 363 24415 24476
intro 24477
+ 3485 1
= 24479 3481
imp 24480 89
all 24481
imp 24482 89
= 10601 18
imp 24484 89
all 24485
imp 24486 89
imp 24487 1329
all 24488
spec 181 5 2729
spec 24489 1 24490
spec 179 51 24491
= 184 3481
imp 24493 89
all 24494
imp 24495 89
= 24479 183
imp 24497 89
all 24498
imp 24499 89
+ 12510 1
= 24501 386
imp 24502 89
all 24503
imp 24504 89
= 24501 5
imp 24506 89
all 24507
imp 24508 89
imp 8014 24509
imp 24505 24510
+ 4541 1
= 24512 17
imp 24513 89
all 24514
imp 24515 89
= 24512 5
imp 24517 89
all 24518
imp 24519 89
imp 123 24520
imp 24516 24521
all 24522
spec 140 3481 2729
spec 24523 6 24524
spec 24511 11660 24525
= 3481 6
imp 3487 24509
spec 125 3481 2729
spec 24528 6 24529
subst 24158 6 3437 3504 24160
subst 3487 3437 6 24531 3484
mp 24527 24530 24532
mp 24500 24526 24533
= 7 3481
imp 24535 89
all 24536
imp 24537 89
imp 201 8014
imp 8936 24539
spec 16030 208 16031
spec 24540 11660 24541
mp 188 24542 2729
= 208 11660
spec 11655 11660 11656
subst 11663 11660 319 11662 11677
subst 3141 319 11660 24546 11686
mp 24544 24545 24547
mp 24538 24543 24548
mp 24496 24534 24549
mp 24483 24492 24550
intro 24551
gen 24552
gen 24553
mp 356 24478 24554
intro 24555
= 1428 436
imp 24557 89
all 24558
imp 24559 89
* 127 64
= 24561 69
spec 24558 64 2729
* 142 6833
= 24564 1
* 341 5
* 1931 17
= 24567 1379
refl 24566
law 24569
subst 24568 341 17 2729 24570
= 1 24567
spec 6893 5 6899
subst 24572 24566 24561 24573 24570
subst 24565 24566 69 24571 24574
mp 24562 24563 24575
intro 24576
mp 24560 2729 24577
intro 24578
gen 24579
mp 344 2729 24580
intro 24581
dne 24582
intro 24583
gen 24584
gen 24585
gen 24586
mp 353 24556 24587
intro 24588
+ 22028 1
= 24590 69
imp 24591 89
all 24592
imp 24593 89
= 319 22028
imp 24595 89
all 24596
imp 24597 89
= 24590 5
imp 24599 89
all 24600
imp 24601 89
imp 24602 332
imp 24598 24603
spec 8876 22028 8877
spec 24604 59 24605
= 51 22028
= 51 1
imp 24608 332
spec 125 51 2729
spec 24609 22028 24610
= 1 22028
refl 22028
law 24613
subst 24612 22028 51 22043 24614
mp 24607 24611 24615
mp 24598 24606 24616
= 24590 163
imp 24618 89
all 24619
imp 24620 89
imp 332 24621
imp 580 24622
= 19660 1931
imp 24624 89
all 24625
imp 24626 89
imp 123 24627
imp 447 24628
all 24629
spec 19675 5 19676
spec 24630 51 24631
spec 24623 1 24632
mp 328 24633 2729
mp 332 24634 2729
mp 24594 24617 24635
intro 24636
intro 24637
gen 24638
gen 24639
mp 340 24589 24640
intro 24641
gen 9245
mp 324 24642 24643
intro 24644
= 51 255
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
imp 253 24650
imp 24651 89
= 51 274
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 272 24657
imp 24658 89
s 6877
+ 24660 1
= 24661 288
imp 24662 89
all 24663
imp 24664 89
+ 293 6877
= 51 24666
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 24665 24671
imp 24672 89
imp 24659 24673
imp 266 24674
all 24675
all 24676
imp 24652 89
imp 24677 24678
imp 24679 89
imp 24680 89
imp 24652 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
spec 315 51 2729
s 22028
= 247 24688
imp 24689 89
all 24690
imp 24691 89
* 1 24688
+ 24693 51
= 51 24694
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
imp 24692 24699
imp 24700 89
* 183 51
s 24702
= 7 24703
imp 24704 89
all 24705
imp 24706 89
* 1 24703
+ 24708 5
= 51 24709
imp 24710 89
all 24711
imp 24712 89
imp 24713 89
imp 24707 24714
imp 24715 89
+ 12352 1
* 286 51
s 24718
= 24717 24719
imp 24720 89
all 24721
imp 24722 89
* 1 24719
+ 24724 6807
= 51 24725
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
imp 24723 24730
imp 24731 89
imp 24716 24732
imp 266 24733
all 24734
all 24735
imp 24701 89
imp 24736 24737
imp 24738 89
imp 24739 89
imp 24701 24740
imp 24741 89
spec 24684 51 2729
+ 246 0
= 24744 24688
spec 24690 0 2729
= 24744 1
+ 51 51
= 1 24688
= 24688 1
= 1 24748
= 24748 1
+ 51 0
s 24753
= 24754 208
add0 51
law 24756
refl 24754
law 24758
subst 24755 24753 51 24757 24759
addS 51 0
law 24761
subst 24752 24754 246 24760 24762
refl 24748
law 24764
subst 24751 24748 246 24763 24765
= 24688 208
refl 24688
law 24768
subst 24767 22028 51 22043 24769
subst 24750 246 24748 24766 24770
subst 24749 24688 24748 24771 24769
+ 24748 0
add0 24748
law 24774
= 24744 11665
refl 24744
law 24777
subst 24776 246 24748 24766 24778
subst 24747 24773 24748 24775 24779
subst 24747 24748 24688 24772 24780
mp 24745 24746 24781
intro 24782
mp 24692 2729 24783
* 0 24688
+ 24785 51
= 51 24786
spec 24696 0 2729
= 1 24786
= 24786 1
+ 0 51
spec 3 51 2729
= 24786 11660
= 24785 1
* 0 24748
spec 49 24748 2729
= 24785 48
refl 24785
law 24798
subst 24797 24688 24748 24771 24799
subst 24794 24795 0 24796 24800
refl 24786
law 24802
subst 24793 24785 0 24801 24803
subst 24790 24791 51 24792 24804
subst 24789 24786 51 24805 24803
mp 24787 24788 24806
intro 24807
mp 24698 24784 24808
intro 24809
mp 24701 2729 24810
mp 24736 2729 18167
mp 24701 24812 24810
intro 24813
mp 24739 24811 24814
intro 24815
mp 24742 24743 24816
intro 24817
mp 24686 24687 24818
intro 24819
gen 24820
mp 318 24645 24821
intro 24822
imp 132 89
= 236 235
= 235 14570
imp 24826 8063
imp 22428 24827
= 14570 236
imp 24829 1610
imp 1329 24830
all 24831
spec 241 5 2729
spec 24832 17 24833
spec 24828 1 24834
imp 24283 451
spec 221 17 2729
spec 24836 5 24837
mp 24824 24838 2729
mp 462 24835 24839
* 127 6
= 1 24841
refl 235
law 24843
subst 24842 235 236 2729 24844
mp 24825 24840 24845
subst 1777 5 17 24846 5324
mp 37 2729 24847
intro 24848
= 14570 235
imp 24850 15730
imp 147 24851
* 142 208
= 24853 236
imp 24854 8675
imp 10620 24855
all 24856
spec 241 17 2729
spec 24857 5 24858
spec 24852 1 24859
mp 132 24860 2729
mp 237 24861 2729
mp 37 2729 24862
intro 24863
mp 24824 24849 24864
intro 24865
dne 24866
intro 24867
gen 24868
gen 24869
gen 24870
mp 245 24823 24871
intro 24872
= 23588 0
= 142 143
= 1 4547
refl 8403
law 24877
subst 24876 8403 127 8405 24878
subst 24875 0 1 9217 24879
subst 10712 128 17 2729 24880
intro 24881
= 24154 0
= 20681 0
imp 24884 206
spec 233 64 2729
spec 24885 1 24886
+ 6833 5
= 24888 1
= 1 24292
mulS 1 5
law 24891
refl 23588
law 24893
subst 24890 23588 24154 24892 24894
subst 24889 23588 0 2729 24895
mp 24883 24887 24896
mp 206 24882 24897
intro 24898
+ 24841 23588
+ 24841 0
= 24900 24901
+ 1 24292
= 24903 11665
= 24292 0
imp 24904 24905
+ 1 24297
= 24907 13
= 24297 5
imp 24908 24909
all 24910
spec 46 23588 2729
spec 24911 0 24912
spec 24906 24841 24913
* 142 183
+ 24915 24292
= 24916 1
* 128 6
* 10466 183
= 24919 1
* 17 6
* 127 183
= 24922 1
+ 24915 0
= 1 24924
add0 24841
law 24926
refl 24901
law 24928
subst 24925 24901 24841 24927 24929
= 1 24915
refl 24841
law 24932
subst 24931 24841 24921 2729 24933
subst 24923 24841 24901 24930 24934
* 1 183
= 24919 24936
refl 24918
law 24938
subst 24937 128 17 2729 24939
subst 24920 24921 24901 24935 24940
+ 6807 127
+ 64 24942
+ 1 24943
= 1 24919
* 2708 3437
* 3196 3439
= 24947 1
+ 1 64
+ 24949 24942
+ 22681 1
+ 5 20681
= 24951 24952
spec 22 64 20066
spec 24953 24942 24954
* 1 3437
* 127 3437
+ 24956 24957
* 5 3439
* 142 3439
+ 24959 24960
= 24961 1
+ 24949 24957
+ 22681 24960
= 24964 24951
= 24960 1
+ 127 6807
spec 9722 6807 9723
+ 20844 163
+ 7401 161
= 24970 1
+ 127 163
+ 142 161
= 24973 143
refl 24972
law 24975
subst 24974 163 6807 12346 24976
= 24970 12495
spec 53 127 2729
refl 24969
law 24980
subst 24978 20844 127 24979 24981
subst 24971 24972 24967 24977 24982
* 142 319
+ 7401 1428
= 24984 24985
spec 22748 51 22749
spec 24986 5 24987
subst 24966 24969 24967 24983 24988
subst 24966 24967 24942 24968 24989
refl 24963
law 24991
subst 24965 24957 24942 24990 24992
+ 1 24960
= 24961 24994
= 24959 1
+ 52 64
+ 20115 6833
+ 1 6833
= 24998 24999
refl 24997
law 25001
subst 25000 52 1 20175 25002
spec 20182 5 20183
subst 24996 24997 24949 25003 25004
refl 24958
law 25006
subst 24995 24956 24949 25005 25007
subst 24962 24963 24950 24993 25008
* 3196 1
+ 59 1428
= 25010 25011
spec 79 127 20193
spec 25012 3437 25013
subst 24948 24958 24950 25009 25014
subst 24948 24950 24944 24955 25015
* 2708 6
* 3196 183
= 25018 25010
refl 25017
law 25020
subst 25019 6 3437 3504 25021
spec 9722 1 9723
subst 24937 128 2708 25023 24939
subst 24920 25017 24946 25022 25024
subst 24920 24946 24944 25016 25025
subst 24945 24918 24944 25026 24939
+ 24942 24949
+ 2148 142
+ 25029 22681
= 25030 1
+ 64 127
+ 1 25032
+ 6807 25033
+ 6833 142
+ 5 25035
+ 2148 25036
= 25037 1
+ 6807 25032
+ 1 25039
+ 2148 25035
+ 5 25041
= 25042 8
+ 2148 20681
+ 6833 12340
= 25044 25045
spec 22854 64 22855
spec 25046 127 25047
refl 25040
law 25049
subst 25043 25039 24943 25048 25050
spec 22854 1 22855
spec 21915 25032 25052
subst 25038 25040 24944 25051 25053
+ 127 24949
+ 6807 25055
+ 142 22681
+ 2148 25057
= 25058 12340
= 25057 1
+ 127 64
+ 1 25061
+ 142 6833
+ 5 25063
= 25064 8
spec 9722 64 9723
refl 25062
law 25067
subst 25065 25061 25032 25066 25068
spec 15329 64 20462
subst 25060 25062 25033 25069 25070
refl 25056
law 25072
subst 25059 25055 25033 25071 25073
+ 25029 1
+ 2148 143
= 25075 25076
+ 884 5
+ 25078 1
= 25079 22850
all 25080
spec 23 6807 2729
spec 25081 127 25082
spec 25077 24949 25083
subst 25031 25056 25034 25074 25084
subst 25031 25034 24944 25054 25085
+ 24942 23588
+ 25029 24292
= 25088 25075
= 24292 1
= 24292 59
subst 25091 6 3437 3504 24894
subst 25090 24956 24949 25005 25092
refl 25087
law 25094
subst 25089 23588 24949 25093 25095
= 24916 24903
= 24915 1
= 24915 1428
subst 25099 6 3437 3504 24933
subst 25098 24957 24942 24990 25100
refl 24900
law 25102
subst 25097 24841 24942 25101 25103
subst 24917 25087 25028 25096 25104
subst 24917 25028 24944 25086 25105
subst 24917 24944 24918 25027 25106
subst 24917 24918 24901 24941 25107
mp 24902 24914 25108
mp 24874 24899 25109
mp 15730 2729 25110
intro 25111
gen 25112
mp 131 2729 25113
intro 25114
dne 25115
intro 25116
intro 25117
gen 25118
gen 25119
gen 25120
mp 242 24873 25121
intro 25122
+ 5 208
= 25124 0
imp 25125 3128
imp 232 25126
all 25127
= 11665 0
imp 25129 1468
ind 232
mp 25130 25131 9211
= 9 0
nz 8
law 25134
s 18
= 25136 1
+ 17 6
= 1 25138
addS 5 1
law 25140
refl 25124
law 25142
subst 25139 25124 9 25141 25143
subst 25137 25124 0 2729 25144
mp 25133 25135 25145
intro 25146
dne 25147
intro 25148
intro 25149
gen 25150
mp 25128 25132 25151
gen 25152
mp 234 25123 25153
intro 25154
spec 16030 1 16031
spec 8016 5 25156
spec 17098 1 17099
mp 123 25158 2729
mp 202 25159 2729
mp 201 25157 25160
mp 219 25161 2729
mp 18148 18149 25162
intro 25163
dne 25164
intro 25165
intro 25166
gen 25167
gen 25168
mp 230 25155 25169
intro 25170
mp 207 23903 2729
spec 1753 1 2729
+ 648 5
= 25174 1
= 1 148
refl 150
law 25177
subst 25176 150 17 2729 25178
subst 1814 17 150 25179 3143
= 25174 143
+ 51 2708
+ 127 208
+ 142 6
= 1 25184
= 25184 1
+ 142 3437
= 25187 1
+ 51 10466
= 25189 319
refl 15325
law 25191
subst 25190 128 2708 25023 25192
+ 142 319
+ 51 143
= 25194 25195
spec 20454 51 20455
spec 25196 1 25197
subst 25188 15325 25182 25193 25198
= 25184 143
refl 25183
law 25201
subst 25200 208 319 11686 25202
subst 25186 15324 25182 25199 25203
subst 25185 25183 25182 25204 25202
+ 12482 1
+ 4510 5
= 25207 1
+ 4510 1
= 25209 25195
spec 3521 127 3522
spec 25210 1 25211
subst 25208 15325 25182 25193 25212
= 25174 13
refl 752
law 25215
subst 25214 386 12482 12525 25216
subst 25175 25206 25182 25213 25217
subst 25175 25182 25183 25205 25218
subst 25181 208 5 11081 25219
subst 25175 150 17 25180 25220
mp 8007 25173 25221
intro 25222
mp 1755 2729 25223
intro 25224
gen 25225
mp 211 25172 25226
intro 25227
dne 25228
mp 8010 2729 25229
intro 25230
= 127 128
subst 25232 0 1 9217 15113
subst 4501 25 5 2729 25233
mp 37 2729 25234
intro 25235
dne 25236
mp 8010 2729 25237
intro 25238
mp 207 25231 25239
intro 25240
dne 25241
mp 8010 2729 25242
intro 25243
gen 25244
mp 122 2729 25245
intro 25246
dne 25247
intro 25248
intro 25249
gen 25250
gen 25251
mp 226 25171 25252
intro 25253
imp 201 89
= 8 183
imp 25256 89
all 25257
imp 25258 89
imp 25255 25259
all 25260
imp 221 25261
all 25262
imp 112 89
imp 25264 1787
all 25265
ind 221
mp 112 2729 9150
intro 25268
dne 25269
intro 25270
gen 25271
mp 25266 25267 25272
spec 190 1 2729
spec 189 17 25274
spec 24836 1 2729
imp 722 8899
spec 190 17 2729
spec 25277 1 25278
mp 136 25279 2729
subst 8871 208 5 11081 25280
mp 8010 2729 25281
intro 25282
mp 375 25276 25283
mp 367 25275 25284
subst 24279 208 5 11081 25285
mp 7913 2729 25286
intro 25287
gen 25288
mp 211 25172 25289
intro 25290
dne 25291
mp 25259 2729 25292
intro 25293
spec 112 6 2729
subst 24213 0 1 9217 25295
mp 25259 2729 25296
intro 25297
mp 207 25294 25298
intro 25299
dne 25300
intro 25301
gen 25302
intro 25303
gen 25304
mp 25263 25273 25305
mp 222 25254 25306
intro 25307
imp 3128 89
imp 12848 89
all 25310
imp 25311 89
imp 25309 25312
imp 213 25313
all 25314
imp 3129 89
all 25316
imp 25317 89
imp 1481 25318
ind 213
dne 13736
intro 25321
mp 25319 25320 25322
= 208 208
spec 25310 1 2729
mp 25324 25325 3137
intro 25326
intro 25327
intro 25328
gen 25329
mp 25315 25323 25330
mp 214 25308 25331
intro 25332
mp 201 25157 2729
spec 124 5 12911
subst 1777 5 1 2729 5324
mp 7960 25335 25336
mp 219 25334 25337
mp 18148 18149 25338
intro 25339
intro 25340
gen 25341
gen 25342
mp 205 25333 25343
intro 25344
nz 1
law 25346
= 25124 3488
+ 1 6
= 25349 11665
= 6 0
imp 25350 25351
+ 1 183
= 25353 13
= 183 5
imp 25354 25355
all 25356
spec 46 208 2729
spec 25357 0 25358
spec 25352 5 25359
= 25138 1
= 1 3490
refl 3488
law 25363
subst 25362 3488 5 3494 25364
subst 22438 5 3488 25365 2729
+ 17 3437
= 25367 1
+ 17 319
= 25369 22447
spec 20304 51 20305
spec 25370 1 25371
subst 25368 3519 22435 22445 25372
= 25138 25
subst 25374 208 319 11686 25143
subst 25361 21438 22435 25373 25375
subst 25361 22435 7 22457 25376
subst 25361 7 3488 25366 25377
mp 25348 25360 25378
mp 3128 25347 25379
mp 89 2729 25380
intro 25381
gen 25382
mp 194 2729 25383
intro 25384
dne 25385
intro 25386
gen 25387
mp 197 25345 25388
intro 25389
spec 8934 1 2729
+ 386 5
= 25392 208
= 1 150
refl 25
law 25395
subst 25394 25 5 2729 25396
subst 1777 5 25 25397 5324
= 25392 1
+ 51 42
s 25
s 150
= 1 25402
= 25402 1
+ 42 51
+ 10090 51
= 25406 1
+ 1 3439
spec 21439 17 21441
+ 1 3485
+ 5 12510
= 25411 8
refl 25410
law 25413
subst 25412 3485 3439 15300 25414
+ 10090 1
= 25416 20302
spec 22 17 20066
spec 25417 51 25418
subst 25407 25410 25408 25415 25419
subst 25407 25408 25400 25409 25420
s 42
= 1 25406
+ 42 0
s 25424
+ 10090 0
s 25426
= 25427 208
add0 42
law 25429
refl 25425
law 25431
subst 25428 25424 42 25430 25432
addS 42 0
law 25434
subst 25407 25425 25422 25433 25435
refl 25405
law 25437
subst 25423 25405 25422 25436 25438
= 25402 208
refl 25401
law 25441
subst 25440 25 42 10127 25442
subst 25404 25422 25405 25439 25443
subst 25404 25405 25400 25421 25444
subst 25403 25401 25400 25445 25442
+ 12482 5
= 25447 1
+ 51 150
= 25449 319
refl 22447
law 25451
subst 25450 25 42 10127 25452
= 25206 15325
spec 3521 17 3522
spec 25454 1 25455
subst 25448 22447 25400 25453 25456
= 25392 13
refl 184
law 25459
subst 25458 183 3439 15313 25460
subst 25399 22446 25400 25457 25461
subst 25399 25400 25401 25446 25462
subst 25393 25 5 25398 25463
mp 185 25391 25464
intro 25465
mp 8936 2729 25466
intro 25467
gen 25468
mp 122 2729 25469
intro 25470
dne 25471
intro 25472
gen 25473
gen 25474
mp 191 25390 25475
intro 25476
spec 145 1 2729
+ 128 5
= 25479 18
= 10601 128
= 10466 127
imp 25481 25482
= 17646 8
= 17645 5
imp 25484 25485
all 25486
spec 40 128 2729
spec 25487 17 25488
spec 25483 5 25489
+ 10466 17
= 25491 1
+ 1 10090
+ 148 5
= 1 25494
= 25494 1
+ 10385 5
= 25497 1
+ 5 2708
spec 32 127 20320
+ 17 10466
= 25501 25
refl 20302
law 25503
subst 25502 128 2708 25023 25504
+ 10385 1
+ 17 143
= 25506 25507
spec 20024 127 20025
spec 25508 1 25509
subst 25498 20302 25499 25505 25510
subst 25498 25499 25493 25500 25511
= 25494 13
refl 174
law 25514
subst 25513 150 10090 10410 25515
subst 25496 25416 25493 25512 25516
subst 25495 174 25493 25517 25515
+ 2708 5
+ 3196 17
= 25520 1
+ 1 150
+ 5 148
= 25523 8
refl 25522
law 25525
subst 25524 150 10090 10410 25526
+ 3196 1
= 25528 15328
spec 22 127 20066
spec 25529 5 25530
subst 25521 25522 25493 25527 25531
= 25491 42
refl 25479
law 25534
subst 25533 128 2708 25023 25535
subst 25492 25519 25493 25532 25536
subst 25492 25493 174 25518 25537
subst 25492 174 18 2729 25538
mp 25480 25490 25539
mp 129 25478 25540
intro 25541
mp 147 2729 25542
intro 25543
gen 25544
mp 177 2729 25545
intro 25546
dne 25547
intro 25548
gen 25549
gen 25550
gen 25551
mp 182 25477 25552
intro 25553
= 12424 161
imp 25555 89
all 25556
imp 25557 89
= 12436 1138
imp 25559 89
all 25560
imp 25561 89
+ 6807 1428
+ 1138 25563
= 25564 161
spec 25560 25563 2729
+ 2148 64
+ 5066 25567
= 25568 1058
= 1 5981
refl 562
law 25571
subst 25570 562 142 2729 25572
subst 8470 142 562 25573 9056
* 5981 5
+ 2148 25575
+ 5066 25576
* 5981 1
= 25577 25578
= 1 10466
refl 128
law 25581
subst 25580 128 17 2729 25582
subst 1814 17 128 25583 3143
= 25577 1
+ 6807 884
+ 4394 25586
+ 64 25587
* 562 128
* 5981 10466
= 1 25590
= 25590 1
+ 5 282
* 25593 2708
+ 17 599
* 25595 3196
= 25596 1
+ 64 6807
+ 4394 884
+ 25598 25599
+ 6833 2148
+ 937 7531
+ 25601 25602
= 25603 1
+ 6807 25599
+ 64 25605
+ 2148 25602
+ 6833 25607
= 25608 20681
+ 2148 19996
+ 937 12340
= 25610 25611
spec 22854 4394 22855
spec 25612 884 25613
refl 25606
law 25615
subst 25609 25605 25587 25614 25616
+ 25601 1
= 25618 25045
spec 20791 6807 20792
spec 25619 25599 25620
subst 25604 25606 25588 25617 25621
* 5 2708
* 282 2708
+ 25623 25624
* 17 3196
* 599 3196
+ 25626 25627
= 25628 1
+ 25598 25624
+ 25601 25627
= 25631 25618
= 25627 1
+ 1283 1138
+ 7677 5066
= 25635 1
+ 4394 1138
+ 937 5066
= 25638 19996
spec 3453 127 3454
refl 25637
law 25641
subst 25639 1138 884 25640 25642
+ 1 5066
= 25635 25644
refl 25634
law 25646
subst 25645 1283 4394 20518 25647
subst 25636 25637 25599 25643 25648
* 599 8
+ 7677 1554
= 25650 25651
spec 3473 1 3474
spec 25652 127 25653
subst 25633 25634 25599 25649 25654
refl 25630
law 25656
subst 25632 25624 25599 25655 25657
+ 1 25627
= 25628 25659
= 25626 1
+ 59 6807
+ 69 2148
= 25663 12341
refl 25662
law 25665
subst 25664 59 64 6846 25666
spec 20131 1 20132
spec 72 127 25668
subst 25661 25662 25598 25667 25669
refl 25625
law 25671
subst 25660 25623 25598 25670 25672
subst 25629 25630 25600 25658 25673
* 25595 1
+ 70 1554
= 25675 25676
* 150 1
+ 341 59
= 25678 25679
all 25680
spec 80 5 2729
spec 25681 282 25682
spec 25677 2708 25683
subst 25597 25625 25600 25674 25684
subst 25597 25600 25588 25622 25685
* 25593 128
* 25595 10466
= 25688 25675
refl 25687
law 25690
subst 25689 128 2708 25023 25691
* 1 10466
= 25590 25693
spec 3399 5 3400
refl 25589
law 25696
subst 25694 562 25593 25695 25697
subst 25592 25687 25594 25692 25698
subst 25592 25594 25588 25686 25699
subst 25591 25589 25588 25700 25697
+ 4394 6807
+ 64 25702
+ 884 25703
+ 937 2148
+ 6833 25705
+ 7531 25706
= 25707 1
+ 884 25702
+ 64 25709
+ 7531 25705
+ 6833 25711
= 25712 20681
= 25711 1
+ 884 6807
+ 4394 25715
+ 7531 2148
+ 937 25717
= 25718 19996
+ 7531 1
+ 1 7531
= 25720 25721
spec 15 884 2729
spec 25722 6807 25723
refl 25716
law 25725
subst 25719 25715 25586 25724 25726
+ 7531 19996
+ 937 25720
= 25728 25729
+ 7628 8
+ 7628 1
+ 5 25732
= 25731 25733
all 25734
spec 34 884 2729
spec 25735 4394 25736
spec 25730 6807 25737
subst 25714 25716 25587 25727 25738
refl 25710
law 25740
subst 25713 25709 25587 25739 25741
+ 7531 20681
+ 6833 25720
= 25743 25744
spec 25735 64 25736
spec 25745 25702 25746
subst 25708 25710 25588 25742 25747
* 562 1
+ 6807 25749
+ 884 25750
+ 7531 25576
= 25752 25720
= 25576 1
+ 64 4394
+ 6807 25755
+ 6833 937
+ 2148 25757
= 25758 1
+ 6807 4394
+ 64 25760
+ 2148 937
+ 6833 25762
= 25763 20681
spec 12342 4394 12343
refl 25761
law 25766
subst 25764 25760 25702 25765 25767
spec 25046 4394 25047
subst 25759 25761 25703 25768 25769
= 25576 12340
= 25575 1
* 25593 1
* 25595 5
= 25774 1
+ 59 1283
+ 69 7677
= 25777 1
+ 64 1283
+ 6833 7677
= 25780 20681
refl 25779
law 25782
subst 25781 1283 4394 20518 25783
= 25777 10862
refl 25776
law 25786
subst 25785 59 64 6846 25787
subst 25778 25779 25755 25784 25788
spec 25677 1 25683
subst 25775 25776 25755 25789 25790
= 25575 64
refl 25749
law 25793
subst 25792 562 25593 25695 25794
subst 25772 25773 25755 25791 25795
refl 25750
law 25797
subst 25771 25749 25755 25796 25798
subst 25754 25756 25703 25770 25799
refl 25751
law 25801
subst 25753 25750 25703 25800 25802
+ 1 25576
= 25577 25804
+ 1138 25750
refl 25806
law 25807
subst 25805 1138 884 25640 25808
subst 25585 25751 25704 25803 25809
subst 25585 25704 25588 25748 25810
subst 25585 25588 25589 25701 25811
subst 25579 128 17 25584 25812
subst 25569 562 142 25574 25813
mp 25565 25566 25814
intro 25815
mp 25562 2729 25816
intro 25817
gen 25818
mp 131 2729 25819
intro 25820
dne 25821
mp 25558 2729 25822
intro 25823
gen 25824
mp 146 2729 25825
intro 25826
dne 25827
intro 25828
intro 25829
gen 25830
gen 25831
gen 25832
gen 25833
mp 173 25554 25834
intro 25835
+ 15275 1
= 25837 148
imp 25838 89
all 25839
imp 25840 89
+ 1141 1
= 25842 15275
imp 25843 89
all 25844
imp 25845 89
+ 15275 8
= 25847 148
spec 25844 8 2729
+ 1141 18
= 25850 2708
+ 5981 1
= 25850 25852
= 25850 1
+ 5 15320
+ 1 25855
+ 562 128
+ 5981 10466
= 1 25858
= 25858 1
+ 25593 2708
+ 25595 3196
= 25862 1
+ 1 15320
+ 5 25864
spec 32 15320 20320
+ 282 2708
+ 5 25867
+ 599 3196
+ 17 25869
= 25870 25
= 25869 1
+ 1 15275
+ 5 1141
= 25874 8
spec 3399 127 3400
refl 25873
law 25877
subst 25875 15275 15320 25876 25878
+ 606 8
+ 5 2248
= 25880 25881
all 25882
spec 34 282 2729
spec 25883 1 25884
spec 10081 127 25885
subst 25872 25873 25864 25879 25886
refl 25868
law 25888
subst 25871 25867 25864 25887 25889
+ 25595 1
+ 17 1503
= 25891 25892
spec 20024 282 20025
spec 25893 2708 25894
subst 25863 25868 25865 25890 25895
subst 25863 25865 25856 25866 25896
+ 25593 128
+ 25595 10466
= 25899 25891
refl 25898
law 25901
subst 25900 128 2708 25023 25902
+ 1 10466
= 25858 25904
refl 25857
law 25906
subst 25905 562 25593 25695 25907
subst 25860 25898 25861 25903 25908
subst 25860 25861 25856 25897 25909
subst 25859 25857 25856 25910 25907
+ 15320 13
+ 142 599
+ 25913 10538
= 25914 1
+ 1 25593
+ 127 25916
+ 5 25595
+ 142 25918
= 25919 1
+ 127 25593
+ 1 25921
+ 142 25595
+ 5 25923
= 25924 8
+ 142 25
= 25926 25507
spec 20454 5 20455
spec 25927 282 25928
refl 25922
law 25930
subst 25925 25921 25855 25929 25931
spec 15329 25593 20462
subst 25920 25922 25856 25932 25933
+ 282 13
+ 127 25935
+ 599 10538
+ 142 25937
= 25938 143
= 25937 1
+ 1 562
+ 5 5981
= 25942 8
refl 25941
law 25944
subst 25943 562 25593 25695 25945
spec 10081 5 25885
subst 25940 25941 25916 25946 25947
refl 25936
law 25949
subst 25939 25935 25916 25948 25950
+ 25913 1
+ 142 1503
= 25952 25953
= 10612 20451
all 25955
spec 23 127 2729
spec 25956 282 25957
spec 25954 13 25958
subst 25915 25936 25917 25951 25959
subst 25915 25917 25856 25934 25960
+ 15320 8
+ 25913 18
= 25963 25952
refl 25962
law 25965
subst 25964 8 13 10564 25966
+ 1 18
= 25850 25968
refl 25847
law 25970
subst 25969 15275 15320 25876 25971
subst 25854 25962 25912 25967 25972
subst 25854 25912 25856 25961 25973
subst 25854 25856 25857 25911 25974
subst 25853 128 17 25584 25975
subst 25851 562 142 25574 25976
mp 25848 25849 25977
intro 25978
mp 25846 2729 25979
intro 25980
gen 25981
mp 131 2729 25982
intro 25983
dne 25984
mp 25841 2729 25985
intro 25986
gen 25987
mp 146 2729 25988
intro 25989
dne 25990
intro 25991
intro 25992
gen 25993
gen 25994
gen 25995
gen 25996
mp 160 25836 25997
intro 25998
= 15327 17
spec 8917 8 2729
+ 282 18
= 26002 1
= 26002 13
= 1 17645
subst 26005 10466 127 2729 17763
subst 3339 127 10466 26006 3341
+ 1 3196
+ 17645 5
= 1 26009
= 26009 1
+ 3346 5
= 26012 1
+ 5 9043
spec 32 142 20320
+ 17 562
= 26016 25
spec 4542 1 4543
refl 15328
law 26019
subst 26017 143 9043 26018 26020
+ 3346 1
+ 17 1344
= 26022 26023
spec 20024 142 20025
spec 26024 1 26025
subst 26013 15328 26014 26021 26026
subst 26013 26014 26008 26015 26027
= 26009 13
spec 4542 5 4543
refl 10601
law 26031
subst 26029 10466 3196 26030 26032
subst 26011 25528 26008 26028 26033
subst 26010 10601 26008 26034 26032
+ 142 13
+ 282 10538
= 26037 1
+ 5 17645
= 26039 8
refl 25904
law 26041
subst 26040 10466 3196 26030 26042
spec 10082 1 10083
spec 20453 5 26044
subst 26038 25904 26008 26043 26045
= 26002 1344
refl 15327
law 26048
subst 26047 8 13 10564 26049
subst 26003 26036 26008 26046 26050
subst 26003 26008 10601 26035 26051
subst 26004 10466 127 26007 26052
subst 26003 128 17 25584 26053
mp 26000 26001 26054
intro 26055
mp 8919 2729 26056
intro 26057
gen 26058
mp 131 2729 26059
intro 26060
dne 26061
mp 1329 2729 26062
intro 26063
gen 26064
mp 131 2729 26065
intro 26066
dne 26067
intro 26068
intro 26069
gen 26070
gen 26071
gen 26072
mp 141 25999 26073
intro 26074
= 3488 1
spec 121 0 2729
= 3490 1
subst 26078 5 1 2729 3494
mp 26076 26077 26079
intro 26080
intro 26081
gen 26082
gen 26083
mp 126 26075 26084
intro 26085
= 11660 208
spec 115 51 2729
subst 3135 208 319 11686 3137
subst 11664 319 208 26089 11662
mp 26087 26088 26090
intro 26091
gen 26092
mp 118 26086 26093
intro 26094
spec 110 1 2729
mp 3 26096 8603
intro 26097
gen 26098
mp 113 26095 26099
intro 26100
= 11665 1
spec 105 0 2729
mp 26102 26103 11669
intro 26104
gen 26105
mp 108 26101 26106
intro 26107
= 12747 0
spec 100 0 2729
mp 26109 26110 12796
intro 26111
gen 26112
mp 103 26108 26113
intro 26114
spec 95 1 2729
mp 56 26116 11584
intro 26117
gen 26118
mp 98 26115 26119
intro 26120
spec 90 51 2729
mp 53 26122 20175
intro 26123
gen 26124
mp 93 26121 26125
intro 26126
* 69 208
* 17 236
= 26128 26129
imp 84 26130
all 26131
* 59 0
* 5 12747
= 26133 26134
ind 84
* 69 0
= 26137 1
= 8392 70
= 1 1714
refl 12747
law 26141
subst 26140 12747 0 12796 26142
refl 1714
law 26144
subst 26139 0 12747 26143 26145
= 1 8392
mul0 5
law 26148
subst 26147 1714 0 26149 26145
subst 2960 1714 26134 26146 26150
mul0 59
law 26152
subst 26138 0 26134 26151 26153
mp 26135 26136 26154
* 436 6
= 26156 1
+ 82 69
* 436 5
+ 26159 436
= 26160 1
+ 83 69
+ 23069 436
= 26163 1
+ 59 5
* 17 26165
+ 69 17
* 127 26167
= 26168 341
= 1 24921
mulS 5 1
law 26171
refl 236
law 26173
subst 26170 236 26165 26172 26174
refl 26166
law 26176
subst 26169 26165 236 26175 26177
= 1 26168
* 127 1800
+ 23069 341
= 26180 26181
spec 20856 59 20857
spec 26182 5 26183
subst 26179 26166 26162 26184 26177
subst 26164 26166 26129 26178 26185
= 26160 22248
refl 26158
law 26188
subst 26187 82 83 2729 26189
subst 26161 26162 26129 26186 26190
mulS 69 1
law 26192
subst 26157 26158 26129 26191 26193
intro 26194
gen 26195
mp 26132 26155 26196
gen 26197
gen 26198
mp 87 26127 26199
intro 26200
* 2347 5
= 26202 1
* 1 18
* 5 2347
= 26205 1
+ 1379 64
+ 6807 6833
= 26208 1
+ 70 64
+ 163 6833
= 26211 8352
spec 66 1 2729
spec 65 5 26213
refl 26210
law 26215
subst 26212 64 59 26214 26216
= 26208 24999
spec 65 17 26213
refl 26207
law 26220
subst 26218 1379 70 26219 26221
subst 26209 26210 77 26217 26222
* 5 128
+ 6807 59
= 26224 26225
spec 73 17 20167
spec 26226 5 26227
subst 26206 26207 77 26223 26228
* 2347 1
* 1 2347
= 26230 26231
spec 66 18 2729
spec 26232 1 26233
subst 26203 26204 77 26229 26234
gen 26235
gen 26236
gen 26237
mp 81 26201 26238
intro 26239
* 17 25124
+ 69 235
= 26241 26242
imp 72 26243
all 26244
* 5 11665
+ 59 1714
= 26246 26247
ind 72
* 17 3488
= 26250 1
= 69 1
+ 59 0
+ 69 0
= 26254 1800
refl 26253
law 26256
subst 26255 0 1714 26150 26257
= 1 26254
add0 59
law 26260
subst 26259 26253 59 26261 26257
subst 26252 26253 26247 26258 26262
= 26250 70
refl 26246
law 26265
subst 26264 11665 1 11669 26266
subst 26251 59 26247 26263 26267
mp 26248 26249 26268
* 127 25138
= 26270 1
* 17 9
* 127 25136
= 26273 1
+ 68 17
* 127 18
+ 26276 127
= 26277 1
+ 71 17
+ 436 163
+ 26280 127
= 26281 1
+ 70 17
+ 69 26283
+ 163 127
+ 436 26285
= 26286 1994
mulS 17 1
law 26288
subst 24842 235 26283 26289 24844
refl 26284
law 26291
subst 26287 26283 235 26290 26292
+ 26280 1
+ 436 8352
= 26294 26295
+ 8656 1
+ 2025 8
= 26297 26298
all 26299
spec 23 69 2729
spec 26300 70 26301
spec 26296 17 26302
subst 26282 26284 26242 26293 26303
= 26277 2708
refl 26275
law 26306
subst 26305 68 71 2729 26307
subst 26278 26279 26242 26304 26308
mulS 17 8
law 26310
subst 26274 26275 26242 26309 26311
= 26270 341
refl 26241
law 26314
subst 26313 25124 9 25141 26315
subst 26271 26272 26242 26312 26316
intro 26317
gen 26318
mp 26245 26269 26319
gen 26320
gen 26321
mp 75 26240 26322
intro 26323
= 236 23921
imp 65 26325
all 26326
= 12747 48
ind 65
= 1714 1
subst 13019 48 0 13018 13021
subst 26330 0 48 26331 12796
mp 26328 26329 26332
= 24921 1
= 26167 1
+ 64 5
* 6 17
= 1 26337
spec 62 1 2729
spec 61 5 26339
refl 23921
law 26341
subst 26338 23921 26336 26340 26342
= 26167 42
refl 26165
law 26345
subst 26344 59 64 2729 26346
subst 26335 26336 23921 26343 26347
subst 26334 26165 23921 26348 26172
intro 26349
gen 26350
mp 26327 26333 26351
gen 26352
mp 67 26324 26353
intro 26354
* 6 208
+ 236 208
= 26356 26357
imp 61 26358
all 26359
+ 12747 0
= 24039 26361
ind 61
= 24043 1
+ 1714 0
= 1 26365
add0 12747
law 26367
refl 26361
law 26369
subst 26366 26361 12747 26368 26370
subst 2960 12747 26361 26371 26143
subst 26364 0 26361 26372 24047
mp 26362 26363 26373
* 183 6
= 26375 1
+ 8949 183
= 26377 1
+ 60 6
+ 69 5
+ 26380 183
= 26381 1
+ 60 5
s 26383
+ 26380 17
s 26385
= 26386 1
+ 26165 1
s 26388
+ 26167 5
s 26390
= 26391 1
+ 26165 208
+ 26167 6
= 26394 25349
refl 26393
law 26396
subst 26395 26165 236 26175 26397
= 1 26394
addS 26165 1
law 26400
subst 26399 26393 26389 26401 26397
subst 26392 26393 26357 26398 26402
= 26386 208
+ 26380 1
+ 1800 5
= 26405 26406
+ 532 1
+ 1994 5
= 26408 26409
all 26410
spec 29 59 2729
spec 26411 1 26412
spec 26407 5 26413
refl 26384
law 26415
subst 26404 26383 26388 26414 26416
subst 26387 26389 26357 26403 26417
addS 60 5
law 26419
subst 26382 26384 26357 26418 26420
= 26377 25353
subst 26422 58 60 2729 24167
subst 26378 26379 26357 26421 26423
mulS 6 1
law 26425
subst 26376 24165 26357 26424 26426
intro 26427
gen 26428
mp 26360 26374 26429
gen 26430
mp 63 26355 26431
intro 26432
* 51 208
= 26434 208
imp 56 26435
all 26436
* 51 0
= 26438 0
ind 56
mul0 51
law 26441
mp 26439 26440 26442
* 51 6
= 26444 1
+ 55 51
+ 248 51
= 26447 1
+ 55 0
s 26449
+ 248 0
s 26451
= 26452 1
subst 11679 55 1 2729 11681
= 26452 208
add0 55
law 26456
refl 26450
law 26458
subst 26455 26449 55 26457 26459
subst 26453 11651 208 26454 26460
addS 55 0
law 26462
subst 26448 26450 208 26461 26463
mulS 51 1
law 26465
subst 26445 26446 208 26464 26466
intro 26467
gen 26468
mp 26437 26443 26469
mp 57 26433 26470
intro 26471
= 20115 1
+ 12747 1
+ 1714 5
= 26475 1
= 26475 13
refl 26474
law 26478
subst 26477 12747 0 12796 26479
subst 26476 2 1 8603 26480
mulS 1 0
law 26482
subst 26473 26474 1 26481 26483
gen 26484
mp 54 26472 26485
intro 26486
* 0 208
= 26488 0
imp 49 26489
all 26490
* 0 0
= 26492 0
ind 49
mul0 0
law 26495
mp 26493 26494 26496
* 0 6
= 26498 1
+ 48 0
+ 8606 0
= 26501 1
add0 48
law 26503
subst 26502 48 0 2729 26504
mulS 0 1
law 26506
subst 26499 26500 0 26505 26507
intro 26508
gen 26509
mp 26491 26497 26510
mp 50 26487 26511
intro 26512
= 128 25
imp 26514 15730
= 143 8
imp 26516 8675
all 26517
spec 40 17 2729
spec 26518 5 26519
spec 26515 1 26520
= 150 1
= 10090 1
spec 14 5 11661
subst 26523 13 8 26524 2729
subst 26522 42 8 26525 10127
mp 36 26521 26526
intro 26527
gen 26528
gen 26529
gen 26530
mp 47 26513 26531
intro 26532
+ 17 208
= 26534 25124
imp 26535 37
imp 38 26536
all 26537
= 3488 11665
imp 26539 119
ind 38
subst 26078 11665 1 11669 2729
subst 2040 3488 1 26542 25365
intro 26543
mp 26540 26541 26544
= 25401 9
inj 25 8
law 26547
+ 127 6
= 26549 1
subst 26550 25124 9 25141 2729
= 1 26549
addS 17 1
law 26553
refl 26534
law 26555
subst 26552 26534 25401 26554 26556
subst 25404 26534 9 26551 26557
mp 26546 26548 26558
mp 36 2729 26559
intro 26560
intro 26561
gen 26562
mp 26538 26545 26563
gen 26564
gen 26565
mp 41 26533 26566
intro 26567
+ 127 18
= 26569 1
+ 2347 5
= 26571 1
+ 10538 1
+ 10665 1
= 26574 20708
spec 20024 17 20025
spec 26575 1 26576
= 26571 13
spec 10125 5 10126
refl 19
law 26580
subst 26578 18 10538 26579 26581
subst 26572 26573 31 26577 26582
= 1 26571
+ 2347 1
= 26585 20707
spec 15344 5 15345
spec 26586 1 26587
subst 26584 19 20 26588 26581
subst 26570 19 31 26583 26589
gen 26590
gen 26591
gen 26592
mp 35 26568 26593
intro 26594
+ 17 13
+ 150 17
= 1 26597
spec 15344 1 15345
spec 20023 5 26599
refl 26
law 26601
subst 26598 26 26596 26600 26602
= 26569 128
refl 20
law 26605
subst 26604 8 13 10564 26606
subst 26570 26596 26 26603 26607
subst 26572 20 26 26608 26588
gen 26609
gen 26610
gen 26611
mp 30 26595 26612
intro 26613
+ 18 208
+ 17 25124
= 26615 26616
imp 21 26617
all 26618
+ 8 0
+ 5 11665
= 26620 26621
ind 21
+ 18 0
= 26624 1
= 18 25
= 1 3488
refl 11665
law 26628
subst 26627 11665 1 11669 26629
refl 8
law 26631
subst 26626 1 11665 26630 26632
add0 8
law 26634
subst 26625 8 26621 26633 26635
mp 26622 26623 26636
+ 2347 6
= 26638 1
s 19
s 26571
= 26641 1
s 20
s 26569
= 26644 1
+ 17 9
+ 127 25136
= 26647 128
refl 26646
law 26649
subst 26648 9 25124 25144 26650
= 1 26647
addS 17 8
law 26653
subst 26652 26646 26643 26654 26650
subst 26645 26646 26616 26651 26655
= 26641 208
refl 26640
law 26658
subst 26657 19 20 2729 26659
subst 26642 26643 26616 26656 26660
addS 18 1
law 26662
subst 26639 26640 26616 26661 26663
intro 26664
gen 26665
mp 26619 26637 26666
gen 26667
gen 26668
mp 24 26614 26669
intro 26670
= 25124 22430
imp 14 26672
all 26673
= 11665 2
ind 14
= 1 10602
refl 2
law 26678
subst 26677 2 1 8603 26679
subst 26076 1 2 26680 11669
mp 26675 26676 26681
s 13
= 1 22433
spec 11 1 2729
spec 10 5 26685
subst 26684 22430 26683 26686 22463
= 25136 208
refl 9
law 26689
subst 26688 8 13 2729 26690
subst 25137 26683 22430 26687 26691
subst 25361 9 22430 26692 25141
intro 26693
gen 26694
mp 26674 26682 26695
gen 26696
mp 16 26671 26697
intro 26698
+ 6 208
s 25124
= 26700 26701
imp 10 26702
all 26703
+ 208 0
= 26705 11666
ind 10
+ 6 0
= 26708 1
subst 12848 1 11665 26630 3137
add0 208
law 26711
subst 26709 208 11666 26710 26712
mp 26706 26707 26713
+ 183 6
= 26715 1
s 7
s 22436
= 26718 1
s 9
s 25136
= 26721 208
refl 26720
law 26723
subst 26722 9 25124 25144 26724
= 26718 208
refl 26717
law 26727
subst 26726 7 9 2729 26728
subst 26719 26720 26701 26725 26729
addS 6 1
law 26731
subst 26716 26717 26701 26730 26732
intro 26733
gen 26734
mp 26704 26714 26735
gen 26736
mp 12 26699 26737
intro 26738
+ 0 208
= 26740 208
imp 3 26741
all 26742
+ 0 0
= 26744 0
ind 3
add0 0
law 26747
mp 26745 26746 26748
+ 0 6
= 26750 1
s 2
s 10602
= 26753 208
refl 26752
law 26755
subst 26754 2 1 2729 26756
addS 0 1
law 26758
subst 26751 26752 208 26757 26759
intro 26760
gen 26761
mp 26743 26749 26762
mp 4 26739 26763"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n4 = 0)) → ((((n1 = 0) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n1 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (Nat.succ n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = 0)) → ((((n3 = 0) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n3 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n3) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (Nat.succ n6)) → False)) → False) → False)) → False)) → False)) → False) → ((((n2 = 0) → (n5 = (Nat.succ 0))) → ((((((n2 = 0) → False) → ((n4 = 0) → (n5 = 0))) → ((((n2 = 0) → False) → (((n4 = 0) → False) → ((n5 + n2) = (Nat.succ (n2 * n4))))) → False)) → False) → False)) → False))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((((n1 = 0) → (n4 = 0)) ∧ (((n1 = 0) → False) → (∃ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n1 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) ∧ (n4 = (Nat.succ n6)))))) → ((((n3 = 0) → (n5 = 0)) ∧ (((n3 = 0) → False) → (∃ n6 : Nat, ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n3 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n3))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n3 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) ∧ (n5 = (Nat.succ n6)))))) → (((n2 = 0) → (n5 = (Nat.succ 0))) ∧ ((((n2 = 0) → False) → ((n4 = 0) → (n5 = 0))) ∧ (((n2 = 0) → False) → (((n4 = 0) → False) → ((n5 + n2) = (Nat.succ (n2 * n4)))))))))))))))))) :=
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
