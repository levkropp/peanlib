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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n5
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 48
* 68 4
+ 31 69
* 68 2
+ 48 71
= 70 72
imp 73 8
all 74
imp 75 8
imp 76 8
all 77
imp 78 8
imp 79 8
imp 67 80
imp 81 8
s 29
+ 83 2
s 22
* 85 31
s 86
= 84 87
imp 88 8
all 89
imp 90 8
* 2 87
+ 92 29
= 38 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 91 98
imp 99 8
imp 82 100
imp 82 8
= 30 87
imp 103 8
all 104
imp 105 8
+ 92 4
= 38 107
imp 108 8
all 109
imp 110 8
imp 111 8
imp 106 112
imp 113 8
imp 102 114
imp 115 8
imp 101 116
imp 117 8
imp 47 118
imp 28 119
all 120
all 121
s 38
+ 123 2
s 31
* 125 4
s 126
= 124 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 38
= 12 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
imp 140 8
imp 122 141
imp 142 8
imp 143 8
imp 21 144
imp 145 8
imp 146 8
all 147
imp 148 8
imp 149 8
all 150
imp 151 8
imp 152 8
all 153
imp 154 8
all 155
s 68
* 157 4
+ 31 158
* 157 2
+ 68 160
= 159 161
imp 162 8
all 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 168 8
imp 67 169
imp 170 8
imp 171 100
imp 171 8
imp 173 114
imp 174 8
imp 172 175
imp 176 8
imp 47 177
imp 28 178
all 179
all 180
imp 181 141
imp 182 8
imp 183 8
imp 21 184
imp 185 8
imp 186 8
all 187
imp 188 8
imp 189 8
all 190
imp 191 8
imp 192 8
all 193
imp 194 8
all 195
s 157
s 197
* 198 4
+ 31 199
* 198 2
+ 197 201
= 200 202
imp 203 8
all 204
imp 205 8
imp 206 8
all 207
imp 208 8
imp 209 8
imp 67 210
imp 211 8
imp 212 100
imp 212 8
imp 214 114
imp 215 8
imp 213 216
imp 217 8
imp 47 218
imp 28 219
all 220
all 221
imp 222 141
imp 223 8
imp 224 8
imp 21 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 230 8
all 231
imp 232 8
imp 233 8
all 234
imp 235 8
all 236
imp 237 8
imp 196 238
imp 239 8
imp 240 8
imp 156 241
imp 242 8"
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
s 51
+ 266 1
= 267 17
imp 268 89
all 269
imp 270 89
= 59 127
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 17
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
s 266
* 285 5
+ 127 286
* 285 1
+ 266 288
= 287 289
imp 290 89
all 291
imp 292 89
imp 293 89
all 294
imp 295 89
imp 296 89
imp 284 297
imp 298 89
s 6
+ 300 1
s 183
* 302 127
s 303
= 301 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 6
= 142 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
imp 299 317
imp 299 89
= 7 304
imp 320 89
all 321
imp 322 89
+ 309 5
= 142 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 323 329
imp 330 89
imp 319 331
imp 332 89
imp 318 333
imp 334 89
imp 265 335
imp 250 336
all 337
all 338
imp 246 89
imp 339 340
imp 341 89
imp 342 89
imp 246 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 348 89
all 349
imp 350 89
= 267 233
imp 352 89
all 353
imp 354 89
+ 238 51
= 17 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
* 183 5
s 364
+ 365 1
= 366 304
imp 367 89
all 368
imp 369 89
+ 309 364
= 142 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 370 376
imp 377 89
imp 265 378
imp 250 379
all 380
all 381
imp 363 89
imp 382 383
imp 384 89
imp 385 89
imp 363 386
imp 387 89
imp 388 89
all 389
imp 390 89
imp 391 89
all 392
imp 393 89
= 231 6
imp 395 89
all 396
imp 397 89
all 398
= 231 17
imp 400 89
all 401
imp 402 89
= 231 5
imp 404 89
all 405
imp 406 89
= 231 69
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
* 127 1
= 416 17
imp 417 89
all 418
imp 419 89
= 416 69
imp 421 89
all 422
imp 423 89
imp 420 424
all 425
all 426
all 427
imp 188 123
all 429
all 430
= 25 69
imp 432 89
all 433
imp 434 89
imp 407 435
all 436
all 437
= 8 127
imp 439 89
all 440
imp 441 89
= 59 17
imp 443 89
all 444
imp 445 89
imp 442 446
imp 407 447
all 448
imp 136 89
imp 449 450
imp 451 89
imp 452 89
imp 407 453
imp 454 89
imp 455 89
all 456
imp 457 89
all 458
all 459
s 127
= 7 461
imp 462 89
all 463
imp 464 89
* 461 1
+ 466 5
= 467 17
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
imp 474 89
all 475
imp 476 89
all 477
all 478
* 252 1
+ 480 5
= 481 142
imp 482 89
all 483
imp 484 89
imp 485 89
imp 256 486
imp 487 89
imp 488 265
all 489
all 490
all 491
all 492
imp 265 89
all 494
imp 495 89
all 496
all 497
all 498
imp 407 212
all 500
* 5 5
* 5 502
s 503
= 58 504
imp 505 89
all 506
imp 507 89
imp 407 508
all 509
* 127 17
* 511 59
* 163 70
= 512 513
all 514
all 515
all 516
all 517
= 231 142
imp 519 89
all 520
imp 521 89
= 8 142
imp 523 89
all 524
imp 525 89
v n5
= 59 527
imp 528 89
all 529
imp 530 89
imp 526 531
imp 407 532
all 533
= 25 127
imp 535 89
all 536
imp 537 89
= 7 17
imp 539 89
all 540
imp 541 89
* 183 527
s 543
* 544 5
* 461 527
s 546
* 547 1
s 548
= 545 549
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 542 556
imp 538 557
imp 534 558
imp 522 559
all 560
all 561
all 562
all 563
s 70
* 5 565
+ 566 1
* 17 567
s 568
s 69
* 570 565
= 569 571
all 572
all 573
all 574
imp 219 275
imp 407 576
all 577
= 7 127
imp 579 89
all 580
imp 581 89
* 6 142
s 583
* 584 1
* 461 142
s 586
* 587 17
s 588
= 585 589
imp 590 89
all 591
imp 592 89
imp 582 593
all 594
imp 595 89
all 596
imp 597 89
imp 578 598
imp 403 599
all 600
all 601
s 466
+ 511 5
* 603 604
+ 17 605
* 1 604
+ 607 17
* 608 461
+ 609 5
= 606 610
all 611
all 612
all 613
all 614
= 184 587
imp 616 89
all 617
imp 618 89
* 1 587
+ 620 17
= 527 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 619 626
imp 627 89
* 587 1
= 629 5
imp 630 89
all 631
imp 632 89
+ 527 5
= 634 621
imp 635 89
all 636
imp 637 89
imp 638 89
imp 619 639
imp 640 89
imp 633 641
imp 628 642
all 643
all 644
all 645
all 646
all 647
= 231 127
imp 649 89
all 650
imp 651 89
= 59 142
imp 653 89
all 654
imp 655 89
imp 442 656
imp 407 657
all 658
= 5 621
imp 660 89
all 661
imp 662 89
imp 663 89
imp 619 664
imp 665 89
= 184 527
imp 667 89
all 668
imp 669 89
v n6
* 183 671
s 672
= 7 673
imp 674 89
all 675
imp 676 89
v n7
* 1 673
+ 679 5
= 678 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 677 685
imp 686 89
= 127 680
imp 688 89
all 689
imp 690 89
imp 691 89
imp 677 692
imp 693 89
imp 687 694
imp 670 695
all 696
all 697
imp 698 89
imp 666 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 442 704
imp 659 705
imp 652 706
all 707
all 708
all 709
all 710
imp 265 526
all 712
all 713
all 714
all 715
imp 215 542
all 717
all 718
s 142
+ 720 1
s 527
= 721 722
imp 723 89
all 724
imp 725 89
* 720 5
+ 727 127
= 728 527
* 720 1
+ 730 17
= 731 527
imp 732 219
imp 729 733
imp 726 734
all 735
all 736
all 737
all 738
all 739
all 740
= 184 461
imp 742 89
all 743
imp 744 89
+ 466 17
= 746 142
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 467 142
imp 754 89
all 755
imp 756 89
imp 757 89
imp 465 758
imp 759 89
imp 760 119
imp 753 761
all 762
all 763
all 764
all 765
imp 265 488
all 767
all 768
all 769
all 770
= 7 587
imp 772 89
all 773
imp 774 89
+ 620 5
= 527 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 119
imp 628 784
all 785
all 786
all 787
all 788
all 789
= 143 5
imp 791 89
all 792
imp 793 89
* 183 142
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 127 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 687 809
imp 670 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 449 817
imp 407 818
all 819
all 820
all 821
all 822
+ 461 1
s 727
= 824 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 127
= 17 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
= 184 671
imp 839 89
all 840
imp 841 89
* 183 678
s 843
= 7 844
imp 845 89
all 846
imp 847 89
v n8
* 1 844
+ 850 5
= 849 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 848 856
imp 857 89
imp 858 265
imp 842 859
all 860
all 861
imp 862 89
imp 838 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
all 871
all 872
all 873
all 874
* 183 849
s 876
= 7 877
imp 878 89
all 879
imp 880 89
v n9
* 1 877
+ 883 5
= 882 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 881 889
imp 890 89
imp 891 687
imp 670 892
all 893
all 894
= 184 127
imp 896 89
all 897
imp 898 89
= 527 802
imp 900 89
all 901
imp 902 89
imp 903 89
imp 800 904
imp 905 89
imp 906 687
imp 899 907
imp 895 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
imp 842 379
all 917
all 918
imp 838 89
imp 919 920
imp 921 89
imp 922 89
imp 363 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
s 671
= 184 932
imp 933 89
all 934
imp 935 89
imp 936 379
all 937
all 938
* 720 127
s 940
+ 941 1
s 720
* 943 5
s 944
= 942 945
imp 946 89
all 947
imp 948 89
* 1 945
+ 950 940
= 17 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
imp 958 89
imp 939 959
imp 960 89
imp 961 89
imp 363 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 931 970
all 971
all 972
imp 931 89
all 974
imp 975 89
all 976
= 824 233
imp 978 89
all 979
imp 980 89
+ 238 127
= 17 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 989 89
imp 382 990
imp 991 89
imp 992 89
imp 363 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 276
all 1002
= 824 945
imp 1004 89
all 1005
imp 1006 89
+ 950 127
= 17 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 1015 89
imp 939 1016
imp 1017 89
imp 1018 89
imp 363 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
= 184 678
imp 1028 89
all 1029
imp 1030 89
imp 1031 379
all 1032
all 1033
* 722 5
s 1035
= 824 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 127
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 89
imp 1034 1050
imp 1051 89
imp 1052 89
imp 363 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
* 183 1
= 5 1062
imp 1063 89
imp 1061 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1027 1069
all 1070
all 1071
imp 931 407
all 1073
all 1074
= 267 5
imp 1076 89
all 1077
imp 1078 89
= 1 5
imp 277 1080
imp 446 1081
all 1082
imp 1083 89
imp 1079 1084
imp 1085 89
imp 1086 89
imp 1080 89
imp 1088 89
imp 277 1089
imp 1090 89
imp 1091 89
imp 446 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1087 1097
imp 1079 1098
all 1099
= 48 5
imp 1101 89
all 1102
imp 1103 89
imp 1104 206
all 1105
= 70 5
imp 1107 89
all 1108
imp 1109 89
= 5 0
imp 1111 89
imp 207 1112
imp 1110 1113
all 1114
all 1115
imp 207 123
imp 1110 1117
all 1118
all 1119
imp 542 89
imp 1079 1121
imp 1122 89
imp 1123 89
imp 446 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1087 1129
imp 1079 1130
all 1131
= 721 127
imp 1133 89
all 1134
imp 1135 89
s 161
+ 1137 1
= 1138 163
imp 1139 89
all 1140
imp 1141 89
imp 123 1142
imp 403 1143
imp 1136 1144
all 1145
all 1146
all 1147
all 1148
imp 582 444
imp 1150 89
imp 1151 89
imp 899 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1087 1160
imp 1160 1087
imp 1162 89
imp 1161 1163
imp 1164 89
imp 1079 1165
all 1166
+ 69 1
= 1168 127
imp 1169 89
imp 582 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 407 1178
all 1179
all 1180
= 8 0
imp 1182 89
all 1183
imp 1184 89
imp 1185 206
all 1186
= 416 18
imp 1188 89
all 1189
imp 1190 89
= 416 5
imp 1192 89
all 1193
imp 1194 89
imp 1191 1195
imp 420 1196
all 1197
all 1198
all 1199
imp 1191 420
imp 1195 1201
all 1202
all 1203
all 1204
+ 17 163
+ 0 416
= 1206 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 1110
all 1215
all 1216
+ 17 142
* 527 5
+ 1218 1219
+ 17 127
* 527 1
+ 1221 1222
= 1220 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
+ 142 1219
+ 127 1222
= 1231 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1230 1239
all 1240
all 1241
all 1242
all 1243
* 142 5
+ 127 1245
* 142 1
+ 17 1247
= 1246 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
+ 17 1245
+ 127 1247
= 1256 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1255 1264
all 1265
all 1266
all 1267
imp 1239 1230
all 1269
all 1270
all 1271
all 1272
imp 1110 1214
all 1274
all 1275
+ 127 17
+ 1277 1247
= 1246 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 1195
imp 1195 1285
imp 1287 89
imp 1286 1288
imp 1289 89
all 1290
all 1291
all 1292
+ 1221 1
= 1294 5
imp 1295 89
all 1296
imp 1297 89
imp 201 1298
imp 1255 1299
all 1300
all 1301
all 1302
+ 5 127
= 184 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 123
imp 1255 1309
all 1310
all 1311
all 1312
imp 582 119
imp 899 1314
imp 1255 1315
all 1316
all 1317
all 1318
+ 127 1219
+ 17 1222
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1231 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1239 1336
all 1337
all 1338
all 1339
all 1340
* 142 127
+ 1342 17
+ 1343 1245
= 1344 1248
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
all 1351
all 1352
all 1353
imp 1255 219
imp 582 1355
all 1356
all 1357
all 1358
+ 161 1219
+ 511 1222
= 1360 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1239 1368
all 1369
all 1370
all 1371
all 1372
* 17 142
+ 1374 1219
* 17 127
+ 1376 1222
= 1375 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1239 1384
all 1385
all 1386
all 1387
all 1388
* 671 5
+ 527 1390
* 671 1
+ 142 1392
= 1391 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
+ 127 1390
+ 17 1392
= 1401 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
* 527 127
+ 1410 1390
+ 161 1392
= 1411 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1409 1419
imp 1400 1420
all 1421
all 1422
all 1423
all 1424
all 1425
+ 511 286
= 1427 289
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
+ 17 286
= 1435 289
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 297 1442
imp 1434 1443
all 1444
all 1445
imp 1110 1195
imp 420 1447
all 1448
all 1449
all 1450
imp 1442 89
imp 446 1452
imp 1453 89
imp 1454 89
imp 1086 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1442 1460
all 1461
imp 446 119
imp 1110 1463
all 1464
all 1465
= 59 51
imp 1467 89
all 1468
imp 1469 89
imp 1470 276
all 1471
imp 1470 89
imp 1086 1473
all 1474
imp 931 1110
imp 403 1476
all 1477
all 1478
imp 119 1110
all 1480
all 1481
= 721 1036
imp 1483 89
all 1484
imp 1485 89
+ 1041 142
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1486 1492
imp 1493 89
imp 1494 89
imp 1034 1495
imp 1496 89
imp 1497 89
imp 363 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1061 119
imp 1506 1507
all 1508
all 1509
all 1510
+ 849 671
= 184 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 379
all 1517
all 1518
+ 671 142
s 1520
* 1521 5
s 1522
= 824 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1519 1537
imp 1538 89
imp 1539 89
imp 363 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 1195
all 1549
all 1550
imp 931 1551
all 1552
all 1553
= 184 849
imp 1555 89
all 1556
imp 1557 89
imp 1558 379
all 1559
all 1560
* 932 5
s 1562
= 721 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 142
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1576 89
imp 1561 1577
imp 1578 89
imp 1579 89
imp 363 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1061 1110
imp 1588 1589
all 1590
all 1591
imp 123 1592
all 1593
all 1594
imp 931 1195
all 1596
imp 123 1597
imp 403 1598
all 1599
all 1600
imp 1086 1452
imp 1602 89
imp 1603 89
imp 201 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
all 1609
imp 842 336
all 1611
all 1612
imp 1613 920
imp 1614 89
imp 1615 89
imp 246 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 936 336
all 1625
all 1626
imp 1627 1016
imp 1628 89
imp 1629 89
imp 246 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 319 1638
imp 1624 1639
all 1640
all 1641
s 461
+ 1643 1
= 1644 945
imp 1645 89
all 1646
imp 1647 89
+ 950 461
= 17 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1627 1657
imp 1658 89
imp 1659 89
imp 246 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 299 1668
imp 1624 1669
all 1670
all 1671
imp 1624 89
all 1673
imp 1674 89
all 1675
imp 339 990
imp 1677 89
imp 1678 89
imp 246 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 206
all 1688
imp 1031 336
all 1690
all 1691
imp 1692 1050
imp 1693 89
imp 1694 89
imp 246 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 267 127
imp 1704 89
all 1705
imp 1706 89
= 1 127
imp 277 1708
imp 656 1709
all 1710
imp 1711 89
imp 1707 1712
imp 1713 89
+ 142 286
= 1715 289
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1714 1723
imp 1724 89
imp 1725 209
imp 1725 89
imp 1727 119
imp 1728 89
imp 1726 1729
imp 1730 89
imp 1731 89
imp 1703 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1638 1737
all 1738
all 1739
imp 1692 1495
imp 1741 89
imp 1742 89
imp 246 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1703 119
imp 1751 1752
all 1753
all 1754
all 1755
s 678
= 184 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 336
all 1762
all 1763
s 722
* 1765 5
s 1766
= 824 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 127
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 89
imp 1764 1781
imp 1782 89
imp 1783 89
imp 246 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 1 6
imp 1725 1793
imp 1727 1080
imp 1795 89
imp 1794 1796
imp 1797 89
imp 1792 1798
imp 1751 1799
all 1800
all 1801
all 1802
imp 670 336
all 1804
all 1805
* 461 5
s 1807
= 721 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 142
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1806 1822
imp 1823 89
imp 1824 89
imp 246 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 526 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 219 1839
imp 1751 1840
all 1841
all 1842
all 1843
imp 1792 123
imp 1751 1845
all 1846
all 1847
all 1848
imp 1558 336
all 1850
all 1851
imp 1852 1577
imp 1853 89
imp 1854 89
imp 246 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
+ 849 678
= 184 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 336
all 1869
all 1870
+ 671 527
s 1872
* 1873 5
s 1874
= 824 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 127
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
imp 1888 89
imp 1871 1889
imp 1890 89
imp 1891 89
imp 246 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 123
imp 1863 1901
all 1902
all 1903
all 1904
all 1905
imp 1703 123
imp 1863 1907
all 1908
all 1909
imp 123 1910
all 1911
all 1912
all 1834
imp 1914 89
all 1915
s 285
* 1917 5
+ 127 1918
* 1917 1
+ 285 1920
= 1919 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 284 1929
imp 1930 89
imp 1931 317
imp 1931 89
imp 1933 331
imp 1934 89
imp 1932 1935
imp 1936 89
imp 265 1937
imp 250 1938
all 1939
all 1940
imp 1941 340
imp 1942 89
imp 1943 89
imp 246 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
+ 511 1918
= 1953 1921
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
+ 17 1918
= 1961 1921
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1929 1968
imp 1960 1969
all 1970
all 1971
imp 1968 89
imp 446 1973
imp 1974 89
imp 1975 89
imp 1086 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1968 1981
all 1982
imp 1086 1973
imp 1984 89
imp 1985 89
imp 201 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
all 1991
imp 842 1938
all 1993
all 1994
imp 1995 920
imp 1996 89
imp 1997 89
imp 246 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 936 1938
all 2007
all 2008
imp 2009 1016
imp 2010 89
imp 2011 89
imp 246 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 1933 2020
imp 2006 2021
all 2022
all 2023
imp 2009 1657
imp 2025 89
imp 2026 89
imp 246 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 1931 2035
imp 2006 2036
all 2037
all 2038
imp 2006 89
all 2040
imp 2041 89
all 2042
imp 1941 990
imp 2044 89
imp 2045 89
imp 246 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 206
all 2055
imp 1031 1938
all 2057
all 2058
imp 2059 1050
imp 2060 89
imp 2061 89
imp 246 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
+ 142 1918
= 2071 1921
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 1714 2079
imp 2080 89
imp 2081 209
imp 2081 89
imp 2083 119
imp 2084 89
imp 2082 2085
imp 2086 89
imp 2087 89
imp 2070 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2020 2093
all 2094
all 2095
imp 2059 1495
imp 2097 89
imp 2098 89
imp 246 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2070 119
imp 2107 2108
all 2109
all 2110
all 2111
imp 1761 1938
all 2113
all 2114
imp 2115 1781
imp 2116 89
imp 2117 89
imp 246 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2081 1793
imp 2083 1080
imp 2128 89
imp 2127 2129
imp 2130 89
imp 2126 2131
imp 2107 2132
all 2133
all 2134
all 2135
imp 670 1938
all 2137
all 2138
imp 2139 1822
imp 2140 89
imp 2141 89
imp 246 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 526 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 219 2156
imp 2107 2157
all 2158
all 2159
all 2160
imp 2126 123
imp 2107 2162
all 2163
all 2164
all 2165
imp 1558 1938
all 2167
all 2168
imp 2169 1577
imp 2170 89
imp 2171 89
imp 246 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 1868 1938
all 2181
all 2182
imp 2183 1889
imp 2184 89
imp 2185 89
imp 246 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 123
imp 2180 2195
all 2196
all 2197
all 2198
all 2199
imp 2070 123
imp 2180 2201
all 2202
all 2203
imp 123 2204
all 2205
all 2206
all 2151
imp 2208 89
all 2209
s 1917
s 2211
* 2212 5
+ 127 2213
* 2212 1
+ 2211 2215
= 2214 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 284 2224
imp 2225 89
imp 2226 317
imp 2226 89
imp 2228 331
imp 2229 89
imp 2227 2230
imp 2231 89
imp 265 2232
imp 250 2233
all 2234
all 2235
imp 2236 340
imp 2237 89
imp 2238 89
imp 246 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
+ 511 2213
= 2248 2216
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
+ 17 2213
= 2256 2216
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2224 2263
imp 2255 2264
all 2265
all 2266
imp 2263 89
imp 446 2268
imp 2269 89
imp 2270 89
imp 1086 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2263 2276
all 2277
imp 1086 2268
imp 2279 89
imp 2280 89
imp 201 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
all 2286
imp 842 2233
all 2288
all 2289
imp 2290 920
imp 2291 89
imp 2292 89
imp 246 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 936 2233
all 2302
all 2303
imp 2304 1016
imp 2305 89
imp 2306 89
imp 246 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2228 2315
imp 2301 2316
all 2317
all 2318
imp 2304 1657
imp 2320 89
imp 2321 89
imp 246 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2226 2330
imp 2301 2331
all 2332
all 2333
imp 2301 89
all 2335
imp 2336 89
all 2337
imp 2236 990
imp 2339 89
imp 2340 89
imp 246 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 206
all 2350
imp 1031 2233
all 2352
all 2353
imp 2354 1050
imp 2355 89
imp 2356 89
imp 246 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
+ 142 2213
= 2366 2216
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 1714 2374
imp 2375 89
imp 2376 209
imp 2376 89
imp 2378 119
imp 2379 89
imp 2377 2380
imp 2381 89
imp 2382 89
imp 2365 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2315 2388
all 2389
all 2390
imp 2354 1495
imp 2392 89
imp 2393 89
imp 246 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2365 119
imp 2402 2403
all 2404
all 2405
all 2406
imp 1761 2233
all 2408
all 2409
imp 2410 1781
imp 2411 89
imp 2412 89
imp 246 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2376 1793
imp 2378 1080
imp 2423 89
imp 2422 2424
imp 2425 89
imp 2421 2426
imp 2402 2427
all 2428
all 2429
all 2430
imp 670 2233
all 2432
all 2433
imp 2434 1822
imp 2435 89
imp 2436 89
imp 246 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 526 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 219 2451
imp 2402 2452
all 2453
all 2454
all 2455
imp 2421 123
imp 2402 2457
all 2458
all 2459
all 2460
imp 1558 2233
all 2462
all 2463
imp 2464 1577
imp 2465 89
imp 2466 89
imp 246 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 1868 2233
all 2476
all 2477
imp 2478 1889
imp 2479 89
imp 2480 89
imp 246 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 123
imp 2475 2490
all 2491
all 2492
all 2493
all 2494
imp 2365 123
imp 2475 2496
all 2497
all 2498
imp 123 2499
all 2500
all 2501
all 2446
imp 2503 89
all 2504
imp 2505 89
imp 2210 2506
imp 2507 89
hyp
mp 1916 2509 2509
mp 2210 2509 2509
mp 2505 2511 2509
intro 2512
mp 2508 2510 2513
intro 2514
intro 2515
+ 943 1
= 2517 1808
imp 2518 89
all 2519
imp 2520 89
+ 1813 720
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 89
imp 2434 2530
imp 2531 89
imp 2532 89
imp 246 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2504 2544
all 2545
= 231 1808
imp 2547 89
all 2548
imp 2549 89
+ 1813 0
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 2434 2559
imp 2560 89
imp 2561 89
imp 246 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
ind 2504
spec 2571 0 2509
mp 2247 2575 2509
intro 2576
mp 2573 2574 2577
+ 1765 1
= 2579 1808
imp 2580 89
all 2581
imp 2582 89
+ 1813 722
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 2434 2592
imp 2593 89
imp 2594 89
imp 246 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
spec 2286 1 2509
s 932
+ 2608 1
= 2609 1808
imp 2610 89
all 2611
imp 2612 89
+ 1813 932
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
imp 2434 2622
imp 2623 89
imp 2624 89
imp 246 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
spec 2337 1 2509
s 1757
+ 2638 1
= 2639 1808
imp 2640 89
all 2641
imp 2642 89
+ 1813 1757
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2643 2649
imp 2650 89
imp 2651 89
imp 2434 2652
imp 2653 89
imp 2654 89
imp 246 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
= 8 461
imp 2667 89
all 2668
imp 2669 89
imp 2670 2664
imp 2671 89
imp 2672 89
all 2673
= 721 6
imp 2675 89
all 2676
imp 2677 89
= 2517 1767
imp 2679 89
all 2680
imp 2681 89
+ 1772 720
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
imp 2690 89
imp 2410 2691
imp 2692 89
imp 2693 89
imp 246 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
= 8 183
imp 2703 89
all 2704
imp 2705 89
= 8 720
imp 2707 89
all 2708
imp 2709 89
imp 2710 2446
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2706 2715
imp 2702 2716
s 849
= 184 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 2233
all 2723
all 2724
* 2608 5
s 2726
= 721 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 142
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2725 2741
imp 2742 89
imp 2743 89
imp 246 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 8 722
imp 2753 89
all 2754
imp 2755 89
imp 2756 2446
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 219 2761
imp 2752 2762
all 2763
spec 2455 6 2509
spec 2764 208 2765
spec 2717 461 2766
= 1644 1767
imp 2768 89
all 2769
imp 2770 89
+ 1772 461
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 2410 2780
imp 2781 89
imp 2782 89
imp 246 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2376 2791
imp 2365 2792
spec 2333 5 2509
spec 2793 1 2794
mp 2301 2795 2509
mp 2226 2796 2509
mp 2330 2767 2797
+ 527 1
= 2799 5
imp 2800 89
all 2801
imp 2802 89
+ 722 1
= 2804 6
imp 2805 89
all 2806
imp 2807 89
imp 2803 2808
spec 190 127 2509
spec 2809 1 2810
+ 932 1
= 2812 1036
imp 2813 89
all 2814
imp 2815 89
+ 1041 671
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 89
imp 2354 2825
imp 2826 89
imp 2827 89
imp 246 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
+ 1757 1
= 2837 1563
imp 2838 89
all 2839
imp 2840 89
+ 1568 678
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 89
imp 2464 2850
imp 2851 89
imp 2852 89
imp 246 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2365 2803
imp 2861 2862
= 184 882
imp 2864 89
all 2865
imp 2866 89
imp 2867 2233
all 2868
all 2869
* 1757 5
s 2871
= 721 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 142
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
imp 2885 89
imp 2870 2886
imp 2887 89
imp 2888 89
imp 246 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 824 1563
imp 2898 89
all 2899
imp 2900 89
+ 1568 127
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 89
imp 2464 2910
imp 2911 89
imp 2912 89
imp 246 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 123
imp 2897 2922
all 2923
v n10
= 184 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 2233
all 2930
all 2931
* 2718 5
s 2933
= 721 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 142
= 17 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
imp 2947 89
imp 2932 2948
imp 2949 89
imp 2950 89
imp 246 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 2496
all 2960
all 2961
imp 794 2962
spec 2501 17 2509
spec 2963 5 2964
= 824 17
imp 2966 89
all 2967
imp 2968 89
= 128 461
imp 2970 89
all 2971
imp 2972 89
= 143 720
imp 2974 89
all 2975
imp 2976 89
= 721 5
imp 2978 89
all 2979
imp 2980 89
imp 2981 794
imp 2977 2982
= 2799 17
imp 2984 89
all 2985
imp 2986 89
imp 123 2803
imp 2987 2988
all 2989
spec 140 17 2509
spec 2990 183 2991
spec 2983 5 2992
spec 117 17 2509
mp 2973 2993 2994
mp 2969 2995 2509
mp 132 2965 2996
spec 2924 127 2997
spec 2863 1 2998
mp 2836 2999 2509
mp 2301 3000 2509
mp 794 2811 3001
mp 2678 2798 3002
s 2718
+ 3004 1
= 3005 1808
imp 3006 89
all 3007
imp 3008 89
+ 1813 2718
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 89
imp 2434 3018
imp 3019 89
imp 3020 89
imp 246 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
spec 3030 1 2509
mp 2663 2509 2509
intro 3034
intro 3035
mp 2671 2509 3036
intro 3037
dne 3038
mp 2663 3033 3039
intro 3040
mp 3032 2509 3041
intro 3042
gen 3043
mp 2674 3003 3044
intro 3045
dne 3046
mp 2666 2509 3047
intro 3048
gen 3049
mp 2336 2637 3050
intro 3051
dne 3052
intro 3053
mp 1086 2509 2509
mp 2263 3055 2509
intro 3056
mp 2280 3054 3057
intro 3058
mp 2263 2509 2509
intro 3060
intro 3061
mp 2279 2509 3062
intro 3063
dne 3064
mp 2263 3059 3065
intro 3066
intro 3055
intro 3068
mp 2279 2509 3069
intro 3070
dne 3071
mp 1086 3067 3072
intro 3073
mp 2280 2509 2509
intro 3075
intro 3076
mp 2282 2509 3077
intro 3078
dne 3079
mp 2280 3074 3080
intro 3081
mp 201 2509 2509
intro 3083
intro 3084
mp 2282 2509 3085
intro 3086
dne 3087
mp 201 3082 3088
intro 3089
mp 2283 3090 2509
mp 2636 2509 3091
intro 3092
gen 3093
mp 2285 2607 3094
intro 3095
dne 3096
mp 2606 2509 3097
intro 3098
gen 3099
mp 2503 2509 3100
intro 3101
dne 3102
intro 3103
gen 3104
mp 2546 2578 3105
mp 2505 2516 3106
intro 3107
+ 882 527
= 184 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 2233
all 3114
all 3115
+ 678 127
s 3117
* 3118 5
s 3119
= 721 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 142
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 89
imp 3116 3134
imp 3135 89
imp 3136 89
imp 246 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
= 2804 2872
imp 3146 89
all 3147
imp 3148 89
+ 2877 527
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 89
imp 2870 3158
imp 3159 89
imp 3160 89
imp 246 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
= 2812 2934
imp 3170 89
all 3171
imp 3172 89
+ 2939 671
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
imp 3181 89
imp 2932 3182
imp 3183 89
imp 3184 89
imp 246 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
+ 2925 671
= 184 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 2233
all 3199
all 3200
+ 849 142
s 3202
* 3203 5
s 3204
= 824 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 127
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3201 3219
imp 3220 89
imp 3221 89
imp 246 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 794
imp 3193 3231
v n11
= 184 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 2233
all 3238
all 3239
s 882
* 3241 5
s 3242
= 721 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 142
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3256 89
imp 3240 3257
imp 3258 89
imp 3259 89
imp 246 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
+ 3233 678
= 184 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 2233
all 3274
all 3275
s 3109
* 3277 5
s 3278
= 824 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 127
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3276 3293
imp 3294 89
imp 3295 89
imp 246 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 123
imp 3268 3305
all 3306
v n12
= 184 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 2233
all 3313
all 3314
s 2925
* 3316 5
s 3317
= 721 3318
imp 3319 89
all 3320
imp 3321 89
* 1 3318
+ 3323 142
= 17 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3322 3329
imp 3330 89
imp 3331 89
imp 3315 3332
imp 3333 89
imp 3334 89
imp 246 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
+ 3308 678
= 184 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 2233
all 3349
all 3350
+ 2925 527
s 3352
* 3353 5
s 3354
= 824 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3368 89
imp 3351 3369
imp 3370 89
imp 3371 89
imp 246 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 123
imp 3343 3381
all 3382
all 3383
spec 2494 142 2509
spec 3384 1 3385
spec 3307 17 3386
spec 3232 5 3387
mp 3169 3388 2509
= 2804 1808
imp 3390 89
all 3391
imp 3392 89
+ 1813 527
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 3401 89
imp 2434 3402
imp 3403 89
imp 3404 89
imp 246 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
= 1 634
refl 143
law 3415
subst 3414 143 127 2509 3416
subst 3413 127 143 3417 2509
mp 3145 3389 3418
mp 132 2509 3419
intro 3420
gen 3421
mp 146 2509 3422
intro 3423
dne 3424
intro 3425
intro 3426
gen 3427
gen 3428
intro 3429
gen 3430
gen 3431
mp 2502 3108 3432
intro 3433
+ 849 1757
= 184 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 2233
all 3440
all 3441
+ 671 722
s 3443
* 3444 5
s 3445
= 824 3446
imp 3447 89
all 3448
imp 3449 89
* 1 3446
+ 3451 127
= 17 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3450 3457
imp 3458 89
imp 3459 89
imp 3442 3460
imp 3461 89
imp 3462 89
imp 246 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 123
imp 2475 3472
all 3473
all 3474
imp 2493 3475
all 3476
+ 678 0
= 184 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 2233
all 3483
all 3484
+ 527 0
s 3486
* 3487 5
s 3488
= 824 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 127
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
imp 3485 3503
imp 3504 89
imp 3505 89
imp 246 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 123
imp 2402 3515
all 3516
all 3517
ind 2493
= 17 1
imp 3520 136
spec 125 5 2509
spec 3521 1 3522
= 2804 1563
imp 3524 89
all 3525
imp 3526 89
+ 1568 527
= 17 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3535 89
imp 2464 3536
imp 3537 89
imp 3538 89
imp 246 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2921 3520
imp 3547 3548
= 824 2872
imp 3550 89
all 3551
imp 3552 89
+ 2877 127
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 89
imp 2870 3562
imp 3563 89
imp 3564 89
imp 246 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 119
imp 2897 3574
all 3575
spec 2406 17 2509
spec 3576 5 3577
spec 3549 1 3578
mp 2402 3579 2509
mp 2365 3580 2509
intro 3581
+ 17 0
add0 17
law 3584
subst 2445 3583 17 3585 2509
mp 2365 3582 3586
mp 119 3523 3587
intro 3588
intro 3589
gen 3590
gen 3591
mp 3518 3519 3592
+ 882 849
= 184 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 2233
all 3599
all 3600
+ 678 671
s 3602
* 3603 5
s 3604
= 824 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 127
= 17 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
imp 3618 89
imp 3601 3619
imp 3620 89
imp 3621 89
imp 246 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
spec 2337 1277 2509
= 143 17
imp 3634 89
all 3635
imp 3636 89
imp 123 794
imp 3637 3638
spec 2990 1 2991
spec 3639 5 3640
+ 2925 882
= 184 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 2233
all 3647
all 3648
s 1864
* 3650 5
s 3651
= 824 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 127
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 89
imp 3649 3666
imp 3667 89
imp 3668 89
imp 246 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 794
imp 3193 3678
+ 3233 2925
= 184 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 2233
all 3685
all 3686
s 3594
* 3688 5
s 3689
= 824 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 127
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
imp 246 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 123
imp 3268 3716
all 3717
spec 3718 17 2509
spec 3679 1 3719
mp 3169 3720 2509
mp 3630 3721 2509
mp 136 3641 3722
= 184 3688
imp 3724 89
all 3725
imp 3726 89
imp 3727 2233
all 3728
all 3729
s 3603
* 3731 5
s 3732
= 721 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 142
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
imp 3746 89
imp 3730 3747
imp 3748 89
imp 3749 89
imp 246 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
= 721 3652
imp 3759 89
all 3760
imp 3761 89
+ 3657 142
= 17 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 89
imp 3649 3771
imp 3772 89
imp 3773 89
imp 246 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
s 3642
= 184 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 2233
all 3788
all 3789
s 3650
* 3791 5
s 3792
= 824 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 127
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 89
imp 3790 3807
imp 3808 89
imp 3809 89
imp 246 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 123
imp 3782 3819
= 721 3690
imp 3821 89
all 3822
imp 3823 89
+ 3695 142
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 3687 3833
imp 3834 89
imp 3835 89
imp 246 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
s 3680
= 184 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 2233
all 3850
all 3851
s 3688
* 3853 5
s 3854
= 824 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 127
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 246 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 123
imp 3844 3881
all 3882
+ 142 127
spec 2460 3884 2509
spec 3883 1 3885
spec 3820 5 3886
mp 3630 3887 2509
+ 142 461
s 3884
+ 527 720
= 3891 1
+ 127 142
+ 51 3893
+ 527 142
s 3895
= 1 3896
= 3896 1
+ 3893 51
+ 142 527
+ 3900 51
= 3901 1
+ 51 142
+ 127 3903
+ 142 231
+ 51 143
= 3905 3906
+ 527 8
+ 5 2799
= 3908 3909
all 3910
spec 34 127 2509
spec 3911 51 3912
spec 3907 142 3913
+ 142 51
+ 127 3915
+ 527 51
+ 142 3917
= 3918 143
+ 1 527
= 2799 3920
spec 15 142 2509
spec 3921 51 3922
refl 3916
law 3924
subst 3919 3915 3903 3923 3925
+ 3900 1
+ 142 2799
= 3927 3928
+ 634 1
= 3930 3908
all 3931
spec 23 127 2509
spec 3932 142 3933
spec 3929 51 3934
subst 3902 3916 3904 3926 3935
subst 3902 3904 3894 3914 3936
s 3893
= 1 3901
+ 3893 0
s 3940
+ 3900 0
s 3942
= 3943 208
add0 3893
law 3945
refl 3941
law 3947
subst 3944 3940 3893 3946 3948
addS 3893 0
law 3950
subst 3902 3941 3938 3949 3951
refl 3899
law 3953
subst 3939 3899 3938 3952 3954
= 3896 208
spec 3921 127 3922
refl 3890
law 3958
subst 3956 3884 3893 3957 3959
subst 3898 3938 3899 3955 3960
subst 3898 3899 3894 3937 3961
subst 3897 3890 3894 3962 3959
+ 51 127
+ 142 3964
+ 527 3903
= 3966 1
+ 51 3884
+ 51 3895
= 3969 231
refl 3968
law 3971
subst 3970 3884 3893 3957 3972
+ 527 231
+ 51 2799
= 3974 3975
+ 671 8
+ 671 1
+ 5 3978
= 3977 3979
all 3980
spec 34 142 2509
spec 3981 51 3982
spec 3976 127 3983
subst 3967 3968 3894 3973 3984
= 3891 2799
= 720 1
+ 127 51
+ 1 142
= 143 3989
spec 15 127 2509
spec 3990 51 3991
= 1 3915
= 3915 1
+ 127 0
s 3995
+ 142 0
s 3997
= 3998 208
add0 127
law 4000
refl 3996
law 4002
subst 3999 3995 127 4001 4003
addS 127 0
law 4005
subst 3994 3996 461 4004 4006
refl 3988
law 4008
subst 3993 3988 461 4007 4009
subst 3987 3988 3964 3992 4010
refl 3889
law 4012
subst 3986 461 3964 4011 4013
subst 3892 3965 3894 3985 4014
subst 3892 3894 3890 3963 4015
subst 3413 3889 3890 4016 2509
mp 3758 3888 4017
mp 219 3723 4018
mp 132 2509 4019
intro 4020
gen 4021
mp 3632 3633 4022
intro 4023
dne 4024
intro 4025
intro 4026
gen 4027
gen 4028
intro 4029
gen 4030
mp 3477 3593 4031
gen 4032
mp 2495 3434 4033
intro 4034
= 824 2727
imp 4036 89
all 4037
imp 4038 89
+ 2732 127
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 2725 4048
imp 4049 89
imp 4050 89
imp 246 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
= 267 142
imp 4060 89
all 4061
imp 4062 89
= 1 142
imp 277 4064
imp 531 4065
all 4066
imp 4067 89
imp 4063 4068
imp 4069 89
+ 527 2213
= 4071 2216
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4070 4079
imp 4080 89
= 1 183
imp 4081 4082
imp 4081 89
imp 4084 278
imp 4085 89
imp 4083 4086
imp 4087 89
imp 4059 4088
imp 3547 4089
= 184 3241
imp 4091 89
all 4092
imp 4093 89
imp 4094 2233
all 4095
all 4096
* 2638 5
s 4098
= 824 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 127
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4097 4113
imp 4114 89
imp 4115 89
imp 246 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
= 267 527
imp 4125 89
all 4126
imp 4127 89
= 59 671
imp 4129 89
all 4130
imp 4131 89
= 1 527
imp 277 4133
imp 4132 4134
all 4135
imp 4136 89
imp 4128 4137
imp 4138 89
+ 671 2213
= 4140 2216
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4139 4148
imp 4149 89
imp 4150 1793
imp 4150 89
imp 4152 1080
imp 4153 89
imp 4151 4154
imp 4155 89
imp 4124 4156
imp 2897 4157
all 4158
spec 2430 17 2509
spec 4159 5 4160
spec 4090 1 4161
mp 2402 4162 2509
mp 2421 4163 2509
mp 2423 2509 2509
intro 4165
intro 4166
mp 2425 4164 4167
intro 4168
dne 4169
mp 2378 4170 2509
refl 1
law 4172
subst 1080 1 5 4171 4173
mp 119 3523 4174
mp 123 2509 4175
intro 4176
= 25 183
imp 4178 89
all 4179
imp 4180 89
= 824 5
imp 4182 89
all 4183
imp 4184 89
imp 4185 136
imp 2973 4186
all 3639
spec 140 5 2509
spec 4188 6 4189
spec 4187 1 4190
spec 117 5 2509
mp 4181 4191 4192
= 6 1
= 183 1
imp 4195 4185
spec 125 6 2509
spec 4196 1 4197
mp 2422 2509 2509
intro 4199
intro 4200
mp 2425 4164 4201
intro 4202
dne 4203
mp 2376 4204 2509
subst 1080 1 6 4205 4173
mp 4194 4198 4206
mp 201 4193 4207
mp 123 2509 4208
intro 4209
mp 2378 4177 4210
intro 4211
dne 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
mp 2461 4035 4218
intro 4219
= 721 1767
imp 4221 89
all 4222
imp 4223 89
+ 1772 142
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 89
imp 2410 4233
imp 4234 89
imp 4235 89
imp 246 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 219 2715
imp 4244 4245
all 4246
all 4247
imp 2455 4248
all 4249
= 721 233
imp 4251 89
all 4252
imp 4253 89
+ 238 142
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 89
imp 2236 4263
imp 4264 89
imp 4265 89
imp 246 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 1185 2446
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 219 4279
imp 4274 4280
all 4281
all 4282
ind 2455
= 2 0
imp 4285 89
all 4286
imp 4287 89
imp 2349 89
imp 4288 4289
imp 4290 89
spec 4277 0 2509
spec 107 0 2509
mp 4288 2509 4293
spec 229 1 2509
spec 228 0 4295
spec 2350 5 2509
mp 4274 4297 2509
subst 123 5 0 4298 2509
mp 1185 4296 4299
spec 112 1 2509
mp 112 4300 4301
subst 1080 1 0 4302 4173
subst 2349 0 1 4303 2509
mp 2349 4294 4304
intro 4305
mp 4291 4292 4306
intro 4307
intro 4308
intro 4309
gen 4310
gen 4311
mp 4283 4284 4312
imp 2921 89
all 4314
spec 2337 17 2509
imp 3413 89
imp 2756 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 17 208
imp 4081 4323
imp 4084 3520
imp 4325 89
imp 4324 4326
= 2804 2727
imp 4328 89
all 4329
imp 4330 89
+ 2732 527
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 4339 89
imp 2725 4340
imp 4341 89
imp 4342 89
imp 246 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
= 184 3316
imp 4352 89
all 4353
imp 4354 89
imp 4355 2233
all 4356
all 4357
* 3004 5
s 4359
= 824 4360
imp 4361 89
all 4362
imp 4363 89
* 1 4360
+ 4365 127
= 17 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4364 4371
imp 4372 89
imp 4373 89
imp 4358 4374
imp 4375 89
imp 4376 89
imp 246 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
= 267 671
imp 4386 89
all 4387
imp 4388 89
= 59 678
imp 4390 89
all 4391
imp 4392 89
= 1 671
imp 277 4394
imp 4393 4395
all 4396
imp 4397 89
imp 4389 4398
imp 4399 89
+ 678 2213
= 4401 2216
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4400 4409
imp 4410 89
imp 4411 1793
imp 4411 89
imp 4413 1080
imp 4414 89
imp 4412 4415
imp 4416 89
imp 4385 4417
imp 2959 4418
all 4419
spec 2430 127 2509
spec 4420 1 4421
spec 4158 17 4422
mp 2921 4423 2509
mp 4351 4424 2509
mp 4325 2509 2509
intro 4426
intro 4427
mp 4327 4425 4428
intro 4429
dne 4430
mp 4084 4431 2509
subst 136 17 1 4432 2509
mp 123 2509 4433
intro 4434
dne 4435
mp 4322 2509 4436
intro 4437
= 721 720
imp 4439 89
all 4440
imp 4441 89
imp 2752 89
imp 4442 4443
imp 4444 89
spec 4320 461 2509
spec 107 461 2509
mp 4442 2509 4447
= 127 1
= 25 6
imp 4450 89
all 4451
imp 4452 89
imp 442 3520
imp 136 4454
spec 229 5 2509
spec 4455 208 4456
mp 4324 2509 2509
intro 4458
intro 4459
mp 4327 4425 4460
intro 4461
dne 4462
mp 4081 4463 2509
subst 136 17 208 4464 2509
mp 4453 4457 4465
imp 450 582
spec 718 5 2509
spec 4467 1 4468
mp 215 4469 2509
mp 542 4466 4470
refl 5
law 4472
subst 278 5 208 4471 4473
subst 4449 208 5 4474 4464
subst 4124 17 5 4475 2509
mp 2752 4448 4476
intro 4477
mp 4445 4446 4478
intro 4479
mp 4322 2509 4480
intro 4481
mp 4084 4438 4482
intro 4483
dne 4484
mp 4322 2509 4485
intro 4486
= 8 527
imp 4488 89
all 4489
imp 4490 89
imp 4491 4317
imp 4492 89
imp 4493 89
all 4494
= 8 671
imp 4496 89
all 4497
imp 4498 89
imp 4499 2446
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 219 4504
imp 2897 4505
= 8 678
imp 4507 89
all 4508
imp 4509 89
imp 4510 2446
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 219 4515
imp 2959 4516
all 4517
spec 4518 1 2509
spec 4506 5 4519
mp 2921 4520 2509
mp 123 4521 2509
= 8 932
imp 4523 89
all 4524
imp 4525 89
= 2812 1808
imp 4527 89
all 4528
imp 4529 89
+ 1813 671
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 89
imp 2434 4539
imp 4540 89
imp 4541 89
imp 246 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4526 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
spec 4554 1 2509
= 2799 722
imp 4558 89
all 4559
imp 4560 89
= 25 671
imp 4562 89
all 4563
imp 4564 89
= 3978 5
imp 4566 89
all 4567
imp 4568 89
imp 4569 123
imp 4565 4570
spec 140 1 2509
spec 139 142 4572
spec 4571 720 4573
mp 4491 4574 2509
spec 117 142 2509
mp 4561 4575 4576
mp 2756 2509 4577
mp 3413 4578 2509
intro 4579
mp 4319 4557 4580
intro 4581
intro 4582
mp 3413 2509 2509
intro 4584
intro 4585
mp 4492 2509 4586
intro 4587
dne 4588
mp 3413 4583 4589
intro 4590
mp 4491 2509 2509
intro 4592
intro 4593
mp 4492 2509 4594
intro 4595
dne 4596
mp 4491 4591 4597
intro 4598
mp 4493 4599 2509
mp 4556 2509 4600
intro 4601
gen 4602
mp 4495 4522 4603
intro 4604
dne 4605
mp 4322 2509 4606
intro 4607
mp 215 4487 4608
intro 4609
dne 4610
mp 4322 2509 4611
intro 4612
gen 4613
mp 4315 4316 4614
intro 4615
dne 4616
intro 4617
intro 4618
gen 4619
gen 4620
intro 4621
gen 4622
mp 4250 4313 4623
mp 2456 4220 4624
intro 4625
imp 4059 119
imp 2752 4627
= 721 4099
imp 4629 89
all 4630
imp 4631 89
+ 4104 142
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 4097 4641
imp 4642 89
imp 4643 89
imp 246 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4124 119
imp 4652 4653
all 4654
spec 2406 183 2509
spec 4655 1 4656
spec 4628 6 4657
mp 2421 4658 2509
= 1644 2727
imp 4660 89
all 4661
imp 4662 89
+ 2732 461
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
imp 4671 89
imp 2725 4672
imp 4673 89
imp 4674 89
imp 246 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4081 4683
imp 2921 4684
spec 2333 17 2509
spec 4685 5 4686
mp 2402 4687 2509
mp 2376 4688 2509
mp 2702 4659 4689
intro 4690
mp 2422 2509 4691
spec 4628 5 4657
mp 2421 4693 2509
imp 4084 4059
imp 2921 4695
spec 2318 17 2509
spec 4696 5 4697
mp 2402 4698 2509
mp 2378 4699 2509
mp 4244 4694 4700
intro 4701
mp 2423 4692 4702
intro 4703
intro 4704
intro 4705
gen 4706
gen 4707
gen 4708
mp 2431 4626 4709
intro 4710
imp 2421 119
imp 4244 4712
all 4713
all 4714
imp 2406 4715
all 4716
imp 2349 119
imp 4274 4718
all 4719
all 4720
ind 2406
spec 2350 1 2509
mp 2349 4723 2509
subst 1080 1 0 4724 4173
subst 3520 0 1 4725 4298
intro 4726
intro 4727
gen 4728
gen 4729
mp 4721 4722 4730
imp 4327 89
imp 4732 89
imp 2921 4733
imp 4734 89
imp 4735 89
all 4736
imp 4150 209
imp 4152 119
imp 4739 89
imp 4738 4740
imp 4741 89
imp 4742 89
imp 3573 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4059 4748
spec 2390 17 2509
spec 4749 5 4750
mp 4244 4751 2509
imp 4150 4323
imp 4152 3520
imp 4754 89
imp 4753 4755
imp 4756 89
imp 4757 89
imp 3573 4758
imp 4759 89
imp 4760 89
all 4761
= 824 2934
imp 4763 89
all 4764
imp 4765 89
+ 2939 127
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 2932 4775
imp 4776 89
imp 4777 89
imp 246 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4411 209
imp 4413 119
imp 4788 89
imp 4787 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4124 4797
spec 2390 127 2509
spec 4798 5 4799
mp 2752 4800 2509
= 127 17
= 142 1
mp 4754 2509 2509
intro 4804
intro 4805
mp 4756 2509 4806
intro 4807
dne 4808
mp 4152 4809 2509
refl 17
law 4811
subst 1708 17 1 4810 4812
= 2804 2934
imp 4814 89
all 4815
imp 4816 89
+ 2939 527
= 17 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
imp 4825 89
imp 2932 4826
imp 4827 89
imp 4828 89
imp 246 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4786 3520
imp 4837 4838
= 824 3243
imp 4840 89
all 4841
imp 4842 89
+ 3248 127
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4851 89
imp 3240 4852
imp 4853 89
imp 4854 89
imp 246 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 119
imp 3268 4864
all 4865
spec 4866 5 2509
spec 4839 1 4867
mp 2897 4868 2509
mp 3573 4869 2509
subst 3520 1 17 4813 4870
= 127 6
imp 4150 4872
= 127 5
imp 4152 4874
imp 4875 89
imp 4873 4876
mp 4875 2509 2509
intro 4878
intro 4879
mp 4877 2509 4880
intro 4881
dne 4882
mp 4152 4883 2509
subst 4803 5 17 4871 4884
mp 4802 2509 4885
intro 4886
mp 4753 2509 2509
intro 4888
intro 4889
mp 4756 2509 4890
intro 4891
dne 4892
mp 4150 4893 2509
subst 1708 17 208 4894 4812
= 183 208
refl 6
law 4897
subst 4896 5 1 4870 4898
subst 4195 208 17 4895 4899
mp 4873 2509 2509
intro 4901
intro 4902
mp 4877 2509 4903
intro 4904
dne 4905
mp 4150 4906 2509
subst 4803 6 17 4900 4907
mp 4802 2509 4908
intro 4909
mp 4152 4887 4910
intro 4911
dne 4912
intro 4913
mp 4757 2509 2509
intro 4915
intro 4916
mp 4759 2509 4917
intro 4918
dne 4919
mp 4757 4914 4920
intro 4921
mp 3573 2509 2509
intro 4923
intro 4924
mp 4759 2509 4925
intro 4926
dne 4927
mp 3573 4922 4928
intro 4929
mp 4760 4930 2509
mp 4802 2509 4931
intro 4932
gen 4933
mp 4762 4801 4934
intro 4935
dne 4936
intro 4937
mp 4732 2509 2509
intro 4939
intro 4940
mp 4734 2509 4941
intro 4942
dne 4943
mp 4732 4938 4944
intro 4945
mp 2921 2509 2509
intro 4947
intro 4948
mp 4734 2509 4949
intro 4950
dne 4951
mp 2921 4946 4952
intro 4953
mp 4735 4954 2509
mp 37 2509 4955
intro 4956
gen 4957
mp 4737 4752 4958
intro 4959
dne 4960
intro 4961
intro 4962
gen 4963
gen 4964
intro 4965
gen 4966
mp 4717 4731 4967
mp 2407 4711 4968
intro 4969
imp 4737 89
= 127 208
imp 4150 4972
imp 4152 4449
imp 4974 89
imp 4973 4975
imp 4976 89
imp 4977 89
imp 3573 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
* 722 17
s 4984
= 7 4985
imp 4986 89
all 4987
imp 4988 89
* 1 4985
+ 4990 5
= 127 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4989 4996
imp 4997 89
imp 4998 89
all 4999
= 527 258
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 256 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
all 5010
spec 498 5 2509
spec 5011 1 5012
spec 496 127 5013
= 142 208
imp 4411 5015
imp 4413 4803
imp 5017 89
imp 5016 5018
imp 5019 89
imp 5020 89
imp 4786 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
spec 5024 1 2509
= 142 239
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 237 5032
imp 5033 89
= 671 258
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 256 5039
imp 5040 89
= 671 310
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 308 5046
imp 5047 89
imp 2226 5048
= 671 324
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 323 5054
imp 5055 89
imp 2228 5056
imp 5057 89
imp 5049 5058
imp 5059 89
imp 5041 5060
imp 1558 5061
all 5062
all 5063
= 184 1563
imp 5065 89
all 5066
imp 5067 89
+ 1568 17
= 142 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 5064 5077
imp 5078 89
imp 5079 89
imp 5034 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
spec 3571 17 2509
* 51 17
s 5087
= 231 5088
imp 5089 89
all 5090
imp 5091 89
* 1 5088
+ 5093 0
= 127 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5092 5099
imp 5100 89
* 302 142
s 5102
= 301 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 6
= 527 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
imp 2226 5116
= 7 5103
imp 5118 89
all 5119
imp 5120 89
+ 5108 5
= 527 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 2228 5129
imp 5130 89
imp 5117 5131
imp 5132 89
imp 906 5133
imp 1031 5134
all 5135
all 5136
imp 5137 4999
imp 5138 89
imp 5139 89
imp 5101 5140
imp 5141 89
spec 5083 5 2509
mp 5101 2509 2509
= 824 2718
imp 5145 89
all 5146
imp 5147 89
= 7 547
imp 5149 89
all 5150
imp 5151 89
* 1 547
+ 5153 5
= 671 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
* 1643 527
s 5162
= 301 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 6
= 671 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
imp 2376 5176
= 7 5163
imp 5178 89
all 5179
imp 5180 89
+ 5168 5
= 671 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 2378 5189
imp 5190 89
imp 5177 5191
imp 5192 89
imp 5161 5193
imp 5148 5194
* 302 671
s 5196
= 301 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 6
= 678 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 2226 5210
= 7 5197
imp 5212 89
all 5213
imp 5214 89
+ 5202 5
= 678 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 2228 5223
imp 5224 89
imp 5211 5225
imp 5226 89
imp 687 5227
imp 4094 5228
all 5229
spec 5230 5 2509
spec 5195 1 5231
+ 678 1
= 5233 1757
imp 5234 89
all 5235
imp 5236 89
= 824 849
imp 5238 89
all 5239
imp 5240 89
+ 849 1
= 5242 5
imp 5243 89
all 5244
imp 5245 89
imp 5246 4185
imp 5241 5247
= 721 17
imp 5249 89
all 5250
imp 5251 89
imp 123 2981
imp 5252 5253
all 5254
spec 140 6 2509
spec 5255 671 5256
spec 5248 932 5257
mp 1031 5258 2509
spec 117 671 2509
mp 5237 5259 5260
mp 1761 5232 5261
mp 906 5262 2509
intro 5263
intro 5264
gen 5265
gen 5266
mp 5137 2509 5267
mp 4998 5268 2509
intro 5269
mp 5139 5144 5270
intro 5271
mp 5142 5143 5272
intro 5273
mp 5085 5086 5274
intro 5275
mp 3573 2509 5276
* 1765 17
s 5278
= 301 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 6
= 127 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
= 721 5279
imp 5293 89
all 5294
imp 5295 89
+ 5284 142
= 127 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
* 2608 127
s 5305
= 2804 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 527
= 142 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
= 7 5306
imp 5320 89
all 5321
imp 5322 89
+ 5311 5
= 142 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5331 4803
imp 5319 5332
* 2638 142
s 5334
= 184 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 17
= 527 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
= 7 5335
imp 5349 89
all 5350
imp 5351 89
+ 5340 5
= 527 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 119
imp 5348 5361
all 5362
= 184 547
imp 5364 89
all 5365
imp 5366 89
+ 5153 17
= 671 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5161 119
imp 5375 5376
all 5377
all 5378
= 678 621
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 619 5384
imp 5385 89
= 678 776
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 775 5391
imp 5392 89
imp 5393 119
imp 5386 5394
all 5395
all 5396
all 5397
spec 789 17 2509
spec 5398 5 5399
spec 5379 720 5400
spec 5363 127 5401
spec 5333 208 5402
mp 5304 5403 2509
imp 4150 5292
= 7 5279
imp 5406 89
all 5407
imp 5408 89
+ 5284 5
= 127 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 4152 5417
imp 5418 89
imp 5405 5419
= 2804 722
imp 5421 89
all 5422
imp 5423 89
= 2812 932
imp 5425 89
all 5426
imp 5427 89
* 932 127
s 5429
= 7 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 5
= 142 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
= 301 5306
imp 5444 89
all 5445
imp 5446 89
+ 5311 6
= 142 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5447 5453
imp 5454 89
imp 4411 5455
imp 4413 5331
imp 5457 89
imp 5456 5458
imp 5459 89
imp 5443 5460
imp 5428 5461
imp 1761 5134
all 5463
spec 5464 142 2509
spec 5462 1 5465
spec 107 720 2509
mp 5424 5466 5467
mp 4998 5468 2509
mp 5405 2509 2509
intro 5470
intro 5471
mp 5420 5469 5472
intro 5473
dne 5474
mp 4150 5475 2509
mp 5292 5404 5476
intro 5477
mp 4973 2509 5478
spec 5333 1 5402
mp 5304 5480 2509
mp 5418 2509 2509
intro 5482
intro 5483
mp 5420 5469 5484
intro 5485
dne 5486
mp 4152 5487 2509
mp 5417 5481 5488
intro 5489
mp 4974 5479 5490
intro 5491
mp 4977 5277 5492
intro 5493
mp 4980 5027 5494
intro 5495
mp 5026 2509 5496
intro 5497
gen 5498
mp 5000 5014 5499
intro 5500
dne 5501
intro 5502
mp 1015 2509 2509
intro 5504
intro 5505
mp 2305 2509 5506
intro 5507
dne 5508
mp 1015 5503 5509
intro 5510
mp 2304 2509 2509
intro 5512
intro 5513
mp 2305 2509 5514
intro 5515
dne 5516
mp 2304 5511 5517
intro 5518
mp 2306 2509 2509
intro 5520
intro 5521
mp 2308 2509 5522
intro 5523
dne 5524
mp 2306 5519 5525
intro 5526
mp 246 2509 2509
intro 5528
intro 5529
mp 2308 2509 5530
intro 5531
dne 5532
mp 246 5527 5533
intro 5534
mp 2309 5535 2509
mp 4983 2509 5536
intro 5537
gen 5538
mp 2311 2509 5539
intro 5540
dne 5541
mp 4971 2509 5542
intro 5543
gen 5544
mp 2314 2509 5545
intro 5546
dne 5547
intro 5548
gen 5549
gen 5550
mp 2391 4970 5551
intro 5552
= 17 0
= 721 5088
imp 5555 89
all 5556
imp 5557 89
+ 5093 142
= 127 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
= 7 5088
imp 5567 89
all 5568
imp 5569 89
+ 5093 5
= 127 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 4449
imp 5566 5579
* 51 127
s 5581
= 184 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 17
= 142 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 7 5582
imp 5596 89
all 5597
imp 5598 89
+ 5587 5
= 142 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 119
imp 5595 5608
all 5609
= 671 621
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 619 5615
imp 5616 89
= 671 776
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 775 5622
imp 5623 89
imp 5624 119
imp 5617 5625
all 5626
all 5627
all 5628
spec 789 5 2509
spec 5629 1 5630
spec 787 0 5631
spec 5610 17 5632
spec 5580 0 5633
mp 989 5634 2509
mp 246 5635 2509
intro 5636
mp 989 2509 2509
intro 5638
intro 5639
mp 2339 2509 5640
intro 5641
dne 5642
mp 989 5637 5643
intro 5644
mp 2236 2509 2509
intro 5646
intro 5647
mp 2339 2509 5648
intro 5649
dne 5650
mp 2236 5645 5651
intro 5652
mp 2340 2509 2509
intro 5654
intro 5655
mp 2342 2509 5656
intro 5657
dne 5658
mp 2340 5653 5659
intro 5660
mp 2342 2509 5530
intro 5662
dne 5663
mp 246 5661 5664
intro 5665
mp 2343 5666 2509
mp 5554 2509 5667
intro 5668
gen 5669
mp 2345 2509 5670
intro 5671
dne 5672
mp 1111 2509 5673
intro 5674
gen 5675
mp 2348 2509 5676
intro 5677
dne 5678
intro 5679
gen 5680
mp 2351 5553 5681
intro 5682
imp 2315 89
all 5684
imp 5685 89
imp 2337 5686
all 5687
all 4289
imp 5689 89
ind 2337
spec 4289 0 2509
mp 2247 5692 2509
intro 5693
mp 5690 5691 5694
imp 2421 89
all 5696
imp 5697 89
spec 5696 1 2509
imp 2378 2421
imp 2365 5700
spec 2318 5 2509
spec 5701 1 5702
mp 2301 5703 2509
mp 2228 5704 2509
mp 2315 5699 5705
intro 5706
mp 5698 2509 5707
intro 5708
spec 5696 208 2509
mp 2330 5710 2797
intro 5711
mp 5698 2509 5712
intro 5713
mp 2228 5709 5714
intro 5715
dne 5716
mp 5698 2509 5717
intro 5718
gen 5719
mp 2336 2509 5720
intro 5721
dne 5722
intro 5723
gen 5724
mp 5688 5695 5725
mp 2338 5683 5726
intro 5727
= 2579 2727
imp 5729 89
all 5730
imp 5731 89
+ 2732 722
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 2725 5741
imp 5742 89
imp 5743 89
imp 246 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 7 544
imp 5753 89
all 5754
imp 5755 89
* 1 544
+ 5757 5
= 671 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5756 5763
imp 5764 89
imp 5765 265
imp 2722 5766
all 5767
all 5768
imp 5769 89
imp 5740 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 687 265
imp 4094 5778
all 5779
all 5780
imp 5781 89
imp 4112 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
= 882 851
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 848 5795
imp 5796 89
imp 5797 265
imp 842 5798
all 5799
all 5800
imp 5801 89
imp 838 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
all 5810
all 5811
spec 874 5 2509
spec 5812 1 5813
spec 872 461 5814
spec 5790 183 5815
= 2609 4099
imp 5817 89
all 5818
imp 5819 89
+ 4104 932
= 17 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
imp 5828 89
imp 4097 5829
imp 5830 89
imp 5831 89
imp 246 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
= 2639 4360
imp 5841 89
all 5842
imp 5843 89
+ 4365 1757
= 17 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5844 5850
imp 5851 89
imp 5852 89
imp 4358 5853
imp 5854 89
imp 5855 89
imp 246 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 4411 5740
imp 4413 4339
imp 5866 89
imp 5865 5867
imp 5868 89
= 127 239
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 237 5874
imp 5875 89
= 527 310
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 308 5881
imp 5882 89
imp 2226 5883
= 527 324
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 323 5889
imp 5890 89
imp 2228 5891
imp 5892 89
imp 5884 5893
imp 5894 89
imp 5007 5895
imp 4094 5896
all 5897
all 5898
= 127 5821
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5820 5904
imp 5905 89
imp 5906 89
imp 5899 5907
imp 5908 89
imp 5909 89
imp 5876 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
spec 5862 5 2509
spec 5913 1 2509
= 231 5582
imp 5918 89
all 5919
imp 5920 89
+ 5587 0
= 142 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5921 5927
imp 5928 89
= 231 932
imp 5930 89
all 5931
imp 5932 89
= 231 1757
imp 5934 89
all 5935
imp 5936 89
* 51 142
s 5938
= 7 5939
imp 5940 89
all 5941
imp 5942 89
* 1 5939
+ 5944 5
= 527 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5943 5950
imp 5951 89
imp 5952 5578
imp 5937 5953
spec 5768 0 2509
spec 5954 0 5955
spec 398 527 2509
mp 5933 5956 5957
mp 5929 5958 2509
mp 246 2509 5959
= 5 678
imp 5961 89
* 302 527
s 5963
= 301 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 6
= 671 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
+ 302 1
= 5978 2718
imp 5979 89
all 5980
imp 5981 89
= 1644 3241
imp 5983 89
all 5984
imp 5985 89
* 1643 671
s 5987
= 7 5988
imp 5989 89
all 5990
imp 5991 89
* 1 5988
+ 5993 5
= 678 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5992 5999
imp 6000 89
* 1643 142
s 6002
= 7 6003
imp 6004 89
all 6005
imp 6006 89
* 1 6003
+ 6008 5
= 527 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6007 6014
imp 6015 89
imp 6001 6016
imp 5986 6017
imp 858 5765
imp 4355 6019
all 6020
spec 6021 6 2509
spec 6018 208 6022
= 1644 6
imp 6024 89
all 6025
imp 6026 89
imp 4185 6027
spec 190 6 2509
spec 6028 678 6029
mp 1558 6030 2509
mp 5982 6023 6031
imp 2226 5977
= 7 5964
imp 6034 89
all 6035
imp 6036 89
+ 5969 5
= 671 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 2228 6045
imp 6046 89
imp 6033 6047
= 824 882
imp 6049 89
all 6050
imp 6051 89
* 461 671
s 6053
= 7 6054
imp 6055 89
all 6056
imp 6057 89
* 1 6054
+ 6059 5
= 678 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
= 301 5988
imp 6068 89
all 6069
imp 6070 89
+ 5993 6
= 678 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 2376 6079
imp 2378 6001
imp 6081 89
imp 6080 6082
imp 6083 89
imp 6067 6084
imp 6052 6085
* 302 678
s 6087
= 301 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 6
= 849 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 2226 6101
= 7 6088
imp 6103 89
all 6104
imp 6105 89
+ 6093 5
= 849 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
imp 2228 6114
imp 6115 89
imp 6102 6116
imp 6117 89
imp 858 6118
imp 2929 6119
all 6120
spec 6121 5 2509
spec 6086 1 6122
mp 1558 6123 2509
all 6021
s 3233
= 184 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 892
all 6131
all 6132
= 824 3241
imp 6134 89
all 6135
imp 6136 89
imp 783 6067
imp 6137 6138
imp 6133 6139
s 3308
= 184 6141
imp 6142 89
all 6143
imp 6144 89
* 183 882
s 6146
= 7 6147
imp 6148 89
all 6149
imp 6150 89
* 1 6147
+ 6152 5
= 2925 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6151 6158
imp 6159 89
imp 6160 858
imp 6145 6161
all 6162
all 6163
imp 5765 858
imp 4355 6165
imp 6164 6166
all 6167
* 183 2925
s 6169
= 7 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 5
= 3233 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
imp 6183 891
imp 670 6184
all 6185
all 6186
imp 687 891
imp 899 6188
imp 6187 6189
all 6190
all 6191
* 183 3233
s 6193
= 7 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 5
= 3308 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
= 2925 680
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 677 6212
imp 6213 89
imp 6207 6214
imp 670 6215
all 6216
all 6217
= 849 802
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 800 6223
imp 6224 89
imp 6225 6160
imp 899 6226
imp 6218 6227
all 6228
all 6229
all 6230
* 183 3308
s 6232
= 7 6233
imp 6234 89
all 6235
imp 6236 89
v n13
* 1 6233
+ 6239 5
= 6238 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6237 6245
imp 6246 89
imp 6247 687
imp 670 6248
all 6249
all 6250
imp 906 6183
imp 899 6252
imp 6251 6253
all 6254
all 6255
all 6256
all 6257
v n14
= 6259 884
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 881 6264
imp 6265 89
imp 6266 687
imp 670 6267
all 6268
all 6269
= 3308 680
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 677 6275
imp 6276 89
imp 906 6277
imp 899 6278
imp 6270 6279
all 6280
all 6281
all 6282
all 6283
all 6284
spec 915 527 2509
spec 6285 142 6286
spec 6258 127 6287
spec 6231 17 6288
spec 6192 1757 6289
spec 6168 5 6290
spec 6140 1 6291
mp 6125 6292 2509
mp 2722 6293 2509
mp 265 6294 2509
mp 5765 6124 6295
mp 6033 2509 2509
intro 6297
intro 6298
mp 6048 6296 6299
intro 6300
dne 6301
mp 2226 6302 2509
mp 5977 6032 6303
intro 6304
mp 2227 2509 6305
spec 6018 1 6022
mp 5982 6307 6031
mp 6046 2509 2509
intro 6309
intro 6310
mp 6048 6296 6311
intro 6312
dne 6313
mp 2228 6314 2509
mp 6045 6308 6315
intro 6316
mp 2229 6306 6317
intro 6318
intro 6319
= 25 849
imp 6321 89
all 6322
imp 6323 89
imp 3520 89
imp 6325 4185
imp 136 6326
spec 225 5 2509
spec 6327 678 6328
= 824 6
imp 6330 89
all 6331
imp 6332 89
imp 6333 136
spec 430 5 2509
spec 6334 678 6335
mp 2722 6336 2509
mp 6324 6329 6337
mp 5962 6338 2509
mp 1558 6320 6339
mp 2232 2509 6340
intro 6341
* 300 142
s 6343
= 5978 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 183
= 527 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 2280 6357
= 184 6344
imp 6359 89
all 6360
imp 6361 89
+ 6349 17
= 527 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6362 6368
imp 6369 89
imp 2281 6370
imp 6371 89
imp 6358 6372
imp 6373 89
subst 278 5 678 2509 4473
= 267 882
imp 6376 89
all 6377
imp 6378 89
= 59 2925
imp 6380 89
all 6381
imp 6382 89
= 1 882
imp 277 6384
imp 6383 6385
all 6386
imp 6387 89
imp 6379 6388
imp 6389 89
+ 2925 2213
= 6391 2216
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6390 6399
imp 6400 89
s 3241
* 6402 142
s 6403
= 301 6404
imp 6405 89
all 6406
imp 6407 89
* 1 6404
+ 6409 6
= 527 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6408 6415
imp 6416 89
imp 6401 6417
imp 6401 89
= 7 6404
imp 6420 89
all 6421
imp 6422 89
+ 6409 5
= 527 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
imp 6419 6431
imp 6432 89
imp 6418 6433
imp 6434 89
* 2718 127
s 6436
= 7 6437
imp 6438 89
all 6439
imp 6440 89
* 1 6437
+ 6442 5
= 142 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6441 6448
imp 6449 89
= 2837 6437
imp 6451 89
all 6452
imp 6453 89
+ 6442 678
= 142 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
+ 2718 1
* 3241 142
s 6464
= 6463 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 849
= 527 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
= 7 6465
imp 6479 89
all 6480
imp 6481 89
+ 6470 5
= 527 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
= 678 1
imp 6490 6491
imp 6478 6492
* 3316 527
s 6494
= 184 6495
imp 6496 89
all 6497
imp 6498 89
* 1 6495
+ 6500 17
= 671 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6499 6506
imp 6507 89
= 7 6495
imp 6509 89
all 6510
imp 6511 89
+ 6500 5
= 671 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6512 6518
imp 6519 89
imp 6520 119
imp 6508 6521
all 6522
= 184 6054
imp 6524 89
all 6525
imp 6526 89
+ 6059 17
= 678 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6067 119
imp 6535 6536
all 6537
all 6538
= 849 621
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 619 6544
imp 6545 89
= 849 776
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 775 6551
imp 6552 89
imp 6553 119
imp 6546 6554
all 6555
all 6556
all 6557
spec 789 127 2509
spec 6558 17 6559
spec 6539 678 6560
spec 6523 671 6561
spec 6493 1 6562
* 2718 527
s 6564
= 2837 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 678
= 671 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
= 6463 2718
imp 6579 89
all 6580
imp 6581 89
+ 3241 1
= 6583 3241
imp 6584 89
all 6585
imp 6586 89
* 3241 671
s 6588
= 7 6589
imp 6590 89
all 6591
imp 6592 89
* 1 6589
+ 6594 5
= 678 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6593 6600
imp 6601 89
imp 6602 6490
imp 6587 6603
spec 6021 678 2509
spec 6604 671 6605
spec 107 1757 2509
mp 6582 6606 6607
mp 6578 6608 2509
mp 6462 6563 6609
= 184 584
imp 6611 89
all 6612
imp 6613 89
* 1 584
+ 6615 17
= 527 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
subst 6623 5 678 2509 2509
mp 6450 6610 6624
subst 6435 671 1 6625 2509
subst 6374 678 5 6375 6626
mp 2232 2509 6627
intro 6628
mp 5962 6342 6629
intro 6630
dne 6631
intro 6632
intro 6633
gen 6634
gen 6635
mp 2725 2509 6636
mp 5740 6637 2509
intro 6638
mp 5743 5960 6639
intro 6640
mp 5746 5917 6641
intro 6642
mp 5915 5916 6643
intro 6644
intro 6645
intro 2509
mp 5865 2509 6647
mp 4411 2509 2509
intro 6649
dne 6650
intro 6651
mp 5866 6648 6652
intro 6653
mp 5869 6646 6654
intro 6655
mp 5769 2509 2509
intro 6657
intro 6658
mp 5771 2509 6659
intro 6660
dne 6661
mp 5769 6656 6662
intro 6663
mp 5740 2509 2509
intro 6665
intro 6666
mp 5771 2509 6667
intro 6668
dne 6669
mp 5740 6664 6670
intro 6671
mp 5772 6672 2509
mp 5864 2509 6673
intro 6674
gen 6675
mp 5774 2509 6676
intro 6677
dne 6678
mp 5840 2509 6679
intro 6680
gen 6681
mp 5777 5816 6682
intro 6683
dne 6684
intro 6685
mp 838 2509 2509
intro 6687
intro 6688
mp 2291 2509 6689
intro 6690
dne 6691
mp 838 6686 6692
intro 6693
mp 2290 2509 2509
intro 6695
intro 6696
mp 2291 2509 6697
intro 6698
dne 6699
mp 2290 6694 6700
intro 6701
mp 2292 2509 2509
intro 6703
intro 6704
mp 2294 2509 6705
intro 6706
dne 6707
mp 2292 6702 6708
intro 6709
mp 2294 2509 5530
intro 6711
dne 6712
mp 246 6710 6713
intro 6714
mp 2295 6715 2509
mp 5752 2509 6716
intro 6717
gen 6718
mp 2297 2509 6719
intro 6720
dne 6721
mp 2702 2509 6722
intro 6723
gen 6724
mp 2300 2509 6725
intro 6726
dne 6727
intro 6728
intro 6729
gen 6730
gen 6731
mp 2334 5728 6732
intro 6733
imp 4339 5770
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
spec 5790 17 5815
= 2812 4099
imp 6743 89
all 6744
imp 6745 89
+ 4104 671
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
imp 6754 89
imp 4097 6755
imp 6756 89
imp 6757 89
imp 246 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
= 2837 4360
imp 6767 89
all 6768
imp 6769 89
+ 4365 678
= 17 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6770 6776
imp 6777 89
imp 6778 89
imp 4358 6779
imp 6780 89
imp 6781 89
imp 246 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
= 127 6747
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6746 6795
imp 6796 89
imp 6797 89
imp 5899 6798
imp 6799 89
imp 6800 89
imp 5876 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
spec 6788 5 2509
spec 6804 1 2509
mp 4339 6637 2509
intro 6809
mp 4342 5960 6810
intro 6811
mp 4345 6808 6812
intro 6813
mp 6806 6807 6814
intro 6815
intro 6816
mp 5865 2509 6652
mp 5866 6818 6647
intro 6819
mp 5869 6817 6820
intro 6821
mp 6735 2509 6659
intro 6823
dne 6824
mp 5769 6822 6825
intro 6826
mp 4339 2509 2509
intro 6828
intro 6829
mp 6735 2509 6830
intro 6831
dne 6832
mp 4339 6827 6833
intro 6834
mp 6736 6835 2509
mp 6790 2509 6836
intro 6837
gen 6838
mp 6738 2509 6839
intro 6840
dne 6841
mp 6766 2509 6842
intro 6843
gen 6844
mp 6741 6742 6845
intro 6846
dne 6847
intro 6848
mp 838 6849 6692
intro 6850
mp 2290 6851 6700
intro 6852
mp 2292 6853 6708
intro 6854
mp 246 6855 6713
intro 6856
mp 2295 6857 2509
mp 4351 2509 6858
intro 6859
gen 6860
mp 2297 2509 6861
intro 6862
dne 6863
mp 4244 2509 6864
intro 6865
gen 6866
mp 2300 2509 6867
intro 6868
dne 6869
intro 6870
intro 6871
gen 6872
gen 6873
mp 2319 6734 6874
intro 6875
spec 976 1 2509
imp 4185 2281
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
spec 500 1 2509
imp 1061 407
spec 1074 5 2509
spec 6884 1 6885
mp 931 6886 2509
mp 407 6883 6887
imp 2981 2281
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
* 2212 17
+ 6894 2211
= 59 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 2268
imp 6900 89
imp 6901 89
imp 1086 6902
imp 6903 89
imp 6904 89
all 6905
+ 6895 2213
= 6907 2216
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
+ 2215 2211
spec 2277 6915 2509
* 2212 127
+ 6917 17
+ 6918 2213
+ 17 2215
= 6919 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
all 6927
spec 1353 2212 2509
spec 6928 1 6929
spec 6927 2211 6930
mp 6914 6916 6931
= 2804 5
imp 6933 89
all 6934
imp 6935 89
imp 6936 2281
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
spec 6939 1 2509
imp 526 89
spec 718 1 2509
spec 717 127 6944
spec 1474 1 2509
mp 1086 6946 2509
+ 6895 51
= 59 6948
imp 6949 89
all 6950
imp 6951 89
+ 6917 2211
= 70 6953
imp 6954 89
all 6955
imp 6956 89
+ 6953 5
= 70 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 1110
imp 6957 6963
+ 2213 2211
spec 1199 1 2509
spec 1198 6965 6966
spec 6964 51 6967
mp 6899 6968 2509
s 6965
+ 6965 51
s 6895
= 6972 1
+ 5 5
+ 5 6974
+ 5 6975
+ 5 6976
+ 5 6977
+ 51 6978
+ 51 6979
+ 51 6980
+ 51 6981
+ 51 6982
+ 51 6983
= 1 6948
= 6948 1
+ 6983 51
+ 17 17
+ 17 6988
+ 17 6989
+ 17 6990
+ 17 6991
+ 51 6992
+ 51 6993
+ 51 6994
+ 51 6995
+ 51 6996
+ 6997 51
= 6998 1
+ 6982 51
+ 51 7000
+ 6996 51
+ 51 7002
= 7003 231
= 7002 1
+ 6981 51
+ 51 7006
+ 6995 51
+ 51 7008
= 7009 231
= 7008 1
+ 6980 51
+ 51 7012
+ 6994 51
+ 51 7014
= 7015 231
= 7014 1
+ 6979 51
+ 51 7018
+ 6993 51
+ 51 7020
= 7021 231
= 7020 1
+ 6978 51
+ 51 7024
+ 6992 51
+ 51 7026
= 7027 231
= 7026 1
+ 51 6977
+ 5 7030
+ 17 231
+ 51 25
= 7032 7033
+ 127 8
+ 5 128
= 7035 7036
all 7037
spec 34 5 2509
spec 7038 51 7039
spec 7034 6977 7040
+ 6977 51
+ 5 7042
+ 6991 51
+ 17 7044
= 7045 25
= 7044 1
+ 51 6976
+ 5 7048
spec 7034 6976 7040
+ 6976 51
+ 5 7051
+ 6990 51
+ 17 7053
= 7054 25
= 7053 1
+ 51 6975
+ 5 7057
spec 7034 6975 7040
+ 6975 51
+ 5 7060
+ 6989 51
+ 17 7062
= 7063 25
= 7062 1
+ 51 6974
+ 5 7066
spec 7034 6974 7040
+ 6974 51
+ 5 7069
+ 6988 51
+ 17 7071
= 7072 25
= 7071 1
+ 51 5
+ 5 7075
spec 7034 5 7040
+ 5 51
+ 5 7078
+ 17 51
+ 17 7080
= 7081 25
= 25 42
spec 15 5 2509
spec 7083 51 7084
refl 7079
law 7086
subst 7082 7078 7075 7085 7087
+ 6988 1
+ 17 25
= 7089 7090
= 174 7035
all 7092
spec 23 5 2509
spec 7093 5 7094
spec 7091 51 7095
subst 7074 7079 7076 7088 7096
subst 7074 7076 7066 7077 7097
refl 7070
law 7099
subst 7073 7069 7066 7098 7100
+ 6989 1
+ 17 7089
= 7102 7103
spec 7093 6974 7094
spec 7104 51 7105
subst 7065 7070 7067 7101 7106
subst 7065 7067 7057 7068 7107
refl 7061
law 7109
subst 7064 7060 7057 7108 7110
+ 6990 1
+ 17 7102
= 7112 7113
spec 7093 6975 7094
spec 7114 51 7115
subst 7056 7061 7058 7111 7116
subst 7056 7058 7048 7059 7117
refl 7052
law 7119
subst 7055 7051 7048 7118 7120
+ 6991 1
+ 17 7112
= 7122 7123
spec 7093 6976 7094
spec 7124 51 7125
subst 7047 7052 7049 7121 7126
subst 7047 7049 7030 7050 7127
refl 7043
law 7129
subst 7046 7042 7030 7128 7130
+ 6992 1
+ 17 7122
= 7132 7133
spec 7093 6977 7094
spec 7134 51 7135
subst 7029 7043 7031 7131 7136
subst 7029 7031 6979 7041 7137
refl 7025
law 7139
subst 7028 7024 6979 7138 7140
+ 6993 1
+ 51 7132
= 7142 7143
+ 7075 1
+ 51 8
= 7145 7146
all 7147
spec 23 51 2509
spec 7148 6978 7149
spec 7144 51 7150
subst 7023 7025 6980 7141 7151
refl 7019
law 7153
subst 7022 7018 6980 7152 7154
+ 6994 1
+ 51 7142
= 7156 7157
spec 7148 6979 7149
spec 7158 51 7159
subst 7017 7019 6981 7155 7160
refl 7013
law 7162
subst 7016 7012 6981 7161 7163
+ 6995 1
+ 51 7156
= 7165 7166
spec 7148 6980 7149
spec 7167 51 7168
subst 7011 7013 6982 7164 7169
refl 7007
law 7171
subst 7010 7006 6982 7170 7172
+ 6996 1
+ 51 7165
= 7174 7175
spec 7148 6981 7149
spec 7176 51 7177
subst 7005 7007 6983 7173 7178
refl 7001
law 7180
subst 7004 7000 6983 7179 7181
+ 6997 1
+ 51 7174
= 7183 7184
spec 7148 6982 7149
spec 7185 51 7186
subst 6999 7001 6984 7182 7187
+ 1 51
= 6948 7189
= 6895 1
+ 51 51
+ 51 7192
+ 51 7193
+ 51 7194
+ 6978 7195
+ 6992 7195
= 7197 1
+ 51 7030
+ 51 7199
+ 51 7200
+ 51 7201
+ 5 7202
+ 51 6991
+ 51 7204
+ 51 7205
+ 51 7206
+ 51 7207
+ 17 7208
= 7209 1
+ 5 7201
+ 51 7211
+ 17 7207
+ 51 7213
= 7214 231
= 7213 1
+ 5 7200
+ 51 7217
+ 17 7206
+ 51 7219
= 7220 231
= 7219 1
+ 5 7199
+ 51 7223
+ 17 7205
+ 51 7225
= 7226 231
= 7225 1
+ 51 7031
+ 17 7204
+ 51 7230
= 7231 231
refl 7229
law 7233
subst 7232 7031 6979 7041 7234
spec 7034 7030 7040
subst 7228 7229 6980 7235 7236
refl 7224
law 7238
subst 7227 7223 6980 7237 7239
spec 7034 7199 7040
subst 7222 7224 6981 7240 7241
refl 7218
law 7243
subst 7221 7217 6981 7242 7244
spec 7034 7200 7040
subst 7216 7218 6982 7245 7246
refl 7212
law 7248
subst 7215 7211 6982 7247 7249
spec 7034 7201 7040
subst 7210 7212 6983 7250 7251
+ 6977 7195
+ 5 7253
+ 6991 7195
+ 17 7255
= 7256 25
= 7255 1
+ 51 7048
+ 51 7259
+ 51 7260
+ 51 7261
+ 5 7262
+ 51 6990
+ 51 7264
+ 51 7265
+ 51 7266
+ 51 7267
+ 17 7268
= 7269 1
+ 5 7261
+ 51 7271
+ 17 7267
+ 51 7273
= 7274 231
= 7273 1
+ 5 7260
+ 51 7277
+ 17 7266
+ 51 7279
= 7280 231
= 7279 1
+ 5 7259
+ 51 7283
+ 17 7265
+ 51 7285
= 7286 231
= 7285 1
+ 51 7049
+ 17 7264
+ 51 7290
= 7291 231
refl 7289
law 7293
subst 7292 7049 7030 7050 7294
spec 7034 7048 7040
subst 7288 7289 7199 7295 7296
refl 7284
law 7298
subst 7287 7283 7199 7297 7299
spec 7034 7259 7040
subst 7282 7284 7200 7300 7301
refl 7278
law 7303
subst 7281 7277 7200 7302 7304
spec 7034 7260 7040
subst 7276 7278 7201 7305 7306
refl 7272
law 7308
subst 7275 7271 7201 7307 7309
spec 7034 7261 7040
subst 7270 7272 7202 7310 7311
+ 6976 7195
+ 5 7313
+ 6990 7195
+ 17 7315
= 7316 25
= 7315 1
+ 51 7057
+ 51 7319
+ 51 7320
+ 51 7321
+ 5 7322
+ 51 6989
+ 51 7324
+ 51 7325
+ 51 7326
+ 51 7327
+ 17 7328
= 7329 1
+ 5 7321
+ 51 7331
+ 17 7327
+ 51 7333
= 7334 231
= 7333 1
+ 5 7320
+ 51 7337
+ 17 7326
+ 51 7339
= 7340 231
= 7339 1
+ 5 7319
+ 51 7343
+ 17 7325
+ 51 7345
= 7346 231
= 7345 1
+ 51 7058
+ 17 7324
+ 51 7350
= 7351 231
refl 7349
law 7353
subst 7352 7058 7048 7059 7354
spec 7034 7057 7040
subst 7348 7349 7259 7355 7356
refl 7344
law 7358
subst 7347 7343 7259 7357 7359
spec 7034 7319 7040
subst 7342 7344 7260 7360 7361
refl 7338
law 7363
subst 7341 7337 7260 7362 7364
spec 7034 7320 7040
subst 7336 7338 7261 7365 7366
refl 7332
law 7368
subst 7335 7331 7261 7367 7369
spec 7034 7321 7040
subst 7330 7332 7262 7370 7371
+ 6975 7195
+ 5 7373
+ 6989 7195
+ 17 7375
= 7376 25
= 7375 1
+ 51 7066
+ 51 7379
+ 51 7380
+ 51 7381
+ 5 7382
+ 51 6988
+ 51 7384
+ 51 7385
+ 51 7386
+ 51 7387
+ 17 7388
= 7389 1
+ 5 7381
+ 51 7391
+ 17 7387
+ 51 7393
= 7394 231
= 7393 1
+ 5 7380
+ 51 7397
+ 17 7386
+ 51 7399
= 7400 231
= 7399 1
+ 5 7379
+ 51 7403
+ 17 7385
+ 51 7405
= 7406 231
= 7405 1
+ 51 7067
+ 17 7384
+ 51 7410
= 7411 231
refl 7409
law 7413
subst 7412 7067 7057 7068 7414
spec 7034 7066 7040
subst 7408 7409 7319 7415 7416
refl 7404
law 7418
subst 7407 7403 7319 7417 7419
spec 7034 7379 7040
subst 7402 7404 7320 7420 7421
refl 7398
law 7423
subst 7401 7397 7320 7422 7424
spec 7034 7380 7040
subst 7396 7398 7321 7425 7426
refl 7392
law 7428
subst 7395 7391 7321 7427 7429
spec 7034 7381 7040
subst 7390 7392 7322 7430 7431
+ 6974 7195
+ 5 7433
+ 6988 7195
+ 17 7435
= 7436 25
= 7435 1
+ 51 7075
+ 51 7439
+ 51 7440
+ 51 7441
+ 5 7442
+ 51 17
+ 51 7444
+ 51 7445
+ 51 7446
+ 51 7447
+ 17 7448
= 7449 1
+ 5 7441
+ 51 7451
+ 17 7447
+ 51 7453
= 7454 231
= 7453 1
+ 5 7440
+ 51 7457
+ 17 7446
+ 51 7459
= 7460 231
= 7459 1
+ 5 7439
+ 51 7463
+ 17 7445
+ 51 7465
= 7466 231
= 7465 1
+ 51 7076
+ 17 7444
+ 51 7470
= 7471 231
refl 7469
law 7473
subst 7472 7076 7066 7077 7474
spec 7034 7075 7040
subst 7468 7469 7379 7475 7476
refl 7464
law 7478
subst 7467 7463 7379 7477 7479
spec 7034 7439 7040
subst 7462 7464 7380 7480 7481
refl 7458
law 7483
subst 7461 7457 7380 7482 7484
spec 7034 7440 7040
subst 7456 7458 7381 7485 7486
refl 7452
law 7488
subst 7455 7451 7381 7487 7489
spec 7034 7441 7040
subst 7450 7452 7382 7490 7491
+ 5 7195
+ 5 7493
+ 17 7195
+ 17 7495
= 7496 25
= 7495 1
+ 5 7194
+ 51 7499
+ 17 7194
+ 51 7501
= 7502 231
= 7501 1
+ 5 7193
+ 51 7505
+ 17 7193
+ 51 7507
= 7508 231
= 7507 1
+ 5 7192
+ 51 7511
+ 17 7192
+ 51 7513
= 7514 231
= 7513 1
+ 51 7078
+ 51 7080
= 7518 231
refl 7517
law 7520
subst 7519 7078 7075 7085 7521
spec 7034 51 7040
subst 7516 7517 7439 7522 7523
refl 7512
law 7525
subst 7515 7511 7439 7524 7526
spec 7034 7192 7040
subst 7510 7512 7440 7527 7528
refl 7506
law 7530
subst 7509 7505 7440 7529 7531
spec 7034 7193 7040
subst 7504 7506 7441 7532 7533
refl 7500
law 7535
subst 7503 7499 7441 7534 7536
spec 7034 7194 7040
subst 7498 7500 7442 7537 7538
refl 7494
law 7540
subst 7497 7493 7442 7539 7541
spec 7091 7195 7095
subst 7438 7494 7443 7542 7543
subst 7438 7443 7382 7492 7544
refl 7434
law 7546
subst 7437 7433 7382 7545 7547
spec 7104 7195 7105
subst 7378 7434 7383 7548 7549
subst 7378 7383 7322 7432 7550
refl 7374
law 7552
subst 7377 7373 7322 7551 7553
spec 7114 7195 7115
subst 7318 7374 7323 7554 7555
subst 7318 7323 7262 7372 7556
refl 7314
law 7558
subst 7317 7313 7262 7557 7559
spec 7124 7195 7125
subst 7258 7314 7263 7560 7561
subst 7258 7263 7202 7312 7562
refl 7254
law 7564
subst 7257 7253 7202 7563 7565
spec 7134 7195 7135
subst 7198 7254 7203 7566 7567
subst 7198 7203 6983 7252 7568
+ 6978 2211
+ 6992 2211
= 7571 7132
= 2211 1
+ 7194 51
= 7574 1
+ 7193 51
+ 51 7576
= 7577 231
= 7576 1
+ 7192 51
+ 51 7580
= 7581 231
+ 7192 1
+ 51 231
= 7583 7584
spec 7148 51 7149
spec 7585 51 7586
refl 7581
law 7588
subst 7582 7580 7193 7587 7589
+ 7193 1
+ 51 7583
= 7591 7592
spec 7148 7192 7149
spec 7593 51 7594
subst 7579 7581 7194 7590 7595
refl 7577
law 7597
subst 7578 7576 7194 7596 7598
+ 7194 1
+ 51 7591
= 7600 7601
spec 7148 7193 7149
spec 7602 51 7603
subst 7575 7577 7195 7599 7604
s 7194
= 1 7574
+ 7194 0
s 7608
= 7609 208
add0 7194
law 7611
refl 7609
law 7613
subst 7610 7608 7194 7612 7614
addS 7194 0
law 7616
subst 7575 7609 7606 7615 7617
refl 7574
law 7619
subst 7607 7574 7606 7618 7620
= 2211 208
= 1917 1
s 7193
= 1 7576
+ 7193 0
s 7626
= 7627 208
add0 7193
law 7629
refl 7627
law 7631
subst 7628 7626 7193 7630 7632
addS 7193 0
law 7634
subst 7579 7627 7624 7633 7635
refl 7576
law 7637
subst 7625 7576 7624 7636 7638
= 1917 208
= 285 1
s 7192
= 1 7580
= 7580 1
+ 7192 0
s 7645
= 7646 208
add0 7192
law 7648
refl 7646
law 7650
subst 7647 7645 7192 7649 7651
addS 7192 0
law 7653
subst 7644 7646 7642 7652 7654
refl 7580
law 7656
subst 7643 7580 7642 7655 7657
= 285 208
= 1 7192
= 7192 1
+ 51 0
s 7662
= 7663 208
add0 51
law 7665
refl 7663
law 7667
subst 7664 7662 51 7666 7668
addS 51 0
law 7670
subst 7661 7663 266 7669 7671
refl 7192
law 7673
subst 7660 7192 266 7672 7674
refl 285
law 7676
subst 7659 266 7192 7675 7677
subst 7641 7642 7580 7658 7678
subst 7641 7580 7193 7587 7679
refl 1917
law 7681
subst 7640 285 7193 7680 7682
subst 7623 7624 7576 7639 7683
subst 7623 7576 7194 7596 7684
refl 2211
law 7686
subst 7622 1917 7194 7685 7687
subst 7573 7606 7574 7621 7688
subst 7573 7574 7195 7605 7689
refl 7570
law 7691
subst 7572 2211 7195 7690 7692
+ 1 2211
= 6895 7694
= 6894 1
+ 51 7195
* 7697 5
* 7697 17
= 7699 1
* 7195 5
+ 232 7701
* 7195 17
+ 5087 7703
= 7704 1
+ 5 7701
+ 17 7703
= 7707 25
= 7703 1
* 7194 5
+ 232 7710
* 7194 17
+ 5087 7712
= 7713 1
+ 5 7710
+ 17 7712
= 7716 25
= 7712 1
* 7193 5
+ 232 7719
* 7193 17
+ 5087 7721
= 7722 1
+ 5 7719
+ 17 7721
= 7725 25
= 7721 1
* 7192 5
+ 232 7728
* 7192 17
+ 5087 7730
= 7731 1
+ 5 7728
+ 17 7730
= 7734 25
= 7730 1
+ 232 232
+ 5087 5087
= 7738 1
+ 5 232
+ 17 5087
= 7741 25
spec 56 5 2509
refl 7740
law 7744
subst 7742 232 5 7743 7745
+ 1 5087
= 7738 7747
refl 7737
law 7749
subst 7748 232 5 7743 7750
subst 7739 7740 6974 7746 7751
* 7192 1
+ 55 55
= 7753 7754
* 7075 1
+ 55 59
= 7756 7757
all 7758
spec 80 51 2509
spec 7759 51 7760
spec 7755 5 7761
subst 7736 7737 6974 7752 7762
refl 7733
law 7764
subst 7735 7728 6974 7763 7765
+ 1 7730
= 7731 7767
refl 7729
law 7769
subst 7768 232 5 7743 7770
subst 7732 7733 6975 7766 7771
* 7193 1
+ 55 7753
= 7773 7774
spec 7759 7192 7760
spec 7775 5 7776
subst 7727 7729 6975 7772 7777
refl 7724
law 7779
subst 7726 7719 6975 7778 7780
+ 1 7721
= 7722 7782
refl 7720
law 7784
subst 7783 232 5 7743 7785
subst 7723 7724 6976 7781 7786
* 7194 1
+ 55 7773
= 7788 7789
spec 7759 7193 7760
spec 7790 5 7791
subst 7718 7720 6976 7787 7792
refl 7715
law 7794
subst 7717 7710 6976 7793 7795
+ 1 7712
= 7713 7797
refl 7711
law 7799
subst 7798 232 5 7743 7800
subst 7714 7715 6977 7796 7801
* 7195 1
+ 55 7788
= 7803 7804
spec 7759 7194 7760
spec 7805 5 7806
subst 7709 7711 6977 7802 7807
refl 7706
law 7809
subst 7708 7701 6977 7808 7810
+ 1 7703
= 7704 7812
refl 7702
law 7814
subst 7813 232 5 7743 7815
subst 7705 7706 6978 7811 7816
* 7697 1
+ 55 7803
= 7818 7819
spec 7759 7195 7760
spec 7820 5 7821
subst 7700 7702 6978 7817 7822
* 1 17
= 6894 7824
= 2212 1
+ 7195 51
= 7827 1
+ 51 7574
= 7829 231
refl 7829
law 7831
subst 7830 7574 7195 7605 7832
+ 7195 1
+ 51 7600
= 7834 7835
spec 7148 7194 7149
spec 7836 51 7837
subst 7828 7829 7697 7833 7838
s 7195
= 1 7827
+ 7195 0
s 7842
= 7843 208
add0 7195
law 7845
refl 7843
law 7847
subst 7844 7842 7195 7846 7848
addS 7195 0
law 7850
subst 7828 7843 7840 7849 7851
refl 7827
law 7853
subst 7841 7827 7840 7852 7854
= 2212 208
refl 2212
law 7857
subst 7856 2211 7195 7690 7858
subst 7826 7840 7827 7855 7859
subst 7826 7827 7697 7839 7860
refl 2213
law 7862
subst 7825 2212 7697 7861 7863
subst 7696 7698 6978 7823 7864
refl 6965
law 7866
subst 7695 2213 6978 7865 7867
subst 7191 7570 7196 7693 7868
subst 7191 7196 6983 7569 7869
refl 6971
law 7871
subst 7190 6965 6983 7870 7872
subst 6986 6987 6984 7188 7873
subst 6985 6971 6984 7874 7872
s 6983
= 1 6998
+ 6983 0
s 7878
+ 6997 0
s 7880
= 7881 208
add0 6983
law 7883
refl 7879
law 7885
subst 7882 7878 6983 7884 7886
addS 6983 0
law 7888
subst 6999 7879 7876 7887 7889
refl 6987
law 7891
subst 7877 6987 7876 7890 7892
= 6972 208
refl 6970
law 7895
subst 7894 6965 6983 7870 7896
subst 6973 7876 6987 7893 7897
subst 6973 6987 6984 7188 7898
subst 6973 6984 6971 7875 7899
* 17 2212
* 127 2212
= 7902 1
= 6917 1
* 2212 6
* 2212 183
= 7906 1
= 1 6972
subst 7908 6970 6984 7899 7896
* 7697 7075
* 7697 7444
= 7911 1
+ 7075 7202
+ 7444 7208
= 7914 1
+ 51 7203
+ 51 7209
= 7917 231
refl 7916
law 7919
subst 7918 7203 6983 7252 7920
+ 7444 1
= 7922 7033
spec 7148 5 7149
spec 7923 7202 7924
subst 7915 7916 6984 7921 7925
* 51 7075
* 7195 7075
+ 7927 7928
* 51 7444
* 7195 7444
+ 7930 7931
= 7932 1
+ 7075 7928
+ 7444 7931
= 7935 7922
= 7931 1
+ 7075 7261
+ 7444 7267
= 7939 1
spec 7923 7261 7924
subst 7940 7272 7202 7310 7941
* 7194 7075
+ 7927 7943
* 7194 7444
+ 7930 7945
= 7946 1
+ 7075 7943
+ 7444 7945
= 7949 7922
= 7945 1
+ 7075 7320
+ 7444 7326
= 7953 1
spec 7923 7320 7924
subst 7954 7338 7261 7365 7955
* 7193 7075
+ 7927 7957
* 7193 7444
+ 7930 7959
= 7960 1
+ 7075 7957
+ 7444 7959
= 7963 7922
= 7959 1
+ 7075 7379
+ 7444 7385
= 7967 1
spec 7923 7379 7924
subst 7968 7404 7320 7420 7969
* 7192 7075
+ 7927 7971
* 7192 7444
+ 7930 7973
= 7974 1
+ 7075 7971
+ 7444 7973
= 7977 7922
= 7973 1
+ 7075 7075
+ 7444 7444
= 7981 1
spec 7923 7075 7924
subst 7982 7469 7379 7475 7983
+ 7927 7927
+ 7930 7930
= 7986 1
+ 7075 7927
+ 7444 7930
= 7989 7922
= 7930 1
* 51 51
+ 7992 232
+ 7992 5087
= 7994 1
+ 51 232
+ 51 5087
= 7997 231
refl 7996
law 7999
subst 7998 232 5 7743 8000
= 7994 7747
spec 56 51 2509
refl 7993
law 8004
subst 8002 7992 51 8003 8005
subst 7995 7996 7075 8001 8006
* 51 231
+ 7992 55
= 8008 8009
* 51 8
+ 232 55
= 8011 8012
all 8013
spec 74 51 2509
spec 8014 51 8015
spec 8010 5 8016
subst 7991 7993 7075 8007 8017
refl 7988
law 8019
subst 7990 7927 7075 8018 8020
+ 1 7930
= 7986 8022
refl 7985
law 8024
subst 8023 7927 7075 8018 8025
subst 7987 7988 7980 8021 8026
spec 7755 7075 7761
subst 7979 7985 7980 8027 8028
subst 7979 7980 7379 7984 8029
refl 7976
law 8031
subst 7978 7971 7379 8030 8032
+ 1 7973
= 7974 8034
refl 7972
law 8036
subst 8035 7927 7075 8018 8037
subst 7975 7976 7966 8033 8038
spec 7775 7075 7776
subst 7965 7972 7966 8039 8040
subst 7965 7966 7320 7970 8041
refl 7962
law 8043
subst 7964 7957 7320 8042 8044
+ 1 7959
= 7960 8046
refl 7958
law 8048
subst 8047 7927 7075 8018 8049
subst 7961 7962 7952 8045 8050
spec 7790 7075 7791
subst 7951 7958 7952 8051 8052
subst 7951 7952 7261 7956 8053
refl 7948
law 8055
subst 7950 7943 7261 8054 8056
+ 1 7945
= 7946 8058
refl 7944
law 8060
subst 8059 7927 7075 8018 8061
subst 7947 7948 7938 8057 8062
spec 7805 7075 7806
subst 7937 7944 7938 8063 8064
subst 7937 7938 7202 7942 8065
refl 7934
law 8067
subst 7936 7928 7202 8066 8068
+ 1 7931
= 7932 8070
refl 7929
law 8072
subst 8071 7927 7075 8018 8073
subst 7933 7934 7913 8069 8074
spec 7820 7075 7821
subst 7912 7929 7913 8075 8076
subst 7912 7913 6984 7926 8077
* 7697 6
* 7697 183
= 8080 7818
= 1 7080
= 7080 1
+ 5 0
s 8084
s 3583
= 8086 208
add0 5
law 8088
refl 8085
law 8090
subst 8087 8084 5 8089 8091
addS 5 0
law 8093
subst 8083 8085 6 8092 8094
refl 7078
law 8096
subst 8082 7078 6 8095 8097
subst 4195 7078 7075 7085 8098
refl 8079
law 8100
subst 8081 6 7075 8099 8101
* 1 183
= 7906 8103
refl 7905
law 8105
subst 8104 2212 7697 7861 8106
subst 7907 8079 7910 8102 8107
subst 7907 7910 6984 8078 8108
subst 7907 6984 6970 7909 8109
= 6917 2215
refl 6894
law 8112
subst 8111 17 6 2509 8113
subst 7904 7905 6970 8110 8114
= 1 6917
* 7697 127
= 8117 1
* 7195 127
+ 5581 8119
= 8120 1
+ 127 8119
= 8122 128
= 8119 1
* 7194 127
+ 5581 8125
= 8126 1
+ 127 8125
= 8128 128
= 8125 1
* 7193 127
+ 5581 8131
= 8132 1
+ 127 8131
= 8134 128
= 8131 1
* 7192 127
+ 5581 8137
= 8138 1
+ 127 8137
= 8140 128
= 8137 1
+ 5581 5581
= 8143 1
+ 127 5581
= 8145 128
spec 56 17 2509
refl 7741
law 8148
subst 8146 5087 17 8147 8149
+ 1 5581
= 8143 8151
refl 7738
law 8153
subst 8152 5087 17 8147 8154
subst 8144 7741 6988 8150 8155
spec 7755 17 7761
subst 8142 7738 6988 8156 8157
refl 7734
law 8159
subst 8141 7730 6988 8158 8160
+ 1 8137
= 8138 8162
refl 7731
law 8164
subst 8163 5087 17 8147 8165
subst 8139 7734 6989 8161 8166
spec 7775 17 7776
subst 8136 7731 6989 8167 8168
refl 7725
law 8170
subst 8135 7721 6989 8169 8171
+ 1 8131
= 8132 8173
refl 7722
law 8175
subst 8174 5087 17 8147 8176
subst 8133 7725 6990 8172 8177
spec 7790 17 7791
subst 8130 7722 6990 8178 8179
refl 7716
law 8181
subst 8129 7712 6990 8180 8182
+ 1 8125
= 8126 8184
refl 7713
law 8186
subst 8185 5087 17 8147 8187
subst 8127 7716 6991 8183 8188
spec 7805 17 7806
subst 8124 7713 6991 8189 8190
refl 7707
law 8192
subst 8123 7703 6991 8191 8193
+ 1 8119
= 8120 8195
refl 7704
law 8197
subst 8196 5087 17 8147 8198
subst 8121 7707 6992 8194 8199
spec 7820 17 7821
subst 8118 7704 6992 8200 8201
* 1 127
= 6917 8203
subst 8204 2212 7697 7861 8113
subst 7904 7699 6992 8202 8205
subst 8116 6894 6992 8206 8113
* 17 7697
* 127 7697
= 8209 1
* 17 51
* 17 7195
+ 8211 8212
* 127 51
* 127 7195
+ 8214 8215
= 8216 1
+ 17 8212
+ 127 8215
= 8219 128
= 8215 1
* 17 7194
+ 8211 8222
* 127 7194
+ 8214 8224
= 8225 1
+ 17 8222
+ 127 8224
= 8228 128
= 8224 1
* 17 7193
+ 8211 8231
* 127 7193
+ 8214 8233
= 8234 1
+ 17 8231
+ 127 8233
= 8237 128
= 8233 1
* 17 7192
+ 8211 8240
* 127 7192
+ 8214 8242
= 8243 1
+ 17 8240
+ 127 8242
= 8246 128
= 8242 1
+ 8211 8211
+ 8214 8214
= 8250 1
+ 17 8211
+ 127 8214
= 8253 128
spec 53 17 2509
refl 8252
law 8256
subst 8254 8211 17 8255 8257
+ 1 8214
= 8250 8259
refl 8249
law 8261
subst 8260 8211 17 8255 8262
subst 8251 8252 6988 8258 8263
* 127 231
+ 8214 416
= 8265 8266
* 142 8
+ 1245 1247
= 8268 8269
all 8270
spec 74 17 2509
spec 8271 51 8272
spec 8267 51 8273
subst 8248 8249 6988 8264 8274
refl 8245
law 8276
subst 8247 8240 6988 8275 8277
+ 1 8242
= 8243 8279
refl 8241
law 8281
subst 8280 8211 17 8255 8282
subst 8244 8245 6989 8278 8283
spec 8267 7192 8273
subst 8239 8241 6989 8284 8285
refl 8236
law 8287
subst 8238 8231 6989 8286 8288
+ 1 8233
= 8234 8290
refl 8232
law 8292
subst 8291 8211 17 8255 8293
subst 8235 8236 6990 8289 8294
spec 8267 7193 8273
subst 8230 8232 6990 8295 8296
refl 8227
law 8298
subst 8229 8222 6990 8297 8299
+ 1 8224
= 8225 8301
refl 8223
law 8303
subst 8302 8211 17 8255 8304
subst 8226 8227 6991 8300 8305
spec 8267 7194 8273
subst 8221 8223 6991 8306 8307
refl 8218
law 8309
subst 8220 8212 6991 8308 8310
+ 1 8215
= 8216 8312
refl 8213
law 8314
subst 8313 8211 17 8255 8315
subst 8217 8218 6992 8311 8316
spec 8267 7195 8273
subst 8210 8213 6992 8317 8318
= 7902 416
refl 7901
law 8321
subst 8320 2212 7697 7861 8322
subst 7903 8208 6992 8319 8323
subst 7903 6992 6894 8207 8324
subst 7903 6894 6970 8115 8325
= 70 142
imp 8327 89
all 8328
imp 8329 89
= 70 1245
imp 8331 89
all 8332
imp 8333 89
imp 8330 8334
spec 427 1 2509
spec 426 17 8336
spec 8335 2212 8337
imp 1561 3536
imp 8339 89
imp 8340 89
imp 363 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 2867 379
all 8350
all 8351
imp 8352 3562
imp 8353 89
imp 8354 89
imp 363 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 1110
spec 1600 1 2509
spec 1599 127 8365
= 231 266
imp 8367 89
all 8368
imp 8369 89
imp 1079 407
imp 8370 8371
imp 123 407
imp 403 8373
all 8374
spec 140 51 2509
spec 8375 266 8376
spec 8372 1 8377
spec 117 51 2509
mp 8370 8378 8379
mp 1079 2509 2509
intro 8381
intro 8382
mp 1085 2509 8383
intro 8384
dne 8385
mp 1079 8380 8386
mp 407 8366 8387
mp 526 8388 2509
spec 8364 17 8389
mp 8349 8390 2509
mp 275 8338 8391
subst 1110 7901 6970 8326 8392
subst 1110 6970 6971 7900 8393
mp 6952 6969 8394
mp 1470 6947 8395
intro 8396
mp 6943 6945 8397
mp 2981 2509 8398
mp 2280 8399 3057
intro 8400
mp 6890 6942 8401
intro 8402
intro 8403
mp 6900 2509 3062
intro 8405
dne 8406
mp 2263 8404 8407
intro 8408
mp 6899 2509 2509
intro 8410
intro 8411
mp 6900 2509 8412
intro 8413
dne 8414
mp 6899 8409 8415
intro 8416
mp 6901 2509 2509
intro 8418
intro 8419
mp 6903 2509 8420
intro 8421
dne 8422
mp 6901 8417 8423
intro 8424
mp 6903 2509 3069
intro 8426
dne 8427
mp 1086 8425 8428
intro 8429
mp 6904 8430 2509
mp 6941 2509 8431
intro 8432
gen 8433
mp 6906 6932 8434
intro 8435
dne 8436
mp 6893 2509 8437
intro 8438
gen 8439
mp 211 6888 8440
intro 8441
dne 8442
mp 6882 2509 8443
intro 8444
gen 8445
mp 975 6877 8446
intro 8447
dne 8448
gen 8449
mp 2287 6876 8450
intro 8451
imp 542 2277
all 8453
all 8454
= 7 6
imp 8456 89
all 8457
imp 8458 89
= 7 183
imp 8460 89
all 8461
imp 8462 89
imp 8463 2277
spec 8454 208 2509
spec 8464 1 8465
spec 107 208 2509
mp 8459 8466 8467
gen 8468
intro 8469
all 8464
imp 8454 8471
all 8472
= 7 0
imp 8474 89
all 8475
imp 8476 89
imp 8477 2277
all 8478
ind 8454
spec 196 1 2509
imp 112 201
imp 250 8482
imp 123 4185
imp 2969 8484
all 8485
spec 140 208 2509
spec 8486 0 8487
spec 8483 1 8488
mp 8477 8489 2509
mp 112 8490 4301
mp 195 8481 8491
intro 8492
dne 8493
intro 8494
gen 8495
mp 8479 8480 8496
spec 1166 1 2509
+ 2211 1
= 8499 5
imp 8500 89
all 8501
imp 8502 89
= 267 2211
imp 8504 89
all 8505
imp 8506 89
imp 8503 1079
imp 8507 8508
imp 123 1079
imp 271 8510
all 8511
spec 140 266 2509
spec 8512 2211 8513
spec 8509 1 8514
+ 266 285
= 8516 2211
spec 8505 285 2509
= 8516 1
= 1 2211
subst 8520 2211 7195 7690 7687
+ 7192 7193
spec 7585 7193 7586
+ 7192 285
= 8524 7583
refl 8524
law 8526
subst 8525 285 7193 7680 8527
+ 1 285
= 8516 8529
refl 8516
law 8531
subst 8530 266 7192 7675 8532
subst 8519 8524 8522 8528 8533
subst 8519 8522 7195 8523 8534
subst 8519 7195 2211 8521 8535
mp 8517 8518 8536
intro 8537
mp 8507 8515 8538
+ 2212 1
= 8540 2212
imp 8541 89
all 8542
imp 8543 89
= 7 2212
imp 8545 89
all 8546
imp 8547 89
= 2214 6920
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 219
imp 8548 8556
all 8557
spec 1358 2212 2509
spec 8558 1 8559
spec 8557 2211 8560
+ 2212 0
= 8562 2212
spec 8542 0 2509
= 8562 1
= 1 2212
subst 8566 2212 7697 7861 7858
+ 7697 0
add0 7697
law 8569
+ 1 0
= 8562 8571
refl 8562
law 8573
subst 8572 2212 7697 7861 8574
subst 8565 8568 7697 8570 8575
subst 8565 7697 2212 8567 8576
mp 8563 8564 8577
intro 8578
mp 8544 8561 8579
mp 2263 8580 2509
mp 8503 8539 8581
mp 1079 8498 8582
mp 1161 2509 2509
intro 8584
intro 8585
mp 1164 8583 8586
intro 8587
dne 8588
mp 1087 8589 2509
imp 275 2268
imp 8591 89
imp 8592 89
imp 1086 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 656 2268
imp 8599 89
imp 8600 89
imp 1086 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
= 7 142
imp 8607 89
all 8608
imp 8609 89
imp 8610 2277
spec 8611 1 2509
mp 582 8612 2509
+ 161 2213
= 8614 2216
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 2374 2263
imp 8621 8622
spec 2266 5 2509
spec 8623 1 8624
= 1 69
refl 59
law 8627
subst 8626 59 17 2509 8628
subst 2263 17 59 8629 2509
mp 2255 8625 8630
mp 2224 8631 2509
mp 2263 8613 8632
imp 531 2268
imp 8634 89
imp 8635 89
imp 1086 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
spec 8639 1 2509
= 70 127
imp 8643 89
all 8644
imp 8645 89
imp 1195 1110
imp 8646 8647
spec 1450 1 2509
spec 1449 5 8649
spec 8648 127 8650
mp 446 8651 2509
* 5 17
= 8653 69
= 70 511
imp 8655 89
spec 8656 17 2509
= 1 511
= 416 8203
spec 66 17 2509
spec 8659 5 8660
refl 69
law 8662
subst 8658 69 8653 8661 8663
mp 8654 8657 8664
intro 8665
subst 1195 69 127 2509 8666
mp 8330 8652 8667
mp 656 2509 8668
mp 2263 8669 2509
intro 8670
mp 8600 3055 8671
intro 8672
mp 8603 8642 8673
intro 8674
intro 8675
mp 2269 2509 3062
intro 8677
dne 8678
mp 2263 8676 8679
intro 8680
mp 446 2509 2509
intro 8682
intro 8683
mp 2269 2509 8684
intro 8685
dne 8686
mp 446 8681 8687
intro 8688
mp 2270 2509 2509
intro 8690
intro 8691
mp 2272 2509 8692
intro 8693
dne 8694
mp 2270 8689 8695
intro 8696
mp 2272 2509 3069
intro 8698
dne 8699
mp 1086 8697 8700
intro 8701
mp 2273 8702 2509
mp 8641 2509 8703
intro 8704
gen 8705
mp 2275 8633 8706
intro 8707
dne 8708
mp 8606 2509 8709
intro 8710
spec 8611 5 2509
mp 899 8712 2509
mp 2223 8713 2509
= 416 142
imp 8715 89
all 8716
imp 8717 89
= 1247 5
imp 8719 89
all 8720
imp 8721 89
imp 8722 1110
imp 8330 8723
spec 1449 17 8649
spec 8724 127 8725
mp 275 8726 2509
= 69 69
= 416 511
imp 8729 89
spec 8730 5 2509
mp 8728 8731 8663
intro 8732
subst 8722 69 127 2509 8733
mp 8718 8727 8734
mp 656 2509 8735
mp 2263 8736 2509
intro 8737
mp 8600 3055 8738
intro 8739
mp 8603 8642 8740
intro 8741
intro 8742
mp 8591 2509 3062
intro 8744
dne 8745
mp 2263 8743 8746
intro 8747
mp 275 2509 2509
intro 8749
intro 8750
mp 8591 2509 8751
intro 8752
dne 8753
mp 275 8748 8754
intro 8755
mp 8592 2509 2509
intro 8757
intro 8758
mp 8594 2509 8759
intro 8760
dne 8761
mp 8592 8756 8762
intro 8763
mp 8594 2509 3069
intro 8765
dne 8766
mp 1086 8764 8767
intro 8768
mp 8595 8769 2509
mp 8641 2509 8770
intro 8771
gen 8772
mp 8597 8714 8773
intro 8774
dne 8775
mp 8606 2509 8776
intro 8777
mp 2224 8711 8778
intro 8779
dne 8780
intro 8781
mp 443 2509 2509
intro 8783
intro 8784
mp 1150 2509 8785
intro 8786
dne 8787
mp 443 8782 8788
intro 8789
mp 582 2509 2509
intro 8791
intro 8792
mp 1150 2509 8793
intro 8794
dne 8795
mp 582 8790 8796
intro 8797
mp 1151 2509 2509
intro 8799
intro 8800
mp 1153 2509 8801
intro 8802
dne 8803
mp 1151 8798 8804
intro 8805
mp 899 2509 2509
intro 8807
intro 8808
mp 1153 2509 8809
intro 8810
dne 8811
mp 899 8806 8812
intro 8813
mp 1154 8814 2509
mp 8606 2509 8815
intro 8816
gen 8817
mp 1156 2509 8818
intro 8819
dne 8820
mp 8598 2509 8821
intro 8822
gen 8823
mp 1159 8590 8824
intro 8825
dne 8826
mp 2276 2509 8827
intro 8828
imp 92 2268
imp 8830 89
imp 8831 89
imp 1086 8832
imp 8833 89
spec 2274 1 2509
spec 92 1 2509
mp 92 2509 8836
mp 2263 8837 2509
intro 8838
mp 8831 3055 8839
intro 8840
mp 8834 8835 8841
intro 8842
mp 2276 2509 8843
intro 8844
mp 1087 8829 8845
intro 8846
dne 8847
intro 8848
intro 8849
imp 136 201
imp 899 8851
spec 8486 5 8487
spec 8852 17 8853
mp 542 8854 2509
spec 6334 17 6335
mp 745 8856 2509
mp 538 8855 8857
mp 582 8612 8858
intro 8859
gen 8860
mp 8454 8850 8861
intro 8862
gen 8863
intro 8864
gen 8865
mp 8473 8497 8866
mp 8455 8470 8867
mp 2278 8452 8868
intro 8869
+ 2213 1
= 8871 127
imp 8872 89
imp 8548 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
= 231 2212
imp 8881 89
all 8882
imp 8883 89
= 1168 142
imp 8885 89
imp 582 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 407 8894
spec 1180 5 2509
spec 8895 2212 8896
+ 51 2211
= 8898 2212
spec 8882 2211 2509
= 8898 1
= 8898 231
refl 8898
law 8903
subst 8902 2211 7195 7690 8904
subst 8901 7697 2212 8567 8905
mp 8899 8900 8906
intro 8907
mp 8884 8897 8908
= 8871 142
imp 8910 89
imp 8548 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
= 1168 527
imp 8919 89
imp 582 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 407 8928
spec 1180 17 2509
spec 8929 2212 8930
mp 8884 8931 8908
imp 5554 89
= 17 51
imp 8934 89
= 17 266
imp 8936 89
+ 285 1
= 8938 127
imp 8939 89
all 8940
imp 8941 89
= 17 285
imp 8943 89
+ 1917 1
= 8945 127
imp 8946 89
all 8947
imp 8948 89
= 17 1917
imp 8950 89
= 8499 127
imp 8952 89
all 8953
imp 8954 89
= 17 2211
imp 8956 89
= 8540 127
imp 8958 89
all 8959
imp 8960 89
= 824 127
imp 8962 89
all 8963
imp 8964 89
spec 196 17 2509
= 824 2212
imp 8967 89
all 8968
imp 8969 89
= 721 2212
imp 8971 89
all 8972
imp 8973 89
= 8540 5
imp 8975 89
all 8976
imp 8977 89
imp 8978 2981
imp 8974 8979
= 2804 17
imp 8981 89
all 8982
imp 8983 89
imp 123 6936
imp 8984 8985
all 8986
spec 140 183 2509
spec 8987 2212 8988
spec 8980 17 8989
mp 8970 8990 2509
mp 8961 8991 2509
mp 8965 8966 8992
intro 8993
dne 8994
intro 8995
= 2211 17
imp 8997 89
imp 7573 89
imp 8999 8978
imp 8503 9000
spec 225 2211 2509
spec 9001 17 9002
mp 8955 9003 2509
subst 8520 2211 17 2509 7687
mp 8956 2509 9005
intro 9006
mp 8998 9004 9007
mp 8961 8996 9008
mp 4147 2509 9009
intro 9010
= 1 266
imp 9012 89
= 8938 5
imp 9014 89
all 9015
imp 9016 89
= 1 285
imp 9018 89
= 8945 5
imp 9020 89
all 9021
imp 9022 89
= 1 1917
imp 9024 89
imp 8520 89
= 184 2212
imp 9027 89
all 9028
imp 9029 89
imp 8978 201
imp 9030 9031
spec 8486 2212 8487
spec 9032 1 9033
mp 8548 9034 2509
mp 8978 9035 2509
mp 195 8481 9036
intro 9037
dne 9038
intro 9039
spec 9001 1 9002
mp 8503 9041 2509
subst 8520 2211 1 2509 7687
mp 8520 2509 9043
intro 9044
mp 8999 9042 9045
mp 8978 9040 9046
mp 4147 2509 9047
intro 9048
+ 849 2213
= 9050 6920
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
+ 527 2215
= 2256 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
* 2212 671
+ 9066 17
+ 9067 2213
= 9068 6920
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
spec 6928 127 6929
spec 9075 17 9076
subst 9065 6918 527 2509 9077
subst 9057 17 2211 2509 9078
mp 4408 2509 9079
intro 9080
dne 9081
mp 4147 2509 9082
intro 9083
mp 9026 9049 9084
intro 9085
dne 9086
intro 9087
imp 7623 89
imp 9089 8503
imp 9023 9090
spec 225 1917 2509
spec 9091 1 9092
mp 9023 9093 2509
subst 9024 1917 1 2509 7682
mp 9024 2509 9095
intro 9096
mp 9089 9094 9097
mp 8503 9088 9098
mp 4147 2509 9099
intro 9100
mp 9025 9101 9084
intro 9102
dne 9103
intro 9104
imp 7641 89
imp 9106 9023
imp 9017 9107
spec 225 285 2509
spec 9108 1 9109
mp 9017 9110 2509
subst 9018 285 1 2509 7677
mp 9018 2509 9112
intro 9113
mp 9106 9111 9114
mp 9023 9105 9115
mp 4147 2509 9116
intro 9117
mp 9019 9118 9084
intro 9119
dne 9120
intro 9121
= 266 1
imp 9123 89
imp 9124 9017
imp 1079 9125
spec 225 266 2509
spec 9126 1 9127
mp 1079 9128 2509
refl 266
law 9130
subst 9012 266 1 2509 9131
mp 9012 2509 9132
intro 9133
mp 9124 9129 9134
mp 9017 9122 9135
mp 4147 2509 9136
intro 9137
mp 9013 9138 9084
intro 9139
dne 9140
intro 9141
= 51 1
imp 9143 89
imp 9144 1079
imp 407 9145
spec 225 51 2509
spec 9146 1 9147
mp 407 9148 2509
refl 51
law 9150
subst 276 51 1 2509 9151
mp 276 2509 9152
intro 9153
mp 9144 9149 9154
mp 1079 9142 9155
mp 4147 2509 9156
intro 9157
mp 277 9158 9084
intro 9159
dne 9160
intro 9161
= 0 1
imp 9163 89
imp 9164 407
imp 112 9165
spec 225 0 2509
spec 9166 1 9167
mp 112 9168 4301
refl 0
law 9170
subst 206 0 1 2509 9171
mp 206 2509 9172
intro 9173
mp 9164 9169 9174
mp 407 9162 9175
mp 4147 2509 9176
intro 9177
mp 207 9178 9084
intro 9179
dne 9180
mp 4147 2509 9181
intro 9182
mp 8957 9011 9183
intro 9184
dne 9185
intro 9186
= 1917 17
imp 9188 89
spec 9091 17 9092
mp 8949 9190 2509
subst 9024 1917 17 2509 7682
mp 8950 2509 9192
intro 9193
mp 9189 9191 9194
mp 8955 9187 9195
mp 4147 2509 9196
intro 9197
= 4401 6920
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
+ 127 2215
= 2256 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
* 2212 142
+ 9214 17
+ 9215 2213
= 9216 6920
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
spec 6928 5 6929
spec 9223 1 9224
subst 9213 8871 142 2509 9225
subst 9205 1 2211 2509 9226
mp 4147 2509 9227
intro 9228
mp 9026 9049 9229
intro 9230
dne 9231
intro 9232
mp 8503 9233 9098
mp 4147 2509 9234
intro 9235
= 1917 2211
= 8499 2211
imp 9238 89
all 9239
imp 9240 89
imp 8503 9089
spec 204 1917 2509
spec 9242 2211 9243
+ 2211 0
= 9245 2211
spec 9239 0 2509
= 9245 1
= 9245 8571
refl 9245
law 9250
subst 9249 2211 7195 7690 9251
subst 9248 7842 7195 7846 9252
subst 9248 7195 2211 8521 9253
mp 9246 9247 9254
intro 9255
mp 9241 9244 9256
= 8499 2212
imp 9258 89
all 9259
imp 9260 89
+ 1917 2213
= 9262 2216
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
= 9262 6920
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 8548 7623
imp 9261 9277
imp 9276 9278
imp 8548 119
imp 9030 9280
imp 8555 9281
all 9282
spec 1318 2212 2509
spec 9283 1917 9284
spec 9279 2211 9285
s 2212
s 9287
s 9288
s 9289
s 9290
s 9291
s 9292
s 9293
s 9294
s 9295
+ 9296 2213
= 9297 2216
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
+ 9296 2215
= 9262 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
= 9297 6920
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 9276
imp 9312 9320
= 9262 9206
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 8555 9276
imp 9328 9329
all 9330
= 2366 9206
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
= 2366 6920
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 8555 9345
imp 9338 9346
all 9347
all 9348
spec 1340 2212 2509
spec 9349 1917 9350
spec 9331 9296 9351
spec 9321 2211 9352
+ 1917 2215
= 9297 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
= 2256 9305
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9319 9368
imp 8555 9213
all 9370
spec 1267 2212 2509
spec 9371 9296 9372
spec 9369 1917 9373
= 2256 9354
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
* 2212 266
+ 9382 1917
= 9383 1
+ 51 7697
+ 51 9385
+ 51 9386
+ 51 9387
+ 51 9388
+ 51 9389
+ 51 9390
+ 51 9391
+ 51 9392
+ 51 9393
= 1 9296
= 9296 1
+ 9393 51
= 9397 1
+ 9392 51
+ 51 9399
= 9400 231
= 9399 1
+ 9391 51
+ 51 9403
= 9404 231
= 9403 1
+ 9390 51
+ 51 9407
= 9408 231
= 9407 1
+ 9389 51
+ 51 9411
= 9412 231
= 9411 1
+ 9388 51
+ 51 9415
= 9416 231
= 9415 1
+ 9387 51
+ 51 9419
= 9420 231
= 9419 1
+ 9386 51
+ 51 9423
= 9424 231
= 9423 1
+ 9385 51
+ 51 9427
= 9428 231
= 9427 1
+ 7697 51
+ 51 9431
= 9432 231
= 9431 1
+ 51 7827
= 9435 231
refl 9435
law 9437
subst 9436 7827 7697 7839 9438
+ 7697 1
+ 51 7834
= 9440 9441
spec 7148 7195 7149
spec 9442 51 9443
subst 9434 9435 9385 9439 9444
refl 9432
law 9446
subst 9433 9431 9385 9445 9447
+ 9385 1
+ 51 9440
= 9449 9450
spec 7148 7697 7149
spec 9451 51 9452
subst 9430 9432 9386 9448 9453
refl 9428
law 9455
subst 9429 9427 9386 9454 9456
+ 9386 1
+ 51 9449
= 9458 9459
spec 7148 9385 7149
spec 9460 51 9461
subst 9426 9428 9387 9457 9462
refl 9424
law 9464
subst 9425 9423 9387 9463 9465
+ 9387 1
+ 51 9458
= 9467 9468
spec 7148 9386 7149
spec 9469 51 9470
subst 9422 9424 9388 9466 9471
refl 9420
law 9473
subst 9421 9419 9388 9472 9474
+ 9388 1
+ 51 9467
= 9476 9477
spec 7148 9387 7149
spec 9478 51 9479
subst 9418 9420 9389 9475 9480
refl 9416
law 9482
subst 9417 9415 9389 9481 9483
+ 9389 1
+ 51 9476
= 9485 9486
spec 7148 9388 7149
spec 9487 51 9488
subst 9414 9416 9390 9484 9489
refl 9412
law 9491
subst 9413 9411 9390 9490 9492
+ 9390 1
+ 51 9485
= 9494 9495
spec 7148 9389 7149
spec 9496 51 9497
subst 9410 9412 9391 9493 9498
refl 9408
law 9500
subst 9409 9407 9391 9499 9501
+ 9391 1
+ 51 9494
= 9503 9504
spec 7148 9390 7149
spec 9505 51 9506
subst 9406 9408 9392 9502 9507
refl 9404
law 9509
subst 9405 9403 9392 9508 9510
+ 9392 1
+ 51 9503
= 9512 9513
spec 7148 9391 7149
spec 9514 51 9515
subst 9402 9404 9393 9511 9516
refl 9400
law 9518
subst 9401 9399 9393 9517 9519
+ 9393 1
+ 51 9512
= 9521 9522
spec 7148 9392 7149
spec 9523 51 9524
subst 9398 9400 9394 9520 9525
s 9393
= 1 9397
+ 9393 0
s 9529
= 9530 208
add0 9393
law 9532
refl 9530
law 9534
subst 9531 9529 9393 9533 9535
addS 9393 0
law 9537
subst 9398 9530 9527 9536 9538
refl 9397
law 9540
subst 9528 9397 9527 9539 9541
= 9296 208
= 9295 1
s 9392
= 1 9399
+ 9392 0
s 9547
= 9548 208
add0 9392
law 9550
refl 9548
law 9552
subst 9549 9547 9392 9551 9553
addS 9392 0
law 9555
subst 9402 9548 9545 9554 9556
refl 9399
law 9558
subst 9546 9399 9545 9557 9559
= 9295 208
= 9294 1
s 9391
= 1 9403
+ 9391 0
s 9565
= 9566 208
add0 9391
law 9568
refl 9566
law 9570
subst 9567 9565 9391 9569 9571
addS 9391 0
law 9573
subst 9406 9566 9563 9572 9574
refl 9403
law 9576
subst 9564 9403 9563 9575 9577
= 9294 208
= 9293 1
s 9390
= 1 9407
+ 9390 0
s 9583
= 9584 208
add0 9390
law 9586
refl 9584
law 9588
subst 9585 9583 9390 9587 9589
addS 9390 0
law 9591
subst 9410 9584 9581 9590 9592
refl 9407
law 9594
subst 9582 9407 9581 9593 9595
= 9293 208
= 9292 1
s 9389
= 1 9411
+ 9389 0
s 9601
= 9602 208
add0 9389
law 9604
refl 9602
law 9606
subst 9603 9601 9389 9605 9607
addS 9389 0
law 9609
subst 9414 9602 9599 9608 9610
refl 9411
law 9612
subst 9600 9411 9599 9611 9613
= 9292 208
= 9291 1
s 9388
= 1 9415
+ 9388 0
s 9619
= 9620 208
add0 9388
law 9622
refl 9620
law 9624
subst 9621 9619 9388 9623 9625
addS 9388 0
law 9627
subst 9418 9620 9617 9626 9628
refl 9415
law 9630
subst 9618 9415 9617 9629 9631
= 9291 208
= 9290 1
s 9387
= 1 9419
+ 9387 0
s 9637
= 9638 208
add0 9387
law 9640
refl 9638
law 9642
subst 9639 9637 9387 9641 9643
addS 9387 0
law 9645
subst 9422 9638 9635 9644 9646
refl 9419
law 9648
subst 9636 9419 9635 9647 9649
= 9290 208
= 9289 1
s 9386
= 1 9423
+ 9386 0
s 9655
= 9656 208
add0 9386
law 9658
refl 9656
law 9660
subst 9657 9655 9386 9659 9661
addS 9386 0
law 9663
subst 9426 9656 9653 9662 9664
refl 9423
law 9666
subst 9654 9423 9653 9665 9667
= 9289 208
= 9288 1
s 9385
= 1 9427
+ 9385 0
s 9673
= 9674 208
add0 9385
law 9676
refl 9674
law 9678
subst 9675 9673 9385 9677 9679
addS 9385 0
law 9681
subst 9430 9674 9671 9680 9682
refl 9427
law 9684
subst 9672 9427 9671 9683 9685
= 9288 208
= 9287 1
s 7697
= 1 9431
s 8568
= 9691 208
refl 9691
law 9693
subst 9692 8568 7697 8570 9694
addS 7697 0
law 9696
subst 9434 9691 9689 9695 9697
refl 9431
law 9699
subst 9690 9431 9689 9698 9700
= 9287 208
refl 9287
law 9703
subst 9702 2212 7697 7861 9704
subst 9688 9689 9431 9701 9705
subst 9688 9431 9385 9445 9706
refl 9288
law 9708
subst 9687 9287 9385 9707 9709
subst 9670 9671 9427 9686 9710
subst 9670 9427 9386 9454 9711
refl 9289
law 9713
subst 9669 9288 9386 9712 9714
subst 9652 9653 9423 9668 9715
subst 9652 9423 9387 9463 9716
refl 9290
law 9718
subst 9651 9289 9387 9717 9719
subst 9634 9635 9419 9650 9720
subst 9634 9419 9388 9472 9721
refl 9291
law 9723
subst 9633 9290 9388 9722 9724
subst 9616 9617 9415 9632 9725
subst 9616 9415 9389 9481 9726
refl 9292
law 9728
subst 9615 9291 9389 9727 9729
subst 9598 9599 9411 9614 9730
subst 9598 9411 9390 9490 9731
refl 9293
law 9733
subst 9597 9292 9390 9732 9734
subst 9580 9581 9407 9596 9735
subst 9580 9407 9391 9499 9736
refl 9294
law 9738
subst 9579 9293 9391 9737 9739
subst 9562 9563 9403 9578 9740
subst 9562 9403 9392 9508 9741
refl 9295
law 9743
subst 9561 9294 9392 9742 9744
subst 9544 9545 9399 9560 9745
subst 9544 9399 9393 9517 9746
refl 9296
law 9748
subst 9543 9295 9393 9747 9749
subst 9396 9527 9397 9542 9750
subst 9396 9397 9394 9526 9751
subst 9395 9296 9394 9752 9749
+ 9390 7194
= 9754 1
+ 9389 7194
+ 51 9756
= 9757 231
= 9756 1
+ 9388 7194
+ 51 9760
= 9761 231
= 9760 1
+ 9387 7194
+ 51 9764
= 9765 231
= 9764 1
+ 9386 7194
+ 51 9768
= 9769 231
= 9768 1
+ 9385 7194
+ 51 9772
= 9773 231
= 9772 1
+ 7697 7194
+ 51 9776
= 9777 231
= 9776 1
+ 7195 7194
+ 51 9780
= 9781 231
= 9780 1
+ 7194 7194
+ 51 9784
= 9785 231
= 9784 1
+ 7193 7194
+ 51 9788
= 9789 231
= 9788 1
+ 7192 7194
+ 51 9792
= 9793 231
spec 7585 7194 7586
refl 9793
law 9796
subst 9794 9792 7697 9795 9797
spec 7593 7194 7594
subst 9791 9793 9385 9798 9799
refl 9789
law 9801
subst 9790 9788 9385 9800 9802
spec 7602 7194 7603
subst 9787 9789 9386 9803 9804
refl 9785
law 9806
subst 9786 9784 9386 9805 9807
spec 7836 7194 7837
subst 9783 9785 9387 9808 9809
refl 9781
law 9811
subst 9782 9780 9387 9810 9812
spec 9442 7194 9443
subst 9779 9781 9388 9813 9814
refl 9777
law 9816
subst 9778 9776 9388 9815 9817
spec 9451 7194 9452
subst 9775 9777 9389 9818 9819
refl 9773
law 9821
subst 9774 9772 9389 9820 9822
spec 9460 7194 9461
subst 9771 9773 9390 9823 9824
refl 9769
law 9826
subst 9770 9768 9390 9825 9827
spec 9469 7194 9470
subst 9767 9769 9391 9828 9829
refl 9765
law 9831
subst 9766 9764 9391 9830 9832
spec 9478 7194 9479
subst 9763 9765 9392 9833 9834
refl 9761
law 9836
subst 9762 9760 9392 9835 9837
spec 9487 7194 9488
subst 9759 9761 9393 9838 9839
refl 9757
law 9841
subst 9758 9756 9393 9840 9842
spec 9496 7194 9497
subst 9755 9757 9394 9843 9844
+ 9390 1917
= 9846 9494
refl 9846
law 9848
subst 9847 1917 7194 7685 9849
+ 1 1917
= 9383 9851
= 9382 1
* 7697 7192
= 9854 1
+ 7192 9388
spec 7585 9388 7586
* 51 7192
* 7195 7192
+ 9858 9859
= 9860 1
+ 7192 9859
= 9862 7583
= 9859 1
+ 7192 9386
spec 7585 9386 7586
* 7194 7192
+ 9858 9867
= 9868 1
+ 7192 9867
= 9870 7583
= 9867 1
+ 7192 7697
spec 7585 7697 7586
* 7193 7192
+ 9858 9875
= 9876 1
+ 7192 9875
= 9878 7583
= 9875 1
* 7192 7192
+ 9858 9881
= 9882 1
+ 7192 9881
= 9884 7583
= 9881 1
+ 7192 7192
spec 7585 7192 7586
+ 9858 9858
= 9889 1
+ 7192 9858
= 9891 7583
= 9858 1
+ 7992 7992
= 9894 1
+ 51 7992
= 9896 231
refl 9896
law 9898
subst 9897 7992 51 8003 9899
+ 1 7992
= 9894 9901
refl 9894
law 9903
subst 9902 7992 51 8003 9904
subst 9895 9896 7192 9900 9905
spec 8010 51 8016
subst 9893 9894 7192 9906 9907
refl 9891
law 9909
subst 9892 9858 7192 9908 9910
+ 1 9858
= 9889 9912
refl 9889
law 9914
subst 9913 9858 7192 9908 9915
subst 9890 9891 9887 9911 9916
spec 7755 7192 7761
subst 9886 9889 9887 9917 9918
subst 9886 9887 7194 9888 9919
refl 9884
law 9921
subst 9885 9881 7194 9920 9922
+ 1 9881
= 9882 9924
refl 9882
law 9926
subst 9925 9858 7192 9908 9927
subst 9883 9884 9792 9923 9928
spec 7775 7192 7776
subst 9880 9882 9792 9929 9930
subst 9880 9792 7697 9795 9931
refl 9878
law 9933
subst 9879 9875 7697 9932 9934
+ 1 9875
= 9876 9936
refl 9876
law 9938
subst 9937 9858 7192 9908 9939
subst 9877 9878 9873 9935 9940
spec 7790 7192 7791
subst 9872 9876 9873 9941 9942
subst 9872 9873 9386 9874 9943
refl 9870
law 9945
subst 9871 9867 9386 9944 9946
+ 1 9867
= 9868 9948
refl 9868
law 9950
subst 9949 9858 7192 9908 9951
subst 9869 9870 9865 9947 9952
spec 7805 7192 7806
subst 9864 9868 9865 9953 9954
subst 9864 9865 9388 9866 9955
refl 9862
law 9957
subst 9863 9859 9388 9956 9958
+ 1 9859
= 9860 9960
refl 9860
law 9962
subst 9961 9858 7192 9908 9963
subst 9861 9862 9856 9959 9964
spec 7820 7192 7821
subst 9855 9860 9856 9965 9966
subst 9855 9856 9390 9857 9967
* 7697 266
= 9969 7818
refl 9969
law 9971
subst 9970 266 7192 7675 9972
* 1 266
= 9382 9974
refl 9382
law 9976
subst 9975 2212 7697 7861 9977
subst 9853 9969 9854 9973 9978
subst 9853 9854 9390 9968 9979
refl 9383
law 9981
subst 9852 9382 9390 9980 9982
subst 9384 9846 9754 9850 9983
subst 9384 9754 9394 9845 9984
subst 9384 9394 9296 9753 9985
+ 9382 17
+ 9987 2213
= 9988 6920
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
spec 6928 266 6929
spec 9995 1917 9996
subst 9381 9383 9296 9986 9997
mp 9361 9374 9998
mp 9312 9353 9999
* 678 671
+ 10001 2213
= 10002 2216
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
+ 10001 2215
= 9297 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
* 849 678
+ 10018 2215
= 9297 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
+ 10018 2213
= 10027 6920
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 9319
imp 10026 10035
= 9297 9206
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 8555 9319
imp 10043 10044
all 10045
* 527 142
spec 9349 9296 9350
spec 10046 10047 10048
spec 10036 2211 10049
= 10002 9305
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
= 2256 10019
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10034 10064
spec 9371 10047 9372
spec 10065 9296 10066
* 1917 1917
= 10068 1
* 7194 7194
= 10070 1
+ 7194 9390
= 10072 1
+ 7193 9390
+ 51 10074
= 10075 231
= 10074 1
+ 7192 9390
+ 51 10078
= 10079 231
spec 7585 9390 7586
refl 10079
law 10082
subst 10080 10078 9392 10081 10083
spec 7593 9390 7594
subst 10077 10079 9393 10084 10085
refl 10075
law 10087
subst 10076 10074 9393 10086 10088
spec 7602 9390 7603
subst 10073 10075 9394 10089 10090
* 51 7194
* 7193 7194
+ 10092 10093
= 10094 1
+ 7194 10093
= 10096 7600
= 10093 1
+ 7194 9386
= 10099 1
+ 7193 9386
+ 51 10101
= 10102 231
= 10101 1
+ 51 9865
= 10105 231
refl 10105
law 10107
subst 10106 9865 9388 9866 10108
spec 7593 9386 7594
subst 10104 10105 9389 10109 10110
refl 10102
law 10112
subst 10103 10101 9389 10111 10113
spec 7602 9386 7603
subst 10100 10102 9390 10114 10115
* 7192 7194
+ 10092 10117
= 10118 1
+ 7194 10117
= 10120 7600
= 10117 1
+ 10092 10092
= 10123 1
+ 7194 10092
= 10125 7600
= 10092 1
* 51 7193
+ 7992 10128
= 10129 1
+ 51 10128
= 10131 231
= 10128 1
+ 7992 9858
= 10134 1
+ 51 9858
= 10136 231
refl 10136
law 10138
subst 10137 9858 7192 9908 10139
= 10134 9912
refl 10134
law 10142
subst 10141 7992 51 8003 10143
subst 10135 10136 7193 10140 10144
spec 8010 7192 8016
subst 10133 10134 7193 10145 10146
refl 10131
law 10148
subst 10132 10128 7193 10147 10149
+ 1 10128
= 10129 10151
refl 10129
law 10153
subst 10152 7992 51 8003 10154
subst 10130 10131 7194 10150 10155
spec 8010 7193 8016
subst 10127 10129 7194 10156 10157
refl 10125
law 10159
subst 10126 10092 7194 10158 10160
+ 1 10092
= 10123 10162
refl 10123
law 10164
subst 10163 10092 7194 10158 10165
subst 10124 10125 9784 10161 10166
spec 7755 7194 7761
subst 10122 10123 9784 10167 10168
subst 10122 9784 9386 9805 10169
refl 10120
law 10171
subst 10121 10117 9386 10170 10172
+ 1 10117
= 10118 10174
refl 10118
law 10176
subst 10175 10092 7194 10158 10177
subst 10119 10120 10099 10173 10178
spec 7775 7194 7776
subst 10098 10118 10099 10179 10180
subst 10098 10099 9390 10116 10181
refl 10096
law 10183
subst 10097 10093 9390 10182 10184
+ 1 10093
= 10094 10186
refl 10094
law 10188
subst 10187 10092 7194 10158 10189
subst 10095 10096 10072 10185 10190
spec 7790 7194 7791
subst 10071 10094 10072 10191 10192
subst 10071 10072 9394 10091 10193
* 7194 1917
= 10195 7788
refl 10195
law 10197
subst 10196 1917 7194 7685 10198
* 1 1917
= 10068 10200
refl 10068
law 10202
subst 10201 1917 7194 7685 10203
subst 10069 10195 10070 10199 10204
subst 10069 10070 9394 10194 10205
subst 10069 9394 9296 9753 10206
= 4140 9354
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
= 4401 9354
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
= 9050 9354
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
* 1917 17
+ 10229 2215
= 10027 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 9205 10237
imp 10228 10238
+ 882 2213
= 10240 9354
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
* 882 127
+ 10248 2213
= 10249 10230
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 8555 10256
imp 10247 10257
all 10258
+ 142 2215
= 6391 10260
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
* 2925 127
+ 10268 2213
+ 161 2215
= 10269 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 8555 10277
imp 10267 10278
all 10279
all 10280
= 4071 10260
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
+ 1410 2213
= 10289 10270
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 8555 10296
imp 10288 10297
all 10298
all 10299
all 10300
spec 1425 2212 2509
spec 10301 527 10302
spec 10281 1917 10303
spec 10259 142 10304
spec 10239 1917 10305
subst 9057 17 1917 2509 9078
mp 10221 10306 10307
subst 9205 1 1917 2509 9226
mp 10214 10308 10309
subst 10034 10068 9296 10207 10310
mp 10057 10067 10311
mp 10017 10050 10312
mp 10009 10313 2509
mp 9304 10000 10314
mp 9269 9286 10315
+ 2211 51
= 10317 2212
spec 9259 51 2509
= 10317 1
= 10317 7189
refl 10317
law 10322
subst 10321 2211 7195 7690 10323
subst 10320 7827 7697 7839 10324
subst 10320 7697 2212 8567 10325
mp 10318 10319 10326
intro 10327
mp 9261 10316 10328
mp 8544 10329 8579
mp 9237 9257 10330
intro 10331
dne 10332
mp 4147 2509 10333
intro 10334
mp 9025 9236 10335
intro 10336
dne 10337
intro 10338
mp 9023 10339 9115
mp 4147 2509 10340
intro 10341
= 0 2211
= 231 2211
imp 10344 89
all 10345
imp 10346 89
imp 407 9164
spec 204 0 2509
spec 10348 2211 10349
+ 51 1917
= 10351 2211
spec 10345 1917 2509
= 10351 1
= 10351 231
refl 10351
law 10356
subst 10355 1917 7194 7685 10357
subst 10354 7195 2211 8521 10358
mp 10352 10353 10359
intro 10360
mp 10347 10350 10361
+ 0 2213
= 10363 2216
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
= 10363 6920
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 8548 9163
imp 8884 10378
imp 10377 10379
spec 9283 0 9284
spec 10380 2211 10381
+ 9292 2213
= 10383 2216
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
+ 9292 2215
= 10363 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
= 10383 6920
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 10377
imp 10398 10406
= 10363 9206
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 8555 10377
imp 10414 10415
all 10416
spec 9349 0 9350
spec 10417 9292 10418
spec 10407 2211 10419
+ 0 2215
= 10383 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
= 2256 10391
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10405 10435
spec 9371 9292 9372
spec 10436 0 10437
= 2256 10421
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
+ 9382 0
= 10446 1
= 1 9292
subst 10448 9292 9390 9732 9729
= 10446 8571
refl 10446
law 10451
subst 10450 9382 9390 9980 10452
subst 10447 9583 9390 9587 10453
subst 10447 9390 9292 10449 10454
spec 9995 0 9996
subst 10445 10446 9292 10455 10456
mp 10428 10438 10457
mp 10398 10420 10458
= 10383 10010
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
= 10383 10019
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10034 10405
imp 10473 10474
= 10383 9206
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 8555 10405
imp 10482 10483
all 10484
spec 9349 9292 9350
spec 10485 10047 10486
spec 10475 2211 10487
= 10002 10391
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
spec 10065 9292 10066
* 1917 285
= 10497 1
* 7194 7193
= 10499 1
+ 7193 9387
= 10501 1
+ 7192 9387
+ 51 10503
= 10504 231
spec 7585 9387 7586
refl 10504
law 10507
subst 10505 10503 9389 10506 10508
spec 7593 9387 7594
subst 10502 10504 9390 10509 10510
* 7193 7193
+ 10128 10512
= 10513 1
+ 7193 10512
= 10515 7591
= 10512 1
+ 7193 7697
= 10518 1
+ 51 9873
= 10520 231
refl 10520
law 10522
subst 10521 9873 9386 9874 10523
spec 7593 7697 7594
subst 10519 10520 9387 10524 10525
* 7192 7193
+ 10128 10527
= 10528 1
+ 7193 10527
= 10530 7591
= 10527 1
+ 7193 7193
= 10533 1
+ 51 8522
= 10535 231
refl 10535
law 10537
subst 10536 8522 7195 8523 10538
spec 7593 7193 7594
subst 10534 10535 7697 10539 10540
+ 10128 10128
= 10542 1
+ 7193 10128
= 10544 7591
refl 10544
law 10546
subst 10545 10128 7193 10147 10547
= 10542 10151
refl 10542
law 10550
subst 10549 10128 7193 10147 10551
subst 10543 10544 10533 10548 10552
spec 7755 7193 7761
subst 10532 10542 10533 10553 10554
subst 10532 10533 7697 10541 10555
refl 10530
law 10557
subst 10531 10527 7697 10556 10558
+ 1 10527
= 10528 10560
refl 10528
law 10562
subst 10561 10128 7193 10147 10563
subst 10529 10530 10518 10559 10564
spec 7775 7193 7776
subst 10517 10528 10518 10565 10566
subst 10517 10518 9387 10526 10567
refl 10515
law 10569
subst 10516 10512 9387 10568 10570
+ 1 10512
= 10513 10572
refl 10513
law 10574
subst 10573 10128 7193 10147 10575
subst 10514 10515 10501 10571 10576
spec 7790 7193 7791
subst 10500 10513 10501 10577 10578
subst 10500 10501 9390 10511 10579
* 7194 285
= 10581 7788
refl 10581
law 10583
subst 10582 285 7193 7680 10584
* 1 285
= 10497 10586
refl 10497
law 10588
subst 10587 1917 7194 7685 10589
subst 10498 10581 10499 10585 10590
subst 10498 10499 9390 10580 10591
subst 10498 9390 9292 10449 10592
+ 285 2215
= 4140 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
spec 10239 285 10305
mp 10221 10602 10307
subst 9205 1 285 2509 9226
mp 10601 10603 10604
subst 10034 10497 9292 10593 10605
mp 10495 10496 10606
mp 10466 10488 10607
mp 10009 10608 2509
mp 10390 10459 10609
mp 10370 10382 10610
mp 8884 10611 8908
mp 8544 10612 8579
mp 10343 10362 10613
intro 10614
dne 10615
mp 4147 2509 10616
intro 10617
mp 9019 10342 10618
intro 10619
dne 10620
intro 10621
mp 9017 10622 9135
mp 4147 2509 10623
intro 10624
= 266 2211
= 8938 2211
imp 10627 89
all 10628
imp 10629 89
imp 9017 9124
spec 204 266 2509
spec 10631 2211 10632
+ 285 266
= 10634 2211
spec 10628 266 2509
= 10634 1
+ 7193 7192
= 10638 1
+ 51 9887
= 10640 231
refl 10640
law 10642
subst 10641 9887 7194 9888 10643
spec 7593 7192 7594
subst 10639 10640 7195 10644 10645
+ 7193 266
= 10647 7591
refl 10647
law 10649
subst 10648 266 7192 7675 10650
+ 1 266
= 10634 10652
refl 10634
law 10654
subst 10653 285 7193 7680 10655
subst 10637 10647 10638 10651 10656
subst 10637 10638 7195 10646 10657
subst 10637 7195 2211 8521 10658
mp 10635 10636 10659
intro 10660
mp 10630 10633 10661
= 8938 2212
imp 10663 89
all 10664
imp 10665 89
+ 266 2213
= 10667 2216
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
= 10667 6920
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 8548 9123
imp 10666 10682
imp 10681 10683
spec 9283 266 9284
spec 10684 2211 10685
+ 9288 2213
= 10687 2216
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
+ 9288 2215
= 10667 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
= 10687 6920
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 10681
imp 10702 10710
= 10667 9206
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 8555 10681
imp 10718 10719
all 10720
spec 9349 266 9350
spec 10721 9288 10722
spec 10711 2211 10723
+ 266 2215
= 10687 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
= 2256 10695
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10709 10739
spec 9371 9288 9372
spec 10740 266 10741
= 2256 10725
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
* 2212 51
+ 10750 266
= 10751 1
= 1 9288
subst 10753 9288 9386 9712 9709
+ 7697 7192
= 10755 1
+ 7195 7192
+ 51 10757
= 10758 231
= 10757 1
+ 7194 7192
+ 51 10761
= 10762 231
= 10761 1
+ 51 10638
= 10765 231
refl 10765
law 10767
subst 10766 10638 7195 10646 10768
spec 7602 7192 7603
subst 10764 10765 7697 10769 10770
refl 10762
law 10772
subst 10763 10761 7697 10771 10773
spec 7836 7192 7837
subst 10760 10762 9385 10774 10775
refl 10758
law 10777
subst 10759 10757 9385 10776 10778
spec 9442 7192 9443
subst 10756 10758 9386 10779 10780
+ 7697 266
= 10782 9440
refl 10782
law 10784
subst 10783 266 7192 7675 10785
= 10751 10652
= 10750 1
* 7697 51
= 10789 1
* 7195 51
+ 7992 10791
= 10792 1
+ 51 10791
= 10794 231
= 10791 1
* 7194 51
+ 7992 10797
= 10798 1
+ 51 10797
= 10800 231
= 10797 1
* 7193 51
+ 7992 10803
= 10804 1
+ 51 10803
= 10806 231
= 10803 1
* 7192 51
+ 7992 10809
= 10810 1
+ 51 10809
= 10812 231
= 10809 1
spec 7755 51 7761
subst 10814 9894 7192 9906 10815
refl 10812
law 10817
subst 10813 10809 7192 10816 10818
+ 1 10809
= 10810 10820
refl 10810
law 10822
subst 10821 7992 51 8003 10823
subst 10811 10812 7193 10819 10824
spec 7775 51 7776
subst 10808 10810 7193 10825 10826
refl 10806
law 10828
subst 10807 10803 7193 10827 10829
+ 1 10803
= 10804 10831
refl 10804
law 10833
subst 10832 7992 51 8003 10834
subst 10805 10806 7194 10830 10835
spec 7790 51 7791
subst 10802 10804 7194 10836 10837
refl 10800
law 10839
subst 10801 10797 7194 10838 10840
+ 1 10797
= 10798 10842
refl 10798
law 10844
subst 10843 7992 51 8003 10845
subst 10799 10800 7195 10841 10846
spec 7805 51 7806
subst 10796 10798 7195 10847 10848
refl 10794
law 10850
subst 10795 10791 7195 10849 10851
+ 1 10791
= 10792 10853
refl 10792
law 10855
subst 10854 7992 51 8003 10856
subst 10793 10794 7697 10852 10857
spec 7820 51 7821
subst 10790 10792 7697 10858 10859
= 10750 52
refl 10750
law 10862
subst 10861 2212 7697 7861 10863
subst 10788 10789 7697 10860 10864
refl 10751
law 10866
subst 10787 10750 7697 10865 10867
subst 10752 10782 10755 10786 10868
subst 10752 10755 9386 10781 10869
subst 10752 9386 9288 10754 10870
+ 10750 17
+ 10872 2213
= 10873 6920
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
spec 6928 51 6929
spec 10880 266 10881
subst 10749 10751 9288 10871 10882
mp 10732 10742 10883
mp 10702 10724 10884
= 10687 10010
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
= 10687 10019
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10034 10709
imp 10899 10900
= 10687 9206
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 8555 10709
imp 10908 10909
all 10910
spec 9349 9288 9350
spec 10911 10047 10912
spec 10901 2211 10913
= 10002 10695
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
spec 10065 9288 10066
* 1917 266
= 10923 1
* 7194 266
= 10925 7788
refl 10925
law 10927
subst 10926 266 7192 7675 10928
= 10923 9974
refl 10923
law 10931
subst 10930 1917 7194 7685 10932
subst 10924 10925 9867 10929 10933
subst 10924 9867 9386 9944 10934
subst 10924 9386 9288 10754 10935
= 4140 10725
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
spec 10239 266 10305
mp 10221 10944 10307
subst 9205 1 266 2509 9226
mp 10943 10945 10946
subst 10034 10923 9288 10936 10947
mp 10921 10922 10948
mp 10892 10914 10949
mp 10009 10950 2509
mp 10694 10885 10951
mp 10674 10686 10952
+ 285 285
= 10954 2212
spec 10664 285 2509
= 10954 1
+ 7193 285
= 10958 7591
refl 10958
law 10960
subst 10959 285 7193 7680 10961
= 10954 8529
refl 10954
law 10964
subst 10963 285 7193 7680 10965
subst 10957 10958 10533 10962 10966
subst 10957 10533 7697 10541 10967
subst 10957 7697 2212 8567 10968
mp 10955 10956 10969
intro 10970
mp 10666 10953 10971
mp 8544 10972 8579
mp 10626 10662 10973
intro 10974
dne 10975
mp 4147 2509 10976
intro 10977
mp 9013 10625 10978
intro 10979
dne 10980
intro 10981
mp 1079 10982 9155
mp 4147 2509 10983
intro 10984
= 9262 9354
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 9276 9276
imp 10992 10993
spec 9331 1917 9351
spec 10994 2211 10995
imp 9276 9381
spec 9371 1917 9372
spec 10997 1917 10998
* 2212 0
+ 11000 1917
= 11001 1
subst 9024 1917 7194 7685 7682
+ 0 7194
spec 3 7194 2509
+ 0 1917
= 11006 2
refl 11006
law 11008
subst 11007 1917 7194 7685 11009
= 11001 9851
= 11000 1
* 7697 0
mul0 7697
law 11014
* 1 0
= 11000 11016
refl 11000
law 11018
subst 11017 2212 7697 7861 11019
subst 11012 11013 0 11015 11020
refl 11001
law 11022
subst 11011 11000 0 11021 11023
subst 11002 11006 11004 11010 11024
subst 11002 11004 7194 11005 11025
subst 11002 7194 1917 11003 11026
+ 11000 17
+ 11028 2213
= 11029 6920
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
spec 6928 0 6929
spec 11036 1917 11037
subst 9381 11001 1917 11027 11038
mp 10992 10999 11039
mp 10992 10996 11040
= 9262 10010
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
= 9262 10019
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 10034 9276
imp 11055 11056
spec 9331 10047 9351
spec 11057 2211 11058
= 10002 9354
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
spec 10065 1917 10066
* 1917 51
= 11068 1
= 11068 52
refl 11068
law 11071
subst 11070 1917 7194 7685 11072
subst 11069 10797 7194 10838 11073
subst 11069 7194 1917 11003 11074
+ 51 2215
= 4140 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
spec 10239 51 10305
mp 10221 11084 10307
subst 9205 1 51 2509 9226
mp 11083 11085 11086
subst 10034 11068 1917 11075 11087
mp 11066 11067 11088
mp 11048 11059 11089
mp 10009 11090 2509
mp 9269 11041 11091
mp 9269 9286 11092
mp 9261 11093 10328
mp 8544 11094 8579
mp 9237 9257 11095
intro 11096
dne 11097
mp 4147 2509 11098
intro 11099
mp 277 10985 11100
intro 11101
dne 11102
intro 11103
mp 407 11104 9175
mp 4147 2509 11105
intro 11106
= 10363 10421
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 10377 10377
imp 11114 11115
spec 10417 0 10418
spec 11116 2211 11117
imp 10377 10445
spec 9371 0 9372
spec 11119 0 11120
+ 11000 0
= 11122 1
+ 0 0
add0 0
law 11125
= 11122 8571
refl 11122
law 11128
subst 11127 11000 0 11021 11129
subst 11123 11124 0 11126 11130
spec 11036 0 11037
subst 10445 11122 0 11131 11132
mp 11114 11121 11133
mp 11114 11118 11134
= 10363 10010
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
= 10363 10019
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 10034 10377
imp 11149 11150
spec 10417 10047 10418
spec 11151 2211 11152
= 10002 10421
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
spec 10065 0 10066
* 1917 0
= 11162 1
* 7194 0
mul0 7194
law 11165
= 11162 11016
refl 11162
law 11168
subst 11167 1917 7194 7685 11169
subst 11163 11164 0 11166 11170
= 4140 10421
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
spec 10239 0 10305
mp 10221 11179 10307
subst 9205 1 0 2509 9226
mp 11178 11180 11181
subst 10034 11162 0 11171 11182
mp 11160 11161 11183
mp 11142 11153 11184
mp 10009 11185 2509
mp 10370 11135 11186
mp 10370 10382 11187
mp 8884 11188 8908
mp 8544 11189 8579
mp 10343 10362 11190
intro 11191
dne 11192
mp 4147 2509 11193
intro 11194
mp 207 11107 11195
intro 11196
dne 11197
mp 4147 2509 11198
intro 11199
mp 8951 9198 11200
intro 11201
dne 11202
intro 11203
= 285 17
imp 11205 89
spec 9108 17 9109
mp 8942 11207 2509
subst 9018 285 17 2509 7677
mp 8943 2509 11209
intro 11210
mp 11206 11208 11211
mp 8949 11204 11212
mp 4147 2509 11213
intro 11214
* 285 1917
= 11216 1
* 7193 1917
= 11218 7773
refl 11218
law 11220
subst 11219 1917 7194 7685 11221
= 11216 10200
refl 11216
law 11224
subst 11223 285 7193 7680 11225
subst 11217 11218 10093 11222 11226
subst 11217 10093 9390 10182 11227
subst 11217 9390 9292 10449 11228
= 4401 10594
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
= 9050 10594
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
* 285 17
+ 11244 2215
= 10027 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 9205 11252
imp 11243 11253
= 10240 10594
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
= 10249 11245
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 8555 11268
imp 11261 11269
all 11270
spec 10281 285 10303
spec 11271 142 11272
spec 11254 1917 11273
subst 9057 17 285 2509 9078
mp 11236 11274 11275
mp 10214 11276 10309
subst 10034 11216 9292 11229 11277
mp 10495 10496 11278
mp 10466 10488 11279
mp 10009 11280 2509
mp 10390 10459 11281
mp 10370 10382 11282
mp 8884 11283 8908
mp 8544 11284 8579
mp 10343 10362 11285
intro 11286
dne 11287
mp 4147 2509 11288
intro 11289
mp 9025 9236 11290
intro 11291
dne 11292
intro 11293
mp 9023 11294 9115
mp 4147 2509 11295
intro 11296
= 285 2211
= 8945 2211
imp 11299 89
all 11300
imp 11301 89
imp 9023 9106
spec 204 285 2509
spec 11303 2211 11304
+ 1917 51
= 11306 2211
spec 11300 51 2509
= 11306 1
= 11306 7189
refl 11306
law 11311
subst 11310 1917 7194 7685 11312
subst 11309 7574 7195 7605 11313
subst 11309 7195 2211 8521 11314
mp 11307 11308 11315
intro 11316
mp 11302 11305 11317
= 8945 2212
imp 11319 89
all 11320
imp 11321 89
+ 285 2213
= 11323 2216
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
= 11323 6920
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 8548 7641
imp 11322 11338
imp 11337 11339
spec 9283 285 9284
spec 11340 2211 11341
+ 9289 2213
= 11343 2216
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
+ 9289 2215
= 11323 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
= 11343 6920
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 11337
imp 11358 11366
= 11323 9206
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 8555 11337
imp 11374 11375
all 11376
spec 9349 285 9350
spec 11377 9289 11378
spec 11367 2211 11379
= 11343 10594
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
= 2256 11351
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11365 11394
spec 9371 9289 9372
spec 11395 285 11396
= 2256 10594
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
+ 10750 285
= 11405 1
= 1 9289
subst 11407 9289 9387 9717 9714
+ 7697 7193
= 11409 1
+ 7195 7193
+ 51 11411
= 11412 231
= 11411 1
+ 7194 7193
+ 51 11415
= 11416 231
= 11415 1
+ 51 10533
= 11419 231
refl 11419
law 11421
subst 11420 10533 7697 10541 11422
spec 7602 7193 7603
subst 11418 11419 9385 11423 11424
refl 11416
law 11426
subst 11417 11415 9385 11425 11427
spec 7836 7193 7837
subst 11414 11416 9386 11428 11429
refl 11412
law 11431
subst 11413 11411 9386 11430 11432
spec 9442 7193 9443
subst 11410 11412 9387 11433 11434
+ 7697 285
= 11436 9440
refl 11436
law 11438
subst 11437 285 7193 7680 11439
= 11405 8529
refl 11405
law 11442
subst 11441 10750 7697 10865 11443
subst 11406 11436 11409 11440 11444
subst 11406 11409 9387 11435 11445
subst 11406 9387 9289 11408 11446
spec 10880 285 10881
subst 11404 11405 9289 11447 11448
mp 11387 11397 11449
mp 11358 11380 11450
= 11343 10010
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
= 11343 10019
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 10034 11365
imp 11465 11466
= 11343 9206
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 8555 11365
imp 11474 11475
all 11476
spec 9349 9289 9350
spec 11477 10047 11478
spec 11467 2211 11479
= 10002 11351
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
spec 10065 9289 10066
* 285 285
= 11489 1
* 7193 285
= 11491 7773
refl 11491
law 11493
subst 11492 285 7193 7680 11494
= 11489 10586
refl 11489
law 11497
subst 11496 285 7193 7680 11498
subst 11490 11491 10512 11495 11499
subst 11490 10512 9387 10568 11500
subst 11490 9387 9289 11408 11501
spec 11254 285 11273
mp 11236 11503 11275
mp 10601 11504 10604
subst 10034 11489 9289 11502 11505
mp 11487 11488 11506
mp 11458 11480 11507
mp 10009 11508 2509
mp 11350 11451 11509
mp 11330 11342 11510
+ 1917 266
= 11512 2212
spec 11320 266 2509
= 11512 1
+ 7194 266
= 11516 7600
refl 11516
law 11518
subst 11517 266 7192 7675 11519
= 11512 10652
refl 11512
law 11522
subst 11521 1917 7194 7685 11523
subst 11515 11516 10761 11520 11524
subst 11515 10761 7697 10771 11525
subst 11515 7697 2212 8567 11526
mp 11513 11514 11527
intro 11528
mp 11322 11511 11529
mp 8544 11530 8579
mp 11298 11318 11531
intro 11532
dne 11533
mp 4147 2509 11534
intro 11535
mp 9019 11297 11536
intro 11537
dne 11538
intro 11539
mp 9017 11540 9135
mp 4147 2509 11541
intro 11542
+ 2212 2213
= 11544 2216
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
+ 2212 2215
= 10363 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
= 11544 6920
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 10377
imp 11559 11567
spec 10417 2212 10418
spec 11568 2211 11569
= 11544 10421
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
= 2256 11552
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11566 11584
spec 9371 2212 9372
spec 11585 0 11586
+ 10750 0
= 11588 1
= 11588 8571
refl 11588
law 11591
subst 11590 10750 7697 10865 11592
subst 11589 8568 7697 8570 11593
subst 11589 7697 2212 8567 11594
spec 10880 0 10881
subst 10445 11588 2212 11595 11596
mp 11577 11587 11597
mp 11559 11570 11598
= 11544 10010
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
= 11544 10019
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 10034 11566
imp 11613 11614
= 11544 9206
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 8555 11566
imp 11622 11623
all 11624
spec 9349 2212 9350
spec 11625 10047 11626
spec 11615 2211 11627
= 10002 11552
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
spec 10065 2212 10066
* 285 266
= 11637 1
* 7193 266
= 11639 7773
refl 11639
law 11641
subst 11640 266 7192 7675 11642
= 11637 9974
refl 11637
law 11645
subst 11644 285 7193 7680 11646
subst 11638 11639 9875 11643 11647
subst 11638 9875 7697 9932 11648
subst 11638 7697 2212 8567 11649
spec 11254 266 11273
mp 11236 11651 11275
mp 10943 11652 10946
subst 10034 11637 2212 11650 11653
mp 11635 11636 11654
mp 11606 11628 11655
mp 10009 11656 2509
mp 11551 11599 11657
mp 10370 10382 11658
mp 8884 11659 8908
mp 8544 11660 8579
mp 10343 10362 11661
intro 11662
dne 11663
mp 4147 2509 11664
intro 11665
mp 9013 11543 11666
intro 11667
dne 11668
intro 11669
mp 1079 11670 9155
mp 4147 2509 11671
intro 11672
= 11323 10594
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11337 11337
imp 11680 11681
spec 11377 285 11378
spec 11682 2211 11683
imp 11337 11404
spec 9371 285 9372
spec 11685 285 11686
+ 11000 285
= 11688 1
subst 9018 285 7193 7680 7677
+ 0 7193
spec 3 7193 2509
+ 0 285
= 11693 2
refl 11693
law 11695
subst 11694 285 7193 7680 11696
= 11688 8529
refl 11688
law 11699
subst 11698 11000 0 11021 11700
subst 11689 11693 11691 11697 11701
subst 11689 11691 7193 11692 11702
subst 11689 7193 285 11690 11703
spec 11036 285 11037
subst 11404 11688 285 11704 11705
mp 11680 11687 11706
mp 11680 11684 11707
= 11323 10010
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
= 11323 10019
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 10034 11337
imp 11722 11723
spec 11377 10047 11378
spec 11724 2211 11725
= 10002 10594
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
spec 10065 285 10066
* 285 51
= 11735 1
= 11735 52
refl 11735
law 11738
subst 11737 285 7193 7680 11739
subst 11736 10803 7193 10827 11740
subst 11736 7193 285 11690 11741
spec 11254 51 11273
mp 11236 11743 11275
mp 11083 11744 11086
subst 10034 11735 285 11742 11745
mp 11733 11734 11746
mp 11715 11726 11747
mp 10009 11748 2509
mp 11330 11708 11749
mp 11330 11342 11750
mp 11322 11751 11529
mp 8544 11752 8579
mp 11298 11318 11753
intro 11754
dne 11755
mp 4147 2509 11756
intro 11757
mp 277 11673 11758
intro 11759
dne 11760
intro 11761
mp 407 11762 9175
mp 4147 2509 11763
intro 11764
* 285 0
= 11766 1
* 7193 0
mul0 7193
law 11769
= 11766 11016
refl 11766
law 11772
subst 11771 285 7193 7680 11773
subst 11767 11768 0 11770 11774
spec 11254 0 11273
mp 11236 11776 11275
mp 11178 11777 11181
subst 10034 11766 0 11775 11778
mp 11160 11161 11779
mp 11142 11153 11780
mp 10009 11781 2509
mp 10370 11135 11782
mp 10370 10382 11783
mp 8884 11784 8908
mp 8544 11785 8579
mp 10343 10362 11786
intro 11787
dne 11788
mp 4147 2509 11789
intro 11790
mp 207 11765 11791
intro 11792
dne 11793
mp 4147 2509 11794
intro 11795
mp 8944 11215 11796
intro 11797
dne 11798
intro 11799
= 266 17
imp 11801 89
spec 9126 17 9127
mp 1707 11803 2509
subst 9012 266 17 2509 9131
mp 8936 2509 11805
intro 11806
mp 11802 11804 11807
mp 8942 11800 11808
mp 4147 2509 11809
intro 11810
* 266 1917
= 11812 1
* 7192 1917
= 11814 7753
refl 11814
law 11816
subst 11815 1917 7194 7685 11817
= 11812 10200
refl 11812
law 11820
subst 11819 266 7192 7675 11821
subst 11813 11814 10117 11818 11822
subst 11813 10117 9386 10170 11823
subst 11813 9386 9288 10754 11824
= 4401 10725
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
= 9050 10725
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
* 266 17
+ 11840 2215
= 10027 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 9205 11848
imp 11839 11849
= 10240 10725
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
= 10249 11841
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 8555 11864
imp 11857 11865
all 11866
spec 10281 266 10303
spec 11867 142 11868
spec 11850 1917 11869
subst 9057 17 266 2509 9078
mp 11832 11870 11871
mp 10214 11872 10309
subst 10034 11812 9288 11825 11873
mp 10921 10922 11874
mp 10892 10914 11875
mp 10009 11876 2509
mp 10694 10885 11877
mp 10674 10686 11878
mp 10666 11879 10971
mp 8544 11880 8579
mp 10626 10662 11881
intro 11882
dne 11883
mp 4147 2509 11884
intro 11885
mp 9025 9236 11886
intro 11887
dne 11888
intro 11889
mp 9023 11890 9115
mp 4147 2509 11891
intro 11892
* 266 285
= 11894 1
* 7192 285
= 11896 7753
refl 11896
law 11898
subst 11897 285 7193 7680 11899
= 11894 10586
refl 11894
law 11902
subst 11901 266 7192 7675 11903
subst 11895 11896 10527 11900 11904
subst 11895 10527 7697 10556 11905
subst 11895 7697 2212 8567 11906
spec 11850 285 11869
mp 11832 11908 11871
mp 10601 11909 10604
subst 10034 11894 2212 11907 11910
mp 11635 11636 11911
mp 11606 11628 11912
mp 10009 11913 2509
mp 11551 11599 11914
mp 10370 10382 11915
mp 8884 11916 8908
mp 8544 11917 8579
mp 10343 10362 11918
intro 11919
dne 11920
mp 4147 2509 11921
intro 11922
mp 9019 11893 11923
intro 11924
dne 11925
intro 11926
mp 9017 11927 9135
mp 4147 2509 11928
intro 11929
* 266 266
= 11931 1
* 7192 266
= 11933 7753
refl 11933
law 11935
subst 11934 266 7192 7675 11936
= 11931 9974
refl 11931
law 11939
subst 11938 266 7192 7675 11940
subst 11932 11933 9881 11937 11941
subst 11932 9881 7194 9920 11942
subst 11932 7194 1917 11003 11943
spec 11850 266 11869
mp 11832 11945 11871
mp 10943 11946 10946
subst 10034 11931 1917 11944 11947
mp 11066 11067 11948
mp 11048 11059 11949
mp 10009 11950 2509
mp 9269 11041 11951
mp 9269 9286 11952
mp 9261 11953 10328
mp 8544 11954 8579
mp 9237 9257 11955
intro 11956
dne 11957
mp 4147 2509 11958
intro 11959
mp 9013 11930 11960
intro 11961
dne 11962
intro 11963
mp 1079 11964 9155
mp 4147 2509 11965
intro 11966
= 10667 10725
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 10681 10681
imp 11974 11975
spec 10721 266 10722
spec 11976 2211 11977
imp 10681 10749
spec 9371 266 9372
spec 11979 266 11980
+ 11000 266
= 11982 1
subst 9012 266 7192 7675 9131
+ 0 7192
spec 3 7192 2509
+ 0 266
= 11987 2
refl 11987
law 11989
subst 11988 266 7192 7675 11990
= 11982 10652
refl 11982
law 11993
subst 11992 11000 0 11021 11994
subst 11983 11987 11985 11991 11995
subst 11983 11985 7192 11986 11996
subst 11983 7192 266 11984 11997
spec 11036 266 11037
subst 10749 11982 266 11998 11999
mp 11974 11981 12000
mp 11974 11978 12001
= 10667 10010
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
= 10667 10019
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 10034 10681
imp 12016 12017
spec 10721 10047 10722
spec 12018 2211 12019
= 10002 10725
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
spec 10065 266 10066
* 266 51
= 12029 1
= 12029 52
refl 12029
law 12032
subst 12031 266 7192 7675 12033
subst 12030 10809 7192 10816 12034
subst 12030 7192 266 11984 12035
spec 11850 51 11869
mp 11832 12037 11871
mp 11083 12038 11086
subst 10034 12029 266 12036 12039
mp 12027 12028 12040
mp 12009 12020 12041
mp 10009 12042 2509
mp 10674 12002 12043
mp 10674 10686 12044
mp 10666 12045 10971
mp 8544 12046 8579
mp 10626 10662 12047
intro 12048
dne 12049
mp 4147 2509 12050
intro 12051
mp 277 11967 12052
intro 12053
dne 12054
intro 12055
mp 407 12056 9175
mp 4147 2509 12057
intro 12058
* 266 0
= 12060 1
* 7192 0
mul0 7192
law 12063
= 12060 11016
refl 12060
law 12066
subst 12065 266 7192 7675 12067
subst 12061 12062 0 12064 12068
spec 11850 0 11869
mp 11832 12070 11871
mp 11178 12071 11181
subst 10034 12060 0 12069 12072
mp 11160 11161 12073
mp 11142 11153 12074
mp 10009 12075 2509
mp 10370 11135 12076
mp 10370 10382 12077
mp 8884 12078 8908
mp 8544 12079 8579
mp 10343 10362 12080
intro 12081
dne 12082
mp 4147 2509 12083
intro 12084
mp 207 12059 12085
intro 12086
dne 12087
mp 4147 2509 12088
intro 12089
mp 8937 11811 12090
intro 12091
dne 12092
intro 12093
= 51 17
imp 12095 89
spec 9146 17 9147
mp 652 12097 2509
subst 276 51 17 2509 9151
mp 8934 2509 12099
intro 12100
mp 12096 12098 12101
mp 1707 12094 12102
mp 4147 2509 12103
intro 12104
* 51 1917
= 12106 1
= 12106 55
refl 12106
law 12109
subst 12108 1917 7194 7685 12110
subst 12107 10092 7194 10158 12111
subst 12107 7194 1917 11003 12112
= 4401 11076
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
= 9050 11076
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
+ 5087 2215
= 10027 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 9205 12135
imp 12127 12136
= 10240 11076
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
= 10249 12128
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 8555 12151
imp 12144 12152
all 12153
spec 10281 51 10303
spec 12154 142 12155
spec 12137 1917 12156
subst 9057 17 51 2509 9078
mp 12120 12157 12158
mp 10214 12159 10309
subst 10034 12106 1917 12113 12160
mp 11066 11067 12161
mp 11048 11059 12162
mp 10009 12163 2509
mp 9269 11041 12164
mp 9269 9286 12165
mp 9261 12166 10328
mp 8544 12167 8579
mp 9237 9257 12168
intro 12169
dne 12170
mp 4147 2509 12171
intro 12172
mp 9025 9236 12173
intro 12174
dne 12175
intro 12176
mp 9023 12177 9115
mp 4147 2509 12178
intro 12179
* 51 285
= 12181 1
= 12181 55
refl 12181
law 12184
subst 12183 285 7193 7680 12185
subst 12182 10128 7193 10147 12186
subst 12182 7193 285 11690 12187
spec 12137 285 12156
mp 12120 12189 12158
mp 10601 12190 10604
subst 10034 12181 285 12188 12191
mp 11733 11734 12192
mp 11715 11726 12193
mp 10009 12194 2509
mp 11330 11708 12195
mp 11330 11342 12196
mp 11322 12197 11529
mp 8544 12198 8579
mp 11298 11318 12199
intro 12200
dne 12201
mp 4147 2509 12202
intro 12203
mp 9019 12180 12204
intro 12205
dne 12206
intro 12207
mp 9017 12208 9135
mp 4147 2509 12209
intro 12210
* 51 266
= 12212 1
= 12212 55
refl 12212
law 12215
subst 12214 266 7192 7675 12216
subst 12213 9858 7192 9908 12217
subst 12213 7192 266 11984 12218
spec 12137 266 12156
mp 12120 12220 12158
mp 10943 12221 10946
subst 10034 12212 266 12219 12222
mp 12027 12028 12223
mp 12009 12020 12224
mp 10009 12225 2509
mp 10674 12002 12226
mp 10674 10686 12227
mp 10666 12228 10971
mp 8544 12229 8579
mp 10626 10662 12230
intro 12231
dne 12232
mp 4147 2509 12233
intro 12234
mp 9013 12211 12235
intro 12236
dne 12237
intro 12238
mp 1079 12239 9155
mp 4147 2509 12240
intro 12241
= 51 2211
imp 1079 9144
spec 204 51 2509
spec 12244 2211 12245
mp 8507 12246 8538
= 267 2212
imp 12248 89
all 12249
imp 12250 89
+ 51 2213
= 12252 2216
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
= 12252 6920
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 8548 9143
imp 12251 12267
imp 12266 12268
spec 9283 51 9284
spec 12269 2211 12270
= 12252 11076
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12266 12266
imp 12278 12279
= 12252 9206
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 8555 12266
imp 12287 12288
all 12289
spec 9349 51 9350
spec 12290 51 12291
spec 12280 2211 12292
= 2256 11076
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12266 12300
spec 9371 51 9372
spec 12301 51 12302
+ 11000 51
= 12304 1
+ 0 51
spec 3 51 2509
= 12304 7189
refl 12304
law 12309
subst 12308 11000 0 11021 12310
subst 12305 12306 51 12307 12311
spec 11036 51 11037
subst 12300 12304 51 12312 12313
mp 12278 12303 12314
mp 12278 12293 12315
= 12252 10010
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
= 12252 10019
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 10034 12266
imp 12330 12331
spec 12290 10047 12291
spec 12332 2211 12333
= 10002 11076
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
spec 10065 51 10066
spec 12137 51 12156
mp 12120 12343 12158
mp 11083 12344 11086
subst 10034 7992 51 8003 12345
mp 12341 12342 12346
mp 12323 12334 12347
mp 10009 12348 2509
mp 12259 12316 12349
mp 12259 12271 12350
+ 266 1917
= 12352 2212
spec 12249 1917 2509
= 12352 1
+ 7192 1917
= 12356 7583
refl 12356
law 12358
subst 12357 1917 7194 7685 12359
= 12352 9851
refl 12352
law 12362
subst 12361 266 7192 7675 12363
subst 12355 12356 9792 12360 12364
subst 12355 9792 7697 9795 12365
subst 12355 7697 2212 8567 12366
mp 12353 12354 12367
intro 12368
mp 12251 12351 12369
mp 8544 12370 8579
mp 12243 12247 12371
intro 12372
dne 12373
mp 4147 2509 12374
intro 12375
mp 277 12242 12376
intro 12377
dne 12378
intro 12379
mp 407 12380 9175
mp 4147 2509 12381
intro 12382
* 51 0
mul0 51
law 12385
spec 12137 0 12156
mp 12120 12387 12158
mp 11178 12388 11181
subst 10034 12384 0 12386 12389
mp 11160 11161 12390
mp 11142 11153 12391
mp 10009 12392 2509
mp 10370 11135 12393
mp 10370 10382 12394
mp 8884 12395 8908
mp 8544 12396 8579
mp 10343 10362 12397
intro 12398
dne 12399
mp 4147 2509 12400
intro 12401
mp 207 12383 12402
intro 12403
dne 12404
mp 4147 2509 12405
intro 12406
mp 8935 12105 12407
intro 12408
dne 12409
intro 12410
= 0 17
imp 12412 89
= 2 127
imp 12414 89
all 12415
imp 12416 89
spec 9166 17 9167
spec 112 17 2509
mp 12417 12418 12419
subst 206 0 17 2509 9171
mp 5554 2509 12421
intro 12422
mp 12413 12420 12423
mp 652 12411 12424
mp 4147 2509 12425
intro 12426
* 0 1917
= 12428 1
* 0 7194
spec 49 7194 2509
= 12428 48
refl 12428
law 12433
subst 12432 1917 7194 7685 12434
subst 12429 12430 0 12431 12435
= 4401 10421
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
= 9050 10421
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
* 0 17
+ 12451 2215
= 10027 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 9205 12459
imp 12450 12460
= 10240 10421
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
= 10249 12452
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 8555 12475
imp 12468 12476
all 12477
spec 10281 0 10303
spec 12478 142 12479
spec 12461 1917 12480
subst 9057 17 0 2509 9078
mp 12443 12481 12482
mp 10214 12483 10309
subst 10034 12428 0 12436 12484
mp 11160 11161 12485
mp 11142 11153 12486
mp 10009 12487 2509
mp 10370 11135 12488
mp 10370 10382 12489
mp 8884 12490 8908
mp 8544 12491 8579
mp 10343 10362 12492
intro 12493
dne 12494
mp 4147 2509 12495
intro 12496
mp 9025 9236 12497
intro 12498
dne 12499
intro 12500
mp 9023 12501 9115
mp 4147 2509 12502
intro 12503
* 0 285
= 12505 1
* 0 7193
spec 49 7193 2509
= 12505 48
refl 12505
law 12510
subst 12509 285 7193 7680 12511
subst 12506 12507 0 12508 12512
spec 12461 285 12480
mp 12443 12514 12482
mp 10601 12515 10604
subst 10034 12505 0 12513 12516
mp 11160 11161 12517
mp 11142 11153 12518
mp 10009 12519 2509
mp 10370 11135 12520
mp 10370 10382 12521
mp 8884 12522 8908
mp 8544 12523 8579
mp 10343 10362 12524
intro 12525
dne 12526
mp 4147 2509 12527
intro 12528
mp 9019 12504 12529
intro 12530
dne 12531
intro 12532
mp 9017 12533 9135
mp 4147 2509 12534
intro 12535
* 0 266
= 12537 1
* 0 7192
spec 49 7192 2509
= 12537 48
refl 12537
law 12542
subst 12541 266 7192 7675 12543
subst 12538 12539 0 12540 12544
spec 12461 266 12480
mp 12443 12546 12482
mp 10943 12547 10946
subst 10034 12537 0 12545 12548
mp 11160 11161 12549
mp 11142 11153 12550
mp 10009 12551 2509
mp 10370 11135 12552
mp 10370 10382 12553
mp 8884 12554 8908
mp 8544 12555 8579
mp 10343 10362 12556
intro 12557
dne 12558
mp 4147 2509 12559
intro 12560
mp 9013 12536 12561
intro 12562
dne 12563
intro 12564
mp 1079 12565 9155
mp 4147 2509 12566
intro 12567
* 0 51
spec 49 51 2509
spec 12461 51 12480
mp 12443 12571 12482
mp 11083 12572 11086
subst 10034 12569 0 12570 12573
mp 11160 11161 12574
mp 11142 11153 12575
mp 10009 12576 2509
mp 10370 11135 12577
mp 10370 10382 12578
mp 8884 12579 8908
mp 8544 12580 8579
mp 10343 10362 12581
intro 12582
dne 12583
mp 4147 2509 12584
intro 12585
mp 277 12568 12586
intro 12587
dne 12588
intro 12589
mp 407 12590 9175
mp 4147 2509 12591
intro 12592
* 0 0
mul0 0
law 12595
spec 12461 0 12480
mp 12443 12597 12482
mp 11178 12598 11181
subst 10034 12594 0 12596 12599
mp 11160 11161 12600
mp 11142 11153 12601
mp 10009 12602 2509
mp 10370 11135 12603
mp 10370 10382 12604
mp 8884 12605 8908
mp 8544 12606 8579
mp 10343 10362 12607
intro 12608
dne 12609
mp 4147 2509 12610
intro 12611
mp 207 12593 12612
intro 12613
dne 12614
mp 4147 2509 12615
intro 12616
mp 8933 12427 12617
intro 12618
dne 12619
intro 12620
mp 8910 2509 2509
intro 12622
intro 12623
mp 8912 2509 12624
intro 12625
dne 12626
mp 8910 12621 12627
intro 12628
mp 8548 2509 2509
intro 12630
intro 12631
mp 8912 2509 12632
intro 12633
dne 12634
mp 8548 12629 12635
intro 12636
mp 8913 12637 2509
mp 4147 2509 12638
intro 12639
gen 12640
mp 8915 2509 12641
intro 12642
dne 12643
mp 4078 2509 12644
intro 12645
gen 12646
mp 8918 8932 12647
intro 12648
dne 12649
intro 12650
mp 8872 2509 2509
intro 12652
intro 12653
mp 8874 2509 12654
intro 12655
dne 12656
mp 8872 12651 12657
intro 12658
mp 8874 2509 12632
intro 12660
dne 12661
mp 8548 12659 12662
intro 12663
mp 8875 12664 2509
mp 2373 2509 12665
intro 12666
gen 12667
mp 8877 2509 12668
intro 12669
dne 12670
mp 2223 2509 12671
intro 12672
gen 12673
mp 8880 8909 12674
intro 12675
dne 12676
intro 12677
intro 12678
gen 12679
gen 12680
mp 2267 8870 12681
intro 12682
= 0 239
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 237 12688
imp 12689 89
= 0 258
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
imp 256 12695
imp 12696 89
= 0 310
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 308 12702
imp 12703 89
imp 2226 12704
= 0 324
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 323 12710
imp 12711 89
imp 2228 12712
imp 12713 89
imp 12705 12714
imp 12715 89
imp 12697 12716
imp 250 12717
all 12718
all 12719
imp 12690 89
imp 12720 12721
imp 12722 89
imp 12723 89
imp 12690 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
spec 2245 0 2509
s 12384
= 231 12731
imp 12732 89
all 12733
imp 12734 89
* 1 12731
+ 12736 0
= 0 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12735 12742
imp 12743 89
* 183 0
s 12745
= 7 12746
imp 12747 89
all 12748
imp 12749 89
* 1 12746
+ 12751 5
= 0 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12750 12757
imp 12758 89
* 302 0
s 12760
= 301 12761
imp 12762 89
all 12763
imp 12764 89
* 1 12761
+ 12766 6
= 0 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12765 12772
imp 12773 89
imp 2226 12774
= 7 12761
imp 12776 89
all 12777
imp 12778 89
+ 12766 5
= 0 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12779 12785
imp 12786 89
imp 2228 12787
imp 12788 89
imp 12775 12789
imp 12790 89
imp 12759 12791
imp 250 12792
all 12793
all 12794
imp 12744 89
imp 12795 12796
imp 12797 89
imp 12798 89
imp 12744 12799
imp 12800 89
spec 12727 0 2509
= 7662 12731
spec 12733 0 2509
= 7662 1
= 1 12731
= 12731 208
refl 12731
law 12808
subst 12807 12384 0 12386 12809
subst 12806 12731 51 12810 12809
subst 12805 51 12731 12811 7666
mp 12803 12804 12812
intro 12813
mp 12735 2509 12814
* 0 12731
+ 12816 0
= 0 12817
spec 12739 0 2509
= 1 12817
= 12817 1
= 12817 8571
= 12816 1
= 12816 48
refl 12816
law 12825
subst 12824 12731 51 12810 12826
subst 12823 12569 0 12570 12827
refl 12817
law 12829
subst 12822 12816 0 12828 12830
subst 12821 11124 0 11126 12831
subst 12820 12817 0 12832 12830
mp 12818 12819 12833
intro 12834
mp 12741 12815 12835
intro 12836
mp 12744 2509 12837
= 184 17
imp 12839 89
all 12840
imp 12841 89
spec 196 5 2509
= 2 17
imp 12844 89
all 12845
imp 12846 89
= 824 0
imp 12848 89
all 12849
imp 12850 89
imp 112 4185
imp 12851 12852
spec 5255 0 5256
spec 12853 5 12854
mp 250 12855 2509
spec 112 5 2509
mp 12847 12856 12857
mp 12842 12843 12858
intro 12859
dne 12860
intro 12861
intro 12862
gen 12863
gen 12864
mp 12795 2509 12865
mp 12744 12866 12837
intro 12867
mp 12798 12838 12868
intro 12869
mp 12801 12802 12870
intro 12871
mp 12729 12730 12872
intro 12873
mp 2247 12683 12874
intro 12875
imp 2139 2530
imp 12877 89
imp 12878 89
imp 246 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 2209 12890
all 12891
imp 2139 2559
imp 12893 89
imp 12894 89
imp 246 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
ind 2209
spec 12904 0 2509
mp 1952 12908 2509
intro 12909
mp 12906 12907 12910
imp 2139 2592
imp 12912 89
imp 12913 89
imp 246 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
spec 1991 1 2509
imp 2139 2622
imp 12927 89
imp 12928 89
imp 246 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
spec 2042 1 2509
imp 2139 2652
imp 12942 89
imp 12943 89
imp 246 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 2670 12953
imp 12956 89
imp 12957 89
all 12958
imp 2115 2691
imp 12960 89
imp 12961 89
imp 246 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 2710 2151
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 2706 12975
imp 12970 12976
imp 2722 1938
all 12978
all 12979
imp 12980 2741
imp 12981 89
imp 12982 89
imp 246 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 2756 2151
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 219 12996
imp 12991 12997
all 12998
spec 2160 6 2509
spec 12999 208 13000
spec 12977 461 13001
imp 2115 2780
imp 13003 89
imp 13004 89
imp 246 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 2081 13013
imp 2070 13014
spec 2038 5 2509
spec 13015 1 13016
mp 2006 13017 2509
mp 1931 13018 2509
mp 2035 13002 13019
imp 2059 2825
imp 13021 89
imp 13022 89
imp 246 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 2169 2850
imp 13032 89
imp 13033 89
imp 246 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 2070 2803
imp 13042 13043
imp 2867 1938
all 13045
all 13046
imp 13047 2886
imp 13048 89
imp 13049 89
imp 246 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 2169 2910
imp 13059 89
imp 13060 89
imp 246 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 123
imp 13058 13070
all 13071
imp 2929 1938
all 13073
all 13074
imp 13075 2948
imp 13076 89
imp 13077 89
imp 246 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 2201
all 13087
all 13088
imp 794 13089
spec 2206 17 2509
spec 13090 5 13091
mp 132 13092 2996
spec 13072 127 13093
spec 13044 1 13094
mp 13031 13095 2509
mp 2006 13096 2509
mp 794 2811 13097
mp 2678 13020 13098
imp 2139 3018
imp 13100 89
imp 13101 89
imp 246 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
spec 13111 1 2509
mp 12952 2509 2509
intro 13115
intro 13116
mp 12956 2509 13117
intro 13118
dne 13119
mp 12952 13114 13120
intro 13121
mp 13113 2509 13122
intro 13123
gen 13124
mp 12959 13099 13125
intro 13126
dne 13127
mp 12955 2509 13128
intro 13129
gen 13130
mp 2041 12941 13131
intro 13132
dne 13133
intro 13134
mp 1968 3055 2509
intro 13136
mp 1985 13135 13137
intro 13138
mp 1968 2509 2509
intro 13140
intro 13141
mp 1984 2509 13142
intro 13143
dne 13144
mp 1968 13139 13145
intro 13146
mp 1984 2509 3069
intro 13148
dne 13149
mp 1086 13147 13150
intro 13151
mp 1985 2509 2509
intro 13153
intro 13154
mp 1987 2509 13155
intro 13156
dne 13157
mp 1985 13152 13158
intro 13159
mp 1987 2509 3085
intro 13161
dne 13162
mp 201 13160 13163
intro 13164
mp 1988 13165 2509
mp 12940 2509 13166
intro 13167
gen 13168
mp 1990 12926 13169
intro 13170
dne 13171
mp 12925 2509 13172
intro 13173
gen 13174
mp 2208 2509 13175
intro 13176
dne 13177
intro 13178
gen 13179
mp 12892 12911 13180
mp 2210 12876 13181
intro 13182
imp 3113 1938
all 13184
all 13185
imp 13186 3134
imp 13187 89
imp 13188 89
imp 246 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13047 3158
imp 13198 89
imp 13199 89
imp 246 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13075 3182
imp 13209 89
imp 13210 89
imp 246 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 3198 1938
all 13220
all 13221
imp 13222 3219
imp 13223 89
imp 13224 89
imp 246 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 794
imp 13219 13234
imp 3237 1938
all 13236
all 13237
imp 13238 3257
imp 13239 89
imp 13240 89
imp 246 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 3273 1938
all 13250
all 13251
imp 13252 3293
imp 13253 89
imp 13254 89
imp 246 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 123
imp 13249 13264
all 13265
imp 3312 1938
all 13267
all 13268
imp 13269 3332
imp 13270 89
imp 13271 89
imp 246 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 3348 1938
all 13281
all 13282
imp 13283 3369
imp 13284 89
imp 13285 89
imp 246 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 123
imp 13280 13295
all 13296
all 13297
spec 2199 142 2509
spec 13298 1 13299
spec 13266 17 13300
spec 13235 5 13301
mp 13208 13302 2509
imp 2139 3402
imp 13304 89
imp 13305 89
imp 246 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
subst 13314 127 143 3417 2509
mp 13197 13303 13315
mp 132 2509 13316
intro 13317
gen 13318
mp 146 2509 13319
intro 13320
dne 13321
intro 13322
intro 13323
gen 13324
gen 13325
intro 13326
gen 13327
gen 13328
mp 2207 13183 13329
intro 13330
imp 3439 1938
all 13332
all 13333
imp 13334 3460
imp 13335 89
imp 13336 89
imp 246 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 123
imp 2180 13346
all 13347
all 13348
imp 2198 13349
all 13350
imp 3482 1938
all 13352
all 13353
imp 13354 3503
imp 13355 89
imp 13356 89
imp 246 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 123
imp 2107 13366
all 13367
all 13368
ind 2198
imp 2169 3536
imp 13371 89
imp 13372 89
imp 246 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13069 3520
imp 13381 13382
imp 13047 3562
imp 13384 89
imp 13385 89
imp 246 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13394 119
imp 13058 13395
all 13396
spec 2111 17 2509
spec 13397 5 13398
spec 13383 1 13399
mp 2107 13400 2509
mp 2070 13401 2509
intro 13402
subst 2150 3583 17 3585 2509
mp 2070 13403 13404
mp 119 3523 13405
intro 13406
intro 13407
gen 13408
gen 13409
mp 13369 13370 13410
imp 3598 1938
all 13412
all 13413
imp 13414 3619
imp 13415 89
imp 13416 89
imp 246 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
spec 2042 1277 2509
imp 3646 1938
all 13429
all 13430
imp 13431 3666
imp 13432 89
imp 13433 89
imp 246 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 794
imp 13219 13443
imp 3684 1938
all 13445
all 13446
imp 13447 3704
imp 13448 89
imp 13449 89
imp 246 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 123
imp 13249 13459
all 13460
spec 13461 17 2509
spec 13444 1 13462
mp 13208 13463 2509
mp 13425 13464 2509
mp 136 3641 13465
imp 3727 1938
all 13467
all 13468
imp 13469 3747
imp 13470 89
imp 13471 89
imp 246 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13431 3771
imp 13481 89
imp 13482 89
imp 246 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 3787 1938
all 13492
all 13493
imp 13494 3807
imp 13495 89
imp 13496 89
imp 246 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 123
imp 13491 13506
imp 13447 3833
imp 13508 89
imp 13509 89
imp 246 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 3849 1938
all 13519
all 13520
imp 13521 3869
imp 13522 89
imp 13523 89
imp 246 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 123
imp 13518 13533
all 13534
spec 2165 3884 2509
spec 13535 1 13536
spec 13507 5 13537
mp 13425 13538 2509
subst 13314 3889 3890 4016 2509
mp 13480 13539 13540
mp 219 13466 13541
mp 132 2509 13542
intro 13543
gen 13544
mp 13427 13428 13545
intro 13546
dne 13547
intro 13548
intro 13549
gen 13550
gen 13551
intro 13552
gen 13553
mp 13351 13411 13554
gen 13555
mp 2200 13331 13556
intro 13557
imp 12980 4048
imp 13559 89
imp 13560 89
imp 246 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
+ 527 1918
= 13570 1921
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 4070 13578
imp 13579 89
imp 13580 4082
imp 13580 89
imp 13582 278
imp 13583 89
imp 13581 13584
imp 13585 89
imp 13569 13586
imp 13381 13587
imp 4094 1938
all 13589
all 13590
imp 13591 4113
imp 13592 89
imp 13593 89
imp 246 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
+ 671 1918
= 13603 1921
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 4139 13611
imp 13612 89
imp 13613 1793
imp 13613 89
imp 13615 1080
imp 13616 89
imp 13614 13617
imp 13618 89
imp 13602 13619
imp 13058 13620
all 13621
spec 2135 17 2509
spec 13622 5 13623
spec 13588 1 13624
mp 2107 13625 2509
mp 2126 13626 2509
mp 2128 2509 2509
intro 13628
intro 13629
mp 2130 13627 13630
intro 13631
dne 13632
mp 2083 13633 2509
subst 1080 1 5 13634 4173
mp 119 3523 13635
mp 123 2509 13636
intro 13637
mp 2127 2509 2509
intro 13639
intro 13640
mp 2130 13627 13641
intro 13642
dne 13643
mp 2081 13644 2509
subst 1080 1 6 13645 4173
mp 4194 4198 13646
mp 201 4193 13647
mp 123 2509 13648
intro 13649
mp 2083 13638 13650
intro 13651
dne 13652
intro 13653
intro 13654
gen 13655
gen 13656
gen 13657
mp 2166 13558 13658
intro 13659
imp 2115 4233
imp 13661 89
imp 13662 89
imp 246 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 219 12975
imp 13671 13672
all 13673
all 13674
imp 2160 13675
all 13676
imp 1941 4263
imp 13678 89
imp 13679 89
imp 246 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 1185 2151
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 219 13693
imp 13688 13694
all 13695
all 13696
ind 2160
imp 2054 89
imp 4288 13699
imp 13700 89
spec 13691 0 2509
spec 2055 5 2509
mp 13688 13703 2509
subst 123 5 0 13704 2509
mp 1185 4296 13705
mp 112 13706 4301
subst 1080 1 0 13707 4173
subst 2054 0 1 13708 2509
mp 2054 4294 13709
intro 13710
mp 13701 13702 13711
intro 13712
intro 13713
intro 13714
gen 13715
gen 13716
mp 13697 13698 13717
imp 13069 89
all 13719
spec 2042 17 2509
imp 13314 89
imp 2756 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13580 4323
imp 13582 3520
imp 13729 89
imp 13728 13730
imp 12980 4340
imp 13732 89
imp 13733 89
imp 246 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 4355 1938
all 13743
all 13744
imp 13745 4374
imp 13746 89
imp 13747 89
imp 246 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
+ 678 1918
= 13757 1921
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 4400 13765
imp 13766 89
imp 13767 1793
imp 13767 89
imp 13769 1080
imp 13770 89
imp 13768 13771
imp 13772 89
imp 13756 13773
imp 13086 13774
all 13775
spec 2135 127 2509
spec 13776 1 13777
spec 13621 17 13778
mp 13069 13779 2509
mp 13742 13780 2509
mp 13729 2509 2509
intro 13782
intro 13783
mp 13731 13781 13784
intro 13785
dne 13786
mp 13582 13787 2509
subst 136 17 1 13788 2509
mp 123 2509 13789
intro 13790
dne 13791
mp 13727 2509 13792
intro 13793
imp 12991 89
imp 4442 13795
imp 13796 89
spec 13725 461 2509
mp 13728 2509 2509
intro 13799
intro 13800
mp 13731 13781 13801
intro 13802
dne 13803
mp 13580 13804 2509
subst 136 17 208 13805 2509
mp 4453 4457 13806
mp 542 13807 4470
subst 278 5 208 13808 4473
subst 4449 208 5 13809 13805
subst 13602 17 5 13810 2509
mp 12991 4448 13811
intro 13812
mp 13797 13798 13813
intro 13814
mp 13727 2509 13815
intro 13816
mp 13582 13794 13817
intro 13818
dne 13819
mp 13727 2509 13820
intro 13821
imp 4491 13722
imp 13823 89
imp 13824 89
all 13825
imp 4499 2151
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 219 13831
imp 13058 13832
imp 4510 2151
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 219 13838
imp 13086 13839
all 13840
spec 13841 1 2509
spec 13833 5 13842
mp 13069 13843 2509
mp 123 13844 2509
imp 2139 4539
imp 13846 89
imp 13847 89
imp 246 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 4526 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
spec 13860 1 2509
mp 13314 4578 2509
intro 13864
mp 13724 13863 13865
intro 13866
intro 13867
mp 13314 2509 2509
intro 13869
intro 13870
mp 13823 2509 13871
intro 13872
dne 13873
mp 13314 13868 13874
intro 13875
mp 13823 2509 4594
intro 13877
dne 13878
mp 4491 13876 13879
intro 13880
mp 13824 13881 2509
mp 13862 2509 13882
intro 13883
gen 13884
mp 13826 13845 13885
intro 13886
dne 13887
mp 13727 2509 13888
intro 13889
mp 215 13822 13890
intro 13891
dne 13892
mp 13727 2509 13893
intro 13894
gen 13895
mp 13720 13721 13896
intro 13897
dne 13898
intro 13899
intro 13900
gen 13901
gen 13902
intro 13903
gen 13904
mp 13677 13718 13905
mp 2161 13660 13906
intro 13907
imp 13569 119
imp 12991 13909
imp 13591 4641
imp 13911 89
imp 13912 89
imp 246 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13602 119
imp 13921 13922
all 13923
spec 2111 183 2509
spec 13924 1 13925
spec 13910 6 13926
mp 2126 13927 2509
imp 12980 4672
imp 13929 89
imp 13930 89
imp 246 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13580 13939
imp 13069 13940
spec 2038 17 2509
spec 13941 5 13942
mp 2107 13943 2509
mp 2081 13944 2509
mp 12970 13928 13945
intro 13946
mp 2127 2509 13947
spec 13910 5 13926
mp 2126 13949 2509
imp 13582 13569
imp 13069 13951
spec 2023 17 2509
spec 13952 5 13953
mp 2107 13954 2509
mp 2083 13955 2509
mp 13671 13950 13956
intro 13957
mp 2128 13948 13958
intro 13959
intro 13960
intro 13961
gen 13962
gen 13963
gen 13964
mp 2136 13908 13965
intro 13966
imp 2126 119
imp 13671 13968
all 13969
all 13970
imp 2111 13971
all 13972
imp 2054 119
imp 13688 13974
all 13975
all 13976
ind 2111
spec 2055 1 2509
mp 2054 13979 2509
subst 1080 1 0 13980 4173
subst 3520 0 1 13981 13704
intro 13982
intro 13983
gen 13984
gen 13985
mp 13977 13978 13986
imp 13731 89
imp 13988 89
imp 13069 13989
imp 13990 89
imp 13991 89
all 13992
imp 13613 209
imp 13615 119
imp 13995 89
imp 13994 13996
imp 13997 89
imp 13998 89
imp 13394 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 13569 14004
spec 2095 17 2509
spec 14005 5 14006
mp 13671 14007 2509
imp 13613 4323
imp 13615 3520
imp 14010 89
imp 14009 14011
imp 14012 89
imp 14013 89
imp 13394 14014
imp 14015 89
imp 14016 89
all 14017
imp 13075 4775
imp 14019 89
imp 14020 89
imp 246 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 13767 209
imp 13769 119
imp 14031 89
imp 14030 14032
imp 14033 89
imp 14034 89
imp 14029 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 13602 14040
spec 2095 127 2509
spec 14041 5 14042
mp 12991 14043 2509
mp 14010 2509 2509
intro 14045
intro 14046
mp 14012 2509 14047
intro 14048
dne 14049
mp 13615 14050 2509
subst 1708 17 1 14051 4812
imp 13075 4826
imp 14053 89
imp 14054 89
imp 246 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14029 3520
imp 14063 14064
imp 13238 4852
imp 14066 89
imp 14067 89
imp 246 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 119
imp 13249 14077
all 14078
spec 14079 5 2509
spec 14065 1 14080
mp 13058 14081 2509
mp 13394 14082 2509
subst 3520 1 17 14052 14083
imp 13613 4872
imp 13615 4874
imp 14086 89
imp 14085 14087
mp 14086 2509 2509
intro 14089
intro 14090
mp 14088 2509 14091
intro 14092
dne 14093
mp 13615 14094 2509
subst 4803 5 17 14084 14095
mp 4802 2509 14096
intro 14097
mp 14009 2509 2509
intro 14099
intro 14100
mp 14012 2509 14101
intro 14102
dne 14103
mp 13613 14104 2509
subst 1708 17 208 14105 4812
subst 4896 5 1 14083 4898
subst 4195 208 17 14106 14107
mp 14085 2509 2509
intro 14109
intro 14110
mp 14088 2509 14111
intro 14112
dne 14113
mp 13613 14114 2509
subst 4803 6 17 14108 14115
mp 4802 2509 14116
intro 14117
mp 13615 14098 14118
intro 14119
dne 14120
intro 14121
mp 14013 2509 2509
intro 14123
intro 14124
mp 14015 2509 14125
intro 14126
dne 14127
mp 14013 14122 14128
intro 14129
mp 13394 2509 2509
intro 14131
intro 14132
mp 14015 2509 14133
intro 14134
dne 14135
mp 13394 14130 14136
intro 14137
mp 14016 14138 2509
mp 4802 2509 14139
intro 14140
gen 14141
mp 14018 14044 14142
intro 14143
dne 14144
intro 14145
mp 13988 2509 2509
intro 14147
intro 14148
mp 13990 2509 14149
intro 14150
dne 14151
mp 13988 14146 14152
intro 14153
mp 13069 2509 2509
intro 14155
intro 14156
mp 13990 2509 14157
intro 14158
dne 14159
mp 13069 14154 14160
intro 14161
mp 13991 14162 2509
mp 37 2509 14163
intro 14164
gen 14165
mp 13993 14008 14166
intro 14167
dne 14168
intro 14169
intro 14170
gen 14171
gen 14172
intro 14173
gen 14174
mp 13973 13987 14175
mp 2112 13967 14176
intro 14177
imp 13993 89
imp 13613 4972
imp 13615 4449
imp 14181 89
imp 14180 14182
imp 14183 89
imp 14184 89
imp 13394 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 13767 5015
imp 13769 4803
imp 14192 89
imp 14191 14193
imp 14194 89
imp 14195 89
imp 14029 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
spec 14199 1 2509
imp 1931 5048
imp 1933 5056
imp 14204 89
imp 14203 14205
imp 14206 89
imp 5041 14207
imp 1558 14208
all 14209
all 14210
imp 14211 5077
imp 14212 89
imp 14213 89
imp 5034 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
spec 13392 17 2509
imp 1931 5116
imp 1933 5129
imp 14222 89
imp 14221 14223
imp 14224 89
imp 906 14225
imp 1031 14226
all 14227
all 14228
imp 14229 4999
imp 14230 89
imp 14231 89
imp 5101 14232
imp 14233 89
spec 14217 5 2509
imp 2081 5176
imp 2083 5189
imp 14237 89
imp 14236 14238
imp 14239 89
imp 5161 14240
imp 5148 14241
imp 1931 5210
imp 1933 5223
imp 14244 89
imp 14243 14245
imp 14246 89
imp 687 14247
imp 4094 14248
all 14249
spec 14250 5 2509
spec 14242 1 14251
mp 1761 14252 5261
mp 906 14253 2509
intro 14254
intro 14255
gen 14256
gen 14257
mp 14229 2509 14258
mp 4998 14259 2509
intro 14260
mp 14231 5144 14261
intro 14262
mp 14234 14235 14263
intro 14264
mp 14219 14220 14265
intro 14266
mp 13394 2509 14267
imp 13613 5292
imp 13615 5417
imp 14270 89
imp 14269 14271
imp 13767 5455
imp 13769 5331
imp 14274 89
imp 14273 14275
imp 14276 89
imp 5443 14277
imp 5428 14278
imp 1761 14226
all 14280
spec 14281 142 2509
spec 14279 1 14282
mp 5424 14283 5467
mp 4998 14284 2509
mp 14269 2509 2509
intro 14286
intro 14287
mp 14272 14285 14288
intro 14289
dne 14290
mp 13613 14291 2509
mp 5292 5404 14292
intro 14293
mp 14180 2509 14294
mp 14270 2509 2509
intro 14296
intro 14297
mp 14272 14285 14298
intro 14299
dne 14300
mp 13615 14301 2509
mp 5417 5481 14302
intro 14303
mp 14181 14295 14304
intro 14305
mp 14184 14268 14306
intro 14307
mp 14187 14202 14308
intro 14309
mp 14201 2509 14310
intro 14311
gen 14312
mp 5000 5014 14313
intro 14314
dne 14315
intro 14316
mp 2010 2509 5506
intro 14318
dne 14319
mp 1015 14317 14320
intro 14321
mp 2009 2509 2509
intro 14323
intro 14324
mp 2010 2509 14325
intro 14326
dne 14327
mp 2009 14322 14328
intro 14329
mp 2011 2509 2509
intro 14331
intro 14332
mp 2013 2509 14333
intro 14334
dne 14335
mp 2011 14330 14336
intro 14337
mp 2013 2509 5530
intro 14339
dne 14340
mp 246 14338 14341
intro 14342
mp 2014 14343 2509
mp 14190 2509 14344
intro 14345
gen 14346
mp 2016 2509 14347
intro 14348
dne 14349
mp 14179 2509 14350
intro 14351
gen 14352
mp 2019 2509 14353
intro 14354
dne 14355
intro 14356
gen 14357
gen 14358
mp 2096 14178 14359
intro 14360
mp 2044 2509 5640
intro 14362
dne 14363
mp 989 5637 14364
intro 14365
mp 1941 2509 2509
intro 14367
intro 14368
mp 2044 2509 14369
intro 14370
dne 14371
mp 1941 14366 14372
intro 14373
mp 2045 2509 2509
intro 14375
intro 14376
mp 2047 2509 14377
intro 14378
dne 14379
mp 2045 14374 14380
intro 14381
mp 2047 2509 5530
intro 14383
dne 14384
mp 246 14382 14385
intro 14386
mp 2048 14387 2509
mp 5554 2509 14388
intro 14389
gen 14390
mp 2050 2509 14391
intro 14392
dne 14393
mp 1111 2509 14394
intro 14395
gen 14396
mp 2053 2509 14397
intro 14398
dne 14399
intro 14400
gen 14401
mp 2056 14361 14402
intro 14403
imp 2020 89
all 14405
imp 14406 89
imp 2042 14407
all 14408
all 13699
imp 14410 89
ind 2042
spec 13699 0 2509
mp 1952 14413 2509
intro 14414
mp 14411 14412 14415
imp 2126 89
all 14417
imp 14418 89
spec 14417 1 2509
imp 2083 2126
imp 2070 14421
spec 2023 5 2509
spec 14422 1 14423
mp 2006 14424 2509
mp 1933 14425 2509
mp 2020 14420 14426
intro 14427
mp 14419 2509 14428
intro 14429
spec 14417 208 2509
mp 2035 14431 13019
intro 14432
mp 14419 2509 14433
intro 14434
mp 1933 14430 14435
intro 14436
dne 14437
mp 14419 2509 14438
intro 14439
gen 14440
mp 2041 2509 14441
intro 14442
dne 14443
intro 14444
gen 14445
mp 14409 14416 14446
mp 2043 14404 14447
intro 14448
imp 12980 5741
imp 14450 89
imp 14451 89
imp 246 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 13591 5829
imp 14461 89
imp 14462 89
imp 246 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 13745 5853
imp 14472 89
imp 14473 89
imp 246 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 13767 5740
imp 13769 4339
imp 14484 89
imp 14483 14485
imp 14486 89
imp 1931 5883
imp 1933 5891
imp 14489 89
imp 14488 14490
imp 14491 89
imp 5007 14492
imp 4094 14493
all 14494
all 14495
imp 14496 5907
imp 14497 89
imp 14498 89
imp 5876 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
spec 14480 5 2509
spec 14502 1 2509
imp 1931 5977
imp 1933 6045
imp 14508 89
imp 14507 14509
imp 2081 6079
imp 2083 6001
imp 14512 89
imp 14511 14513
imp 14514 89
imp 6067 14515
imp 6052 14516
imp 1931 6101
imp 1933 6114
imp 14519 89
imp 14518 14520
imp 14521 89
imp 858 14522
imp 2929 14523
all 14524
spec 14525 5 2509
spec 14517 1 14526
mp 1558 14527 2509
mp 5765 14528 6295
mp 14507 2509 2509
intro 14530
intro 14531
mp 14510 14529 14532
intro 14533
dne 14534
mp 1931 14535 2509
mp 5977 6032 14536
intro 14537
mp 1932 2509 14538
mp 14508 2509 2509
intro 14540
intro 14541
mp 14510 14529 14542
intro 14543
dne 14544
mp 1933 14545 2509
mp 6045 6308 14546
intro 14547
mp 1934 14539 14548
intro 14549
intro 14550
mp 1558 14551 6339
mp 1937 2509 14552
intro 14553
imp 1985 6357
imp 1986 6370
imp 14556 89
imp 14555 14557
imp 14558 89
+ 2925 1918
= 14560 1921
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 6390 14568
imp 14569 89
imp 14570 6417
imp 14570 89
imp 14572 6431
imp 14573 89
imp 14571 14574
imp 14575 89
subst 14576 671 1 6625 2509
subst 14559 678 5 6375 14577
mp 1937 2509 14578
intro 14579
mp 5962 14554 14580
intro 14581
dne 14582
intro 14583
intro 14584
gen 14585
gen 14586
mp 12980 2509 14587
mp 5740 14588 2509
intro 14589
mp 14451 5960 14590
intro 14591
mp 14454 14506 14592
intro 14593
mp 14504 14505 14594
intro 14595
intro 14596
mp 14483 2509 6647
mp 13767 2509 2509
intro 14599
dne 14600
intro 14601
mp 14484 14598 14602
intro 14603
mp 14487 14597 14604
intro 14605
mp 5769 14606 6662
intro 14607
mp 5740 14608 6670
intro 14609
mp 5772 14610 2509
mp 14482 2509 14611
intro 14612
gen 14613
mp 5774 2509 14614
intro 14615
dne 14616
mp 14471 2509 14617
intro 14618
gen 14619
mp 5777 5816 14620
intro 14621
dne 14622
intro 14623
mp 1996 2509 6689
intro 14625
dne 14626
mp 838 14624 14627
intro 14628
mp 1995 2509 2509
intro 14630
intro 14631
mp 1996 2509 14632
intro 14633
dne 14634
mp 1995 14629 14635
intro 14636
mp 1997 2509 2509
intro 14638
intro 14639
mp 1999 2509 14640
intro 14641
dne 14642
mp 1997 14637 14643
intro 14644
mp 1999 2509 5530
intro 14646
dne 14647
mp 246 14645 14648
intro 14649
mp 2000 14650 2509
mp 14460 2509 14651
intro 14652
gen 14653
mp 2002 2509 14654
intro 14655
dne 14656
mp 12970 2509 14657
intro 14658
gen 14659
mp 2005 2509 14660
intro 14661
dne 14662
intro 14663
intro 14664
gen 14665
gen 14666
mp 2039 14449 14667
intro 14668
imp 13591 6755
imp 14670 89
imp 14671 89
imp 246 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 13745 6779
imp 14681 89
imp 14682 89
imp 246 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14496 6798
imp 14692 89
imp 14693 89
imp 5876 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
spec 14689 5 2509
spec 14697 1 2509
mp 4339 14588 2509
intro 14702
mp 13733 5960 14703
intro 14704
mp 13736 14701 14705
intro 14706
mp 14699 14700 14707
intro 14708
intro 14709
mp 14483 2509 14602
mp 14484 14711 6647
intro 14712
mp 14487 14710 14713
intro 14714
mp 5769 14715 6825
intro 14716
mp 4339 14717 6833
intro 14718
mp 6736 14719 2509
mp 14691 2509 14720
intro 14721
gen 14722
mp 6738 2509 14723
intro 14724
dne 14725
mp 14680 2509 14726
intro 14727
gen 14728
mp 6741 6742 14729
intro 14730
dne 14731
intro 14732
mp 838 14733 14627
intro 14734
mp 1995 14735 14635
intro 14736
mp 1997 14737 14643
intro 14738
mp 246 14739 14648
intro 14740
mp 2000 14741 2509
mp 13742 2509 14742
intro 14743
gen 14744
mp 2002 2509 14745
intro 14746
dne 14747
mp 13671 2509 14748
intro 14749
gen 14750
mp 2005 2509 14751
intro 14752
dne 14753
intro 14754
intro 14755
gen 14756
gen 14757
mp 2024 14669 14758
intro 14759
imp 4185 1986
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 2981 1986
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
+ 10229 285
= 59 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 1973
imp 14776 89
imp 14777 89
imp 1086 14778
imp 14779 89
imp 14780 89
all 14781
+ 14771 1918
= 14783 1921
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
+ 1920 285
spec 1982 14791 2509
* 1917 127
+ 14793 17
+ 14794 1918
+ 17 1920
= 14795 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
all 14803
spec 1353 1917 2509
spec 14804 1 14805
spec 14803 285 14806
mp 14790 14792 14807
imp 6936 1986
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
spec 14811 1 2509
+ 14771 51
= 59 14815
imp 14816 89
all 14817
imp 14818 89
+ 14793 285
= 70 14820
imp 14821 89
all 14822
imp 14823 89
+ 14820 5
= 70 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 1110
imp 14824 14830
+ 1918 285
spec 1198 14832 6966
spec 14831 51 14833
mp 14775 14834 2509
s 14832
+ 14832 51
s 14771
= 14838 1
= 1 14815
= 14815 1
+ 7260 51
+ 7266 51
= 14843 1
+ 7259 51
+ 51 14845
+ 7265 51
+ 51 14847
= 14848 231
= 14847 1
+ 7048 51
+ 51 14851
+ 7264 51
+ 51 14853
= 14854 231
= 14853 1
+ 51 7051
+ 51 7053
= 14858 231
refl 14857
law 14860
subst 14859 7051 7048 7118 14861
+ 7264 1
+ 51 7112
= 14863 14864
spec 7148 6976 7149
spec 14865 51 14866
subst 14856 14857 7259 14862 14867
refl 14852
law 14869
subst 14855 14851 7259 14868 14870
+ 7265 1
+ 51 14863
= 14872 14873
spec 7148 7048 7149
spec 14874 51 14875
subst 14850 14852 7260 14871 14876
refl 14846
law 14878
subst 14849 14845 7260 14877 14879
+ 7266 1
+ 51 14872
= 14881 14882
spec 7148 7259 7149
spec 14883 51 14884
subst 14844 14846 7261 14880 14885
= 14815 7189
= 14771 1
+ 6976 7193
+ 6990 7193
= 14890 1
+ 6975 7193
+ 5 14892
+ 6989 7193
+ 17 14894
= 14895 25
= 14894 1
+ 6974 7193
+ 5 14898
+ 6988 7193
+ 17 14900
= 14901 25
= 14900 1
+ 5 7505
+ 17 7507
= 14905 25
refl 14904
law 14907
subst 14906 7505 7440 7529 14908
spec 7091 7193 7095
subst 14903 14904 7457 14909 14910
subst 14903 7457 7380 7482 14911
refl 14899
law 14913
subst 14902 14898 7380 14912 14914
spec 7104 7193 7105
subst 14897 14899 7397 14915 14916
subst 14897 7397 7320 7422 14917
refl 14893
law 14919
subst 14896 14892 7320 14918 14920
spec 7114 7193 7115
subst 14891 14893 7337 14921 14922
subst 14891 7337 7260 7362 14923
+ 6976 285
+ 6990 285
= 14926 7112
refl 14925
law 14928
subst 14927 285 7193 7680 14929
= 14771 8529
= 10229 1
= 10229 7824
refl 1918
law 14934
subst 14933 1917 7194 7685 14935
subst 14932 7710 6976 7793 14936
refl 14832
law 14938
subst 14931 1918 6976 14937 14939
subst 14888 14925 14889 14930 14940
subst 14888 14889 7260 14924 14941
refl 14837
law 14943
subst 14887 14832 7260 14942 14944
subst 14841 14842 7261 14886 14945
subst 14840 14837 7261 14946 14944
s 7260
= 1 14843
+ 7260 0
s 14950
+ 7266 0
s 14952
= 14953 208
add0 7260
law 14955
refl 14951
law 14957
subst 14954 14950 7260 14956 14958
addS 7260 0
law 14960
subst 14844 14951 14948 14959 14961
refl 14842
law 14963
subst 14949 14842 14948 14962 14964
= 14838 208
refl 14836
law 14967
subst 14966 14832 7260 14942 14968
subst 14839 14948 14842 14965 14969
subst 14839 14842 7261 14886 14970
subst 14839 7261 14837 14947 14971
* 17 1917
* 127 1917
= 14974 1
= 14793 1
* 1917 6
* 1917 183
= 14978 1
= 1 14838
subst 14980 14836 7261 14971 14968
* 7194 6
* 7194 183
= 14983 7788
refl 14982
law 14985
subst 14984 6 7075 8099 14986
= 14978 8103
refl 14977
law 14989
subst 14988 1917 7194 7685 14990
subst 14979 14982 7943 14987 14991
subst 14979 7943 7261 8054 14992
subst 14979 7261 14836 14981 14993
= 14793 1920
refl 10229
law 14996
subst 14995 17 6 2509 14997
subst 14976 14977 14836 14994 14998
= 1 14793
= 14793 8203
subst 15001 1917 7194 7685 14997
subst 14976 7712 6990 8180 15002
subst 15000 10229 6990 15003 14997
= 14974 416
refl 14973
law 15006
subst 15005 1917 7194 7685 15007
subst 14975 8222 6990 8297 15008
subst 14975 6990 10229 15004 15009
subst 14975 10229 14836 14999 15010
spec 8335 1917 8337
mp 275 15012 8391
subst 1110 14973 14836 15011 15013
subst 1110 14836 14837 14972 15014
mp 14819 14835 15015
mp 1470 6947 15016
intro 15017
mp 6943 6945 15018
mp 2981 2509 15019
mp 1985 15020 13137
intro 15021
mp 14767 14814 15022
intro 15023
intro 15024
mp 14776 2509 13142
intro 15026
dne 15027
mp 1968 15025 15028
intro 15029
mp 14775 2509 2509
intro 15031
intro 15032
mp 14776 2509 15033
intro 15034
dne 15035
mp 14775 15030 15036
intro 15037
mp 14777 2509 2509
intro 15039
intro 15040
mp 14779 2509 15041
intro 15042
dne 15043
mp 14777 15038 15044
intro 15045
mp 14779 2509 3069
intro 15047
dne 15048
mp 1086 15046 15049
intro 15050
mp 14780 15051 2509
mp 14813 2509 15052
intro 15053
gen 15054
mp 14782 14808 15055
intro 15056
dne 15057
mp 14770 2509 15058
intro 15059
gen 15060
mp 211 6888 15061
intro 15062
dne 15063
mp 14765 2509 15064
intro 15065
gen 15066
mp 975 6877 15067
intro 15068
dne 15069
gen 15070
mp 1992 14760 15071
intro 15072
imp 542 1982
all 15074
all 15075
imp 8463 1982
spec 15075 208 2509
spec 15077 1 15078
mp 8459 15079 8467
gen 15080
intro 15081
all 15077
imp 15075 15083
all 15084
imp 8477 1982
all 15086
ind 15075
mp 15087 15088 8496
= 267 285
imp 15090 89
all 15091
imp 15092 89
imp 9017 1079
imp 15093 15094
spec 8512 285 8513
spec 15095 1 15096
+ 266 51
= 15098 285
spec 15091 51 2509
= 15098 1
= 15098 7189
refl 15098
law 15103
subst 15102 266 7192 7675 15104
subst 15101 7580 7193 7587 15105
subst 15101 7193 285 11690 15106
mp 15099 15100 15107
intro 15108
mp 15093 15097 15109
= 8945 1917
imp 15111 89
all 15112
imp 15113 89
= 7 1917
imp 15115 89
all 15116
imp 15117 89
= 1919 14796
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15125 219
imp 15118 15126
all 15127
spec 1358 1917 2509
spec 15128 1 15129
spec 15127 285 15130
+ 1917 0
= 15132 1917
spec 15112 0 2509
= 15132 1
= 15132 8571
refl 15132
law 15137
subst 15136 1917 7194 7685 15138
subst 15135 7608 7194 7612 15139
subst 15135 7194 1917 11003 15140
mp 15133 15134 15141
intro 15142
mp 15114 15131 15143
mp 1968 15144 2509
mp 9017 15110 15145
mp 1079 8498 15146
mp 1164 15147 8586
intro 15148
dne 15149
mp 1087 15150 2509
imp 275 1973
imp 15152 89
imp 15153 89
imp 1086 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 656 1973
imp 15160 89
imp 15161 89
imp 1086 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 8610 1982
spec 15168 1 2509
mp 582 15169 2509
+ 161 1918
= 15171 1921
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 2079 1968
imp 15178 15179
spec 1971 5 2509
spec 15180 1 15181
subst 1968 17 59 8629 2509
mp 1960 15182 15183
mp 1929 15184 2509
mp 1968 15170 15185
imp 531 1973
imp 15187 89
imp 15188 89
imp 1086 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
spec 15192 1 2509
mp 1968 8669 2509
intro 15196
mp 15161 3055 15197
intro 15198
mp 15164 15195 15199
intro 15200
intro 15201
mp 1974 2509 13142
intro 15203
dne 15204
mp 1968 15202 15205
intro 15206
mp 1974 2509 8684
intro 15208
dne 15209
mp 446 15207 15210
intro 15211
mp 1975 2509 2509
intro 15213
intro 15214
mp 1977 2509 15215
intro 15216
dne 15217
mp 1975 15212 15218
intro 15219
mp 1977 2509 3069
intro 15221
dne 15222
mp 1086 15220 15223
intro 15224
mp 1978 15225 2509
mp 15194 2509 15226
intro 15227
gen 15228
mp 1980 15186 15229
intro 15230
dne 15231
mp 15167 2509 15232
intro 15233
spec 15168 5 2509
mp 899 15235 2509
mp 1928 15236 2509
mp 1968 8736 2509
intro 15238
mp 15161 3055 15239
intro 15240
mp 15164 15195 15241
intro 15242
intro 15243
mp 15152 2509 13142
intro 15245
dne 15246
mp 1968 15244 15247
intro 15248
mp 15152 2509 8751
intro 15250
dne 15251
mp 275 15249 15252
intro 15253
mp 15153 2509 2509
intro 15255
intro 15256
mp 15155 2509 15257
intro 15258
dne 15259
mp 15153 15254 15260
intro 15261
mp 15155 2509 3069
intro 15263
dne 15264
mp 1086 15262 15265
intro 15266
mp 15156 15267 2509
mp 15194 2509 15268
intro 15269
gen 15270
mp 15158 15237 15271
intro 15272
dne 15273
mp 15167 2509 15274
intro 15275
mp 1929 15234 15276
intro 15277
dne 15278
intro 15279
mp 443 15280 8788
intro 15281
mp 582 15282 8796
intro 15283
mp 1151 15284 8804
intro 15285
mp 899 15286 8812
intro 15287
mp 1154 15288 2509
mp 15167 2509 15289
intro 15290
gen 15291
mp 1156 2509 15292
intro 15293
dne 15294
mp 15159 2509 15295
intro 15296
gen 15297
mp 1159 15151 15298
intro 15299
dne 15300
mp 1981 2509 15301
intro 15302
imp 92 1973
imp 15304 89
imp 15305 89
imp 1086 15306
imp 15307 89
spec 1979 1 2509
mp 1968 8837 2509
intro 15310
mp 15305 3055 15311
intro 15312
mp 15308 15309 15313
intro 15314
mp 1981 2509 15315
intro 15316
mp 1087 15303 15317
intro 15318
dne 15319
intro 15320
intro 15321
mp 582 15169 8858
intro 15323
gen 15324
mp 15075 15322 15325
intro 15326
gen 15327
intro 15328
gen 15329
mp 15085 15089 15330
mp 15076 15082 15331
mp 1983 15073 15332
intro 15333
+ 1918 1
= 15335 127
imp 15336 89
imp 15118 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
all 15343
= 231 1917
imp 15345 89
all 15346
imp 15347 89
spec 8895 1917 8896
+ 51 285
= 15350 1917
spec 15346 285 2509
= 15350 1
= 15350 231
refl 15350
law 15355
subst 15354 285 7193 7680 15356
subst 15353 7194 1917 11003 15357
mp 15351 15352 15358
intro 15359
mp 15348 15349 15360
= 15335 142
imp 15362 89
imp 15118 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
spec 8929 1917 8930
mp 15348 15371 15360
= 824 1917
imp 15373 89
all 15374
imp 15375 89
= 721 1917
imp 15377 89
all 15378
imp 15379 89
imp 9023 2981
imp 15380 15381
spec 8987 1917 8988
spec 15382 17 15383
mp 15376 15384 2509
mp 8949 15385 2509
mp 8965 8966 15386
intro 15387
dne 15388
intro 15389
mp 8949 15390 11212
mp 13610 2509 15391
intro 15392
= 184 1917
imp 15394 89
all 15395
imp 15396 89
imp 9023 201
imp 15397 15398
spec 8486 1917 8487
spec 15399 1 15400
mp 15118 15401 2509
mp 9023 15402 2509
mp 195 8481 15403
intro 15404
dne 15405
intro 15406
mp 9023 15407 9115
mp 13610 2509 15408
intro 15409
+ 849 1918
= 15411 14796
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
+ 527 1920
= 1961 15419
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
* 1917 671
+ 15427 17
+ 15428 1918
= 15429 14796
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
spec 14804 127 14805
spec 15436 17 15437
subst 15426 14794 527 2509 15438
subst 15418 17 285 2509 15439
mp 13764 2509 15440
intro 15441
dne 15442
mp 13610 2509 15443
intro 15444
mp 9019 15410 15445
intro 15446
dne 15447
intro 15448
mp 9017 15449 9135
mp 13610 2509 15450
intro 15451
mp 9013 15452 15445
intro 15453
dne 15454
intro 15455
mp 1079 15456 9155
mp 13610 2509 15457
intro 15458
mp 277 15459 15445
intro 15460
dne 15461
intro 15462
mp 407 15463 9175
mp 13610 2509 15464
intro 15465
mp 207 15466 15445
intro 15467
dne 15468
mp 13610 2509 15469
intro 15470
mp 8944 15393 15471
intro 15472
dne 15473
intro 15474
mp 8942 15475 11808
mp 13610 2509 15476
intro 15477
= 13757 14796
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
+ 127 1920
= 1961 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
* 1917 142
+ 15494 17
+ 15495 1918
= 15496 14796
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
spec 14804 5 14805
spec 15503 1 15504
subst 15493 15335 142 2509 15505
subst 15485 1 285 2509 15506
mp 13610 2509 15507
intro 15508
mp 9019 15410 15509
intro 15510
dne 15511
intro 15512
mp 9017 15513 9135
mp 13610 2509 15514
intro 15515
= 0 285
= 231 285
imp 15518 89
all 15519
imp 15520 89
spec 10348 285 10349
+ 51 266
= 15523 285
spec 15519 266 2509
= 15523 1
= 15523 231
refl 15523
law 15528
subst 15527 266 7192 7675 15529
subst 15526 7193 285 11690 15530
mp 15524 15525 15531
intro 15532
mp 15521 15522 15533
+ 0 1918
= 15535 1921
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
= 15535 14796
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15118 9163
imp 15348 15550
imp 15549 15551
imp 15118 119
imp 15397 15553
imp 15125 15554
all 15555
spec 1318 1917 2509
spec 15556 0 15557
spec 15552 285 15558
+ 1917 1918
= 15560 1921
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
+ 1917 1920
= 15535 15568
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
= 15560 14796
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 15549
imp 15575 15583
= 15535 15486
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15125 15549
imp 15591 15592
all 15593
= 2071 15486
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
= 2071 14796
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15125 15608
imp 15601 15609
all 15610
all 15611
spec 1340 1917 2509
spec 15612 0 15613
spec 15594 1917 15614
spec 15584 285 15615
+ 0 1920
= 15560 15617
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
= 1961 15568
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15582 15631
imp 15125 15493
all 15633
spec 1267 1917 2509
spec 15634 1917 15635
spec 15632 0 15636
= 1961 15617
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
+ 11068 0
= 15645 1
= 15645 8571
refl 15645
law 15648
subst 15647 11068 7194 11074 15649
subst 15646 7608 7194 7612 15650
subst 15646 7194 1917 11003 15651
+ 11068 17
+ 15653 1918
= 15654 14796
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
spec 14804 51 14805
spec 15661 0 15662
subst 15644 15645 1917 15652 15663
mp 15624 15637 15664
mp 15575 15616 15665
+ 10001 1918
= 15667 1921
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
+ 10001 1920
= 15560 15675
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
+ 10018 1920
= 15560 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
+ 10018 1918
= 15691 14796
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15698 15582
imp 15690 15699
= 15560 15486
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15125 15582
imp 15707 15708
all 15709
spec 15612 1917 15613
spec 15710 10047 15711
spec 15700 285 15712
= 15667 15568
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
= 1961 15683
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15698 15727
spec 15634 10047 15635
spec 15728 1917 15729
+ 266 1920
= 13603 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
= 13757 15731
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
= 15411 15731
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
+ 11840 1920
= 15691 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15485 15760
imp 15752 15761
+ 882 1918
= 15763 15731
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
+ 10248 1918
= 15771 15753
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15125 15778
imp 15770 15779
all 15780
+ 142 1920
= 14560 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
+ 10268 1918
+ 161 1920
= 15790 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15125 15798
imp 15789 15799
all 15800
all 15801
= 13570 15782
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
+ 1410 1918
= 15810 15791
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15125 15817
imp 15809 15818
all 15819
all 15820
all 15821
spec 1425 1917 2509
spec 15822 527 15823
spec 15802 266 15824
spec 15781 142 15825
spec 15762 266 15826
subst 15418 17 266 2509 15439
mp 15745 15827 15828
subst 15485 1 266 2509 15506
mp 15738 15829 15830
subst 15698 11931 1917 11944 15831
mp 15720 15730 15832
mp 15682 15713 15833
mp 15674 15834 2509
mp 15567 15666 15835
mp 15542 15559 15836
mp 15348 15837 15360
mp 15114 15838 15143
mp 15517 15534 15839
intro 15840
dne 15841
mp 13610 2509 15842
intro 15843
mp 9013 15516 15844
intro 15845
dne 15846
intro 15847
mp 1079 15848 9155
mp 13610 2509 15849
intro 15850
= 266 285
= 8938 285
imp 15853 89
all 15854
imp 15855 89
spec 10631 285 10632
+ 285 0
= 15858 285
spec 15854 0 2509
= 15858 1
= 15858 8571
refl 15858
law 15863
subst 15862 285 7193 7680 15864
subst 15861 7626 7193 7630 15865
subst 15861 7193 285 11690 15866
mp 15859 15860 15867
intro 15868
mp 15856 15857 15869
= 8938 1917
imp 15871 89
all 15872
imp 15873 89
+ 266 1918
= 15875 1921
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
= 15875 14796
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 15118 9123
imp 15874 15890
imp 15889 15891
spec 15556 266 15557
spec 15892 285 15893
= 15875 15731
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15889 15889
imp 15901 15902
= 15875 15486
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15125 15889
imp 15910 15911
all 15912
spec 15612 266 15613
spec 15913 266 15914
spec 15903 285 15915
= 1961 15731
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15889 15923
spec 15634 266 15635
spec 15924 266 15925
+ 11162 266
= 15927 1
= 15927 10652
refl 15927
law 15930
subst 15929 11162 0 11171 15931
subst 15928 11987 11985 11991 15932
subst 15928 11985 7192 11986 15933
subst 15928 7192 266 11984 15934
+ 11162 17
+ 15936 1918
= 15937 14796
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
spec 14804 0 14805
spec 15944 266 15945
subst 15923 15927 266 15935 15946
mp 15901 15926 15947
mp 15901 15916 15948
= 15875 15675
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
= 15875 15683
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15698 15889
imp 15963 15964
spec 15913 10047 15914
spec 15965 285 15966
= 15667 15731
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
spec 15728 266 15729
+ 51 1920
= 13603 15976
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
spec 15762 51 15826
mp 15745 15984 15828
subst 15485 1 51 2509 15506
mp 15983 15985 15986
subst 15698 12029 266 12036 15987
mp 15974 15975 15988
mp 15956 15967 15989
mp 15674 15990 2509
mp 15882 15949 15991
mp 15882 15894 15992
+ 285 51
= 15994 1917
spec 15872 51 2509
= 15994 1
= 15994 7189
refl 15994
law 15999
subst 15998 285 7193 7680 16000
subst 15997 7576 7194 7596 16001
subst 15997 7194 1917 11003 16002
mp 15995 15996 16003
intro 16004
mp 15874 15993 16005
mp 15114 16006 15143
mp 15852 15870 16007
intro 16008
dne 16009
mp 13610 2509 16010
intro 16011
mp 277 15851 16012
intro 16013
dne 16014
intro 16015
mp 407 16016 9175
mp 13610 2509 16017
intro 16018
= 15535 15617
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 15549 15549
imp 16026 16027
spec 15594 0 15614
spec 16028 285 16029
imp 15549 15644
spec 15634 0 15635
spec 16031 0 16032
+ 11162 0
= 16034 1
= 16034 8571
refl 16034
law 16037
subst 16036 11162 0 11171 16038
subst 16035 11124 0 11126 16039
spec 15944 0 15945
subst 15644 16034 0 16040 16041
mp 16026 16033 16042
mp 16026 16030 16043
= 15535 15675
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
= 15535 15683
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 15698 15549
imp 16058 16059
spec 15594 10047 15614
spec 16060 285 16061
= 15667 15617
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
spec 15728 0 15729
= 13603 15617
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
spec 15762 0 15826
mp 15745 16078 15828
subst 15485 1 0 2509 15506
mp 16077 16079 16080
subst 15698 12060 0 12069 16081
mp 16069 16070 16082
mp 16051 16062 16083
mp 15674 16084 2509
mp 15542 16044 16085
mp 15542 15559 16086
mp 15348 16087 15360
mp 15114 16088 15143
mp 15517 15534 16089
intro 16090
dne 16091
mp 13610 2509 16092
intro 16093
mp 207 16019 16094
intro 16095
dne 16096
mp 13610 2509 16097
intro 16098
mp 8937 15478 16099
intro 16100
dne 16101
intro 16102
mp 1707 16103 12102
mp 13610 2509 16104
intro 16105
= 13757 15976
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
= 15411 15976
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
+ 5087 1920
= 15691 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 15485 16128
imp 16120 16129
= 15763 15976
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
= 15771 16121
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 15125 16144
imp 16137 16145
all 16146
spec 15802 51 15824
spec 16147 142 16148
spec 16130 266 16149
subst 15418 17 51 2509 15439
mp 16113 16150 16151
mp 15738 16152 15830
subst 15698 12212 266 12219 16153
mp 15974 15975 16154
mp 15956 15967 16155
mp 15674 16156 2509
mp 15882 15949 16157
mp 15882 15894 16158
mp 15874 16159 16005
mp 15114 16160 15143
mp 15852 15870 16161
intro 16162
dne 16163
mp 13610 2509 16164
intro 16165
mp 9013 15516 16166
intro 16167
dne 16168
intro 16169
mp 1079 16170 9155
mp 13610 2509 16171
intro 16172
= 51 285
spec 12244 285 12245
mp 15093 16175 15109
= 267 1917
imp 16177 89
all 16178
imp 16179 89
+ 51 1918
= 16181 1921
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
= 16181 14796
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 15118 9143
imp 16180 16196
imp 16195 16197
spec 15556 51 15557
spec 16198 285 16199
= 16181 15976
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16195 16195
imp 16207 16208
= 16181 15486
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 15125 16195
imp 16216 16217
all 16218
spec 15612 51 15613
spec 16219 51 16220
spec 16209 285 16221
= 1961 15976
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16195 16229
spec 15634 51 15635
spec 16230 51 16231
+ 11162 51
= 16233 1
= 16233 7189
refl 16233
law 16236
subst 16235 11162 0 11171 16237
subst 16234 12306 51 12307 16238
spec 15944 51 15945
subst 16229 16233 51 16239 16240
mp 16207 16232 16241
mp 16207 16222 16242
= 16181 15675
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
= 16181 15683
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 15698 16195
imp 16257 16258
spec 16219 10047 16220
spec 16259 285 16260
= 15667 15976
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
spec 15728 51 15729
spec 16130 51 16149
mp 16113 16270 16151
mp 15983 16271 15986
subst 15698 7992 51 8003 16272
mp 16268 16269 16273
mp 16250 16261 16274
mp 15674 16275 2509
mp 16188 16243 16276
mp 16188 16200 16277
+ 266 266
= 16279 1917
spec 16178 266 2509
= 16279 1
+ 7192 266
= 16283 7583
refl 16283
law 16285
subst 16284 266 7192 7675 16286
= 16279 10652
refl 16279
law 16289
subst 16288 266 7192 7675 16290
subst 16282 16283 9887 16287 16291
subst 16282 9887 7194 9888 16292
subst 16282 7194 1917 11003 16293
mp 16280 16281 16294
intro 16295
mp 16180 16278 16296
mp 15114 16297 15143
mp 16174 16176 16298
intro 16299
dne 16300
mp 13610 2509 16301
intro 16302
mp 277 16173 16303
intro 16304
dne 16305
intro 16306
mp 407 16307 9175
mp 13610 2509 16308
intro 16309
spec 16130 0 16149
mp 16113 16311 16151
mp 16077 16312 16080
subst 15698 12384 0 12386 16313
mp 16069 16070 16314
mp 16051 16062 16315
mp 15674 16316 2509
mp 15542 16044 16317
mp 15542 15559 16318
mp 15348 16319 15360
mp 15114 16320 15143
mp 15517 15534 16321
intro 16322
dne 16323
mp 13610 2509 16324
intro 16325
mp 207 16310 16326
intro 16327
dne 16328
mp 13610 2509 16329
intro 16330
mp 8935 16106 16331
intro 16332
dne 16333
intro 16334
mp 652 16335 12424
mp 13610 2509 16336
intro 16337
= 13757 15617
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
= 15411 15617
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
+ 12451 1920
= 15691 16353
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 15485 16360
imp 16352 16361
= 15763 15617
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
= 15771 16353
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 15125 16376
imp 16369 16377
all 16378
spec 15802 0 15824
spec 16379 142 16380
spec 16362 266 16381
subst 15418 17 0 2509 15439
mp 16345 16382 16383
mp 15738 16384 15830
subst 15698 12537 0 12545 16385
mp 16069 16070 16386
mp 16051 16062 16387
mp 15674 16388 2509
mp 15542 16044 16389
mp 15542 15559 16390
mp 15348 16391 15360
mp 15114 16392 15143
mp 15517 15534 16393
intro 16394
dne 16395
mp 13610 2509 16396
intro 16397
mp 9013 15516 16398
intro 16399
dne 16400
intro 16401
mp 1079 16402 9155
mp 13610 2509 16403
intro 16404
spec 16362 51 16381
mp 16345 16406 16383
mp 15983 16407 15986
subst 15698 12569 0 12570 16408
mp 16069 16070 16409
mp 16051 16062 16410
mp 15674 16411 2509
mp 15542 16044 16412
mp 15542 15559 16413
mp 15348 16414 15360
mp 15114 16415 15143
mp 15517 15534 16416
intro 16417
dne 16418
mp 13610 2509 16419
intro 16420
mp 277 16405 16421
intro 16422
dne 16423
intro 16424
mp 407 16425 9175
mp 13610 2509 16426
intro 16427
spec 16362 0 16381
mp 16345 16429 16383
mp 16077 16430 16080
subst 15698 12594 0 12596 16431
mp 16069 16070 16432
mp 16051 16062 16433
mp 15674 16434 2509
mp 15542 16044 16435
mp 15542 15559 16436
mp 15348 16437 15360
mp 15114 16438 15143
mp 15517 15534 16439
intro 16440
dne 16441
mp 13610 2509 16442
intro 16443
mp 207 16428 16444
intro 16445
dne 16446
mp 13610 2509 16447
intro 16448
mp 8933 16338 16449
intro 16450
dne 16451
intro 16452
mp 15362 2509 2509
intro 16454
intro 16455
mp 15364 2509 16456
intro 16457
dne 16458
mp 15362 16453 16459
intro 16460
mp 15118 2509 2509
intro 16462
intro 16463
mp 15364 2509 16464
intro 16465
dne 16466
mp 15118 16461 16467
intro 16468
mp 15365 16469 2509
mp 13610 2509 16470
intro 16471
gen 16472
mp 15367 2509 16473
intro 16474
dne 16475
mp 13577 2509 16476
intro 16477
gen 16478
mp 15370 15372 16479
intro 16480
dne 16481
intro 16482
mp 15336 2509 2509
intro 16484
intro 16485
mp 15338 2509 16486
intro 16487
dne 16488
mp 15336 16483 16489
intro 16490
mp 15338 2509 16464
intro 16492
dne 16493
mp 15118 16491 16494
intro 16495
mp 15339 16496 2509
mp 2078 2509 16497
intro 16498
gen 16499
mp 15341 2509 16500
intro 16501
dne 16502
mp 1928 2509 16503
intro 16504
gen 16505
mp 15344 15361 16506
intro 16507
dne 16508
intro 16509
intro 16510
gen 16511
gen 16512
mp 1972 15334 16513
intro 16514
imp 1931 12704
imp 1933 12712
imp 16517 89
imp 16516 16518
imp 16519 89
imp 12697 16520
imp 250 16521
all 16522
all 16523
imp 16524 12721
imp 16525 89
imp 16526 89
imp 12690 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
spec 1950 0 2509
imp 1931 12774
imp 1933 12787
imp 16535 89
imp 16534 16536
imp 16537 89
imp 12759 16538
imp 250 16539
all 16540
all 16541
imp 16542 12796
imp 16543 89
imp 16544 89
imp 12744 16545
imp 16546 89
spec 16530 0 2509
mp 16542 2509 12865
mp 12744 16549 12837
intro 16550
mp 16544 12838 16551
intro 16552
mp 16547 16548 16553
intro 16554
mp 16532 16533 16555
intro 16556
mp 1952 16515 16557
intro 16558
imp 1806 2530
imp 16560 89
imp 16561 89
imp 246 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
all 16571
imp 16572 89
imp 1915 16573
all 16574
imp 1806 2559
imp 16576 89
imp 16577 89
imp 246 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
ind 1915
spec 16587 0 2509
mp 351 16591 2509
intro 16592
mp 16589 16590 16593
imp 1806 2592
imp 16595 89
imp 16596 89
imp 246 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
spec 1609 1 2509
imp 1806 2622
imp 16610 89
imp 16611 89
imp 246 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
all 16621
imp 16622 89
spec 1675 1 2509
imp 1806 2652
imp 16625 89
imp 16626 89
imp 246 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 2670 16636
imp 16639 89
imp 16640 89
all 16641
imp 1764 2691
imp 16643 89
imp 16644 89
imp 246 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 2710 1834
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 2706 16658
imp 16653 16659
imp 2722 336
all 16661
all 16662
imp 16663 2741
imp 16664 89
imp 16665 89
imp 246 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 2756 1834
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 219 16679
imp 16674 16680
all 16681
spec 1843 6 2509
spec 16682 208 16683
spec 16660 461 16684
imp 1764 2780
imp 16686 89
imp 16687 89
imp 246 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 1725 16696
imp 1703 16697
spec 1671 5 2509
spec 16698 1 16699
mp 1624 16700 2509
mp 299 16701 2509
mp 1668 16685 16702
imp 1692 2825
imp 16704 89
imp 16705 89
imp 246 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 1852 2850
imp 16715 89
imp 16716 89
imp 246 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 1703 2803
imp 16725 16726
imp 2867 336
all 16728
all 16729
imp 16730 2886
imp 16731 89
imp 16732 89
imp 246 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 1852 2910
imp 16742 89
imp 16743 89
imp 246 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 123
imp 16741 16753
all 16754
imp 2929 336
all 16756
all 16757
imp 16758 2948
imp 16759 89
imp 16760 89
imp 246 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 1907
all 16770
all 16771
imp 794 16772
spec 1912 17 2509
spec 16773 5 16774
mp 132 16775 2996
spec 16755 127 16776
spec 16727 1 16777
mp 16714 16778 2509
mp 1624 16779 2509
mp 794 2811 16780
mp 2678 16703 16781
imp 1806 3018
imp 16783 89
imp 16784 89
imp 246 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
spec 16794 1 2509
mp 16635 2509 2509
intro 16798
intro 16799
mp 16639 2509 16800
intro 16801
dne 16802
mp 16635 16797 16803
intro 16804
mp 16796 2509 16805
intro 16806
gen 16807
mp 16642 16782 16808
intro 16809
dne 16810
mp 16638 2509 16811
intro 16812
gen 16813
mp 1674 16624 16814
intro 16815
dne 16816
intro 16817
mp 1442 3055 2509
intro 16819
mp 1603 16818 16820
intro 16821
mp 1442 2509 2509
intro 16823
intro 16824
mp 1602 2509 16825
intro 16826
dne 16827
mp 1442 16822 16828
intro 16829
mp 1602 2509 3069
intro 16831
dne 16832
mp 1086 16830 16833
intro 16834
mp 1603 2509 2509
intro 16836
intro 16837
mp 1605 2509 16838
intro 16839
dne 16840
mp 1603 16835 16841
intro 16842
mp 1605 2509 3085
intro 16844
dne 16845
mp 201 16843 16846
intro 16847
mp 1606 16848 2509
mp 16623 2509 16849
intro 16850
gen 16851
mp 1608 16609 16852
intro 16853
dne 16854
mp 16608 2509 16855
intro 16856
gen 16857
mp 1914 2509 16858
intro 16859
dne 16860
intro 16861
gen 16862
mp 16575 16594 16863
mp 1916 16559 16864
intro 16865
imp 3113 336
all 16867
all 16868
imp 16869 3134
imp 16870 89
imp 16871 89
imp 246 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16730 3158
imp 16881 89
imp 16882 89
imp 246 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 16758 3182
imp 16892 89
imp 16893 89
imp 246 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 3198 336
all 16903
all 16904
imp 16905 3219
imp 16906 89
imp 16907 89
imp 246 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 794
imp 16902 16917
imp 3237 336
all 16919
all 16920
imp 16921 3257
imp 16922 89
imp 16923 89
imp 246 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 3273 336
all 16933
all 16934
imp 16935 3293
imp 16936 89
imp 16937 89
imp 246 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16946 123
imp 16932 16947
all 16948
imp 3312 336
all 16950
all 16951
imp 16952 3332
imp 16953 89
imp 16954 89
imp 246 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 3348 336
all 16964
all 16965
imp 16966 3369
imp 16967 89
imp 16968 89
imp 246 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
imp 16977 123
imp 16963 16978
all 16979
all 16980
spec 1905 142 2509
spec 16981 1 16982
spec 16949 17 16983
spec 16918 5 16984
mp 16891 16985 2509
imp 1806 3402
imp 16987 89
imp 16988 89
imp 246 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
subst 16997 127 143 3417 2509
mp 16880 16986 16998
mp 132 2509 16999
intro 17000
gen 17001
mp 146 2509 17002
intro 17003
dne 17004
intro 17005
intro 17006
gen 17007
gen 17008
intro 17009
gen 17010
gen 17011
mp 1913 16866 17012
intro 17013
imp 3439 336
all 17015
all 17016
imp 17017 3460
imp 17018 89
imp 17019 89
imp 246 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 123
imp 1863 17029
all 17030
all 17031
imp 1904 17032
all 17033
imp 3482 336
all 17035
all 17036
imp 17037 3503
imp 17038 89
imp 17039 89
imp 246 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 123
imp 1751 17049
all 17050
all 17051
ind 1904
imp 1852 3536
imp 17054 89
imp 17055 89
imp 246 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 16752 3520
imp 17064 17065
imp 16730 3562
imp 17067 89
imp 17068 89
imp 246 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 119
imp 16741 17078
all 17079
spec 1755 17 2509
spec 17080 5 17081
spec 17066 1 17082
mp 1751 17083 2509
mp 1703 17084 2509
intro 17085
subst 1833 3583 17 3585 2509
mp 1703 17086 17087
mp 119 3523 17088
intro 17089
intro 17090
gen 17091
gen 17092
mp 17052 17053 17093
imp 3598 336
all 17095
all 17096
imp 17097 3619
imp 17098 89
imp 17099 89
imp 246 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
spec 1675 1277 2509
imp 3646 336
all 17112
all 17113
imp 17114 3666
imp 17115 89
imp 17116 89
imp 246 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17125 794
imp 16902 17126
imp 3684 336
all 17128
all 17129
imp 17130 3704
imp 17131 89
imp 17132 89
imp 246 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 123
imp 16932 17142
all 17143
spec 17144 17 2509
spec 17127 1 17145
mp 16891 17146 2509
mp 17108 17147 2509
mp 136 3641 17148
imp 3727 336
all 17150
all 17151
imp 17152 3747
imp 17153 89
imp 17154 89
imp 246 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17114 3771
imp 17164 89
imp 17165 89
imp 246 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 3787 336
all 17175
all 17176
imp 17177 3807
imp 17178 89
imp 17179 89
imp 246 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 123
imp 17174 17189
imp 17130 3833
imp 17191 89
imp 17192 89
imp 246 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 3849 336
all 17202
all 17203
imp 17204 3869
imp 17205 89
imp 17206 89
imp 246 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 123
imp 17201 17216
all 17217
spec 1848 3884 2509
spec 17218 1 17219
spec 17190 5 17220
mp 17108 17221 2509
subst 16997 3889 3890 4016 2509
mp 17163 17222 17223
mp 219 17149 17224
mp 132 2509 17225
intro 17226
gen 17227
mp 17110 17111 17228
intro 17229
dne 17230
intro 17231
intro 17232
gen 17233
gen 17234
intro 17235
gen 17236
mp 17034 17094 17237
gen 17238
mp 1906 17014 17239
intro 17240
imp 16663 4048
imp 17242 89
imp 17243 89
imp 246 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
+ 527 286
= 17253 289
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 4070 17261
imp 17262 89
imp 17263 4082
imp 17263 89
imp 17265 278
imp 17266 89
imp 17264 17267
imp 17268 89
imp 17252 17269
imp 17064 17270
imp 4094 336
all 17272
all 17273
imp 17274 4113
imp 17275 89
imp 17276 89
imp 246 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
+ 671 286
= 17286 289
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 4139 17294
imp 17295 89
imp 17296 1793
imp 17296 89
imp 17298 1080
imp 17299 89
imp 17297 17300
imp 17301 89
imp 17285 17302
imp 16741 17303
all 17304
spec 1802 17 2509
spec 17305 5 17306
spec 17271 1 17307
mp 1751 17308 2509
mp 1792 17309 2509
mp 1795 2509 2509
intro 17311
intro 17312
mp 1797 17310 17313
intro 17314
dne 17315
mp 1727 17316 2509
subst 1080 1 5 17317 4173
mp 119 3523 17318
mp 123 2509 17319
intro 17320
mp 1794 2509 2509
intro 17322
intro 17323
mp 1797 17310 17324
intro 17325
dne 17326
mp 1725 17327 2509
subst 1080 1 6 17328 4173
mp 4194 4198 17329
mp 201 4193 17330
mp 123 2509 17331
intro 17332
mp 1727 17321 17333
intro 17334
dne 17335
intro 17336
intro 17337
gen 17338
gen 17339
gen 17340
mp 1849 17241 17341
intro 17342
imp 1764 4233
imp 17344 89
imp 17345 89
imp 246 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 219 16658
imp 17354 17355
all 17356
all 17357
imp 1843 17358
all 17359
imp 339 4263
imp 17361 89
imp 17362 89
imp 246 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 1185 1834
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 219 17376
imp 17371 17377
all 17378
all 17379
ind 1843
imp 1687 89
imp 4288 17382
imp 17383 89
spec 17374 0 2509
spec 1688 5 2509
mp 17371 17386 2509
subst 123 5 0 17387 2509
mp 1185 4296 17388
mp 112 17389 4301
subst 1080 1 0 17390 4173
subst 1687 0 1 17391 2509
mp 1687 4294 17392
intro 17393
mp 17384 17385 17394
intro 17395
intro 17396
intro 17397
gen 17398
gen 17399
mp 17380 17381 17400
imp 16752 89
all 17402
spec 1675 17 2509
imp 16997 89
imp 2756 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17263 4323
imp 17265 3520
imp 17412 89
imp 17411 17413
imp 16663 4340
imp 17415 89
imp 17416 89
imp 246 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 4355 336
all 17426
all 17427
imp 17428 4374
imp 17429 89
imp 17430 89
imp 246 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
+ 678 286
= 17440 289
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 4400 17448
imp 17449 89
imp 17450 1793
imp 17450 89
imp 17452 1080
imp 17453 89
imp 17451 17454
imp 17455 89
imp 17439 17456
imp 16769 17457
all 17458
spec 1802 127 2509
spec 17459 1 17460
spec 17304 17 17461
mp 16752 17462 2509
mp 17425 17463 2509
mp 17412 2509 2509
intro 17465
intro 17466
mp 17414 17464 17467
intro 17468
dne 17469
mp 17265 17470 2509
subst 136 17 1 17471 2509
mp 123 2509 17472
intro 17473
dne 17474
mp 17410 2509 17475
intro 17476
imp 16674 89
imp 4442 17478
imp 17479 89
spec 17408 461 2509
mp 17411 2509 2509
intro 17482
intro 17483
mp 17414 17464 17484
intro 17485
dne 17486
mp 17263 17487 2509
subst 136 17 208 17488 2509
mp 4453 4457 17489
mp 542 17490 4470
subst 278 5 208 17491 4473
subst 4449 208 5 17492 17488
subst 17285 17 5 17493 2509
mp 16674 4448 17494
intro 17495
mp 17480 17481 17496
intro 17497
mp 17410 2509 17498
intro 17499
mp 17265 17477 17500
intro 17501
dne 17502
mp 17410 2509 17503
intro 17504
imp 4491 17405
imp 17506 89
imp 17507 89
all 17508
imp 4499 1834
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 219 17514
imp 16741 17515
imp 4510 1834
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 219 17521
imp 16769 17522
all 17523
spec 17524 1 2509
spec 17516 5 17525
mp 16752 17526 2509
mp 123 17527 2509
imp 1806 4539
imp 17529 89
imp 17530 89
imp 246 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 4526 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
spec 17543 1 2509
mp 16997 4578 2509
intro 17547
mp 17407 17546 17548
intro 17549
intro 17550
mp 16997 2509 2509
intro 17552
intro 17553
mp 17506 2509 17554
intro 17555
dne 17556
mp 16997 17551 17557
intro 17558
mp 17506 2509 4594
intro 17560
dne 17561
mp 4491 17559 17562
intro 17563
mp 17507 17564 2509
mp 17545 2509 17565
intro 17566
gen 17567
mp 17509 17528 17568
intro 17569
dne 17570
mp 17410 2509 17571
intro 17572
mp 215 17505 17573
intro 17574
dne 17575
mp 17410 2509 17576
intro 17577
gen 17578
mp 17403 17404 17579
intro 17580
dne 17581
intro 17582
intro 17583
gen 17584
gen 17585
intro 17586
gen 17587
mp 17360 17401 17588
mp 1844 17343 17589
intro 17590
imp 17252 119
imp 16674 17592
imp 17274 4641
imp 17594 89
imp 17595 89
imp 246 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17285 119
imp 17604 17605
all 17606
spec 1755 183 2509
spec 17607 1 17608
spec 17593 6 17609
mp 1792 17610 2509
imp 16663 4672
imp 17612 89
imp 17613 89
imp 246 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17263 17622
imp 16752 17623
spec 1671 17 2509
spec 17624 5 17625
mp 1751 17626 2509
mp 1725 17627 2509
mp 16653 17611 17628
intro 17629
mp 1794 2509 17630
spec 17593 5 17609
mp 1792 17632 2509
imp 17265 17252
imp 16752 17634
spec 1641 17 2509
spec 17635 5 17636
mp 1751 17637 2509
mp 1727 17638 2509
mp 17354 17633 17639
intro 17640
mp 1795 17631 17641
intro 17642
intro 17643
intro 17644
gen 17645
gen 17646
gen 17647
mp 1803 17591 17648
intro 17649
imp 1792 119
imp 17354 17651
all 17652
all 17653
imp 1755 17654
all 17655
imp 1687 119
imp 17371 17657
all 17658
all 17659
ind 1755
spec 1688 1 2509
mp 1687 17662 2509
subst 1080 1 0 17663 4173
subst 3520 0 1 17664 17387
intro 17665
intro 17666
gen 17667
gen 17668
mp 17660 17661 17669
imp 17414 89
imp 17671 89
imp 16752 17672
imp 17673 89
imp 17674 89
all 17675
imp 17296 209
imp 17298 119
imp 17678 89
imp 17677 17679
imp 17680 89
imp 17681 89
imp 17077 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
imp 17252 17687
spec 1739 17 2509
spec 17688 5 17689
mp 17354 17690 2509
imp 17296 4323
imp 17298 3520
imp 17693 89
imp 17692 17694
imp 17695 89
imp 17696 89
imp 17077 17697
imp 17698 89
imp 17699 89
all 17700
imp 16758 4775
imp 17702 89
imp 17703 89
imp 246 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17450 209
imp 17452 119
imp 17714 89
imp 17713 17715
imp 17716 89
imp 17717 89
imp 17712 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17285 17723
spec 1739 127 2509
spec 17724 5 17725
mp 16674 17726 2509
mp 17693 2509 2509
intro 17728
intro 17729
mp 17695 2509 17730
intro 17731
dne 17732
mp 17298 17733 2509
subst 1708 17 1 17734 4812
imp 16758 4826
imp 17736 89
imp 17737 89
imp 246 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17712 3520
imp 17746 17747
imp 16921 4852
imp 17749 89
imp 17750 89
imp 246 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17759 119
imp 16932 17760
all 17761
spec 17762 5 2509
spec 17748 1 17763
mp 16741 17764 2509
mp 17077 17765 2509
subst 3520 1 17 17735 17766
imp 17296 4872
imp 17298 4874
imp 17769 89
imp 17768 17770
mp 17769 2509 2509
intro 17772
intro 17773
mp 17771 2509 17774
intro 17775
dne 17776
mp 17298 17777 2509
subst 4803 5 17 17767 17778
mp 4802 2509 17779
intro 17780
mp 17692 2509 2509
intro 17782
intro 17783
mp 17695 2509 17784
intro 17785
dne 17786
mp 17296 17787 2509
subst 1708 17 208 17788 4812
subst 4896 5 1 17766 4898
subst 4195 208 17 17789 17790
mp 17768 2509 2509
intro 17792
intro 17793
mp 17771 2509 17794
intro 17795
dne 17796
mp 17296 17797 2509
subst 4803 6 17 17791 17798
mp 4802 2509 17799
intro 17800
mp 17298 17781 17801
intro 17802
dne 17803
intro 17804
mp 17696 2509 2509
intro 17806
intro 17807
mp 17698 2509 17808
intro 17809
dne 17810
mp 17696 17805 17811
intro 17812
mp 17077 2509 2509
intro 17814
intro 17815
mp 17698 2509 17816
intro 17817
dne 17818
mp 17077 17813 17819
intro 17820
mp 17699 17821 2509
mp 4802 2509 17822
intro 17823
gen 17824
mp 17701 17727 17825
intro 17826
dne 17827
intro 17828
mp 17671 2509 2509
intro 17830
intro 17831
mp 17673 2509 17832
intro 17833
dne 17834
mp 17671 17829 17835
intro 17836
mp 16752 2509 2509
intro 17838
intro 17839
mp 17673 2509 17840
intro 17841
dne 17842
mp 16752 17837 17843
intro 17844
mp 17674 17845 2509
mp 37 2509 17846
intro 17847
gen 17848
mp 17676 17691 17849
intro 17850
dne 17851
intro 17852
intro 17853
gen 17854
gen 17855
intro 17856
gen 17857
mp 17656 17670 17858
mp 1756 17650 17859
intro 17860
imp 17676 89
imp 17296 4972
imp 17298 4449
imp 17864 89
imp 17863 17865
imp 17866 89
imp 17867 89
imp 17077 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17450 5015
imp 17452 4803
imp 17875 89
imp 17874 17876
imp 17877 89
imp 17878 89
imp 17712 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
spec 17882 1 2509
imp 299 5048
imp 319 5056
imp 17887 89
imp 17886 17888
imp 17889 89
imp 5041 17890
imp 1558 17891
all 17892
all 17893
imp 17894 5077
imp 17895 89
imp 17896 89
imp 5034 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
spec 17075 17 2509
imp 299 5116
imp 319 5129
imp 17905 89
imp 17904 17906
imp 17907 89
imp 906 17908
imp 1031 17909
all 17910
all 17911
imp 17912 4999
imp 17913 89
imp 17914 89
imp 5101 17915
imp 17916 89
spec 17900 5 2509
imp 1725 5176
imp 1727 5189
imp 17920 89
imp 17919 17921
imp 17922 89
imp 5161 17923
imp 5148 17924
imp 299 5210
imp 319 5223
imp 17927 89
imp 17926 17928
imp 17929 89
imp 687 17930
imp 4094 17931
all 17932
spec 17933 5 2509
spec 17925 1 17934
mp 1761 17935 5261
mp 906 17936 2509
intro 17937
intro 17938
gen 17939
gen 17940
mp 17912 2509 17941
mp 4998 17942 2509
intro 17943
mp 17914 5144 17944
intro 17945
mp 17917 17918 17946
intro 17947
mp 17902 17903 17948
intro 17949
mp 17077 2509 17950
imp 17296 5292
imp 17298 5417
imp 17953 89
imp 17952 17954
imp 17450 5455
imp 17452 5331
imp 17957 89
imp 17956 17958
imp 17959 89
imp 5443 17960
imp 5428 17961
imp 1761 17909
all 17963
spec 17964 142 2509
spec 17962 1 17965
mp 5424 17966 5467
mp 4998 17967 2509
mp 17952 2509 2509
intro 17969
intro 17970
mp 17955 17968 17971
intro 17972
dne 17973
mp 17296 17974 2509
mp 5292 5404 17975
intro 17976
mp 17863 2509 17977
mp 17953 2509 2509
intro 17979
intro 17980
mp 17955 17968 17981
intro 17982
dne 17983
mp 17298 17984 2509
mp 5417 5481 17985
intro 17986
mp 17864 17978 17987
intro 17988
mp 17867 17951 17989
intro 17990
mp 17870 17885 17991
intro 17992
mp 17884 2509 17993
intro 17994
gen 17995
mp 5000 5014 17996
intro 17997
dne 17998
intro 17999
mp 1628 2509 5506
intro 18001
dne 18002
mp 1015 18000 18003
intro 18004
mp 1627 2509 2509
intro 18006
intro 18007
mp 1628 2509 18008
intro 18009
dne 18010
mp 1627 18005 18011
intro 18012
mp 1629 2509 2509
intro 18014
intro 18015
mp 1631 2509 18016
intro 18017
dne 18018
mp 1629 18013 18019
intro 18020
mp 1631 2509 5530
intro 18022
dne 18023
mp 246 18021 18024
intro 18025
mp 1632 18026 2509
mp 17873 2509 18027
intro 18028
gen 18029
mp 1634 2509 18030
intro 18031
dne 18032
mp 17862 2509 18033
intro 18034
gen 18035
mp 1637 2509 18036
intro 18037
dne 18038
intro 18039
gen 18040
gen 18041
mp 1740 17861 18042
intro 18043
mp 1677 2509 5640
intro 18045
dne 18046
mp 989 5637 18047
intro 18048
mp 339 2509 2509
intro 18050
intro 18051
mp 1677 2509 18052
intro 18053
dne 18054
mp 339 18049 18055
intro 18056
mp 1678 2509 2509
intro 18058
intro 18059
mp 1680 2509 18060
intro 18061
dne 18062
mp 1678 18057 18063
intro 18064
mp 1680 2509 5530
intro 18066
dne 18067
mp 246 18065 18068
intro 18069
mp 1681 18070 2509
mp 5554 2509 18071
intro 18072
gen 18073
mp 1683 2509 18074
intro 18075
dne 18076
mp 1111 2509 18077
intro 18078
gen 18079
mp 1686 2509 18080
intro 18081
dne 18082
intro 18083
gen 18084
mp 1689 18044 18085
intro 18086
imp 1638 89
all 18088
imp 18089 89
imp 1675 18090
all 18091
all 17382
imp 18093 89
ind 1675
spec 17382 0 2509
mp 351 18096 2509
intro 18097
mp 18094 18095 18098
imp 1792 89
all 18100
imp 18101 89
spec 18100 1 2509
imp 1727 1792
imp 1703 18104
spec 1641 5 2509
spec 18105 1 18106
mp 1624 18107 2509
mp 319 18108 2509
mp 1638 18103 18109
intro 18110
mp 18102 2509 18111
intro 18112
spec 18100 208 2509
mp 1668 18114 16702
intro 18115
mp 18102 2509 18116
intro 18117
mp 319 18113 18118
intro 18119
dne 18120
mp 18102 2509 18121
intro 18122
gen 18123
mp 1674 2509 18124
intro 18125
dne 18126
intro 18127
gen 18128
mp 18092 18099 18129
mp 1676 18087 18130
intro 18131
imp 16663 5741
imp 18133 89
imp 18134 89
imp 246 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 17274 5829
imp 18144 89
imp 18145 89
imp 246 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 17428 5853
imp 18155 89
imp 18156 89
imp 246 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
imp 17450 5740
imp 17452 4339
imp 18167 89
imp 18166 18168
imp 18169 89
imp 299 5883
imp 319 5891
imp 18172 89
imp 18171 18173
imp 18174 89
imp 5007 18175
imp 4094 18176
all 18177
all 18178
imp 18179 5907
imp 18180 89
imp 18181 89
imp 5876 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
spec 18163 5 2509
spec 18185 1 2509
imp 299 5977
imp 319 6045
imp 18191 89
imp 18190 18192
imp 1725 6079
imp 1727 6001
imp 18195 89
imp 18194 18196
imp 18197 89
imp 6067 18198
imp 6052 18199
imp 299 6101
imp 319 6114
imp 18202 89
imp 18201 18203
imp 18204 89
imp 858 18205
imp 2929 18206
all 18207
spec 18208 5 2509
spec 18200 1 18209
mp 1558 18210 2509
mp 5765 18211 6295
mp 18190 2509 2509
intro 18213
intro 18214
mp 18193 18212 18215
intro 18216
dne 18217
mp 299 18218 2509
mp 5977 6032 18219
intro 18220
mp 318 2509 18221
mp 18191 2509 2509
intro 18223
intro 18224
mp 18193 18212 18225
intro 18226
dne 18227
mp 319 18228 2509
mp 6045 6308 18229
intro 18230
mp 332 18222 18231
intro 18232
intro 18233
mp 1558 18234 6339
mp 335 2509 18235
intro 18236
imp 1603 6357
imp 1604 6370
imp 18239 89
imp 18238 18240
imp 18241 89
+ 2925 286
= 18243 289
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 6390 18251
imp 18252 89
imp 18253 6417
imp 18253 89
imp 18255 6431
imp 18256 89
imp 18254 18257
imp 18258 89
subst 18259 671 1 6625 2509
subst 18242 678 5 6375 18260
mp 335 2509 18261
intro 18262
mp 5962 18237 18263
intro 18264
dne 18265
intro 18266
intro 18267
gen 18268
gen 18269
mp 16663 2509 18270
mp 5740 18271 2509
intro 18272
mp 18134 5960 18273
intro 18274
mp 18137 18189 18275
intro 18276
mp 18187 18188 18277
intro 18278
intro 18279
mp 18166 2509 6647
mp 17450 2509 2509
intro 18282
dne 18283
intro 18284
mp 18167 18281 18285
intro 18286
mp 18170 18280 18287
intro 18288
mp 5769 18289 6662
intro 18290
mp 5740 18291 6670
intro 18292
mp 5772 18293 2509
mp 18165 2509 18294
intro 18295
gen 18296
mp 5774 2509 18297
intro 18298
dne 18299
mp 18154 2509 18300
intro 18301
gen 18302
mp 5777 5816 18303
intro 18304
dne 18305
intro 18306
mp 1614 2509 6689
intro 18308
dne 18309
mp 838 18307 18310
intro 18311
mp 1613 2509 2509
intro 18313
intro 18314
mp 1614 2509 18315
intro 18316
dne 18317
mp 1613 18312 18318
intro 18319
mp 1615 2509 2509
intro 18321
intro 18322
mp 1617 2509 18323
intro 18324
dne 18325
mp 1615 18320 18326
intro 18327
mp 1617 2509 5530
intro 18329
dne 18330
mp 246 18328 18331
intro 18332
mp 1618 18333 2509
mp 18143 2509 18334
intro 18335
gen 18336
mp 1620 2509 18337
intro 18338
dne 18339
mp 16653 2509 18340
intro 18341
gen 18342
mp 1623 2509 18343
intro 18344
dne 18345
intro 18346
intro 18347
gen 18348
gen 18349
mp 1672 18132 18350
intro 18351
imp 17274 6755
imp 18353 89
imp 18354 89
imp 246 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 17428 6779
imp 18364 89
imp 18365 89
imp 246 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18179 6798
imp 18375 89
imp 18376 89
imp 5876 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
spec 18372 5 2509
spec 18380 1 2509
mp 4339 18271 2509
intro 18385
mp 17416 5960 18386
intro 18387
mp 17419 18384 18388
intro 18389
mp 18382 18383 18390
intro 18391
intro 18392
mp 18166 2509 18285
mp 18167 18394 6647
intro 18395
mp 18170 18393 18396
intro 18397
mp 5769 18398 6825
intro 18399
mp 4339 18400 6833
intro 18401
mp 6736 18402 2509
mp 18374 2509 18403
intro 18404
gen 18405
mp 6738 2509 18406
intro 18407
dne 18408
mp 18363 2509 18409
intro 18410
gen 18411
mp 6741 6742 18412
intro 18413
dne 18414
intro 18415
mp 838 18416 18310
intro 18417
mp 1613 18418 18318
intro 18419
mp 1615 18420 18326
intro 18421
mp 246 18422 18331
intro 18423
mp 1618 18424 2509
mp 17425 2509 18425
intro 18426
gen 18427
mp 1620 2509 18428
intro 18429
dne 18430
mp 17354 2509 18431
intro 18432
gen 18433
mp 1623 2509 18434
intro 18435
dne 18436
intro 18437
intro 18438
gen 18439
gen 18440
mp 1642 18352 18441
intro 18442
imp 4185 1604
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
imp 2981 1604
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
+ 11244 266
= 59 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 1452
imp 18459 89
imp 18460 89
imp 1086 18461
imp 18462 89
imp 18463 89
all 18464
+ 18454 286
= 18466 289
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
+ 288 266
spec 1461 18474 2509
* 285 127
+ 18476 17
+ 18477 286
+ 17 288
= 18478 18479
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
all 18486
spec 1353 285 2509
spec 18487 1 18488
spec 18486 266 18489
mp 18473 18475 18490
imp 6936 1604
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
spec 18494 1 2509
+ 18454 51
= 59 18498
imp 18499 89
all 18500
imp 18501 89
+ 18476 266
= 70 18503
imp 18504 89
all 18505
imp 18506 89
+ 18503 5
= 70 18508
imp 18509 89
all 18510
imp 18511 89
imp 18512 1110
imp 18507 18513
+ 286 266
spec 1198 18515 6966
spec 18514 51 18516
mp 18458 18517 2509
s 18515
+ 18515 51
s 18454
= 18521 1
= 1 18498
= 18498 1
+ 7319 51
+ 7325 51
= 18526 1
+ 7057 51
+ 51 18528
+ 7324 51
+ 51 18530
= 18531 231
= 18530 1
+ 51 7060
+ 51 7062
= 18535 231
refl 18534
law 18537
subst 18536 7060 7057 7108 18538
+ 7324 1
+ 51 7102
= 18540 18541
spec 7148 6975 7149
spec 18542 51 18543
subst 18533 18534 7319 18539 18544
refl 18529
law 18546
subst 18532 18528 7319 18545 18547
+ 7325 1
+ 51 18540
= 18549 18550
spec 7148 7057 7149
spec 18551 51 18552
subst 18527 18529 7320 18548 18553
= 18498 7189
= 18454 1
+ 6975 7192
+ 6989 7192
= 18558 1
+ 6974 7192
+ 5 18560
+ 6988 7192
+ 17 18562
= 18563 25
= 18562 1
+ 5 7511
+ 17 7513
= 18567 25
refl 18566
law 18569
subst 18568 7511 7439 7524 18570
spec 7091 7192 7095
subst 18565 18566 7463 18571 18572
subst 18565 7463 7379 7477 18573
refl 18561
law 18575
subst 18564 18560 7379 18574 18576
spec 7104 7192 7105
subst 18559 18561 7403 18577 18578
subst 18559 7403 7319 7417 18579
+ 6975 266
+ 6989 266
= 18582 7102
refl 18581
law 18584
subst 18583 266 7192 7675 18585
= 18454 10652
= 11244 1
= 11244 7824
refl 286
law 18590
subst 18589 285 7193 7680 18591
subst 18588 7719 6975 7778 18592
refl 18515
law 18594
subst 18587 286 6975 18593 18595
subst 18556 18581 18557 18586 18596
subst 18556 18557 7319 18580 18597
refl 18520
law 18599
subst 18555 18515 7319 18598 18600
subst 18524 18525 7320 18554 18601
subst 18523 18520 7320 18602 18600
s 7319
= 1 18526
+ 7319 0
s 18606
+ 7325 0
s 18608
= 18609 208
add0 7319
law 18611
refl 18607
law 18613
subst 18610 18606 7319 18612 18614
addS 7319 0
law 18616
subst 18527 18607 18604 18615 18617
refl 18525
law 18619
subst 18605 18525 18604 18618 18620
= 18521 208
refl 18519
law 18623
subst 18622 18515 7319 18598 18624
subst 18522 18604 18525 18621 18625
subst 18522 18525 7320 18554 18626
subst 18522 7320 18520 18603 18627
* 17 285
* 127 285
= 18630 1
= 18476 1
* 285 6
* 285 183
= 18634 1
= 1 18521
subst 18636 18519 7320 18627 18624
* 7193 6
* 7193 183
= 18639 7773
refl 18638
law 18641
subst 18640 6 7075 8099 18642
= 18634 8103
refl 18633
law 18645
subst 18644 285 7193 7680 18646
subst 18635 18638 7957 18643 18647
subst 18635 7957 7320 8042 18648
subst 18635 7320 18519 18637 18649
= 18476 288
refl 11244
law 18652
subst 18651 17 6 2509 18653
subst 18632 18633 18519 18650 18654
= 1 18476
= 18476 8203
subst 18657 285 7193 7680 18653
subst 18632 7721 6989 8169 18658
subst 18656 11244 6989 18659 18653
= 18630 416
refl 18629
law 18662
subst 18661 285 7193 7680 18663
subst 18631 8231 6989 8286 18664
subst 18631 6989 11244 18660 18665
subst 18631 11244 18519 18655 18666
spec 8335 285 8337
mp 275 18668 8391
subst 1110 18629 18519 18667 18669
subst 1110 18519 18520 18628 18670
mp 18502 18518 18671
mp 1470 6947 18672
intro 18673
mp 6943 6945 18674
mp 2981 2509 18675
mp 1603 18676 16820
intro 18677
mp 18450 18497 18678
intro 18679
intro 18680
mp 18459 2509 16825
intro 18682
dne 18683
mp 1442 18681 18684
intro 18685
mp 18458 2509 2509
intro 18687
intro 18688
mp 18459 2509 18689
intro 18690
dne 18691
mp 18458 18686 18692
intro 18693
mp 18460 2509 2509
intro 18695
intro 18696
mp 18462 2509 18697
intro 18698
dne 18699
mp 18460 18694 18700
intro 18701
mp 18462 2509 3069
intro 18703
dne 18704
mp 1086 18702 18705
intro 18706
mp 18463 18707 2509
mp 18496 2509 18708
intro 18709
gen 18710
mp 18465 18491 18711
intro 18712
dne 18713
mp 18453 2509 18714
intro 18715
gen 18716
mp 211 6888 18717
intro 18718
dne 18719
mp 18448 2509 18720
intro 18721
gen 18722
mp 975 6877 18723
intro 18724
dne 18725
gen 18726
mp 1610 18443 18727
intro 18728
imp 1561 2910
imp 18730 89
imp 18731 89
imp 363 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
all 18741
spec 976 17 2509
= 1247 17
imp 18744 89
all 18745
imp 18746 89
= 1222 17
imp 18748 89
all 18749
imp 18750 89
= 1222 5
imp 18752 89
all 18753
imp 18754 89
imp 1110 18755
imp 18751 18756
= 1392 17
imp 18758 89
all 18759
imp 18760 89
= 1392 5
imp 18762 89
all 18763
imp 18764 89
imp 1110 18765
imp 18761 18766
all 18767
spec 1450 127 2509
spec 18768 1 18769
spec 18757 5 18770
= 231 527
imp 18772 89
all 18773
imp 18774 89
imp 8363 18755
imp 18775 18776
spec 1478 127 2509
spec 18777 1 18778
mp 522 18779 2509
mp 18740 18780 2509
mp 8722 18771 18781
imp 8352 2886
imp 18783 89
imp 18784 89
imp 363 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18740 1110
imp 18793 18794
imp 2929 379
all 18796
all 18797
imp 18798 2948
imp 18799 89
imp 18800 89
imp 363 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 8364
all 18810
imp 3237 379
all 18812
all 18813
imp 18814 3257
imp 18815 89
imp 18816 89
imp 363 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 1589
all 18826
all 18827
imp 2803 18828
spec 1594 127 2509
spec 18829 17 18830
mp 147 18831 2509
spec 18811 1 18832
spec 18795 5 18833
mp 18740 18834 2509
mp 1506 18835 2509
mp 446 18782 18836
mp 18747 2509 18837
intro 18838
gen 18839
mp 18742 18743 18840
intro 18841
dne 18842
intro 18843
gen 18844
intro 18845
intro 18846
gen 18847
gen 18848
mp 1601 18729 18849
intro 18850
imp 3113 379
all 18852
all 18853
imp 18854 3134
imp 18855 89
imp 18856 89
imp 363 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
all 18863
imp 18864 89
imp 3198 379
all 18866
all 18867
imp 18868 3219
imp 18869 89
imp 18870 89
imp 363 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18879 8722
+ 3233 671
= 184 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 379
all 18886
all 18887
+ 882 142
s 18889
* 18890 5
s 18891
= 824 18892
imp 18893 89
all 18894
imp 18895 89
* 1 18892
+ 18897 127
= 17 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18896 18903
imp 18904 89
imp 18905 89
imp 18888 18906
imp 18907 89
imp 18908 89
imp 363 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 18917 18755
all 18918
imp 8352 3158
imp 18920 89
imp 18921 89
imp 363 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18798 4775
imp 18931 89
imp 18932 89
imp 363 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
+ 3308 671
= 184 18942
imp 18943 89
all 18944
imp 18945 89
imp 18946 379
all 18947
all 18948
+ 2925 142
s 18950
* 18951 5
s 18952
= 824 18953
imp 18954 89
all 18955
imp 18956 89
* 1 18953
+ 18958 127
= 17 18959
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
imp 18957 18964
imp 18965 89
imp 18966 89
imp 18949 18967
imp 18968 89
imp 18969 89
imp 363 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 1195
all 18979
all 18980
imp 18941 18981
spec 1553 142 2509
spec 18982 17 18983
mp 18930 18984 2509
spec 18919 1 18985
spec 18880 5 18986
imp 670 379
all 18988
all 18989
imp 18990 3402
imp 18991 89
imp 18992 89
imp 363 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
subst 19001 127 143 3417 2509
mp 18865 18987 19002
mp 420 2509 19003
intro 19004
gen 19005
mp 146 2509 19006
intro 19007
dne 19008
intro 19009
intro 19010
gen 19011
gen 19012
intro 19013
gen 19014
gen 19015
mp 1595 18851 19016
intro 19017
+ 849 932
= 184 19019
imp 19020 89
all 19021
imp 19022 89
imp 19023 379
all 19024
all 19025
+ 671 720
s 19027
* 19028 5
s 19029
= 824 19030
imp 19031 89
all 19032
imp 19033 89
* 1 19030
+ 19035 127
= 17 19036
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
imp 19034 19041
imp 19042 89
imp 19043 89
imp 19026 19044
imp 19045 89
imp 19046 89
imp 363 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19055 1195
all 19056
imp 1550 19057
all 19058
imp 3482 379
all 19060
all 19061
imp 19062 3503
imp 19063 89
imp 19064 89
imp 363 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 1110
all 19074
ind 1550
imp 3520 1195
spec 1481 5 2509
spec 19077 1 19078
imp 18740 3520
imp 8349 19080
imp 8363 119
imp 18793 19082
all 19083
spec 1510 17 2509
spec 19084 5 19085
spec 19081 1 19086
mp 1506 19087 2509
imp 18990 1822
imp 19089 89
imp 19090 89
imp 363 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
subst 19099 3583 17 3585 2509
mp 1061 19088 19100
mp 119 19079 19101
intro 19102
gen 19103
mp 19075 19076 19104
+ 882 678
= 184 19106
imp 19107 89
all 19108
imp 19109 89
imp 19110 379
all 19111
all 19112
+ 678 527
s 19114
* 19115 5
s 19116
= 824 19117
imp 19118 89
all 19119
imp 19120 89
* 1 19117
+ 19122 127
= 17 19123
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 19121 19128
imp 19129 89
imp 19130 89
imp 19113 19131
imp 19132 89
imp 19133 89
imp 363 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
s 148
* 19143 1
= 5 19144
imp 19145 89
imp 19142 19146
imp 19147 89
imp 19148 89
all 19149
s 1512
= 184 19151
imp 19152 89
all 19153
imp 19154 89
imp 19155 379
all 19156
all 19157
s 1521
* 19159 5
s 19160
= 824 19161
imp 19162 89
all 19163
imp 19164 89
* 1 19161
+ 19166 127
= 17 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
imp 19165 19172
imp 19173 89
imp 19174 89
imp 19158 19175
imp 19176 89
imp 19177 89
imp 363 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
s 19106
= 184 19187
imp 19188 89
all 19189
imp 19190 89
imp 19191 379
all 19192
all 19193
s 19115
* 19195 5
s 19196
= 824 19197
imp 19198 89
all 19199
imp 19200 89
* 1 19197
+ 19202 127
= 17 19203
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 19201 19208
imp 19209 89
imp 19210 89
imp 19194 19211
imp 19212 89
imp 19213 89
imp 363 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
+ 2925 849
= 184 19223
imp 19224 89
all 19225
imp 19226 89
imp 19227 379
all 19228
all 19229
* 19151 5
s 19231
= 824 19232
imp 19233 89
all 19234
imp 19235 89
* 1 19232
+ 19237 127
= 17 19238
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
imp 19236 19243
imp 19244 89
imp 19245 89
imp 19230 19246
imp 19247 89
imp 19248 89
imp 363 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
+ 527 127
s 19258
* 19259 1
= 5 19260
imp 19261 89
imp 19257 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19222 19267
spec 1071 150 2509
spec 19268 1 19269
+ 127 6
s 150
+ 142 183
= 19273 1
+ 51 1304
= 1 19143
= 19143 1
+ 1304 51
+ 1218 51
= 19279 1
+ 5 3964
spec 7034 127 7040
+ 5 3988
+ 17 3915
= 19284 25
refl 19283
law 19286
subst 19285 3988 3964 3992 19287
+ 1218 1
+ 17 143
= 19289 19290
spec 7093 127 7094
spec 19291 51 19292
subst 19280 19283 19281 19288 19293
subst 19280 19281 19275 19282 19294
s 1304
= 1 19279
+ 1304 0
s 19298
+ 1218 0
s 19300
= 19301 208
add0 1304
law 19303
refl 19299
law 19305
subst 19302 19298 1304 19304 19306
addS 1304 0
law 19308
subst 19280 19299 19296 19307 19309
refl 19278
law 19311
subst 19297 19278 19296 19310 19312
= 19143 208
spec 3990 5 3991
refl 19272
law 19316
subst 19314 150 1304 19315 19317
subst 19277 19296 19278 19313 19318
subst 19277 19278 19275 19295 19319
subst 19276 19272 19275 19320 19317
+ 127 7075
+ 142 7444
= 19323 1
+ 51 150
+ 51 148
= 19326 231
refl 19325
law 19328
subst 19327 150 1304 19315 19329
spec 3907 5 3913
subst 19324 19325 19275 19330 19331
= 19273 143
refl 19271
law 19334
subst 19333 6 7075 8099 19335
subst 19274 19322 19275 19332 19336
subst 19274 19275 19272 19321 19337
subst 19099 19271 19272 19338 2509
mp 19186 19270 19339
subst 278 5 19144 2509 4473
* 1 19143
* 5 19259
= 19343 1
* 1 142
+ 7824 19345
+ 1 19346
* 19259 5
= 1 19348
= 19348 1
+ 51 1218
* 19351 1
+ 127 527
+ 51 19353
* 19354 5
= 19355 1
* 1218 1
+ 55 19357
* 19353 5
+ 232 19359
= 19360 1
+ 1 19357
+ 5 19359
= 19363 8
= 19359 1
+ 70 1247
+ 163 1219
= 19367 1
+ 7824 1247
* 5 127
+ 19370 1219
+ 19370 1
= 19371 19372
* 1 527
= 1222 19374
spec 66 142 2509
spec 19375 1 19376
refl 19369
law 19378
subst 19373 1247 19345 19377 19379
+ 1 1219
= 19367 19381
spec 8659 1 8660
refl 19366
law 19384
subst 19382 70 7824 19383 19385
subst 19368 19369 19346 19380 19386
* 19353 1
+ 416 1222
= 19388 19389
+ 142 5
* 19391 1
+ 1247 59
= 19392 19393
all 19394
spec 80 17 2509
spec 19395 142 19396
spec 19390 1 19397
subst 19365 19366 19346 19387 19398
refl 19362
law 19400
subst 19364 19357 19346 19399 19401
+ 1 19359
= 19360 19403
spec 56 1 2509
refl 19358
law 19406
subst 19404 55 1 19405 19407
subst 19361 19362 19347 19402 19408
* 19354 1
+ 55 19388
= 19410 19411
spec 7759 1218 7760
spec 19412 1 19413
subst 19356 19358 19347 19409 19414
= 19348 64
= 19259 1
+ 19353 51
= 19418 1
+ 17 3903
+ 127 231
+ 51 128
= 19421 19422
+ 142 8
+ 5 143
= 19424 19425
all 19426
spec 34 17 2509
spec 19427 51 19428
spec 19423 142 19429
+ 127 3917
= 19431 128
refl 19284
law 19433
subst 19432 3915 3903 3923 19434
+ 19353 1
+ 127 2799
= 19436 19437
+ 19391 1
= 19439 19424
all 19440
spec 23 17 2509
spec 19441 142 19442
spec 19438 51 19443
subst 19419 19284 19420 19435 19444
subst 19419 19420 19351 19430 19445
s 1218
= 1 19418
+ 19353 0
s 19449
= 19450 208
add0 1218
law 19452
refl 19301
law 19454
subst 19451 19300 1218 19453 19455
addS 1218 0
law 19457
subst 19419 19301 19447 19456 19458
refl 19279
law 19460
subst 19448 19279 19447 19459 19461
= 19259 208
spec 3921 17 3922
refl 19143
law 19465
subst 19463 148 1218 19464 19466
subst 19417 19447 19279 19462 19467
subst 19417 19279 19351 19446 19468
refl 19144
law 19470
subst 19416 19143 19351 19469 19471
subst 19350 19352 19347 19415 19472
subst 19349 19144 19347 19473 19471
* 1 19351
* 5 19354
= 19476 1
* 1 1218
+ 52 19478
* 5 51
* 5 19353
+ 19480 19481
= 19482 1
+ 1 19478
+ 5 19481
= 19485 8
* 5 128
+ 19370 59
= 19487 19488
spec 74 1 2509
spec 73 17 19490
spec 19489 142 19491
refl 19484
law 19493
subst 19486 19478 19346 19492 19494
+ 1 19481
= 19482 19496
spec 53 1 2509
refl 19479
law 19499
subst 19497 52 1 19498 19500
subst 19483 19484 19347 19495 19501
* 5 231
+ 19480 59
= 19503 19504
spec 73 51 19490
spec 19505 1218 19506
subst 19477 19479 19347 19502 19507
= 19343 59
refl 19342
law 19510
subst 19509 19143 19351 19469 19511
subst 19344 19475 19347 19508 19512
subst 19344 19347 19144 19474 19513
= 1222 69
imp 19515 89
all 19516
imp 19517 89
imp 18751 19518
= 1392 69
imp 19520 89
all 19521
imp 19522 89
imp 18761 19523
all 19524
spec 427 127 2509
spec 19525 1 19526
spec 19519 19143 19527
imp 19257 18755
spec 19529 1 2509
mp 19142 19530 2509
mp 8722 19528 19531
subst 18755 19342 19144 19514 19532
subst 18755 19144 5 19341 19533
intro 19534
mp 19145 2509 2509
intro 19536
intro 19537
mp 19147 2509 19538
intro 19539
dne 19540
mp 19145 19535 19541
intro 19542
mp 19142 2509 2509
intro 19544
intro 19545
mp 19147 2509 19546
intro 19547
dne 19548
mp 19142 19543 19549
intro 19550
mp 19148 19551 2509
mp 18747 2509 19552
intro 19553
gen 19554
mp 19150 19340 19555
intro 19556
dne 19557
intro 19558
gen 19559
intro 19560
gen 19561
mp 19059 19105 19562
intro 19563
gen 19564
gen 19565
mp 1554 19018 19566
intro 19567
imp 1761 379
all 19569
all 19570
imp 19571 4233
imp 19572 89
imp 19573 89
imp 363 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19571 1781
imp 19583 89
imp 19584 89
imp 363 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 19593 119
imp 19582 19594
all 19595
all 19596
imp 1510 19597
all 19598
imp 382 4263
imp 19600 89
imp 19601 89
imp 363 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 1001 119
imp 19610 19611
all 19612
all 19613
ind 1510
spec 1002 1 2509
mp 1001 19616 2509
subst 1080 1 51 19617 4173
spec 1002 5 2509
mp 19610 19619 2509
subst 3520 51 1 19618 19620
intro 19621
intro 19622
gen 19623
gen 19624
mp 19614 19615 19625
= 17 466
imp 19627 89
imp 18740 19628
imp 19629 89
imp 19630 89
all 19631
imp 2722 379
all 19633
all 19634
imp 19635 4048
imp 19636 89
imp 19637 89
imp 363 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
= 5 730
imp 19647 89
imp 8363 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19646 19653
spec 1071 17 2509
spec 19654 5 19655
mp 19582 19656 2509
= 17 730
imp 19658 89
imp 8363 19659
imp 19660 89
imp 19661 89
all 19662
imp 19635 2741
imp 19664 89
imp 19665 89
imp 363 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 4094 379
all 19675
all 19676
imp 19677 4113
imp 19678 89
imp 19679 89
imp 363 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
* 722 1
= 5 19689
imp 19690 89
imp 18941 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19688 19696
spec 1071 127 2509
spec 19697 5 19698
mp 19674 19699 2509
= 4984 1
mp 19658 2509 2509
intro 19702
intro 19703
mp 19660 2509 19704
intro 19705
dne 19706
subst 1708 17 730 19707 4812
= 4984 19689
imp 18798 4826
imp 19710 89
imp 19711 89
imp 363 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 18941 3520
imp 19720 19721
imp 18814 4852
imp 19723 89
imp 19724 89
imp 363 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 119
imp 18825 19734
all 19735
spec 19736 5 2509
spec 19722 1 19737
= 127 727
imp 19739 89
imp 18793 19740
mp 18793 2509 2509
intro 19742
intro 19743
mp 19741 2509 19744
intro 19745
dne 19746
mp 18793 19738 19747
mp 8363 2509 2509
intro 19749
intro 19750
mp 19660 2509 19751
intro 19752
dne 19753
mp 8363 19748 19754
refl 727
law 19756
subst 19709 5 1 19755 19757
subst 19701 730 17 19708 19758
mp 19739 2509 2509
intro 19760
intro 19761
mp 19741 2509 19762
intro 19763
dne 19764
subst 4803 727 17 19759 19765
mp 4802 2509 19766
intro 19767
gen 19768
mp 19663 19700 19769
intro 19770
dne 19771
mp 37 2509 19772
intro 19773
gen 19774
mp 19632 19657 19775
intro 19776
dne 19777
intro 19778
intro 19779
gen 19780
gen 19781
intro 19782
gen 19783
mp 19599 19626 19784
mp 1511 19568 19785
intro 19786
spec 92 5 2509
subst 1195 5 1 2509 19788
intro 19789
gen 19790
gen 19791
mp 1482 19787 19792
intro 19793
imp 4323 89
all 19795
spec 500 5 2509
mp 403 19797 2509
= 17 58
imp 19799 89
imp 931 19800
imp 19801 89
imp 19802 89
all 19803
= 184 722
imp 19805 89
all 19806
imp 19807 89
imp 19808 379
all 19809
all 19810
* 1643 5
s 19812
= 721 19813
imp 19814 89
all 19815
imp 19816 89
* 1 19813
+ 19818 142
= 17 19819
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 19817 19824
imp 19825 89
imp 19826 89
imp 19811 19827
imp 19828 89
imp 19829 89
imp 363 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
spec 1071 1 2509
spec 1070 5 19839
subst 19001 17 208 2509 2509
mp 19838 19840 19841
= 1247 127
imp 19843 89
all 19844
imp 19845 89
spec 19844 1 2509
= 1245 1
subst 1708 17 58 2509 4812
= 1245 64
refl 416
law 19851
subst 19850 127 6 2509 19852
subst 19848 58 17 19849 19853
mp 417 19847 19854
intro 19855
intro 19856
mp 19799 2509 2509
intro 19858
intro 19859
mp 19801 2509 19860
intro 19861
dne 19862
mp 19799 19857 19863
intro 19864
mp 931 2509 2509
intro 19866
intro 19867
mp 19801 2509 19868
intro 19869
dne 19870
mp 931 19865 19871
intro 19872
mp 19802 19873 2509
mp 19846 2509 19874
intro 19875
gen 19876
mp 19804 19842 19877
intro 19878
dne 19879
mp 420 2509 19880
intro 19881
gen 19882
mp 19796 19798 19883
intro 19884
dne 19885
intro 19886
intro 19887
gen 19888
gen 19889
mp 1479 19794 19890
intro 19891
spec 12244 1 12245
mp 1079 19893 8386
subst 1080 1 51 2509 4173
mp 9143 19894 19895
intro 19896
spec 1471 1 2509
mp 1470 19898 2509
mp 276 19897 19899
intro 19900
intro 19901
gen 19902
mp 1475 19892 19903
intro 19904
spec 1465 1 2509
spec 1464 51 19906
mp 1470 19907 2509
spec 97 1 2509
mp 97 19908 19909
intro 19910
gen 19911
mp 1472 19905 19912
intro 19913
spec 4455 1 4456
imp 207 136
imp 1195 19916
spec 1119 5 2509
spec 19917 1 19918
mp 1110 19919 2509
mp 207 19920 2509
mp 123 19915 19921
spec 1119 1 2509
spec 1118 5 19923
mp 446 19924 2509
mp 1112 19925 2509
mp 219 19922 19926
mp 119 2509 19927
intro 19928
subst 278 5 0 2509 4473
subst 119 0 5 19930 2509
intro 19931
= 48 17
imp 19933 89
all 19934
imp 19935 89
spec 1105 5 2509
subst 275 1 0 2509 2509
mp 19936 19937 19938
mp 1111 19932 19939
subst 1080 1 5 19940 4173
mp 119 2509 19941
intro 19942
mp 207 19929 19943
intro 19944
dne 19945
mp 119 2509 19946
intro 19947
subst 1080 1 0 2509 4173
subst 3520 0 1 19949 2509
intro 19950
spec 1105 1 2509
subst 446 5 0 2509 2509
mp 1104 19952 19953
mp 206 19951 19954
mp 119 2509 19955
intro 19956
mp 1112 19948 19957
intro 19958
dne 19959
intro 19960
intro 19961
gen 19962
gen 19963
mp 1466 19914 19964
intro 19965
imp 542 1461
all 19967
all 19968
imp 8463 1461
spec 19968 208 2509
spec 19970 1 19971
mp 8459 19972 8467
gen 19973
intro 19974
all 19970
imp 19968 19976
all 19977
imp 8477 1461
all 19979
ind 19968
mp 19980 19981 8496
= 267 266
imp 19983 89
all 19984
imp 19985 89
imp 1079 1079
imp 19986 19987
spec 8512 266 8513
spec 19988 1 19989
+ 266 0
= 19991 266
spec 19984 0 2509
= 19991 1
= 19991 8571
refl 19991
law 19996
subst 19995 266 7192 7675 19997
subst 19994 7645 7192 7649 19998
subst 19994 7192 266 11984 19999
mp 19992 19993 20000
intro 20001
mp 19986 19990 20002
= 7 285
imp 20004 89
all 20005
imp 20006 89
= 287 18479
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 219
imp 20007 20015
all 20016
spec 1358 285 2509
spec 20017 1 20018
spec 20016 266 20019
mp 15856 20020 15869
mp 1442 20021 2509
mp 1079 20003 20022
mp 1079 8498 20023
mp 1164 20024 8586
intro 20025
dne 20026
mp 1087 20027 2509
imp 275 1452
imp 20029 89
imp 20030 89
imp 1086 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 656 1452
imp 20037 89
imp 20038 89
imp 1086 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 8610 1461
spec 20045 1 2509
mp 582 20046 2509
+ 161 286
= 20048 289
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 1723 1442
imp 20055 20056
spec 1445 5 2509
spec 20057 1 20058
subst 1442 17 59 8629 2509
mp 1434 20059 20060
mp 297 20061 2509
mp 1442 20047 20062
imp 531 1452
imp 20064 89
imp 20065 89
imp 1086 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
spec 20069 1 2509
mp 1442 8669 2509
intro 20073
mp 20038 3055 20074
intro 20075
mp 20041 20072 20076
intro 20077
intro 20078
mp 1453 2509 16825
intro 20080
dne 20081
mp 1442 20079 20082
intro 20083
mp 1453 2509 8684
intro 20085
dne 20086
mp 446 20084 20087
intro 20088
mp 1454 2509 2509
intro 20090
intro 20091
mp 1456 2509 20092
intro 20093
dne 20094
mp 1454 20089 20095
intro 20096
mp 1456 2509 3069
intro 20098
dne 20099
mp 1086 20097 20100
intro 20101
mp 1457 20102 2509
mp 20071 2509 20103
intro 20104
gen 20105
mp 1459 20063 20106
intro 20107
dne 20108
mp 20044 2509 20109
intro 20110
spec 20045 5 2509
mp 899 20112 2509
mp 296 20113 2509
mp 1442 8736 2509
intro 20115
mp 20038 3055 20116
intro 20117
mp 20041 20072 20118
intro 20119
intro 20120
mp 20029 2509 16825
intro 20122
dne 20123
mp 1442 20121 20124
intro 20125
mp 20029 2509 8751
intro 20127
dne 20128
mp 275 20126 20129
intro 20130
mp 20030 2509 2509
intro 20132
intro 20133
mp 20032 2509 20134
intro 20135
dne 20136
mp 20030 20131 20137
intro 20138
mp 20032 2509 3069
intro 20140
dne 20141
mp 1086 20139 20142
intro 20143
mp 20033 20144 2509
mp 20071 2509 20145
intro 20146
gen 20147
mp 20035 20114 20148
intro 20149
dne 20150
mp 20044 2509 20151
intro 20152
mp 297 20111 20153
intro 20154
dne 20155
intro 20156
mp 443 20157 8788
intro 20158
mp 582 20159 8796
intro 20160
mp 1151 20161 8804
intro 20162
mp 899 20163 8812
intro 20164
mp 1154 20165 2509
mp 20044 2509 20166
intro 20167
gen 20168
mp 1156 2509 20169
intro 20170
dne 20171
mp 20036 2509 20172
intro 20173
gen 20174
mp 1159 20028 20175
intro 20176
dne 20177
mp 1460 2509 20178
intro 20179
imp 92 1452
imp 20181 89
imp 20182 89
imp 1086 20183
imp 20184 89
spec 1458 1 2509
mp 1442 8837 2509
intro 20187
mp 20182 3055 20188
intro 20189
mp 20185 20186 20190
intro 20191
mp 1460 2509 20192
intro 20193
mp 1087 20180 20194
intro 20195
dne 20196
intro 20197
intro 20198
mp 582 20046 8858
intro 20200
gen 20201
mp 19968 20199 20202
intro 20203
gen 20204
intro 20205
gen 20206
mp 19978 19982 20207
mp 19969 19975 20208
mp 1462 19966 20209
intro 20210
= 1222 127
imp 20212 89
all 20213
imp 20214 89
* 142 59
= 20216 17
spec 20213 59 2509
* 527 69
= 20219 1
* 1245 1
* 527 17
* 20222 5
= 20223 1
= 20223 64
refl 20221
law 20226
subst 20225 1245 127 2509 20227
subst 20224 416 17 2509 20228
= 1 20223
* 20222 1
* 527 70
= 20231 20232
* 1390 1
* 671 59
= 20234 20235
all 20236
spec 86 142 2509
spec 20237 5 20238
spec 20233 1 20239
subst 20230 20221 20216 20240 20227
subst 20220 20221 17 20229 20241
mp 20217 20218 20242
intro 20243
mp 20215 2509 20244
intro 20245
gen 20246
mp 419 2509 20247
intro 20248
dne 20249
mp 18747 2509 20250
intro 20251
gen 20252
mp 419 2509 20253
intro 20254
dne 20255
intro 20256
intro 20257
gen 20258
gen 20259
gen 20260
mp 1451 20211 20261
intro 20262
+ 286 1
= 20264 127
imp 20265 89
imp 20007 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
all 20272
spec 8895 285 8896
mp 15521 20274 15533
= 20264 142
imp 20276 89
imp 20007 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
all 20283
spec 8929 285 8930
mp 15521 20285 15533
= 824 285
imp 20287 89
all 20288
imp 20289 89
= 721 285
imp 20291 89
all 20292
imp 20293 89
imp 9017 2981
imp 20294 20295
spec 8987 285 8988
spec 20296 17 20297
mp 20290 20298 2509
mp 8942 20299 2509
mp 8965 8966 20300
intro 20301
dne 20302
intro 20303
mp 8942 20304 11808
mp 17293 2509 20305
intro 20306
= 184 285
imp 20308 89
all 20309
imp 20310 89
imp 9017 201
imp 20311 20312
spec 8486 285 8487
spec 20313 1 20314
mp 20007 20315 2509
mp 9017 20316 2509
mp 195 8481 20317
intro 20318
dne 20319
intro 20320
mp 9017 20321 9135
mp 17293 2509 20322
intro 20323
+ 849 286
= 20325 18479
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
+ 527 288
= 1435 20333
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
all 20338
imp 20339 89
* 285 671
+ 20341 17
+ 20342 286
= 20343 18479
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
spec 18487 127 18488
spec 20350 17 20351
subst 20340 18477 527 2509 20352
subst 20332 17 266 2509 20353
mp 17447 2509 20354
intro 20355
dne 20356
mp 17293 2509 20357
intro 20358
mp 9013 20324 20359
intro 20360
dne 20361
intro 20362
mp 1079 20363 9155
mp 17293 2509 20364
intro 20365
mp 277 20366 20359
intro 20367
dne 20368
intro 20369
mp 407 20370 9175
mp 17293 2509 20371
intro 20372
mp 207 20373 20359
intro 20374
dne 20375
mp 17293 2509 20376
intro 20377
mp 8937 20307 20378
intro 20379
dne 20380
intro 20381
mp 1707 20382 12102
mp 17293 2509 20383
intro 20384
= 17440 18479
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
+ 127 288
= 1435 20393
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
* 285 142
+ 20401 17
+ 20402 286
= 20403 18479
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
spec 18487 5 18488
spec 20410 1 20411
subst 20400 20264 142 2509 20412
subst 20392 1 266 2509 20413
mp 17293 2509 20414
intro 20415
mp 9013 20324 20416
intro 20417
dne 20418
intro 20419
mp 1079 20420 9155
mp 17293 2509 20421
intro 20422
= 51 266
spec 12244 266 12245
mp 19986 20425 20002
+ 51 286
= 20427 289
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
= 20427 18479
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20007 9143
imp 15093 20442
imp 20441 20443
imp 20007 119
imp 20311 20445
imp 20014 20446
all 20447
spec 1318 285 2509
spec 20448 51 20449
spec 20444 266 20450
+ 51 288
= 20427 20452
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20441 20441
imp 20459 20460
= 20427 20393
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 20014 20441
imp 20468 20469
all 20470
= 1715 20393
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
= 1715 18479
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
imp 20014 20485
imp 20478 20486
all 20487
all 20488
spec 1340 285 2509
spec 20489 51 20490
spec 20471 51 20491
spec 20461 266 20492
= 1435 20452
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20441 20500
imp 20014 20400
all 20502
spec 1267 285 2509
spec 20503 51 20504
spec 20501 51 20505
+ 11766 51
= 20507 1
= 20507 7189
refl 20507
law 20510
subst 20509 11766 0 11775 20511
subst 20508 12306 51 12307 20512
+ 11766 17
+ 20514 286
= 20515 18479
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
spec 18487 0 18488
spec 20522 51 20523
subst 20500 20507 51 20513 20524
mp 20459 20506 20525
mp 20459 20493 20526
+ 10001 286
= 20528 289
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
+ 10001 288
= 20427 20536
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
+ 10018 288
= 20427 20544
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
+ 10018 286
= 20552 18479
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20559 20441
imp 20551 20560
spec 20471 10047 20491
spec 20561 266 20562
= 20528 20452
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
= 1435 20544
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
all 20575
imp 20576 89
imp 20559 20577
spec 20503 10047 20504
spec 20578 51 20579
= 17286 20452
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
all 20585
imp 20586 89
= 17440 20452
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
= 20325 20452
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
+ 5087 288
= 20552 20602
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20392 20609
imp 20601 20610
+ 882 286
= 20612 20452
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
+ 10248 286
= 20620 20602
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20014 20627
imp 20619 20628
all 20629
+ 142 288
= 18243 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
+ 10268 286
+ 161 288
= 20639 20640
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20014 20647
imp 20638 20648
all 20649
all 20650
= 17253 20631
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
+ 1410 286
= 20659 20640
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 20014 20666
imp 20658 20667
all 20668
all 20669
all 20670
spec 1425 285 2509
spec 20671 527 20672
spec 20651 51 20673
spec 20630 142 20674
spec 20611 51 20675
subst 20332 17 51 2509 20353
mp 20594 20676 20677
subst 20392 1 51 2509 20413
mp 20587 20678 20679
subst 20559 7992 51 8003 20680
mp 20570 20580 20681
mp 20543 20563 20682
mp 20535 20683 2509
mp 20434 20527 20684
mp 20434 20451 20685
mp 15093 20686 15109
mp 15856 20687 15869
mp 20424 20426 20688
intro 20689
dne 20690
mp 17293 2509 20691
intro 20692
mp 277 20423 20693
intro 20694
dne 20695
intro 20696
mp 407 20697 9175
mp 17293 2509 20698
intro 20699
= 0 266
spec 10348 266 10349
= 7192 266
spec 8368 51 2509
mp 20703 20704 11984
intro 20705
mp 8370 20702 20706
+ 0 286
= 20708 289
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
= 20708 18479
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
all 20720
imp 20721 89
imp 20007 9163
imp 15521 20723
imp 20722 20724
spec 20448 0 20449
spec 20725 266 20726
+ 0 288
= 20708 20728
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20722 20722
imp 20735 20736
= 20708 20393
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20014 20722
imp 20744 20745
all 20746
spec 20489 0 20490
spec 20747 0 20748
spec 20737 266 20749
= 1435 20728
imp 20751 89
all 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 20722 20757
spec 20503 0 20504
spec 20758 0 20759
+ 11766 0
= 20761 1
= 20761 8571
refl 20761
law 20764
subst 20763 11766 0 11775 20765
subst 20762 11124 0 11126 20766
spec 20522 0 20523
subst 20757 20761 0 20767 20768
mp 20735 20760 20769
mp 20735 20750 20770
= 20708 20536
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
= 20708 20544
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20559 20722
imp 20785 20786
spec 20747 10047 20748
spec 20787 266 20788
= 20528 20728
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
spec 20578 0 20579
= 17286 20728
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
spec 20611 0 20675
mp 20594 20805 20677
subst 20392 1 0 2509 20413
mp 20804 20806 20807
subst 20559 12384 0 12386 20808
mp 20796 20797 20809
mp 20778 20789 20810
mp 20535 20811 2509
mp 20715 20771 20812
mp 20715 20727 20813
mp 15521 20814 15533
mp 15856 20815 15869
mp 20701 20707 20816
intro 20817
dne 20818
mp 17293 2509 20819
intro 20820
mp 207 20700 20821
intro 20822
dne 20823
mp 17293 2509 20824
intro 20825
mp 8935 20385 20826
intro 20827
dne 20828
intro 20829
mp 652 20830 12424
mp 17293 2509 20831
intro 20832
= 17440 20728
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
= 20325 20728
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
+ 12451 288
= 20552 20848
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20392 20855
imp 20847 20856
= 20612 20728
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
= 20620 20848
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
imp 20014 20871
imp 20864 20872
all 20873
spec 20651 0 20673
spec 20874 142 20875
spec 20857 51 20876
subst 20332 17 0 2509 20353
mp 20840 20877 20878
mp 20587 20879 20679
subst 20559 12569 0 12570 20880
mp 20796 20797 20881
mp 20778 20789 20882
mp 20535 20883 2509
mp 20715 20771 20884
mp 20715 20727 20885
mp 15521 20886 15533
mp 15856 20887 15869
mp 20701 20707 20888
intro 20889
dne 20890
mp 17293 2509 20891
intro 20892
mp 277 20423 20893
intro 20894
dne 20895
intro 20896
mp 407 20897 9175
mp 17293 2509 20898
intro 20899
spec 20857 0 20876
mp 20840 20901 20878
mp 20804 20902 20807
subst 20559 12594 0 12596 20903
mp 20796 20797 20904
mp 20778 20789 20905
mp 20535 20906 2509
mp 20715 20771 20907
mp 20715 20727 20908
mp 15521 20909 15533
mp 15856 20910 15869
mp 20701 20707 20911
intro 20912
dne 20913
mp 17293 2509 20914
intro 20915
mp 207 20900 20916
intro 20917
dne 20918
mp 17293 2509 20919
intro 20920
mp 8933 20833 20921
intro 20922
dne 20923
intro 20924
mp 20276 2509 2509
intro 20926
intro 20927
mp 20278 2509 20928
intro 20929
dne 20930
mp 20276 20925 20931
intro 20932
mp 20007 2509 2509
intro 20934
intro 20935
mp 20278 2509 20936
intro 20937
dne 20938
mp 20007 20933 20939
intro 20940
mp 20279 20941 2509
mp 17293 2509 20942
intro 20943
gen 20944
mp 20281 2509 20945
intro 20946
dne 20947
mp 17260 2509 20948
intro 20949
gen 20950
mp 20284 20286 20951
intro 20952
dne 20953
intro 20954
mp 20265 2509 2509
intro 20956
intro 20957
mp 20267 2509 20958
intro 20959
dne 20960
mp 20265 20955 20961
intro 20962
mp 20267 2509 20936
intro 20964
dne 20965
mp 20007 20963 20966
intro 20967
mp 20268 20968 2509
mp 1722 2509 20969
intro 20970
gen 20971
mp 20270 2509 20972
intro 20973
dne 20974
mp 296 2509 20975
intro 20976
gen 20977
mp 20273 20275 20978
intro 20979
dne 20980
intro 20981
intro 20982
gen 20983
gen 20984
mp 1446 20263 20985
intro 20986
+ 1342 1390
= 20988 1412
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
+ 1342 1392
= 1411 20996
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
all 21001
imp 21002 89
* 671 142
* 678 5
+ 21004 21005
* 678 1
+ 10047 21007
= 21006 21008
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
+ 10047 21005
+ 17 21007
= 21016 21017
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
= 21006 21017
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21024 21031
imp 21015 21032
* 678 527
* 849 5
+ 21034 21035
* 849 1
+ 127 21037
= 21036 21038
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
+ 127 21035
+ 17 21037
= 21046 21047
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
= 21036 21047
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
imp 21054 21061
imp 21045 21062
all 21063
* 882 5
+ 142 21065
* 882 1
+ 127 21067
= 21066 21068
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
+ 127 21065
+ 17 21067
= 21076 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
= 21066 21077
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 21084 21091
imp 21075 21092
all 21093
all 21094
spec 1340 142 2509
spec 21095 163 21096
spec 21064 69 21097
spec 21033 70 21098
+ 671 21005
+ 527 21007
= 21100 21101
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
* 671 17
+ 21109 21005
+ 20222 21007
= 21110 21111
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
all 21116
imp 21117 89
imp 21108 21118
+ 678 21035
= 21120 21038
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
all 21125
imp 21126 89
* 678 17
+ 21128 21035
+ 511 21037
= 21129 21130
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
all 21135
imp 21136 89
imp 21127 21137
all 21138
+ 161 21065
+ 511 21067
= 21140 21141
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 21075 21148
all 21149
all 21150
spec 1372 142 2509
spec 21151 127 21152
spec 21139 17 21153
spec 21119 5 21154
mp 1400 21155 2509
mp 21003 21099 21156
+ 142 21005
+ 127 21007
= 21158 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
+ 1374 21005
+ 1376 21007
= 21167 21168
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
imp 21166 21175
+ 527 21035
= 21177 21038
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
* 17 527
+ 21185 21035
+ 1376 21037
= 21186 21187
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21184 21194
all 21195
+ 1374 21065
+ 1376 21067
= 21197 21198
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 21075 21205
all 21206
all 21207
spec 1388 142 2509
spec 21208 5 21209
spec 21196 1 21210
spec 21176 17 21211
mp 1409 21212 2509
mp 20995 21157 21213
intro 21214
intro 21215
gen 21216
gen 21217
gen 21218
gen 21219
gen 21220
mp 1426 20987 21221
intro 21222
* 127 527
+ 21224 1390
* 127 142
+ 21226 1392
= 21225 21227
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
all 21232
imp 21233 89
* 142 671
+ 21235 21005
* 142 527
+ 21237 21007
= 21236 21238
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
* 671 511
+ 21224 21246
= 21247 21227
imp 21248 89
all 21249
imp 21250 89
spec 21243 69 2509
+ 1374 20219
+ 1376 20232
= 21253 21254
spec 21249 70 2509
= 21247 1
* 17 1231
+ 527 21109
* 127 21259
= 21260 1
* 17 1232
+ 142 1390
* 127 21263
= 21264 1
* 1 21185
+ 21266 1376
* 671 163
+ 21226 21268
= 1 21269
= 21269 1
+ 1376 21266
+ 21226 1
+ 1 21226
= 21273 21274
spec 15 1376 2509
spec 21275 21266 21276
= 21269 21273
= 21268 1
* 527 7824
* 671 19370
= 21281 1
* 1 20222
* 671 127
* 5 21284
= 21285 59
* 1 671
= 1392 21287
spec 66 527 2509
spec 21288 17 21289
refl 21283
law 21291
subst 21286 20222 21185 21290 21292
* 19374 17
* 5 671
* 21295 1
* 5 1392
= 21296 21297
spec 86 1 2509
spec 85 527 21299
spec 21298 17 21300
* 1222 17
* 1390 127
= 21303 8203
spec 21288 1 21289
refl 21302
law 21306
subst 21304 1222 19374 21305 21307
= 1 21303
* 21005 1
* 678 59
= 21310 21311
all 21312
spec 86 527 2509
spec 21313 1 21314
spec 20236 17 21315
subst 21309 21302 21280 21316 21307
subst 21282 21302 21294 21308 21317
subst 21282 21294 21283 21301 21318
subst 21282 21283 21266 21293 21319
= 21268 1392
refl 20232
law 21322
subst 21321 70 7824 19383 21323
subst 21279 21280 21266 21320 21324
refl 21254
law 21326
subst 21278 20232 21266 21325 21327
subst 21271 21272 21267 21277 21328
subst 21270 21254 21267 21329 21327
+ 19374 127
* 17 21331
+ 21295 142
* 127 21333
= 21334 1
* 17 19374
+ 21336 1376
* 127 21295
+ 21338 21226
= 21339 21274
= 21338 1
* 7824 527
* 19370 1
* 5 416
= 21343 21344
spec 85 17 21299
spec 21345 527 21346
* 70 527
* 163 671
= 21349 21287
refl 21348
law 21351
subst 21350 70 7824 19383 21352
= 1 21349
* 163 1
* 127 59
= 21355 21356
= 20221 20216
all 21358
spec 86 17 2509
spec 21359 1 21360
spec 21357 527 21361
subst 21354 21348 21336 21362 21352
subst 21341 21348 21342 21353 21363
subst 21341 21342 21266 21347 21364
refl 21337
law 21366
subst 21340 21336 21266 21365 21367
+ 21295 1
* 127 21369
+ 21338 416
= 21370 21371
spec 8271 19374 8272
spec 21372 127 21373
subst 21335 21337 21267 21368 21374
= 21264 416
= 21263 1
+ 127 19374
spec 3990 19374 3991
= 21263 143
refl 1232
law 21381
subst 21380 1222 19374 21305 21382
subst 21377 21378 21331 21379 21383
refl 21262
law 21385
subst 21376 1232 21331 21384 21386
subst 21265 21332 21267 21375 21387
subst 21265 21267 21254 21330 21388
= 21260 416
refl 21258
law 21391
subst 21390 1231 1232 2509 21392
subst 21261 21262 21254 21389 21393
* 5 21185
+ 21395 1374
= 1 21260
* 5 527
+ 21398 142
* 17 21399
* 17 671
+ 21401 527
* 127 21402
= 21403 1
* 17 21398
+ 21405 1374
* 127 21401
+ 21407 21224
+ 1 21224
= 21408 21409
= 21407 1
* 8653 527
* 1376 1
* 17 416
= 21413 21414
all 21357
spec 86 5 2509
spec 21416 17 21417
spec 21415 527 21418
* 69 527
* 511 671
= 21421 21287
refl 21420
law 21423
subst 21422 69 8653 8661 21424
= 1 21421
* 511 1
* 127 70
= 21427 21428
spec 21359 5 21360
spec 21429 527 21430
subst 21426 21420 21405 21431 21424
subst 21411 21420 21412 21425 21432
subst 21411 21412 21395 21419 21433
refl 21406
law 21435
subst 21410 21405 21395 21434 21436
+ 21401 1
* 127 21438
+ 21407 416
= 21439 21440
spec 8271 21398 8272
spec 21441 142 21442
subst 21404 21406 21396 21437 21443
= 21259 1
+ 142 21398
spec 3921 21398 3922
= 21259 2799
spec 21288 5 21289
refl 1231
law 21450
subst 21448 1219 21398 21449 21451
subst 21445 21446 21399 21447 21452
subst 21390 1231 21399 21453 21392
subst 21261 21400 21396 21444 21454
subst 21397 21258 21396 21455 21392
+ 1374 21395
+ 21224 1
= 21458 21409
spec 15 1374 2509
spec 21459 21395 21460
= 21247 21458
= 21246 1
* 527 8653
* 671 1376
= 21465 1
* 5 20222
* 17 21284
= 21468 70
refl 21467
law 21470
subst 21469 20222 21185 21290 21471
* 21398 17
* 21401 1
* 17 1392
= 21474 21475
spec 21416 527 21417
spec 21476 17 21477
* 1219 17
* 21109 127
= 21480 8203
refl 21479
law 21482
subst 21481 1219 21398 21449 21483
= 1 21480
* 21109 1
* 671 70
= 21486 21487
spec 21313 5 21314
spec 21488 17 21489
subst 21485 21479 21464 21490 21483
subst 21466 21479 21473 21484 21491
subst 21466 21473 21467 21478 21492
subst 21466 21467 21395 21472 21493
= 21246 1392
refl 20219
law 21496
subst 21495 69 8653 8661 21497
subst 21463 21464 21395 21494 21498
refl 21253
law 21500
subst 21462 20219 21395 21499 21501
subst 21257 21457 21396 21461 21502
subst 21257 21396 21258 21456 21503
subst 21257 21258 21254 21394 21504
mp 21255 21256 21505
intro 21506
mp 21251 21252 21507
intro 21508
mp 21245 2509 21509
intro 21510
gen 21511
mp 1235 2509 21512
intro 21513
dne 21514
mp 21234 2509 21515
intro 21516
gen 21517
mp 1238 2509 21518
intro 21519
dne 21520
intro 21521
gen 21522
gen 21523
gen 21524
gen 21525
mp 1389 21223 21526
intro 21527
+ 1410 21246
= 21529 20996
imp 21530 89
all 21531
imp 21532 89
spec 21013 69 2509
+ 161 20219
+ 511 20232
= 21535 21536
spec 21531 70 2509
= 21529 1
* 1231 17
* 21259 127
= 21541 1
* 1232 17
* 21263 127
= 21544 1
+ 1342 21268
= 1 21546
= 21546 1
+ 1 21268
= 21546 21549
= 1247 19345
spec 66 127 2509
spec 21551 17 21552
refl 21536
law 21554
subst 21550 511 1376 21553 21555
subst 21548 21254 21272 21328 21556
subst 21548 21272 21267 21277 21557
subst 21547 21536 21267 21558 21555
* 21331 17
* 21333 127
= 21561 1
+ 21294 511
* 21295 127
+ 21564 1342
= 21565 1
+ 21266 511
* 127 671
* 5 21568
+ 21569 1342
+ 21569 1
= 21570 21571
refl 21567
law 21573
subst 21572 511 1376 21553 21574
+ 1 1342
= 21565 21576
= 21564 1
subst 21578 21283 21266 21293 21301
refl 21563
law 21580
subst 21577 21294 21266 21579 21581
subst 21566 21567 21267 21575 21582
* 21333 1
+ 21296 1247
= 21584 21585
* 17 678
+ 21587 5
* 21588 1
* 21587 1
+ 21590 59
= 21589 21591
all 21592
spec 80 19374 2509
spec 21593 127 21594
spec 21586 17 21595
subst 21562 21563 21267 21583 21596
= 21544 8203
refl 21543
law 21599
subst 21598 1232 21331 21384 21600
subst 21545 21560 21267 21597 21601
subst 21545 21267 21536 21559 21602
= 21541 8203
refl 21540
law 21605
subst 21604 1231 1232 2509 21606
subst 21542 21543 21536 21603 21607
= 1 21541
* 21399 17
* 21402 127
= 21611 1
+ 21473 161
* 21401 127
+ 21614 1410
= 21615 1
+ 21395 161
* 17 21568
+ 21618 1410
+ 21618 1
= 21619 21620
spec 19375 17 19376
refl 21617
law 21623
subst 21621 161 1374 21622 21624
+ 1 1410
= 21615 21626
= 21614 1
subst 21628 21467 21395 21472 21478
refl 21613
law 21630
subst 21627 21473 21395 21629 21631
subst 21616 21617 21396 21625 21632
* 21402 1
+ 21474 1222
= 21634 21635
* 127 678
+ 21637 5
* 21638 1
* 21637 1
+ 21640 59
= 21639 21641
all 21642
spec 80 21398 2509
spec 21643 142 21644
spec 21636 17 21645
subst 21612 21613 21396 21633 21646
subst 21604 1231 21399 21453 21606
subst 21542 21610 21396 21647 21648
subst 21609 21540 21396 21649 21606
+ 1 21246
= 21529 21651
refl 21535
law 21653
subst 21652 161 1374 21622 21654
subst 21539 21253 21457 21502 21655
subst 21539 21457 21396 21461 21656
subst 21539 21396 21540 21650 21657
subst 21539 21540 21536 21608 21658
mp 21537 21538 21659
intro 21660
mp 21533 21534 21661
intro 21662
mp 21015 2509 21663
intro 21664
gen 21665
mp 1235 2509 21666
intro 21667
dne 21668
mp 21003 2509 21669
intro 21670
gen 21671
mp 1238 2509 21672
intro 21673
dne 21674
intro 21675
gen 21676
gen 21677
gen 21678
gen 21679
mp 1373 21528 21680
intro 21681
= 7 527
imp 21683 89
all 21684
imp 21685 89
+ 1245 1
= 21687 127
imp 21688 89
imp 21686 21689
imp 21690 89
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
all 21695
spec 8895 17 8896
= 231 183
imp 21698 89
all 21699
imp 21700 89
imp 201 407
imp 21701 21702
spec 8375 208 8376
spec 21703 17 21704
imp 112 398
spec 190 0 2509
spec 21706 1 21707
mp 112 21708 4301
mp 398 21705 21709
mp 582 21710 2509
mp 652 21697 21711
= 128 142
imp 21713 89
all 21714
imp 21715 89
= 1256 127
spec 21714 1245 2509
+ 127 20222
= 21719 1
+ 1245 17
+ 20222 127
= 21722 1
+ 20222 1
= 21722 21724
subst 1080 1 17 2509 4173
refl 21721
law 21727
subst 21725 17 1 21726 21728
subst 21723 21687 127 2509 21729
* 5 142
+ 21731 17
= 1 21722
+ 1 127
= 21722 21734
spec 19375 5 19376
subst 21735 1245 21731 21736 21728
subst 21733 21721 21732 21737 21728
+ 17 21731
= 128 21734
spec 15 17 2509
spec 21740 21731 21741
= 21719 128
refl 1256
law 21744
subst 21743 1245 21731 21736 21745
subst 21720 21739 21732 21742 21746
subst 21720 21732 21721 21738 21747
subst 21720 21721 127 21730 21748
mp 21717 21718 21749
intro 21750
intro 21751
= 824 527
imp 21753 89
all 21754
imp 21755 89
+ 17 1390
= 21757 1393
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
+ 127 21005
= 21765 21017
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
= 7 671
imp 21773 89
all 21774
imp 21775 89
imp 21776 119
imp 842 21777
imp 21772 21778
= 7 678
imp 21780 89
all 21781
imp 21782 89
imp 21783 119
imp 1031 21784
imp 21054 21785
all 21786
spec 1318 142 2509
spec 21787 1 21788
spec 21779 17 21789
+ 527 1392
= 21757 21791
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
+ 671 21007
= 21765 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
= 21100 21017
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 21813 21772
imp 21806 21814
+ 142 21035
= 21816 21038
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
= 21816 21047
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21054 21830
imp 21823 21831
all 21832
spec 21095 1 21096
spec 21833 127 21834
spec 21815 17 21835
= 1391 1402
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
+ 17 21005
= 21844 21799
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 21813 21851
+ 17 21035
= 21853 21038
imp 21854 89
all 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
imp 21054 21860
all 21861
spec 1267 142 2509
spec 21862 127 21863
spec 21852 1 21864
= 21844 21159
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
* 678 142
+ 21873 17
+ 21874 21005
= 21875 21017
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
* 849 127
+ 21883 17
+ 21884 21035
= 21885 21047
imp 21886 89
all 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
all 21892
spec 1353 142 2509
spec 21893 5 21894
spec 21882 1 21895
subst 21872 21687 127 2509 21896
mp 21843 21865 21897
mp 21798 21836 21898
mp 1400 21899 2509
mp 21764 21790 21900
mp 21686 21901 2509
mp 21756 21902 2509
mp 278 21752 21903
intro 21904
mp 21688 2509 2509
intro 21906
intro 21907
mp 21690 2509 21908
intro 21909
dne 21910
mp 21688 21905 21911
intro 21912
mp 21686 2509 2509
intro 21914
intro 21915
mp 21690 2509 21916
intro 21917
dne 21918
mp 21686 21913 21919
intro 21920
mp 21691 21921 2509
mp 21716 2509 21922
intro 21923
gen 21924
mp 21693 2509 21925
intro 21926
dne 21927
mp 538 2509 21928
intro 21929
gen 21930
mp 21696 21712 21931
intro 21932
dne 21933
intro 21934
intro 21935
gen 21936
gen 21937
gen 21938
mp 1359 21682 21939
intro 21940
* 127 0
+ 604 21942
+ 5 416
= 21943 21944
imp 21945 89
all 21946
imp 21947 89
spec 1349 0 2509
* 17 0
+ 1168 21950
+ 1 69
= 21951 21952
spec 21946 5 2509
= 21943 1
+ 1 8653
+ 5 511
= 1 21957
= 21957 8
refl 21952
law 21960
subst 21959 69 8653 8661 21961
subst 21958 21952 21956 21962 21961
+ 21956 0
add0 21956
law 21965
+ 21956 21950
+ 5 1376
+ 21968 21942
+ 21968 1
= 21969 21970
mul0 17
law 21972
refl 21967
law 21974
subst 21971 21950 0 21973 21975
+ 1 21942
= 21943 21977
= 604 1
+ 8653 1
+ 1376 1
+ 1 1376
= 21981 21982
spec 15 8653 2509
spec 21983 1 21984
= 604 13
refl 1168
law 21987
subst 21986 69 8653 8661 21988
subst 21979 21980 21956 21985 21989
refl 21951
law 21991
subst 21978 1168 21956 21990 21992
subst 21955 21967 21964 21976 21993
subst 21955 21964 21956 21966 21994
subst 21955 21956 21952 21963 21995
mp 21953 21954 21996
intro 21997
mp 21948 21949 21998
intro 21999
gen 22000
gen 22001
gen 22002
mp 1354 21941 22003
intro 22004
+ 127 1392
= 1391 22006
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
+ 142 21007
= 21100 22014
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
+ 527 21005
= 22022 22014
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
+ 527 21037
= 21120 22029
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
+ 849 21065
+ 671 21067
= 22037 22038
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
* 849 148
+ 678 22046
= 22047 22029
imp 22048 89
all 22049
imp 22050 89
spec 22043 150 2509
* 678 150
+ 671 22053
* 678 25
+ 142 22055
= 22054 22056
spec 22049 25 2509
= 22047 1
* 678 127
+ 671 22060
+ 22061 21005
* 849 142
+ 678 22063
* 849 17
+ 22064 22065
= 22066 1
+ 527 21128
+ 22068 21005
+ 671 21883
+ 22070 22065
= 22071 1
+ 22022 21128
+ 671 22065
+ 22074 21883
= 22075 1
+ 22014 21128
+ 21177 21883
= 22078 1
* 1 678
+ 21587 142
+ 22080 22081
* 849 150
+ 527 22083
= 1 22084
= 22084 1
+ 22080 21587
+ 142 22087
* 5 849
* 127 849
+ 22089 22090
+ 527 22091
= 22092 1
+ 142 21587
+ 22080 22094
+ 527 22090
+ 22089 22096
+ 22089 1
= 22097 22098
spec 3921 21587 3922
refl 22095
law 22101
subst 22099 22094 22081 22100 22102
+ 527 22098
+ 22089 2799
= 22104 22105
spec 3981 22080 3982
spec 22106 21587 22107
subst 22093 22095 22082 22103 22108
= 22084 2799
= 22083 1
* 678 42
* 849 1304
= 22113 1
+ 21007 21128
+ 21035 21883
= 22116 1
+ 22080 21128
+ 22089 21883
= 22119 22098
* 1 849
= 21037 22121
spec 66 678 2509
spec 22122 17 22123
refl 22118
law 22125
subst 22120 21128 21587 22124 22126
+ 1 21883
= 22116 22128
spec 22122 1 22123
refl 22115
law 22131
subst 22129 21007 22080 22130 22132
subst 22117 22118 22087 22127 22133
* 849 8
+ 21035 21037
= 22135 22136
* 882 8
+ 21065 21067
= 22138 22139
all 22140
spec 74 678 2509
spec 22141 1 22142
spec 22137 17 22143
subst 22114 22115 22087 22134 22144
= 22083 21037
spec 21740 1 21741
refl 22055
law 22148
subst 22146 25 42 22147 22149
subst 22111 22112 22087 22145 22150
refl 22056
law 22152
subst 22110 22055 22087 22151 22153
subst 22086 22088 22082 22109 22154
subst 22085 22056 22082 22155 22153
+ 22080 142
+ 22157 21587
+ 22089 527
+ 22159 22090
= 22160 1
+ 22159 1
= 22162 22105
* 17 882
+ 22164 5
+ 22165 1
+ 22164 8
= 22166 22167
all 22168
spec 23 22080 2509
spec 22169 142 22170
spec 22163 21587 22171
subst 22161 22095 22082 22103 22172
+ 22157 21128
+ 22159 21883
= 22175 22162
refl 22174
law 22177
subst 22176 21128 21587 22124 22178
= 22078 22128
= 21177 1
+ 142 22080
spec 3921 22080 3922
= 21177 2799
refl 22014
law 22185
subst 22184 21007 22080 22130 22186
subst 22181 22182 22157 22183 22187
refl 22077
law 22189
subst 22180 22014 22157 22188 22190
subst 22079 22174 22158 22179 22191
subst 22079 22158 22082 22173 22192
subst 22079 22082 22056 22156 22193
= 22075 22128
refl 22073
law 22196
subst 22195 22022 22014 2509 22197
subst 22076 22077 22056 22194 22198
* 5 678
+ 21587 527
+ 22200 22201
= 1 22075
+ 22200 527
+ 22204 21587
* 17 849
+ 22206 671
+ 22207 22090
= 22208 1
+ 527 21587
+ 22200 22210
+ 671 22090
+ 22206 22212
+ 22206 1
= 22213 22214
+ 1 671
= 3978 22216
spec 15 527 2509
spec 22217 21587 22218
refl 22211
law 22220
subst 22215 22210 22201 22219 22221
+ 22207 1
+ 22206 3978
= 22223 22224
* 127 882
+ 22226 5
+ 22227 1
+ 22226 8
= 22228 22229
all 22230
spec 23 22200 2509
spec 22231 527 22232
spec 22225 21587 22233
subst 22209 22211 22202 22222 22234
+ 22204 21128
+ 22207 21883
= 22237 22223
refl 22236
law 22239
subst 22238 21128 21587 22124 22240
= 22074 1
+ 527 22200
spec 22217 22200 22218
= 22074 3978
spec 22122 5 22123
refl 22022
law 22247
subst 22245 21005 22200 22246 22248
subst 22242 22243 22204 22244 22249
subst 22195 22022 22204 22250 22197
subst 22076 22236 22205 22241 22251
subst 22076 22205 22202 22235 22252
subst 22203 22073 22202 22253 22197
+ 22201 22200
+ 22090 671
+ 22256 22206
= 22257 1
+ 21587 22204
+ 22090 22214
+ 22090 1
+ 22206 22261
= 22260 22262
* 142 882
+ 22264 8
+ 22264 1
+ 5 22266
= 22265 22267
all 22268
spec 34 21587 2509
spec 22269 22200 22270
spec 22263 527 22271
+ 21587 22243
+ 671 22206
+ 22090 22274
= 22275 22261
refl 22273
law 22277
subst 22276 22243 22204 22244 22278
+ 22256 1
+ 22090 3978
= 22280 22281
+ 22264 5
+ 22283 1
= 22284 22265
all 22285
spec 23 21587 2509
spec 22286 527 22287
spec 22282 22200 22288
subst 22258 22273 22259 22279 22289
subst 22258 22259 22202 22272 22290
+ 22201 21005
+ 22256 22065
= 22293 22280
refl 22292
law 22295
subst 22294 21005 22200 22246 22296
+ 1 22065
= 22071 22298
= 22070 1
= 22070 3978
refl 22068
law 22302
subst 22301 21128 21587 22124 22303
subst 22300 22210 22201 22219 22304
refl 22069
law 22306
subst 22299 22068 22201 22305 22307
subst 22072 22292 22255 22297 22308
subst 22072 22255 22202 22291 22309
subst 22072 22202 22073 22254 22310
subst 22072 22073 22056 22199 22311
= 22066 22298
refl 22062
law 22314
subst 22313 22061 22068 2509 22315
subst 22067 22069 22056 22312 22316
+ 21637 671
+ 22200 22318
= 1 22066
+ 22318 22200
* 142 849
+ 22322 678
+ 22323 22206
= 22324 1
+ 22200 671
+ 21637 22326
+ 22322 22214
+ 22322 1
+ 22206 22329
= 22328 22330
* 527 882
+ 22332 8
+ 22332 1
+ 5 22334
= 22333 22335
all 22336
spec 34 21637 2509
spec 22337 22200 22338
spec 22331 671 22339
+ 671 22200
+ 21637 22341
+ 678 22206
+ 22322 22343
= 22344 22329
+ 1 678
= 5233 22346
spec 15 671 2509
spec 22347 22200 22348
refl 22342
law 22350
subst 22345 22341 22326 22349 22351
+ 22323 1
+ 22322 5233
= 22353 22354
+ 22332 5
+ 22356 1
= 22357 22333
all 22358
spec 23 21637 2509
spec 22359 671 22360
spec 22355 22200 22361
subst 22325 22342 22327 22352 22362
subst 22325 22327 22319 22340 22363
+ 22318 21005
+ 22323 22065
= 22366 22353
refl 22365
law 22368
subst 22367 21005 22200 22246 22369
= 22064 1
+ 671 21637
spec 22347 21637 22348
= 22064 5233
spec 22122 127 22123
refl 22061
law 22376
subst 22374 22060 21637 22375 22377
subst 22371 22372 22318 22373 22378
subst 22313 22061 22318 22379 22315
subst 22067 22365 22321 22370 22380
subst 22067 22321 22319 22364 22381
subst 22320 22062 22319 22382 22315
+ 22200 21637
+ 671 22384
+ 22206 22322
+ 678 22386
= 22387 1
+ 22200 22372
+ 678 22322
+ 22206 22390
= 22391 22214
refl 22389
law 22393
subst 22392 22372 22318 22373 22394
+ 678 22214
+ 22206 5233
= 22396 22397
+ 849 8
+ 5 5242
= 22399 22400
all 22401
spec 34 671 2509
spec 22402 22200 22403
spec 22398 21637 22404
subst 22388 22389 22319 22395 22405
= 22047 5233
= 22046 1
* 678 1304
* 849 1218
= 22410 1
+ 21005 22060
+ 22065 22063
= 22413 1
+ 22200 22060
+ 22206 22063
= 22416 22214
refl 22415
law 22418
subst 22417 22060 21637 22375 22419
+ 1 22063
= 22413 22421
refl 22412
law 22423
subst 22422 21005 22200 22246 22424
subst 22414 22415 22384 22420 22425
* 849 25
+ 22065 21037
= 22427 22428
spec 22141 5 22142
spec 22429 127 22430
subst 22411 22412 22384 22426 22431
= 22046 21037
refl 22053
law 22434
subst 22433 150 1304 19315 22435
subst 22408 22409 22384 22432 22436
refl 22054
law 22438
subst 22407 22053 22384 22437 22439
subst 22059 22385 22319 22406 22440
subst 22059 22319 22062 22383 22441
subst 22059 22062 22056 22317 22442
mp 22057 22058 22443
intro 22444
mp 22051 22052 22445
intro 22446
mp 22045 2509 22447
intro 22448
gen 22449
mp 22025 2509 22450
intro 22451
dne 22452
mp 22036 2509 22453
intro 22454
gen 22455
mp 22028 2509 22456
intro 22457
dne 22458
mp 22021 2509 22459
intro 22460
gen 22461
mp 1235 2509 22462
intro 22463
dne 22464
mp 22013 2509 22465
intro 22466
gen 22467
mp 1238 2509 22468
intro 22469
dne 22470
intro 22471
intro 22472
gen 22473
gen 22474
gen 22475
gen 22476
mp 1341 22005 22477
intro 22478
+ 5 142
= 824 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 136
imp 1335 22485
+ 5 527
= 184 22487
imp 22488 89
all 22489
imp 22490 89
imp 22491 123
imp 1409 22492
all 22493
spec 1312 17 2509
spec 22494 5 22495
spec 22486 1 22496
mp 1255 22497 2509
= 128 1304
imp 22499 89
all 22500
imp 22501 89
= 824 142
imp 22503 89
all 22504
imp 22505 89
imp 794 4185
imp 22506 22507
spec 5255 17 5256
spec 22508 42 22509
mp 899 22510 2509
spec 22500 1 2509
mp 7083 22512 22147
intro 22513
mp 22502 22511 22514
mp 1308 22498 22515
mp 123 19915 22516
= 7 1221
imp 22518 89
all 22519
imp 22520 89
= 184 22480
imp 22522 89
all 22523
imp 22524 89
imp 22525 123
imp 1328 22526
spec 22494 1 22495
spec 22527 5 22528
+ 17 1219
+ 142 1222
= 22530 22531
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
imp 1335 22538
= 21757 22006
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
imp 1409 22546
all 22547
spec 1267 17 2509
spec 22548 5 22549
spec 22539 1 22550
mp 1255 22551 2509
mp 1264 22529 22552
= 128 1221
imp 22554 89
all 22555
imp 22556 89
= 184 142
imp 22558 89
all 22559
imp 22560 89
imp 794 201
imp 22561 22562
+ 5 17
spec 8486 17 8487
spec 22563 22564 22565
mp 582 22566 2509
= 18 22564
spec 22555 5 2509
spec 21740 5 21741
mp 22568 22569 22570
intro 22571
mp 22557 22567 22572
mp 22521 22553 22573
mp 219 22517 22574
intro 22575
intro 22576
intro 22577
gen 22578
gen 22579
gen 22580
mp 1319 22479 22581
intro 22582
+ 1304 1
= 22584 17
imp 22585 89
all 22586
imp 22587 89
= 824 1218
imp 22589 89
all 22590
imp 22591 89
= 19289 5
imp 22593 89
all 22594
imp 22595 89
imp 22596 4185
imp 22592 22597
spec 5255 42 5256
spec 22598 5 22599
mp 1308 22600 2509
imp 201 22596
imp 1328 22602
+ 17 527
+ 22604 1
= 22605 5
imp 22606 89
all 22607
imp 22608 89
imp 201 22609
imp 1409 22610
all 22611
spec 1302 17 2509
spec 22612 1 22613
spec 22603 5 22614
mp 1264 22615 22552
mp 542 22616 4470
mp 22588 22601 22617
mp 12842 12843 22618
intro 22619
dne 22620
intro 22621
intro 22622
gen 22623
gen 22624
gen 22625
mp 1313 22583 22626
intro 22627
mp 201 4193 2509
+ 3893 1
= 22630 17
imp 22631 89
all 22632
imp 22633 89
= 174 17
imp 22635 89
all 22636
imp 22637 89
= 22630 150
imp 22639 89
all 22640
imp 22641 89
= 3927 148
imp 22643 89
all 22644
imp 22645 89
= 149 5
imp 22647 89
all 22648
imp 22649 89
= 3927 5
imp 22651 89
all 22652
imp 22653 89
imp 22650 22654
imp 22646 22655
+ 527 671
+ 22657 1
= 22658 17
imp 22659 89
all 22660
imp 22661 89
= 22658 5
imp 22663 89
all 22664
imp 22665 89
imp 123 22666
imp 22662 22667
all 22668
spec 140 1221 2509
spec 22669 25 22670
spec 22656 5 22671
= 128 127
imp 22673 89
all 22674
imp 22675 89
= 143 142
imp 22677 89
all 22678
imp 22679 89
= 3927 19391
imp 22681 89
all 22682
imp 22683 89
imp 2803 22684
imp 22680 22685
= 2799 527
imp 22687 89
all 22688
imp 22689 89
+ 527 17
+ 22691 1
= 22692 634
imp 22693 89
all 22694
imp 22695 89
imp 123 22696
imp 22690 22697
all 22698
= 3978 127
imp 22700 89
all 22701
imp 22702 89
+ 671 17
+ 22704 1
= 22705 150
imp 22706 89
all 22707
imp 22708 89
imp 123 22709
imp 22703 22710
all 22711
all 22712
spec 159 17 2509
spec 22713 17 22714
spec 22699 127 22715
spec 22686 1 22716
spec 107 17 2509
mp 22676 22717 22718
imp 207 2803
imp 18755 22720
spec 1119 127 2509
spec 22721 1 22722
+ 148 1222
= 1231 22724
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
imp 22731 8722
imp 8722 22731
imp 22733 89
imp 22732 22734
+ 22691 1392
= 1391 22736
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 18755
imp 18755 22743
imp 22745 89
imp 22744 22746
imp 22747 89
+ 1277 21007
= 21765 22749
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
imp 22756 18765
imp 18765 22756
imp 22758 89
imp 22757 22759
imp 22760 89
all 22761
spec 1292 127 2509
spec 22762 17 22763
spec 22748 1 22764
mp 22732 2509 2509
intro 22766
intro 22767
mp 22735 22765 22768
intro 22769
dne 22770
= 1 150
refl 25
law 22773
subst 22772 25 5 2509 22774
subst 21843 5 25 22775 2509
mp 22731 22771 22776
mp 8722 22723 22777
mp 207 22778 2509
mp 794 22719 22779
mp 22642 22672 22780
= 150 1
imp 22782 22650
spec 125 25 2509
spec 22783 5 22784
mp 120 22785 2509
mp 22638 22781 22786
intro 22787
imp 4449 89
imp 2981 22789
spec 204 17 2509
spec 22790 5 22791
mp 2969 22792 2509
= 3995 1
= 3995 128
refl 3583
law 22796
subst 22795 0 1 19949 22797
subst 22794 25 5 2509 22798
= 1 3995
subst 22800 3583 17 3585 22797
subst 4449 3583 5 22799 22801
mp 37 22793 22802
intro 22803
mp 207 22788 22804
mp 22634 2509 22805
intro 22806
gen 22807
mp 122 22629 22808
intro 22809
dne 22810
intro 22811
intro 22812
gen 22813
gen 22814
gen 22815
mp 1303 22628 22816
intro 22817
+ 0 1247
= 1256 22819
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
+ 0 1222
= 22530 22827
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22834 8722
spec 1216 17 2509
spec 22835 1 22836
+ 1277 1245
+ 3995 1247
= 22838 22839
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
+ 1221 1219
+ 3583 1222
= 22847 22848
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
= 1320 22827
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22855 22862
+ 1218 1390
+ 1221 1392
= 22864 22865
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
all 22870
imp 22871 89
= 21263 22006
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22872 22879
all 22880
+ 1218 21005
+ 1221 21007
= 22882 22883
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
all 22888
imp 22889 89
imp 22890 21166
all 22891
all 22892
spec 1243 17 2509
spec 22893 1 22894
spec 22881 0 22895
spec 22863 5 22896
+ 3884 1219
= 22898 1321
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
= 1 3583
refl 8084
law 22907
subst 22906 8084 5 8089 22908
refl 8
law 22910
spec 22539 8 22550
mp 1285 22912 2509
subst 22538 8 8 22911 22913
subst 22905 5 8084 22909 22914
mp 22846 22897 22915
mp 22826 22837 22916
intro 22917
mp 1286 2509 22918
= 22838 1257
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
all 22924
imp 22925 89
+ 3884 1222
= 22530 22927
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
imp 22905 22934
spec 22548 8 22549
spec 22935 5 22936
+ 3997 1222
= 22530 22938
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22862 22855
imp 22879 22872
all 22947
imp 21166 22890
all 22949
all 22950
spec 1272 17 2509
spec 22951 1 22952
spec 22948 0 22953
spec 22946 5 22954
imp 8722 22834
spec 1275 17 2509
spec 22956 1 22957
mp 1195 22958 2509
mp 22826 22955 22959
subst 22945 8 8 22911 22960
subst 22905 8084 5 8089 22961
mp 22926 22937 22962
intro 22963
mp 1287 22919 22964
intro 22965
gen 22966
gen 22967
gen 22968
mp 1293 22818 22969
intro 22970
= 1246 22819
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
+ 17 21942
= 22979 1207
imp 22980 89
all 22981
imp 22982 89
spec 22976 0 2509
+ 5 21950
+ 0 70
= 22985 22986
spec 22981 1 2509
= 22979 1
= 163 1
+ 0 163
= 1 22991
= 22991 1
+ 0 7824
spec 3 7824 2509
= 22991 2
refl 22986
law 22997
subst 22996 70 7824 19383 22998
subst 22993 22994 7824 22995 22999
subst 22992 22986 7824 23000 22998
subst 22990 7824 22986 23001 19383
= 1 163
refl 70
law 23004
subst 23003 70 5 2509 23005
subst 3520 70 22986 23002 23006
= 22979 25
refl 22985
law 23009
subst 23008 21950 0 21973 23010
subst 22989 8084 5 8089 23011
subst 22989 5 22986 23007 23012
mp 22987 22988 23013
intro 23014
mp 22983 22984 23015
intro 23016
mp 22978 2509 23017
intro 23018
gen 23019
mp 1109 2509 23020
intro 23021
dne 23022
intro 23023
gen 23024
gen 23025
mp 1276 22971 23026
intro 23027
+ 19353 1390
+ 3893 1392
= 23029 23030
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
all 23035
imp 23036 89
+ 142 671
+ 23038 21005
+ 3900 21007
= 23039 23040
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
+ 19353 21109
= 23048 23030
imp 23049 89
all 23050
imp 23051 89
spec 23045 5 2509
spec 23050 1 2509
= 23048 1
+ 17 1231
+ 127 21259
= 23057 1
+ 17 1232
+ 127 21263
= 23060 1
+ 19374 1221
+ 3893 1390
= 1 23063
= 23063 1
+ 1221 19374
+ 3893 21295
= 23067 1
+ 17 21331
+ 127 21369
+ 21295 128
= 23070 23071
spec 19427 19374 19428
spec 23072 127 23073
+ 17 21378
+ 142 21295
+ 127 23076
= 23077 128
refl 23075
law 23079
subst 23078 21378 21331 21379 23080
+ 127 143
= 22630 23082
spec 19441 127 19442
spec 23083 19374 23084
subst 23068 23075 23069 23081 23085
subst 23068 23069 23062 23074 23086
= 23063 22630
refl 1223
law 23089
subst 23088 1222 19374 21305 23090
subst 23065 23066 23062 23087 23091
subst 23064 1223 23062 23092 23090
= 23060 128
refl 23059
law 23095
subst 23094 1232 21331 21384 23096
subst 23061 23069 23062 23074 23097
subst 23061 23062 1223 23093 23098
= 23057 128
refl 23056
law 23101
subst 23100 1231 1232 2509 23102
subst 23058 23059 1223 23099 23103
+ 21398 1218
= 1 23057
+ 17 21399
+ 127 21438
+ 21401 128
= 23108 23109
spec 19427 21398 19428
spec 23110 142 23111
subst 23100 1231 21399 21453 23102
subst 23058 23107 23105 23112 23113
subst 23106 23056 23105 23114 23102
+ 1218 21398
+ 19353 21401
= 23117 1
+ 17 21446
+ 527 21401
+ 127 23120
= 23121 128
refl 23119
law 23123
subst 23122 21446 21399 21447 23124
spec 19438 21398 19443
subst 23118 23119 23107 23125 23126
subst 23118 23107 23105 23112 23127
= 23048 19436
refl 1220
law 23130
subst 23129 1219 21398 21449 23131
subst 23055 23116 23105 23128 23132
subst 23055 23105 23056 23115 23133
subst 23055 23056 1223 23104 23134
mp 1224 23054 23135
intro 23136
mp 23052 23053 23137
intro 23138
mp 23047 2509 23139
intro 23140
gen 23141
mp 1235 2509 23142
intro 23143
dne 23144
mp 23037 2509 23145
intro 23146
gen 23147
mp 1238 2509 23148
intro 23149
dne 23150
intro 23151
gen 23152
gen 23153
gen 23154
gen 23155
mp 1273 23028 23156
intro 23157
= 1320 22531
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
= 21263 21791
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
spec 23170 1 2509
= 1248 1246
spec 23160 5 2509
+ 142 20222
= 1 23176
refl 1246
law 23178
subst 23177 1246 1248 2509 23179
mp 23174 23175 23180
intro 23181
mp 23162 23173 23182
intro 23183
mp 23172 2509 23184
intro 23185
gen 23186
mp 1251 2509 23187
intro 23188
dne 23189
mp 23165 2509 23190
intro 23191
gen 23192
mp 1254 2509 23193
intro 23194
dne 23195
intro 23196
gen 23197
gen 23198
gen 23199
mp 1268 23158 23200
intro 23201
= 21259 1393
imp 23203 89
all 23204
imp 23205 89
spec 21106 5 2509
spec 23204 1 2509
= 23056 23059
+ 1 21259
+ 1 21263
= 23210 23211
= 21259 21263
imp 23212 23213
+ 1 22061
= 23215 13
= 22061 5
imp 23216 23217
all 23218
spec 46 1231 2509
spec 23219 1232 23220
spec 23214 17 23221
= 1 23060
subst 23223 23059 23062 23098 23096
subst 23065 23062 23059 23224 23092
subst 23055 1223 23059 23225 2509
= 1 23048
subst 23227 1220 23105 23133 23131
subst 23058 23105 1220 23228 23114
subst 23058 1220 23059 23226 23229
mp 23209 23222 23230
mp 1233 23208 23231
intro 23232
mp 23206 23207 23233
intro 23234
mp 21108 2509 23235
intro 23236
gen 23237
mp 1226 2509 23238
intro 23239
dne 23240
mp 1400 2509 23241
intro 23242
gen 23243
mp 1229 2509 23244
intro 23245
dne 23246
intro 23247
gen 23248
gen 23249
gen 23250
gen 23251
mp 1244 23202 23252
intro 23253
+ 127 161
= 1247 23255
imp 23256 89
all 23257
imp 23258 89
= 1247 161
imp 23260 89
all 23261
imp 23262 89
= 1222 19391
imp 23264 89
all 23265
imp 23266 89
= 1222 142
imp 23268 89
all 23269
imp 23270 89
imp 23267 23271
imp 18755 23272
= 1392 18
imp 23274 89
all 23275
imp 23276 89
imp 23277 18761
imp 18765 23278
all 23279
spec 1204 127 2509
spec 23280 17 23281
spec 23273 163 23282
= 163 163
spec 23261 5 2509
refl 163
law 23286
mp 23284 23285 23287
intro 23288
mp 23263 23283 23289
= 416 1206
spec 23257 1 2509
= 1 23255
refl 1206
law 23294
subst 23293 1206 1207 2509 23295
+ 0 1245
= 1 23297
= 23297 1
+ 0 8203
spec 3 8203 2509
= 23297 2
spec 21551 1 21552
refl 1207
law 23304
subst 23302 416 8203 23303 23305
subst 23299 23300 8203 23301 23306
subst 23298 1207 8203 23307 23305
subst 19848 8203 1207 23308 23303
subst 19848 1207 1206 23296 23309
mp 23291 23292 23310
intro 23311
mp 23259 23290 23312
mp 19846 2509 23313
intro 23314
gen 23315
mp 1210 2509 23316
intro 23317
dne 23318
mp 420 2509 23319
intro 23320
gen 23321
mp 1213 2509 23322
intro 23323
dne 23324
intro 23325
gen 23326
gen 23327
mp 1217 23254 23328
intro 23329
= 416 22564
imp 23331 89
all 23332
imp 23333 89
= 1247 18
imp 23335 89
all 23336
imp 23337 89
imp 23338 8722
imp 18747 23339
= 1222 18
imp 23341 89
all 23342
imp 23343 89
imp 23344 18755
imp 18751 23345
all 23346
spec 1199 17 2509
spec 23347 1 23348
spec 23340 5 23349
mp 1195 23350 2509
spec 7083 1 7084
subst 8722 8 13 23352 2509
mp 23334 23351 23353
intro 23354
intro 23355
gen 23356
gen 23357
gen 23358
mp 1205 23330 23359
intro 23360
= 1247 1277
imp 23362 89
all 23363
+ 3884 1
= 23365 142
imp 23366 89
all 23367
imp 23368 89
subst 1708 17 0 2509 4812
spec 102 142 2509
subst 18765 0 17 23370 23371
intro 23372
= 128 0
imp 23374 89
all 23375
imp 23376 89
spec 1186 17 2509
+ 0 142
= 22630 23379
imp 23380 89
all 23381
imp 23382 89
+ 0 5
= 19439 23384
imp 23385 89
all 23386
imp 23387 89
= 143 0
imp 23389 89
all 23390
imp 23391 89
imp 23388 23392
= 3930 18
imp 23394 89
all 23395
imp 23396 89
imp 23397 2987
all 23398
spec 181 17 2509
spec 23399 0 23400
spec 23393 127 23401
= 23365 23379
imp 23403 89
all 23404
imp 23405 89
= 22630 3884
imp 23407 89
all 23408
imp 23409 89
= 3927 3895
imp 23411 89
all 23412
imp 23413 89
+ 3895 1
= 23415 5
imp 23416 89
all 23417
imp 23418 89
imp 23419 22654
imp 23414 23420
+ 0 127
spec 22669 1277 22670
spec 23421 23422 23423
= 1221 1277
= 3893 1
imp 23426 22654
spec 125 1221 2509
spec 23427 1277 23428
= 1 3884
spec 3990 17 3991
refl 1277
law 23432
subst 23430 1277 1221 23431 23433
mp 23425 23429 23434
mp 23410 23424 23435
= 143 23379
imp 23437 89
all 23438
imp 23439 89
= 23415 527
imp 23441 89
all 23442
imp 23443 89
imp 2803 23419
imp 23444 23445
+ 1872 1
= 23447 17
imp 23448 89
all 23449
imp 23450 89
= 23447 5
imp 23452 89
all 23453
imp 23454 89
imp 123 23455
imp 23451 23456
all 23457
spec 140 1277 2509
spec 23458 127 23459
spec 23446 23422 23460
mp 23369 23461 2509
= 127 23422
imp 4803 2803
spec 125 127 2509
spec 23464 23422 23465
= 1 23379
spec 3 127 2509
refl 23422
law 23469
subst 23467 23422 127 23468 23470
mp 23463 23466 23471
mp 23440 23462 23472
mp 23406 23436 23473
mp 23383 23402 23474
mp 23377 23378 23475
mp 5554 23373 23476
intro 23477
+ 1219 1
= 23479 142
imp 23480 89
all 23481
imp 23482 89
= 23365 1219
imp 23484 89
all 23485
imp 23486 89
= 23415 21109
imp 23488 89
all 23489
imp 23490 89
+ 21109 1
= 23492 5
imp 23493 89
all 23494
imp 23495 89
imp 23496 23419
imp 23491 23497
spec 23458 1247 23459
spec 23498 127 23499
= 1277 1247
= 3884 1
imp 23502 23419
spec 125 1277 2509
spec 23503 1247 23504
= 1 1219
refl 1247
law 23507
subst 23506 1247 1277 2509 23508
mp 23501 23505 23509
mp 23487 23500 23510
= 21724 142
imp 23512 89
all 23513
imp 23514 89
= 23479 20222
imp 23516 89
all 23517
imp 23518 89
= 23492 21284
imp 23520 89
all 23521
imp 23522 89
+ 21284 1
= 23524 5
imp 23525 89
all 23526
imp 23527 89
imp 23528 23496
imp 23523 23529
+ 22060 1
= 23531 17
imp 23532 89
all 23533
imp 23534 89
= 23531 5
imp 23536 89
all 23537
imp 23538 89
imp 123 23539
imp 23535 23540
all 23541
spec 140 1247 2509
spec 23542 1245 23543
spec 23530 127 23544
= 3978 671
imp 23546 89
all 23547
imp 23548 89
= 23492 1390
imp 23550 89
all 23551
imp 23552 89
imp 123 23553
imp 23549 23554
= 5233 678
imp 23556 89
all 23557
imp 23558 89
+ 21128 1
= 23560 21005
imp 23561 89
all 23562
imp 23563 89
imp 123 23564
imp 23559 23565
all 23566
= 5242 127
imp 23568 89
all 23569
imp 23570 89
+ 22065 1
= 23572 163
imp 23573 89
all 23574
imp 23575 89
imp 123 23576
imp 23571 23577
all 23578
all 23579
spec 172 142 2509
spec 23580 142 23581
spec 23567 1 23582
spec 23555 5 23583
spec 107 142 2509
mp 22690 23584 23585
imp 450 442
spec 221 5 2509
spec 23587 1 23588
mp 215 23589 2509
mp 219 23586 23590
mp 23519 23545 23591
= 1245 127
= 20222 1
imp 23594 23528
spec 125 1245 2509
spec 23595 127 23596
mp 23593 23597 2509
mp 23515 23592 23598
mp 23483 23511 23599
mp 23369 23478 23600
mp 20215 2509 23601
intro 23602
= 1392 142
imp 23604 89
all 23605
imp 23606 89
spec 23605 1 2509
= 22531 3884
+ 1 1390
= 23610 3989
= 1390 142
imp 23611 23612
+ 1 21128
= 23614 13
= 21128 5
imp 23615 23616
all 23617
spec 46 1222 2509
spec 23618 127 23619
spec 23613 142 23620
= 1391 1
+ 20222 1222
+ 21284 1390
= 23624 1
* 527 25
* 671 150
= 23627 1
= 23627 1392
refl 23626
law 23630
subst 23629 25 5 2509 23631
subst 23628 1219 3884 2509 23632
= 1 23627
* 671 128
+ 21284 1392
= 23635 23636
* 678 8
+ 21005 21007
= 23638 23639
all 23640
spec 74 527 2509
spec 23641 17 23642
spec 23637 1 23643
subst 23634 23626 23623 23644 23631
subst 23625 23626 3884 23633 23645
= 1391 23610
= 1 21284
refl 20222
law 23649
subst 23648 20222 142 2509 23650
refl 22531
law 23652
subst 23647 142 20222 23651 23653
subst 23622 23623 3884 23646 23654
mp 23609 23621 23655
mp 20212 23608 23656
intro 23657
mp 23607 2509 23658
intro 23659
gen 23660
mp 122 2509 23661
intro 23662
dne 23663
mp 20215 2509 23664
intro 23665
mp 215 23603 23666
intro 23667
dne 23668
mp 20215 2509 23669
intro 23670
gen 23671
mp 23364 2509 23672
intro 23673
dne 23674
mp 18747 2509 23675
intro 23676
gen 23677
mp 419 2509 23678
intro 23679
dne 23680
intro 23681
intro 23682
gen 23683
gen 23684
gen 23685
mp 1200 23361 23686
intro 23687
mp 1185 4296 2509
mp 112 23689 4301
intro 23690
gen 23691
mp 1187 23688 23692
intro 23693
mp 407 6883 2509
+ 163 1
= 23696 142
imp 23697 89
imp 8610 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
subst 278 5 208 2509 4473
+ 1062 5
= 23708 142
imp 23709 89
all 23710
imp 23711 89
imp 23712 89
imp 8463 23713
imp 23714 89
imp 23715 89
all 23716
spec 478 1 2509
spec 477 17 23718
= 7 720
imp 23720 89
all 23721
imp 23722 89
+ 1807 1
= 23724 527
imp 23725 89
imp 23723 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
= 7 722
imp 23735 89
all 23736
imp 23737 89
+ 727 1
= 23739 671
imp 23740 89
imp 23738 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
spec 23747 1 2509
imp 745 23710
imp 23751 89
spec 23729 5 2509
mp 745 2509 2509
mp 23709 23754 2509
intro 23755
mp 23752 23753 23756
intro 23757
mp 23731 23750 23758
intro 23759
mp 23749 2509 23760
intro 23761
gen 23762
mp 23711 2509 23763
intro 23764
dne 23765
intro 23766
mp 23712 2509 2509
intro 23768
intro 23769
mp 23714 2509 23770
intro 23771
dne 23772
mp 23712 23767 23773
intro 23774
mp 8463 2509 2509
intro 23776
intro 23777
mp 23714 2509 23778
intro 23779
dne 23780
mp 8463 23775 23781
intro 23782
mp 23715 23783 2509
mp 23734 2509 23784
intro 23785
gen 23786
mp 23717 23719 23787
intro 23788
dne 23789
subst 8928 208 5 23707 23790
mp 23706 2509 23791
intro 23792
gen 23793
mp 211 23695 23794
intro 23795
dne 23796
intro 23797
gen 23798
gen 23799
mp 1181 23694 23800
intro 23801
spec 1131 1 2509
mp 1079 23803 2509
mp 1087 23804 2509
imp 8610 273
imp 23806 89
imp 23807 89
imp 22561 23808
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 21686 654
imp 23817 89
imp 23818 89
imp 670 23819
imp 23820 89
imp 23821 89
all 23822
imp 23823 89
imp 23824 89
all 23825
imp 23826 89
imp 8610 8644
imp 23828 89
imp 23829 89
imp 22506 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
spec 23825 5 2509
spec 23833 1 2509
+ 233 1
= 23838 127
imp 23839 89
all 23840
imp 23841 89
= 7 233
imp 23843 89
all 23844
imp 23845 89
= 184 5088
imp 23847 89
all 23848
imp 23849 89
+ 5088 1
= 23851 5
imp 23852 89
all 23853
imp 23854 89
imp 23855 201
imp 23850 23856
s 55
spec 8486 23858 8487
spec 23857 17 23859
= 208 23858
imp 4194 201
spec 125 208 2509
spec 23862 23858 23863
= 1 233
= 233 1
spec 15 1 2509
spec 14 51 23867
= 1 7078
= 7078 1
s 8571
= 8085 208
add0 1
law 23873
refl 23871
law 23875
subst 23872 8571 1 23874 23876
addS 1 0
law 23878
subst 23870 23871 208 23877 23879
refl 7189
law 23881
subst 23869 7189 208 23880 23882
= 233 208
refl 23858
law 23885
subst 23884 55 1 19405 23886
subst 23866 208 7189 23883 23887
subst 23866 7189 231 23868 23888
subst 23865 23858 231 23889 23886
subst 4194 7189 231 23868 23883
subst 4194 231 23858 23890 23891
mp 23861 23864 23892
mp 23846 23860 23893
all 1170
imp 23895 89
= 23838 69
imp 23897 89
all 23898
imp 23899 89
= 23851 511
imp 23901 89
all 23902
imp 23903 89
+ 511 1
= 23905 5
imp 23906 89
all 23907
imp 23908 89
imp 23909 23855
imp 23904 23910
+ 5582 1
= 23912 17
imp 23913 89
all 23914
imp 23915 89
= 23912 5
imp 23917 89
all 23918
imp 23919 89
imp 123 23920
imp 23916 23921
all 23922
spec 140 23858 2509
spec 23923 59 23924
spec 23911 17 23925
= 23851 163
imp 23927 89
all 23928
imp 23929 89
imp 123 23930
imp 403 23931
imp 1707 23932
= 23851 1245
imp 23934 89
all 23935
imp 23936 89
imp 123 23937
imp 403 23938
imp 4063 23939
all 23940
all 23933
all 23942
spec 1148 51 2509
spec 23943 5 23944
spec 23941 1 23945
spec 23933 1 23946
mp 271 23947 2509
spec 1115 1 2509
spec 1114 17 23949
= 64 17
spec 273 5 2509
= 8653 1
= 70 7824
spec 66 5 2509
spec 23954 1 23955
subst 8626 59 64 23956 8628
subst 23953 59 17 2509 23957
mp 23951 23952 23958
intro 23959
mp 275 23950 23960
spec 10348 17 10349
spec 8372 17 8377
mp 8370 23963 8379
mp 1707 23964 2509
mp 652 23962 23965
mp 12412 23966 23370
intro 23967
mp 8933 23961 23968
mp 206 23969 9172
intro 23970
mp 9164 9169 23971
mp 407 23948 23972
spec 107 1 2509
mp 107 23973 23974
mp 23900 23926 23975
= 69 1
imp 23977 23909
spec 125 59 2509
spec 23978 17 23979
mp 443 23980 2509
mp 23896 23976 23981
mp 23842 23894 23982
mp 582 2509 23983
mp 443 23984 2509
intro 23985
mp 1151 8807 23986
intro 23987
mp 1154 23837 23988
intro 23989
mp 23835 23836 23990
intro 23991
mp 23827 2509 23992
intro 23993
gen 23994
mp 445 2509 23995
intro 23996
dne 23997
intro 23998
mp 542 2509 2509
intro 24000
intro 24001
mp 1122 2509 24002
intro 24003
dne 24004
mp 542 23999 24005
intro 24006
mp 1122 2509 8383
intro 24008
dne 24009
mp 1079 24007 24010
intro 24011
mp 1123 2509 2509
intro 24013
intro 24014
mp 1125 2509 24015
intro 24016
dne 24017
mp 1123 24012 24018
intro 24019
mp 1125 2509 8684
intro 24021
dne 24022
mp 446 24020 24023
intro 24024
mp 1126 24025 2509
mp 23816 2509 24026
intro 24027
gen 24028
mp 1128 23805 24029
intro 24030
dne 24031
intro 24032
mp 1161 2509 24033
imp 284 89
imp 1714 89
spec 204 1 2509
spec 203 17 24037
mp 582 24038 2509
= 64 5
= 5 17
imp 4185 6325
spec 204 5 2509
spec 24042 17 24043
mp 899 24044 2509
= 5 51
imp 24046 89
mp 1711 2509 2509
intro 24048
intro 24049
mp 1713 2509 24050
intro 24051
dne 24052
spec 1710 5 24053
spec 8644 1 2509
mp 443 24055 2509
intro 24056
mp 8646 24054 24057
mp 24047 24058 2509
mp 24041 24045 24059
intro 24060
dne 24061
subst 278 5 51 24062 4473
subst 24040 51 5 24063 19405
subst 8626 59 1 24064 8628
subst 119 59 17 2509 24065
mp 278 24039 24066
intro 24067
intro 24068
mp 443 24069 8788
intro 24070
mp 582 24071 8796
intro 24072
mp 1151 24073 8804
intro 24074
mp 899 24075 8812
intro 24076
mp 1154 24077 2509
mp 24036 2509 24078
intro 24079
gen 24080
mp 1156 2509 24081
intro 24082
dne 24083
mp 24035 2509 24084
intro 24085
gen 24086
mp 1159 2509 24087
intro 24088
dne 24089
intro 24090
mp 1162 24034 24091
intro 24092
intro 24093
gen 24094
mp 1167 23802 24095
intro 24096
* 720 17
+ 24098 1
= 24099 163
imp 24100 89
all 24101
imp 24102 89
= 1138 24098
imp 24104 89
all 24105
imp 24106 89
s 1410
+ 24108 1
* 722 127
= 24109 24110
imp 24111 89
all 24112
imp 24113 89
+ 24110 1
= 24115 5
imp 24116 89
all 24117
imp 24118 89
= 24109 5
imp 24120 89
all 24121
imp 24122 89
imp 24119 24123
imp 24114 24124
s 21004
+ 24126 1
= 24127 17
imp 24128 89
all 24129
imp 24130 89
= 24127 5
imp 24132 89
all 24133
imp 24134 89
imp 123 24135
imp 24131 24136
all 24137
s 163
spec 140 24139 2509
spec 24138 1807 24140
spec 24125 70 24141
+ 161 51
+ 24143 1
= 24144 24098
imp 24145 89
all 24146
imp 24147 89
= 1138 24143
imp 24149 89
all 24150
imp 24151 89
+ 1410 51
= 24109 24153
imp 24154 89
all 24155
imp 24156 89
+ 24153 1
= 24158 5
imp 24159 89
all 24160
imp 24161 89
imp 24162 24123
imp 24157 24163
+ 163 51
spec 24138 24165 24140
spec 24164 1807 24166
= 24139 24165
= 1137 1
imp 24169 24123
spec 125 24139 2509
spec 24170 24165 24171
+ 51 19370
= 1 24143
= 24143 1
+ 19370 51
+ 1374 1
+ 1 1374
= 24177 24178
spec 15 19370 2509
spec 24179 51 24180
= 24143 7189
spec 21551 5 21552
refl 24165
law 24184
subst 24182 163 19370 24183 24185
subst 24175 24176 24173 24181 24186
subst 24174 24165 24173 24187 24185
s 19370
+ 1374 51
= 1 24190
= 24190 1
+ 19370 0
s 24193
+ 1374 0
s 24195
= 24196 208
add0 19370
law 24198
refl 24194
law 24200
subst 24197 24193 19370 24199 24201
addS 19370 0
law 24203
subst 24192 24194 24189 24202 24204
refl 24176
law 24206
subst 24191 24176 24189 24205 24207
= 1137 208
refl 24139
law 24210
subst 24209 163 19370 24183 24211
subst 24169 24189 24176 24208 24212
subst 24169 24176 24173 24181 24213
subst 24169 24173 24165 24188 24214
mp 24168 24172 24215
mp 24152 24167 24216
+ 161 17
+ 24218 1
= 24219 24098
imp 24220 89
all 24221
imp 24222 89
= 24144 24218
imp 24224 89
all 24225
imp 24226 89
+ 1410 127
= 24158 24228
imp 24229 89
all 24230
imp 24231 89
+ 24228 1
= 24233 5
imp 24234 89
all 24235
imp 24236 89
imp 24237 24162
imp 24232 24238
+ 21004 51
+ 24240 1
= 24241 17
imp 24242 89
all 24243
imp 24244 89
= 24241 5
imp 24246 89
all 24247
imp 24248 89
imp 123 24249
imp 24245 24250
all 24251
+ 163 5
spec 140 24165 2509
spec 24252 24253 24254
spec 24239 1807 24255
= 162 161
imp 24257 89
all 24258
imp 24259 89
+ 1410 1
= 24261 1410
imp 24262 89
all 24263
imp 24264 89
+ 1410 5
= 24158 24266
imp 24267 89
all 24268
imp 24269 89
imp 407 24270
imp 24265 24271
+ 21004 1
= 24273 21004
imp 24274 89
all 24275
imp 24276 89
+ 21004 17
+ 24278 1
+ 21004 5
= 24279 24280
imp 24281 89
all 24282
imp 24283 89
imp 123 24284
imp 24277 24285
all 24286
+ 21034 1
= 24288 127
imp 24289 89
all 24290
imp 24291 89
+ 21034 17
+ 24293 1
= 24294 150
imp 24295 89
all 24296
imp 24297 89
imp 123 24298
imp 24292 24299
all 24300
all 24301
spec 159 163 2509
spec 24302 163 24303
spec 24287 51 24304
spec 24272 5 24305
spec 107 163 2509
mp 24260 24306 24307
mp 403 24308 2509
mp 24227 24256 24309
= 24253 1807
= 24218 1
imp 24312 24237
spec 125 24253 2509
spec 24313 1807 24314
+ 5 19370
= 1 24098
= 24098 1
* 3964 5
* 3903 17
= 24320 1
+ 232 163
+ 5087 161
= 24323 1
+ 5 163
+ 17 161
= 24326 25
refl 24325
law 24328
subst 24327 163 19370 24183 24329
+ 1 161
= 24323 24331
refl 24322
law 24333
subst 24332 232 5 7743 24334
subst 24324 24325 24316 24330 24335
* 3903 1
+ 55 1247
= 24337 24338
spec 7759 127 7760
spec 24339 5 24340
subst 24321 24322 24316 24336 24341
= 24098 7824
refl 1807
law 24344
subst 24343 461 3964 4011 24345
subst 24318 24319 24316 24342 24346
subst 24317 1807 24316 24347 24345
+ 19370 5
spec 24179 5 24180
= 24218 42
refl 24253
law 24352
subst 24351 163 19370 24183 24353
subst 24312 24349 24316 24350 24354
subst 24312 24316 1807 24348 24355
mp 24311 24315 24356
mp 24223 24310 24357
mp 24148 24217 24358
mp 24107 24142 24359
= 2804 142
imp 24361 89
all 24362
imp 24363 89
= 24115 1245
imp 24365 89
all 24366
imp 24367 89
imp 136 24368
imp 24364 24369
= 2812 527
imp 24371 89
all 24372
imp 24373 89
* 932 17
+ 24375 1
= 24376 1219
imp 24377 89
all 24378
imp 24379 89
imp 123 24380
imp 24374 24381
all 24382
= 2837 127
imp 24384 89
all 24385
imp 24386 89
* 1757 17
+ 24388 1
= 24389 163
imp 24390 89
all 24391
imp 24392 89
imp 123 24393
imp 24387 24394
all 24395
all 24396
spec 172 461 2509
spec 24397 17 24398
spec 24383 5 24399
spec 24370 1 24400
mp 1136 24401 2509
mp 123 24402 2509
mp 24103 24360 24403
intro 24404
intro 24405
intro 24406
gen 24407
gen 24408
gen 24409
gen 24410
mp 1149 24097 24411
intro 24412
spec 1099 1 2509
mp 1079 24414 2509
mp 1087 24415 2509
imp 582 89
imp 1079 24417
imp 24418 89
imp 24419 89
imp 275 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
spec 24423 1 2509
spec 1114 5 23949
mp 446 24427 2509
= 0 5
spec 10348 5 10349
spec 8372 5 8377
mp 8370 24431 8379
mp 271 24432 2509
mp 403 24430 24433
mp 24429 24434 19930
intro 24435
mp 1112 24428 24436
mp 206 24437 9172
intro 24438
mp 9164 9169 24439
mp 407 9148 24440
mp 9144 24441 9154
mp 1079 2509 24442
spec 225 1 2509
spec 224 5 24444
mp 1112 19925 24436
mp 219 24445 24446
mp 1088 24447 2509
mp 542 24443 24448
intro 24449
mp 1123 8682 24450
intro 24451
mp 1126 24426 24452
intro 24453
intro 24454
mp 1088 2509 2509
intro 24456
intro 24457
mp 1090 2509 24458
intro 24459
dne 24460
mp 1088 24455 24461
intro 24462
mp 277 2509 2509
intro 24464
intro 24465
mp 1090 2509 24466
intro 24467
dne 24468
mp 277 24463 24469
intro 24470
mp 1091 2509 2509
intro 24472
intro 24473
mp 1093 2509 24474
intro 24475
dne 24476
mp 1091 24471 24477
intro 24478
mp 1093 2509 8684
intro 24480
dne 24481
mp 446 24479 24482
intro 24483
mp 1094 24484 2509
mp 24425 2509 24485
intro 24486
gen 24487
mp 1096 24416 24488
intro 24489
dne 24490
intro 24491
intro 24492
gen 24493
mp 1132 24413 24494
intro 24495
= 23696 17
imp 24497 89
all 24498
imp 24499 89
= 128 163
imp 24501 89
all 24502
imp 24503 89
= 143 161
imp 24505 89
all 24506
imp 24507 89
= 162 5
imp 24509 89
all 24510
imp 24511 89
imp 24512 794
imp 24508 24513
spec 2990 70 2991
spec 24514 5 24515
= 143 1245
imp 24517 89
all 24518
imp 24519 89
imp 407 24520
spec 437 17 2509
spec 24521 1 24522
mp 407 24523 9175
mp 24504 24516 24524
imp 22990 24512
spec 125 70 2509
spec 24526 5 24527
mp 1107 24528 2509
mp 24500 24525 24529
intro 24530
= 163 416
subst 24532 1 0 2509 23005
subst 22990 21950 0 21973 24533
subst 3520 70 0 24534 23006
mp 1111 2509 24535
intro 24536
mp 207 24531 24537
mp 132 2509 24538
intro 24539
gen 24540
mp 1109 2509 24541
intro 24542
dne 24543
intro 24544
intro 24545
gen 24546
gen 24547
mp 1120 24496 24548
intro 24549
mp 206 2509 19954
intro 24551
intro 24552
intro 24553
gen 24554
gen 24555
mp 1116 24550 24556
intro 24557
spec 49 1 2509
* 0 5
= 1 24560
refl 48
law 24562
subst 24561 48 5 2509 24563
subst 3520 48 0 24559 24564
mp 1111 2509 24565
intro 24566
gen 24567
mp 1103 2509 24568
intro 24569
dne 24570
intro 24571
gen 24572
mp 1106 24558 24573
intro 24574
imp 278 89
imp 24576 89
imp 277 24577
imp 24578 89
imp 24579 89
imp 275 24580
imp 24581 89
imp 24582 89
all 24583
imp 24584 89
spec 24583 1 2509
mp 1088 24464 2509
intro 24587
mp 1091 8682 24588
intro 24589
mp 1094 24586 24590
intro 24591
mp 24585 2509 24592
intro 24593
dne 24594
intro 24595
intro 24596
gen 24597
mp 1083 8381 24598
intro 24599
mp 1086 2509 24600
intro 24601
dne 24602
intro 24603
intro 24604
gen 24605
mp 1100 24575 24606
intro 24607
imp 1027 407
all 24609
imp 1074 24610
all 24611
imp 1001 407
all 24613
ind 1074
spec 398 0 2509
subst 407 51 1 19618 24616
intro 24617
gen 24618
mp 24614 24615 24619
= 5 466
imp 24621 89
imp 18740 24622
imp 24623 89
imp 24624 89
all 24625
imp 24626 89
imp 19593 24627
spec 1071 5 2509
spec 24628 1 24629
mp 1027 24630 2509
subst 278 5 1062 2509 4473
= 231 461
imp 24633 89
all 24634
imp 24635 89
= 231 720
imp 24637 89
all 24638
imp 24639 89
= 231 727
imp 24641 89
all 24642
imp 24643 89
imp 407 24644
imp 24640 24645
spec 414 183 2509
spec 24646 1 24647
spec 398 17 2509
mp 24636 24648 24649
imp 18740 407
spec 24651 1 2509
mp 1061 24652 2509
mp 407 24650 24653
subst 407 1062 5 24632 24654
intro 24655
mp 1063 2509 2509
intro 24657
intro 24658
mp 1065 2509 24659
intro 24660
dne 24661
mp 1063 24656 24662
intro 24663
mp 1061 2509 2509
intro 24665
intro 24666
mp 1065 2509 24667
intro 24668
dne 24669
mp 1061 24664 24670
intro 24671
mp 1066 24672 2509
mp 403 2509 24673
intro 24674
gen 24675
mp 1068 24631 24676
intro 24677
dne 24678
intro 24679
gen 24680
intro 24681
gen 24682
mp 24612 24620 24683
mp 1075 24608 24684
intro 24685
imp 19632 89
= 127 730
imp 24688 89
imp 8363 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
= 142 19689
imp 24695 89
imp 18941 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
spec 24699 1 2509
= 142 356
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
imp 355 24707
imp 24708 89
= 671 371
imp 24710 89
all 24711
imp 24712 89
imp 24713 89
imp 370 24714
imp 24715 89
imp 5041 24716
imp 1558 24717
all 24718
all 24719
imp 24720 5077
imp 24721 89
imp 24722 89
imp 24709 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
spec 8361 17 2509
= 267 5088
imp 24730 89
all 24731
imp 24732 89
+ 5093 51
= 127 24734
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
imp 24733 24739
imp 24740 89
= 366 5103
imp 24742 89
all 24743
imp 24744 89
+ 5108 364
= 527 24746
imp 24747 89
all 24748
imp 24749 89
imp 24750 89
imp 24745 24751
imp 24752 89
imp 906 24753
imp 1031 24754
all 24755
all 24756
imp 24757 4999
imp 24758 89
imp 24759 89
imp 24741 24760
imp 24761 89
spec 24726 5 2509
mp 24741 2509 2509
+ 1808 1
= 24765 5163
imp 24766 89
all 24767
imp 24768 89
+ 5168 1807
= 671 24770
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
imp 24769 24775
imp 24776 89
imp 5161 24777
imp 5148 24778
= 366 5197
imp 24780 89
all 24781
imp 24782 89
+ 5202 364
= 678 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
imp 24783 24789
imp 24790 89
imp 687 24791
imp 4094 24792
all 24793
spec 24794 5 2509
spec 24779 1 24795
mp 1761 24796 5261
mp 906 24797 2509
intro 24798
intro 24799
gen 24800
gen 24801
mp 24757 2509 24802
mp 4998 24803 2509
intro 24804
mp 24759 24764 24805
intro 24806
mp 24762 24763 24807
intro 24808
mp 24728 24729 24809
intro 24810
mp 8363 2509 24811
+ 1036 1
= 24813 5279
imp 24814 89
all 24815
imp 24816 89
+ 5284 1035
= 127 24818
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
imp 24817 24823
imp 24824 89
spec 5333 730 5402
mp 5304 24826 2509
+ 1563 1
= 24828 5306
imp 24829 89
all 24830
imp 24831 89
+ 5311 1562
= 142 24833
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
imp 24832 24838
imp 24839 89
imp 5443 24840
imp 5428 24841
imp 1761 24754
all 24843
spec 24844 142 2509
spec 24842 1 24845
mp 5424 24846 5467
mp 4998 24847 2509
mp 24825 24827 24848
mp 24688 24812 24849
intro 24850
mp 24691 24702 24851
intro 24852
mp 24701 2509 24853
intro 24854
gen 24855
mp 5000 5014 24856
intro 24857
dne 24858
intro 24859
mp 1017 2509 5506
intro 24861
dne 24862
mp 1015 24860 24863
intro 24864
mp 939 2509 2509
intro 24866
intro 24867
mp 1017 2509 24868
intro 24869
dne 24870
mp 939 24865 24871
intro 24872
mp 1018 2509 2509
intro 24874
intro 24875
mp 1020 2509 24876
intro 24877
dne 24878
mp 1018 24873 24879
intro 24880
mp 363 2509 2509
intro 24882
intro 24883
mp 1020 2509 24884
intro 24885
dne 24886
mp 363 24881 24887
intro 24888
mp 1021 24889 2509
mp 24694 2509 24890
intro 24891
gen 24892
mp 1023 2509 24893
intro 24894
dne 24895
mp 24687 2509 24896
intro 24897
gen 24898
mp 1026 2509 24899
intro 24900
dne 24901
intro 24902
gen 24903
gen 24904
mp 1072 24686 24905
intro 24906
spec 5580 51 5633
mp 989 24908 2509
mp 363 24909 2509
intro 24910
mp 991 2509 5640
intro 24912
dne 24913
mp 989 24911 24914
intro 24915
mp 382 2509 2509
intro 24917
intro 24918
mp 991 2509 24919
intro 24920
dne 24921
mp 382 24916 24922
intro 24923
mp 992 2509 2509
intro 24925
intro 24926
mp 994 2509 24927
intro 24928
dne 24929
mp 992 24924 24930
intro 24931
mp 994 2509 24884
intro 24933
dne 24934
mp 363 24932 24935
intro 24936
mp 995 24937 2509
mp 8934 2509 24938
intro 24939
gen 24940
mp 997 2509 24941
intro 24942
dne 24943
mp 24046 2509 24944
intro 24945
gen 24946
mp 1000 2509 24947
intro 24948
dne 24949
intro 24950
gen 24951
mp 1003 24907 24952
intro 24953
imp 1027 89
all 24955
imp 24956 89
imp 976 24957
all 24958
imp 1001 89
all 24960
imp 24961 89
ind 976
spec 24960 51 2509
mp 394 24964 2509
intro 24965
mp 24962 24963 24966
imp 19593 89
all 24968
imp 24969 89
spec 24968 58 2509
s 24110
+ 24972 1
= 24973 1767
imp 24974 89
all 24975
imp 24976 89
+ 1772 24110
= 17 24978
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
imp 24977 24983
imp 24984 89
imp 24985 89
imp 19571 24986
imp 24987 89
imp 24988 89
imp 363 24989
imp 24990 89
imp 24991 89
all 24992
imp 24993 89
imp 24994 89
all 24995
imp 24996 89
imp 1061 24997
spec 972 5 2509
spec 24998 1 24999
mp 931 25000 2509
mp 970 24971 25001
intro 25002
mp 24970 2509 25003
intro 25004
gen 25005
mp 975 2509 25006
intro 25007
dne 25008
intro 25009
gen 25010
mp 24959 24967 25011
mp 977 24954 25012
intro 25013
* 722 142
s 25015
+ 25016 1
= 25017 1767
imp 25018 89
all 25019
imp 25020 89
+ 1772 25015
= 17 25022
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
imp 25021 25027
imp 25028 89
imp 25029 89
imp 19571 25030
imp 25031 89
imp 25032 89
imp 363 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
* 932 527
s 25042
+ 25043 1
= 25044 2727
imp 25045 89
all 25046
imp 25047 89
+ 2732 25042
= 17 25049
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 25048 25054
imp 25055 89
imp 25056 89
imp 19635 25057
imp 25058 89
imp 25059 89
imp 363 25060
imp 25061 89
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
all 25066
imp 25067 89
imp 25056 5770
imp 25069 89
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
all 25074
* 461 17
spec 5790 25076 5815
* 1757 671
s 25078
+ 25079 1
= 25080 4099
imp 25081 89
all 25082
imp 25083 89
+ 4104 25078
= 17 25085
imp 25086 89
all 25087
imp 25088 89
imp 25089 89
imp 25084 25090
imp 25091 89
imp 25092 89
imp 19677 25093
imp 25094 89
imp 25095 89
imp 363 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 4355 379
all 25105
all 25106
* 2718 678
s 25108
+ 25109 1
= 25110 4360
imp 25111 89
all 25112
imp 25113 89
+ 4365 25108
= 17 25115
imp 25116 89
all 25117
imp 25118 89
imp 25119 89
imp 25114 25120
imp 25121 89
imp 25122 89
imp 25107 25123
imp 25124 89
imp 25125 89
imp 363 25126
imp 25127 89
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
= 127 356
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 355 25139
imp 25140 89
= 527 371
imp 25142 89
all 25143
imp 25144 89
imp 25145 89
imp 370 25146
imp 25147 89
imp 5007 25148
imp 4094 25149
all 25150
all 25151
= 127 25085
imp 25153 89
all 25154
imp 25155 89
imp 25156 89
imp 25084 25157
imp 25158 89
imp 25159 89
imp 25152 25160
imp 25161 89
imp 25162 89
imp 25141 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
spec 25132 5 2509
spec 25166 1 2509
= 267 5582
imp 25171 89
all 25172
imp 25173 89
+ 5587 51
= 142 25175
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
imp 25174 25180
imp 25181 89
spec 5954 51 5955
mp 5933 25183 5957
mp 25182 25184 2509
mp 363 2509 25185
= 366 5964
imp 25187 89
all 25188
imp 25189 89
+ 5969 364
= 671 25191
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
imp 25190 25196
imp 25197 89
spec 6018 58 6022
mp 5982 25199 6031
= 24765 5988
imp 25201 89
all 25202
imp 25203 89
+ 5993 1807
= 678 25205
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 25204 25210
imp 25211 89
imp 6067 25212
imp 6052 25213
= 366 6088
imp 25215 89
all 25216
imp 25217 89
+ 6093 364
= 849 25219
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 25218 25224
imp 25225 89
imp 858 25226
imp 2929 25227
all 25228
spec 25229 5 2509
spec 25214 1 25230
mp 1558 25231 2509
mp 5765 25232 6295
mp 25198 25200 25233
intro 25234
mp 1558 25235 6339
mp 378 2509 25236
intro 25237
* 6 17
s 25239
+ 25240 1
= 25241 6344
imp 25242 89
all 25243
imp 25244 89
+ 6349 25239
= 527 25246
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
imp 25245 25251
imp 25252 89
+ 3243 1
= 25254 6404
imp 25255 89
all 25256
imp 25257 89
+ 6409 3242
= 527 25259
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 25258 25264
imp 25265 89
subst 25266 671 1 6625 2509
subst 25253 678 5 6375 25267
mp 378 2509 25268
intro 25269
mp 5962 25238 25270
intro 25271
dne 25272
intro 25273
intro 25274
gen 25275
gen 25276
mp 19635 2509 25277
mp 25056 25278 2509
intro 25279
mp 25059 25186 25280
intro 25281
mp 25062 25170 25282
intro 25283
mp 25168 25169 25284
intro 25285
intro 25286
mp 25069 2509 6659
intro 25288
dne 25289
mp 5769 25287 25290
intro 25291
mp 25056 2509 2509
intro 25293
intro 25294
mp 25069 2509 25295
intro 25296
dne 25297
mp 25056 25292 25298
intro 25299
mp 25070 25300 2509
mp 25134 2509 25301
intro 25302
gen 25303
mp 25072 2509 25304
intro 25305
dne 25306
mp 25104 2509 25307
intro 25308
gen 25309
mp 25075 25077 25310
intro 25311
dne 25312
intro 25313
mp 921 2509 6689
intro 25315
dne 25316
mp 838 25314 25317
intro 25318
mp 919 2509 2509
intro 25320
intro 25321
mp 921 2509 25322
intro 25323
dne 25324
mp 919 25319 25325
intro 25326
mp 922 2509 2509
intro 25328
intro 25329
mp 924 2509 25330
intro 25331
dne 25332
mp 922 25327 25333
intro 25334
mp 924 2509 24884
intro 25336
dne 25337
mp 363 25335 25338
intro 25339
mp 925 25340 2509
mp 25068 2509 25341
intro 25342
gen 25343
mp 927 2509 25344
intro 25345
dne 25346
mp 25041 2509 25347
intro 25348
gen 25349
mp 930 2509 25350
intro 25351
dne 25352
intro 25353
gen 25354
gen 25355
mp 973 25014 25356
intro 25357
* 461 678
s 25359
= 7 25360
imp 25361 89
all 25362
imp 25363 89
* 1 25360
+ 25365 5
= 849 25366
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
imp 25364 25371
imp 25372 89
imp 25373 89
all 25374
imp 891 89
all 25376
imp 25377 89
= 2925 258
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
imp 256 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
all 25388
spec 498 671 2509
spec 25389 527 25390
spec 25378 5 25391
= 184 25360
imp 25393 89
all 25394
imp 25395 89
+ 25365 17
= 849 25397
imp 25398 89
all 25399
imp 25400 89
imp 25401 89
imp 25396 25402
imp 25403 89
* 720 849
s 25405
= 7 25406
imp 25407 89
all 25408
imp 25409 89
* 1 25406
+ 25411 5
= 882 25412
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
imp 25410 25417
imp 25418 89
* 720 671
s 25420
= 184 25421
imp 25422 89
all 25423
imp 25424 89
* 1 25421
+ 25426 17
= 678 25427
imp 25428 89
all 25429
imp 25430 89
imp 25431 89
imp 25425 25432
imp 25433 89
= 7 25421
imp 25435 89
all 25436
imp 25437 89
+ 25426 5
= 678 25439
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
imp 25438 25444
imp 25445 89
imp 25446 119
imp 25434 25447
* 722 678
s 25449
= 184 25450
imp 25451 89
all 25452
imp 25453 89
* 1 25450
+ 25455 17
= 849 25456
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
imp 25454 25461
imp 25462 89
= 7 25450
imp 25464 89
all 25465
imp 25466 89
+ 25455 5
= 849 25468
imp 25469 89
all 25470
imp 25471 89
imp 25472 89
imp 25467 25473
imp 25474 89
imp 25475 119
imp 25463 25476
all 25477
* 461 849
s 25479
= 184 25480
imp 25481 89
all 25482
imp 25483 89
* 1 25480
+ 25485 17
= 882 25486
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
imp 25484 25491
imp 25492 89
= 7 25480
imp 25494 89
all 25495
imp 25496 89
+ 25485 5
= 882 25498
imp 25499 89
all 25500
imp 25501 89
imp 25502 89
imp 25497 25503
imp 25504 89
imp 25505 119
imp 25493 25506
all 25507
all 25508
= 2925 621
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 619 25514
imp 25515 89
= 2925 776
imp 25517 89
all 25518
imp 25519 89
imp 25520 89
imp 775 25521
imp 25522 89
imp 25523 119
imp 25516 25524
all 25525
all 25526
all 25527
spec 789 527 2509
spec 25528 142 25529
spec 25509 17 25530
spec 25478 1 25531
spec 25448 5 25532
= 721 527
imp 25534 89
all 25535
imp 25536 89
imp 25419 25446
imp 25537 25538
imp 842 6161
all 25540
spec 25541 17 2509
spec 25539 1 25542
mp 22506 25543 2509
mp 25373 25544 2509
mp 5161 25533 25545
mp 5375 25546 2509
subst 25419 1 5 25547 2509
mp 25404 2509 25548
intro 25549
gen 25550
mp 25375 25392 25551
intro 25552
dne 25553
intro 25554
intro 25555
intro 25556
gen 25557
gen 25558
gen 25559
gen 25560
gen 25561
gen 25562
gen 25563
mp 916 25358 25564
intro 25565
imp 526 446
imp 407 25567
all 25568
= 22692 5
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
imp 25569 25574
imp 25575 89
imp 25576 89
imp 407 25577
imp 25578 89
imp 25579 89
all 25580
+ 671 127
+ 25582 1
= 25583 5
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
imp 449 25588
imp 25589 89
imp 25590 89
imp 407 25591
imp 25592 89
imp 25593 89
all 25594
imp 25595 89
spec 459 128 2509
spec 25596 5 25597
imp 891 265
imp 1031 25599
all 25600
all 25601
imp 25602 89
imp 1494 25603
imp 25604 89
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
imp 858 809
imp 842 25612
all 25613
all 25614
imp 25615 89
all 25616
imp 4491 446
imp 407 25618
all 25619
imp 891 809
imp 1031 25621
all 25622
all 25623
imp 25624 89
all 25625
imp 25626 89
imp 4569 25627
imp 25620 25628
imp 407 25629
= 5233 5
imp 25631 89
all 25632
imp 25633 89
imp 6160 809
imp 670 25635
all 25636
all 25637
imp 25638 89
all 25639
imp 25640 89
imp 25634 25641
imp 449 25642
imp 407 25643
all 25644
= 3233 680
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
imp 677 25650
imp 25651 89
imp 25652 809
imp 670 25653
all 25654
all 25655
imp 25656 89
all 25657
imp 25658 89
imp 5246 25659
imp 449 25660
imp 407 25661
all 25662
all 25663
spec 822 142 2509
spec 25664 127 25665
spec 25645 17 25666
spec 25630 1 25667
mp 407 25668 2509
mp 25569 25669 2509
= 2799 22691
imp 25671 89
all 25672
imp 25673 89
= 3978 25582
imp 25675 89
all 25676
imp 25677 89
imp 25587 4569
imp 25678 25679
= 5233 17
imp 25681 89
all 25682
imp 25683 89
imp 123 25634
imp 25684 25685
all 25686
spec 140 142 2509
spec 25687 19391 25688
spec 25680 1 25689
= 19391 19391
spec 25672 5 2509
refl 19391
law 25693
mp 25691 25692 25694
intro 25695
mp 25674 25690 25696
mp 25573 25697 2509
mp 2803 25670 25698
imp 6160 265
imp 1558 25700
all 25701
all 25702
imp 25703 89
imp 3535 25704
imp 25705 89
imp 25706 89
all 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
= 721 24972
imp 25713 89
all 25714
imp 25715 89
* 1 24972
+ 25717 142
= 5 25718
imp 25719 89
all 25720
imp 25721 89
imp 25722 89
imp 25716 25723
imp 25724 89
= 142 5758
imp 25726 89
all 25727
imp 25728 89
imp 25729 89
imp 5756 25730
imp 25731 89
= 127 5758
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
imp 5756 25737
imp 25738 89
imp 25732 25739
imp 1031 25740
all 25741
all 25742
imp 25743 89
imp 25725 25744
imp 25745 89
imp 25746 89
all 25747
imp 4491 275
imp 407 25749
all 25750
imp 4499 656
imp 407 25752
all 25753
* 932 142
s 25755
= 184 25756
imp 25757 89
all 25758
imp 25759 89
* 1 25756
+ 25761 17
= 5 25762
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
imp 25760 25767
imp 25768 89
= 527 680
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 677 25774
imp 25775 89
imp 25776 694
imp 1558 25777
all 25778
all 25779
imp 25780 89
imp 25769 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
imp 442 25786
imp 25754 25787
imp 652 25788
imp 442 531
imp 407 25790
all 25791
= 5 5368
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
imp 5367 25797
imp 25798 89
= 671 851
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
imp 848 25804
imp 25805 89
= 127 851
imp 25807 89
all 25808
imp 25809 89
imp 25810 89
imp 848 25811
imp 25812 89
imp 25806 25813
imp 670 25814
all 25815
all 25816
imp 25817 89
imp 25799 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 526 25823
imp 25792 25824
imp 522 25825
all 25826
spec 710 1 2509
spec 709 5 25828
spec 25827 127 25829
spec 25789 17 25830
mp 403 25831 2509
mp 25751 25832 2509
= 25583 17
imp 25834 89
all 25835
imp 25836 89
= 128 25582
imp 25838 89
all 25839
imp 25840 89
+ 678 142
= 143 25842
imp 25843 89
all 25844
imp 25845 89
+ 25842 1
= 25847 5
imp 25848 89
all 25849
imp 25850 89
imp 25851 794
imp 25846 25852
spec 2990 22691 2991
spec 25853 5 25854
= 22604 22691
spec 25839 527 2509
spec 21740 527 21741
mp 25856 25857 25858
intro 25859
mp 25841 25855 25860
mp 25837 25861 2509
mp 132 25833 25862
= 2812 2872
imp 25864 89
all 25865
imp 25866 89
+ 2877 671
= 17 25868
imp 25869 89
all 25870
imp 25871 89
imp 25872 89
imp 25867 25873
imp 25874 89
imp 6183 265
imp 2867 25876
all 25877
all 25878
imp 25879 89
imp 25875 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
spec 25886 1 2509
imp 891 25739
imp 1031 25890
all 25891
all 25892
imp 25893 89
imp 25725 25894
imp 25895 89
spec 25707 17 2509
mp 25725 2509 2509
= 527 6060
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 6058 25903
imp 25904 89
= 142 6060
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
imp 6058 25910
imp 25911 89
imp 25905 25912
imp 5241 25913
= 527 851
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
imp 848 25919
imp 25920 89
imp 25806 25921
imp 2867 25922
all 25923
spec 25924 5 2509
spec 25914 1 25925
mp 1031 25926 2509
* 461 882
s 25928
= 7 25929
imp 25930 89
all 25931
imp 25932 89
* 1 25929
+ 25934 5
= 2925 25935
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
imp 25933 25940
imp 25941 89
imp 25942 25905
imp 5241 25943
imp 6183 25806
imp 2867 25945
all 25946
spec 25947 5 2509
spec 25944 1 25948
mp 1031 25949 2509
mp 891 25950 2509
mp 25732 25927 25951
intro 25952
intro 25953
gen 25954
gen 25955
mp 25893 25898 25956
intro 25957
mp 25896 25897 25958
intro 25959
mp 25709 25889 25960
intro 25961
intro 25962
mp 25743 2509 2509
intro 25964
intro 25965
mp 25745 2509 25966
intro 25967
dne 25968
mp 25743 25963 25969
intro 25970
intro 25898
intro 25972
mp 25745 2509 25973
intro 25974
dne 25975
mp 25725 25971 25976
intro 25977
mp 25746 25978 2509
mp 25888 2509 25979
intro 25980
gen 25981
mp 25748 25863 25982
intro 25983
dne 25984
mp 25712 2509 25985
intro 25986
gen 25987
mp 25617 25699 25988
intro 25989
dne 25990
intro 25991
mp 25573 2509 2509
intro 25993
intro 25994
mp 25575 2509 25995
intro 25996
dne 25997
mp 25573 25992 25998
intro 25999
mp 25569 2509 2509
intro 26001
intro 26002
mp 25575 2509 26003
intro 26004
dne 26005
mp 25569 26000 26006
intro 26007
mp 25576 2509 2509
intro 26009
intro 26010
mp 25578 2509 26011
intro 26012
dne 26013
mp 25576 26008 26014
intro 26015
mp 407 2509 2509
intro 26017
intro 26018
mp 25578 2509 26019
intro 26020
dne 26021
mp 407 26016 26022
intro 26023
mp 25579 26024 2509
mp 25611 2509 26025
intro 26026
gen 26027
mp 25581 25598 26028
intro 26029
dne 26030
gen 26031
gen 26032
gen 26033
gen 26034
mp 875 25566 26035
intro 26036
imp 858 25739
imp 22561 26038
all 26039
all 26040
imp 26041 89
all 26042
imp 26043 89
imp 442 26044
all 26045
= 25 17
imp 26047 89
all 26048
imp 26049 89
spec 26045 5 2509
spec 107 5 2509
mp 26050 26051 26052
intro 26053
= 184 720
imp 26055 89
all 26056
imp 26057 89
imp 26058 26038
all 26059
all 26060
imp 26061 89
all 26062
imp 26063 89
imp 582 26064
imp 26045 26065
all 26066
imp 250 810
all 26068
all 26069
imp 26070 89
all 26071
imp 26072 89
imp 12847 26073
ind 26045
imp 5765 12697
imp 250 26076
all 26077
all 26078
spec 26071 0 2509
mp 26079 26080 12865
intro 26081
intro 26082
mp 26074 26075 26083
mp 442 2509 2509
imp 891 694
imp 19808 26086
all 26087
all 26088
imp 26089 89
all 26090
imp 26091 89
imp 6067 89
all 26093
imp 858 89
all 26095
imp 26096 89
= 882 258
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
imp 256 26102
imp 26103 89
imp 26104 89
all 26105
imp 26106 89
all 26107
spec 498 527 2509
spec 26108 142 26109
spec 26097 5 26110
imp 6160 25813
imp 936 26112
all 26113
all 26114
imp 26115 89
all 26116
imp 26117 89
* 720 527
s 26119
= 184 26120
imp 26121 89
all 26122
imp 26123 89
* 1 26120
+ 26125 17
= 5 26126
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
imp 26124 26131
imp 26132 89
imp 25921 25813
imp 842 26134
all 26135
all 26136
imp 26137 89
imp 26133 26138
imp 26139 89
imp 26140 89
all 26141
imp 4491 4132
imp 407 26143
all 26144
* 722 671
s 26146
= 184 26147
imp 26148 89
all 26149
imp 26150 89
* 1 26147
+ 26152 17
= 5 26153
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
imp 26151 26158
imp 26159 89
= 671 884
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
imp 881 26165
imp 26166 89
= 127 884
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 881 26172
imp 26173 89
imp 26167 26174
imp 1031 26175
all 26176
all 26177
imp 26178 89
imp 26160 26179
imp 26180 89
imp 26181 89
all 26182
imp 26183 89
imp 4491 26184
imp 26145 26185
imp 18775 26186
= 231 671
imp 26188 89
all 26189
imp 26190 89
imp 442 4393
imp 407 26192
all 26193
= 5 25397
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 25396 26199
imp 26200 89
= 678 6153
imp 26202 89
all 26203
imp 26204 89
imp 26205 89
imp 6151 26206
imp 26207 89
= 127 6153
imp 26209 89
all 26210
imp 26211 89
imp 26212 89
imp 6151 26213
imp 26214 89
imp 26208 26215
imp 670 26216
all 26217
all 26218
imp 26219 89
imp 26201 26220
imp 26221 89
imp 26222 89
all 26223
imp 26224 89
imp 4499 26225
imp 26194 26226
imp 26191 26227
all 26228
= 849 680
imp 26230 89
all 26231
imp 26232 89
imp 26233 89
imp 677 26234
imp 26235 89
imp 26236 694
imp 670 26237
all 26238
all 26239
imp 26240 89
imp 666 26241
imp 26242 89
imp 26243 89
all 26244
imp 26245 89
imp 442 26246
imp 659 26247
imp 652 26248
all 26249
all 26250
spec 710 5 2509
spec 26251 127 26252
spec 26229 17 26253
spec 26187 1 26254
mp 522 26255 2509
imp 4510 4132
imp 407 26257
spec 26258 1 2509
mp 407 26259 2509
= 143 671
imp 26261 89
all 26262
imp 26263 89
= 25 527
imp 26265 89
all 26266
imp 26267 89
imp 2803 123
imp 26268 26269
spec 139 127 4572
spec 26270 527 26271
mp 526 26272 2509
mp 26264 26273 2509
mp 4499 26260 26274
intro 26275
intro 26276
gen 26277
mp 534 26256 26278
= 5233 142
imp 26280 89
all 26281
imp 26282 89
imp 5246 123
imp 6324 26284
spec 139 671 4572
spec 26285 127 26286
* 720 678
s 26288
= 7 26289
imp 26290 89
all 26291
imp 26292 89
* 1 26289
+ 26294 5
= 849 26295
imp 26296 89
all 26297
imp 26298 89
imp 26299 89
imp 26293 26300
imp 26301 89
= 8 849
imp 26303 89
all 26304
imp 26305 89
imp 26302 26306
= 8 882
imp 26308 89
all 26309
imp 26310 89
imp 891 26311
all 26312
= 8 2925
imp 26314 89
all 26315
imp 26316 89
imp 25385 26317
all 26318
all 26319
spec 715 671 2509
spec 26320 527 26321
spec 26313 17 26322
spec 26307 1 26323
mp 6067 26324 2509
mp 4510 26287 26325
mp 26283 26326 2509
mp 526 26279 26327
imp 6183 26174
imp 1761 26329
all 26330
all 26331
imp 26332 89
all 26333
imp 26334 89
spec 26333 1 2509
= 5 527
imp 26337 89
= 824 678
imp 26339 89
all 26340
imp 26341 89
= 671 25498
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
imp 25497 26347
imp 26348 89
= 142 25498
imp 26350 89
all 26351
imp 26352 89
imp 26353 89
imp 25497 26354
imp 26355 89
imp 26349 26356
imp 26342 26357
= 527 6153
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
imp 6151 26363
imp 26364 89
imp 26208 26365
imp 1558 26366
all 26367
spec 26368 5 2509
spec 26358 1 26369
mp 842 26370 2509
* 461 2925
s 26372
= 7 26373
imp 26374 89
all 26375
imp 26376 89
* 1 26373
+ 26378 5
= 3233 26379
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
imp 26377 26384
imp 26385 89
imp 26386 26349
imp 26342 26387
imp 6207 26208
imp 1558 26389
all 26390
spec 26391 5 2509
spec 26388 1 26392
mp 842 26393 2509
mp 6160 26394 2509
mp 25921 26371 26395
intro 26396
spec 6327 527 6328
spec 6334 527 6335
mp 936 26399 2509
mp 4565 26398 26400
mp 26338 26401 2509
mp 842 26397 26402
mp 25813 2509 26403
intro 26404
* 6 849
s 26406
= 184 26407
imp 26408 89
all 26409
imp 26410 89
* 1 26407
+ 26412 17
= 142 26413
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
imp 26411 26418
imp 26419 89
subst 278 5 527 2509 4473
* 932 882
s 26422
= 7 26423
imp 26424 89
all 26425
imp 26426 89
* 1 26423
+ 26428 5
= 2925 26429
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
imp 26427 26434
imp 26435 89
* 1757 849
s 26437
= 7 26438
imp 26439 89
all 26440
imp 26441 89
* 1 26438
+ 26443 5
= 142 26444
imp 26445 89
all 26446
imp 26447 89
imp 26448 89
imp 26442 26449
imp 26450 89
= 721 26423
imp 26452 89
all 26453
imp 26454 89
+ 26428 142
= 2925 26456
imp 26457 89
all 26458
imp 26459 89
imp 26460 89
imp 26455 26461
imp 26462 89
* 1757 2925
s 26464
= 2804 26465
imp 26466 89
all 26467
imp 26468 89
* 1 26465
+ 26470 527
= 3233 26471
imp 26472 89
all 26473
imp 26474 89
imp 26475 89
imp 26469 26476
imp 26477 89
= 7 26465
imp 26479 89
all 26480
imp 26481 89
+ 26470 5
= 3233 26483
imp 26484 89
all 26485
imp 26486 89
imp 26487 89
imp 26482 26488
imp 26489 89
imp 26490 4803
imp 26478 26491
* 2718 3233
s 26493
= 184 26494
imp 26495 89
all 26496
imp 26497 89
* 1 26494
+ 26499 17
= 3308 26500
imp 26501 89
all 26502
imp 26503 89
imp 26504 89
imp 26498 26505
imp 26506 89
= 7 26494
imp 26508 89
all 26509
imp 26510 89
+ 26499 5
= 3308 26512
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
imp 26511 26517
imp 26518 89
imp 26519 119
imp 26507 26520
all 26521
* 461 3308
s 26523
= 184 26524
imp 26525 89
all 26526
imp 26527 89
* 1 26524
+ 26529 17
= 6238 26530
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 26528 26535
imp 26536 89
= 7 26524
imp 26538 89
all 26539
imp 26540 89
+ 26529 5
= 6238 26542
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
imp 26541 26547
imp 26548 89
imp 26549 119
imp 26537 26550
all 26551
all 26552
= 6259 621
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
imp 619 26558
imp 26559 89
= 6259 776
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
imp 775 26565
imp 26566 89
imp 26567 119
imp 26560 26568
all 26569
all 26570
all 26571
spec 789 882 2509
spec 26572 849 26573
spec 26553 527 26574
spec 26522 127 26575
spec 26492 1 26576
mp 26463 26577 2509
mp 26436 26578 2509
subst 26451 127 1 26579 2509
intro 26580
* 6 2925
s 26582
= 184 26583
imp 26584 89
all 26585
imp 26586 89
* 1 26583
+ 26588 17
= 3233 26589
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
imp 26587 26594
imp 26595 89
refl 527
law 26597
subst 4394 527 5 26421 26598
subst 26596 5 527 26599 2509
mp 26436 26581 26600
subst 26420 527 5 26421 26601
mp 25813 2509 26602
intro 26603
mp 26338 26405 26604
intro 26605
dne 26606
intro 26607
intro 26608
gen 26609
gen 26610
mp 26115 26336 26611
intro 26612
intro 26613
mp 26137 2509 2509
intro 26615
intro 26616
mp 26139 2509 26617
intro 26618
dne 26619
mp 26137 26614 26620
intro 26621
mp 26133 2509 2509
intro 26623
intro 26624
mp 26139 2509 26625
intro 26626
dne 26627
mp 26133 26622 26628
intro 26629
mp 26140 26630 2509
mp 26335 2509 26631
intro 26632
gen 26633
mp 26142 26328 26634
intro 26635
dne 26636
mp 26118 2509 26637
intro 26638
gen 26639
mp 26094 26111 26640
intro 26641
dne 26642
mp 26092 2509 26643
intro 26644
gen 26645
mp 26043 26085 26646
intro 26647
dne 26648
intro 26649
imp 201 123
imp 4181 26651
spec 139 208 4572
spec 26652 17 26653
spec 117 1 2509
mp 117 26654 26655
mp 582 26656 2509
mp 442 26650 26657
intro 26658
intro 26659
gen 26660
mp 26067 26084 26661
mp 26046 26054 26662
intro 26663
intro 26664
intro 26665
gen 26666
gen 26667
gen 26668
gen 26669
mp 823 26037 26670
intro 26671
+ 629 5
= 26673 527
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 775 26678
imp 26679 89
+ 629 17
= 26681 527
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
imp 619 26686
imp 26687 89
= 824 26120
imp 26689 89
all 26690
imp 26691 89
* 26120 1
+ 26693 127
= 26694 671
imp 26695 89
all 26696
imp 26697 89
imp 26698 89
imp 26692 26699
imp 26700 89
= 7 26120
imp 26702 89
all 26703
imp 26704 89
+ 26693 5
= 26706 671
imp 26707 89
all 26708
imp 26709 89
imp 26710 89
imp 26705 26711
imp 26712 89
imp 26713 3520
imp 26701 26714
* 26147 1
+ 26716 17
= 26717 678
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
imp 26151 26722
imp 26723 89
= 7 26147
imp 26725 89
all 26726
imp 26727 89
+ 26716 5
= 26729 678
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
imp 26728 26734
imp 26735 89
imp 26736 119
imp 26724 26737
all 26738
= 746 849
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
imp 745 26744
imp 26745 89
= 467 849
imp 26747 89
all 26748
imp 26749 89
imp 26750 89
imp 465 26751
imp 26752 89
imp 26753 119
imp 26746 26754
all 26755
all 26756
spec 765 142 2509
spec 26757 251 26758
spec 26739 5 26759
spec 26715 1 26760
+ 26125 5
= 671 26762
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
imp 26705 26767
imp 26768 89
imp 26769 26713
* 673 1
+ 26771 5
= 26772 678
imp 26773 89
all 26774
imp 26775 89
imp 26776 89
imp 677 26777
imp 26778 89
imp 687 26779
all 26780
= 849 258
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
imp 256 26786
imp 26787 89
= 481 849
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 256 26793
imp 26794 89
imp 26788 26795
all 26796
all 26797
spec 770 142 2509
spec 26798 127 26799
spec 26781 17 26800
spec 26770 5 26801
mp 628 26802 2509
mp 26688 26761 26803
spec 26770 1 26801
mp 783 26805 2509
mp 26680 26804 26806
intro 26807
intro 26808
gen 26809
gen 26810
gen 26811
gen 26812
gen 26813
mp 790 26672 26814
intro 26815
mp 256 2509 2509
intro 26817
intro 26818
mp 264 2509 26819
intro 26820
dne 26821
mp 256 2509 26822
mp 262 2509 2509
intro 26824
intro 26825
mp 264 2509 26826
intro 26827
dne 26828
spec 26683 1 2509
* 587 5
+ 26831 17
= 26832 1
refl 142
law 26834
subst 4133 142 258 2509 26835
= 26832 42
= 629 620
spec 66 252 2509
spec 26838 1 26839
refl 481
law 26841
subst 26837 480 257 26840 26842
subst 26833 258 142 26836 26843
mp 482 26830 26844
intro 26845
mp 26685 2509 26846
intro 26847
gen 26848
mp 261 26829 26849
intro 26850
dne 26851
mp 485 26823 26852
intro 26853
intro 26854
gen 26855
gen 26856
gen 26857
gen 26858
mp 771 26816 26859
intro 26860
imp 732 89
all 26862
+ 727 17
= 728 26864
= 3989 21734
= 142 127
imp 26866 26867
= 3920 13
= 527 5
imp 26869 26870
all 26871
spec 46 127 2509
spec 26872 17 26873
spec 26868 727 26874
+ 4984 142
= 26876 1
= 671 1
+ 19689 127
+ 4984 127
= 26879 26880
= 824 722
imp 26882 89
all 26883
imp 26884 89
= 721 932
imp 26886 89
all 26887
imp 26888 89
+ 1035 127
= 26890 671
+ 19689 142
= 26892 671
imp 26893 219
imp 26891 26894
imp 26889 26895
= 2804 1757
imp 26897 89
all 26898
imp 26899 89
+ 1562 142
= 26901 678
* 932 1
+ 26903 527
= 26904 678
imp 26905 219
imp 26902 26906
imp 26900 26907
all 26908
= 2812 2718
imp 26910 89
all 26911
imp 26912 89
+ 2871 527
= 26914 849
* 1757 1
+ 26916 17
= 26917 849
imp 26918 219
imp 26915 26919
imp 26913 26920
all 26921
all 26922
= 721 3241
imp 26924 89
all 26925
imp 26926 89
+ 2933 127
= 26928 882
* 2718 1
+ 26930 17
= 26931 882
imp 26932 219
imp 26929 26933
imp 26927 26934
all 26935
all 26936
all 26937
= 728 2925
= 731 2925
imp 26940 219
imp 26939 26941
imp 726 26942
all 26943
all 26944
all 26945
all 26946
spec 740 527 2509
spec 26947 142 26948
spec 26938 17 26949
spec 26923 127 26950
spec 26909 1 26951
spec 26896 5 26952
mp 26885 26953 2509
mp 732 26954 2509
mp 729 26955 2509
mp 123 19915 26956
= 2804 932
imp 26958 89
all 26959
imp 26960 89
= 26876 671
= 26879 671
imp 26963 442
imp 26962 26964
imp 26961 26965
= 2812 1757
imp 26967 89
all 26968
imp 26969 89
+ 1562 527
= 26971 678
+ 26903 142
= 26973 678
imp 26974 219
imp 26972 26975
imp 26970 26976
all 26977
= 2837 2718
imp 26979 89
all 26980
imp 26981 89
+ 2871 671
= 26983 849
imp 26984 26919
imp 26982 26985
all 26986
all 26987
spec 26938 127 26949
spec 26988 17 26989
spec 26978 5 26990
spec 26966 1 26991
mp 726 26992 2509
mp 729 26993 2509
mp 732 26994 2509
mp 219 26957 26995
subst 278 5 1 26996 4473
subst 1080 1 5 26997 4173
refl 26864
law 26999
subst 26881 5 1 26998 27000
= 1 26890
refl 731
law 27003
subst 27002 731 527 2509 27004
subst 26878 731 26864 27001 27005
subst 26877 527 26864 27006 2509
mp 26865 26875 27007
mp 4802 2509 27008
intro 27009
gen 27010
mp 26863 2509 27011
intro 27012
dne 27013
mp 37 2509 27014
intro 27015
gen 27016
mp 749 2509 27017
intro 27018
dne 27019
intro 27020
mp 757 2509 2509
intro 27022
intro 27023
mp 759 2509 27024
intro 27025
dne 27026
mp 757 27021 27027
intro 27028
mp 465 2509 2509
intro 27030
intro 27031
mp 759 2509 27032
intro 27033
dne 27034
mp 465 27029 27035
intro 27036
mp 760 27037 2509
intro 27038
mp 750 2509 2509
intro 27040
intro 27041
mp 752 2509 27042
intro 27043
dne 27044
mp 750 27039 27045
intro 27046
intro 23754
intro 27048
mp 752 2509 27049
intro 27050
dne 27051
mp 745 27047 27052
intro 27053
mp 753 27054 2509
intro 27055
intro 27056
gen 27057
gen 27058
gen 27059
gen 27060
mp 766 26861 27061
intro 27062
s 26876
+ 27064 1
= 27065 26876
imp 27066 89
all 27067
imp 27068 89
spec 196 728 2509
+ 26890 1
= 27071 26876
imp 27072 89
all 27073
imp 27074 89
= 27065 26890
imp 27076 89
all 27077
imp 27078 89
+ 5429 527
s 27080
+ 27081 1
+ 24375 142
= 27082 27083
imp 27084 89
all 27085
imp 27086 89
+ 27083 1
= 27088 5
imp 27089 89
all 27090
imp 27091 89
= 27082 5
imp 27093 89
all 27094
imp 27095 89
imp 27092 27096
imp 27087 27097
* 1757 142
+ 27099 671
s 27100
+ 27101 1
= 27102 17
imp 27103 89
all 27104
imp 27105 89
= 27102 5
imp 27107 89
all 27108
imp 27109 89
imp 123 27110
imp 27106 27111
all 27112
s 728
spec 140 27114 2509
spec 27113 731 27115
spec 27098 728 27116
+ 4984 722
+ 27118 1
= 27119 26890
imp 27120 89
all 27121
imp 27122 89
= 27065 27118
imp 27124 89
all 27125
imp 27126 89
+ 5429 932
= 27082 27128
imp 27129 89
all 27130
imp 27131 89
+ 27128 1
= 27133 5
imp 27134 89
all 27135
imp 27136 89
imp 27137 27096
imp 27132 27138
+ 727 720
spec 27113 27140 27115
spec 27139 731 27141
+ 4984 720
+ 27143 1
= 27144 27118
imp 27145 89
all 27146
imp 27147 89
= 27065 27143
imp 27149 89
all 27150
imp 27151 89
+ 5429 722
= 27082 27153
imp 27154 89
all 27155
imp 27156 89
+ 27153 1
= 27158 5
imp 27159 89
all 27160
imp 27161 89
imp 27162 27096
imp 27157 27163
+ 727 461
spec 27113 27165 27115
spec 27164 27140 27166
= 27114 27165
= 27064 1
imp 27169 27096
spec 125 27114 2509
spec 27170 27165 27171
= 1 27143
addS 727 127
law 27174
refl 27165
law 27176
subst 27173 27165 27114 27175 27177
mp 27168 27172 27178
mp 27152 27167 27179
+ 4984 1
= 27181 4984
imp 27182 89
all 27183
imp 27184 89
+ 5429 1
= 27186 5429
imp 27187 89
all 27188
imp 27189 89
+ 5429 5
= 27158 27191
imp 27192 89
all 27193
imp 27194 89
imp 6936 27195
imp 27190 27196
+ 27099 1
= 27198 27099
imp 27199 89
all 27200
imp 27201 89
+ 27099 17
+ 27203 1
+ 27099 5
= 27204 27205
imp 27206 89
all 27207
imp 27208 89
imp 123 27209
imp 27202 27210
all 27211
+ 6564 1
= 27213 127
imp 27214 89
all 27215
imp 27216 89
+ 6564 17
+ 27218 1
= 27219 150
imp 27220 89
all 27221
imp 27222 89
imp 123 27223
imp 27217 27224
all 27225
all 27226
spec 159 727 2509
spec 27227 727 27228
spec 27212 461 27229
spec 27197 720 27230
spec 107 727 2509
mp 27185 27231 27232
mp 726 27233 2509
mp 27148 27180 27234
mp 27127 27142 27235
+ 1035 1
= 27237 26890
imp 27238 89
all 27239
imp 27240 89
= 27119 1035
imp 27242 89
all 27243
imp 27244 89
= 27133 24375
imp 27246 89
all 27247
imp 27248 89
= 24376 5
imp 27250 89
all 27251
imp 27252 89
imp 27253 27137
imp 27249 27254
+ 27099 1757
+ 27256 1
= 27257 17
imp 27258 89
all 27259
imp 27260 89
= 27257 5
imp 27262 89
all 27263
imp 27264 89
imp 123 27265
imp 27261 27266
all 27267
spec 140 27140 2509
spec 27268 730 27269
spec 27255 731 27270
* 722 183
+ 27272 1
= 27273 1035
imp 27274 89
all 27275
imp 27276 89
= 27119 27272
imp 27278 89
all 27279
imp 27280 89
* 932 461
= 27133 27282
imp 27283 89
all 27284
imp 27285 89
+ 27282 1
= 27287 5
imp 27288 89
all 27289
imp 27290 89
imp 27291 27137
imp 27286 27292
* 720 6
spec 27268 27294 27269
spec 27293 730 27295
= 27140 27294
= 27118 1
imp 27298 27137
spec 125 27140 2509
spec 27299 27294 27300
= 1 27272
mulS 720 5
law 27303
refl 27294
law 27305
subst 27302 27294 27140 27304 27306
mp 27297 27301 27307
mp 27281 27296 27308
= 27287 1562
imp 27310 89
all 27311
imp 27312 89
imp 4185 27313
imp 5428 27314
= 2837 1757
imp 27316 89
all 27317
imp 27318 89
= 24389 2871
imp 27320 89
all 27321
imp 27322 89
imp 123 27323
imp 27319 27324
all 27325
= 6463 127
imp 27327 89
all 27328
imp 27329 89
* 2718 17
+ 27331 1
= 27332 163
imp 27333 89
all 27334
imp 27335 89
imp 123 27336
imp 27330 27337
all 27338
all 27339
spec 172 720 2509
spec 27340 720 27341
spec 27326 6 27342
spec 27315 1 27343
mp 5424 27344 5467
mp 201 27345 2509
mp 27277 27309 27346
mp 27245 27271 27347
= 731 731
spec 27239 17 2509
mp 27349 27350 27004
intro 27351
mp 27241 27348 27352
mp 27123 27236 27353
mp 27079 27117 27354
= 731 728
= 26890 1
imp 27357 27092
spec 125 731 2509
spec 27358 728 27359
= 1 26876
refl 728
law 27362
subst 27361 728 527 2509 27363
subst 27357 527 728 27364 2509
mp 27356 27360 27365
mp 27075 27355 27366
mp 27069 27070 27367
intro 27368
imp 219 89
spec 717 5 6944
mp 27370 27371 2509
mp 201 27369 27372
intro 27373
dne 27374
intro 27375
intro 27376
intro 27377
gen 27378
gen 27379
gen 27380
gen 27381
gen 27382
gen 27383
mp 741 27063 27384
intro 27385
mp 219 24445 23590
subst 1080 1 5 2509 4173
mp 119 3523 27388
mp 123 2509 27389
intro 27390
mp 1088 27387 27391
intro 27392
gen 27393
gen 27394
mp 719 27386 27395
intro 27396
+ 5 257
= 27398 142
spec 26266 257 2509
* 5 587
+ 17 27401
= 27402 1
spec 7083 257 7084
subst 27403 258 142 26836 27404
mp 27399 27400 27405
intro 27406
mp 26268 2509 27407
intro 27408
gen 27409
mp 261 26829 27410
intro 27411
dne 27412
intro 27413
gen 27414
gen 27415
gen 27416
gen 27417
mp 716 27397 27418
intro 27419
* 6 527
s 27421
* 27422 1
* 26120 17
s 27424
= 27423 27425
imp 27426 89
all 27427
imp 27428 89
imp 8610 27429
all 27430
imp 27431 89
all 27432
imp 219 531
imp 407 27434
all 27435
* 6 671
s 27437
* 27438 1
* 6054 17
s 27440
= 27439 27441
imp 27442 89
all 27443
imp 27444 89
imp 582 27445
all 27446
imp 27447 89
all 27448
imp 27449 89
imp 27436 27450
imp 522 27451
spec 601 17 2509
spec 27452 5 27453
mp 652 27454 2509
mp 659 27455 2509
+ 26125 127
= 5 27457
imp 27458 89
all 27459
imp 27460 89
imp 27461 89
imp 26692 27462
imp 27463 89
imp 858 25813
imp 842 27465
all 27466
all 27467
imp 27468 89
imp 27464 27469
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
s 26831
* 586 527
+ 27476 17
* 27475 27477
+ 527 27478
= 27479 621
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
imp 619 27484
imp 27485 89
* 26147 127
s 27487
* 26146 678
+ 27489 142
* 27488 27490
+ 678 27491
= 27492 680
imp 27493 89
all 27494
imp 27495 89
imp 27496 89
imp 677 27497
imp 27498 89
imp 687 27499
imp 670 27500
all 27501
all 27502
imp 27503 89
imp 27486 27504
imp 27505 89
s 480
* 251 142
+ 27508 5
* 27507 27509
+ 142 27510
spec 27472 27511 2509
= 25 586
imp 27513 89
all 27514
imp 27515 89
imp 136 6333
spec 190 5 2509
spec 27517 251 27518
= 143 586
imp 27520 89
all 27521
imp 27522 89
= 25 142
imp 27524 89
all 27525
imp 27526 89
= 128 527
imp 27528 89
all 27529
imp 27530 89
imp 2803 136
imp 27531 27532
spec 4188 127 4189
spec 27533 251 27534
mp 27527 27535 2509
+ 5938 1
= 27537 586
imp 27538 89
all 27539
imp 27540 89
= 143 5938
imp 27542 89
all 27543
imp 27544 89
* 51 527
= 2799 27546
imp 27547 89
all 27548
imp 27549 89
+ 27546 1
= 27551 5
imp 27552 89
all 27553
imp 27554 89
imp 27555 2803
imp 27550 27556
= 3978 17
imp 27558 89
all 27559
imp 27560 89
imp 123 4569
imp 27561 27562
all 27563
spec 140 127 2509
spec 27564 5581 27565
spec 27557 251 27566
= 127 5581
spec 23464 5581 23465
= 1 5938
spec 56 127 2509
refl 5581
law 27572
subst 27570 5581 127 27571 27573
mp 27568 27569 27574
mp 27545 27567 27575
= 27551 727
imp 27577 89
all 27578
imp 27579 89
imp 2803 27580
imp 24640 27581
= 231 722
imp 27583 89
all 27584
imp 27585 89
+ 5087 1
= 27587 1035
imp 27588 89
all 27589
imp 27590 89
imp 123 27591
imp 27586 27592
all 27593
= 27587 163
imp 27595 89
all 27596
imp 27597 89
imp 123 27598
imp 652 27599
all 27600
all 27601
spec 172 51 2509
spec 27602 183 27603
spec 27594 127 27604
spec 27582 127 27605
mp 24636 27606 24649
spec 107 127 2509
mp 22680 27607 27608
mp 27541 27576 27609
mp 27523 27536 27610
mp 27516 27519 27611
mp 619 2509 27612
* 1 27509
+ 27614 142
* 27615 252
+ 27616 5
= 27511 27617
spec 27481 27615 2509
s 629
* 27620 27477
+ 527 27621
* 1 27477
+ 27623 527
* 27624 587
+ 27625 17
= 27622 27626
s 26693
* 26119 671
+ 27629 5
* 27628 27630
+ 671 27631
* 1 27630
+ 27633 671
* 27634 26120
+ 27635 5
= 27632 27636
all 27637
s 26716
* 26146 17
+ 27640 5
* 27639 27641
+ 17 27642
* 1 27641
+ 27644 17
* 27645 26147
+ 27646 5
= 27643 27647
all 27648
all 27649
spec 614 251 2509
spec 27650 142 27651
spec 27638 5 27652
spec 27627 1 27653
mp 27618 27619 27654
intro 27655
mp 27483 27613 27656
intro 27657
mp 27486 2509 27658
= 26771 27491
imp 27660 89
all 27661
imp 27662 89
* 25360 1
= 27664 5
imp 27665 89
all 27666
imp 27667 89
+ 849 5
= 27669 25397
imp 27670 89
all 27671
imp 27672 89
imp 27673 89
imp 25396 27674
imp 27675 89
imp 27668 27676
imp 25404 27677
+ 27629 127
* 27425 27679
= 184 25406
imp 27681 89
all 27682
imp 27683 89
+ 25411 17
= 882 27685
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
imp 27684 27690
imp 27691 89
* 25406 1
= 27693 5
imp 27694 89
all 27695
imp 27696 89
+ 882 5
= 27698 27685
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
imp 27684 27703
imp 27704 89
imp 27697 27705
imp 27692 27706
all 27707
= 184 25929
imp 27709 89
all 27710
imp 27711 89
+ 25934 17
= 2925 27713
imp 27714 89
all 27715
imp 27716 89
imp 27717 89
imp 27712 27718
imp 27719 89
* 25929 1
= 27721 5
imp 27722 89
all 27723
imp 27724 89
+ 2925 5
= 27726 27713
imp 27727 89
all 27728
imp 27729 89
imp 27730 89
imp 27712 27731
imp 27732 89
imp 27725 27733
imp 27720 27734
all 27735
all 27736
= 3233 621
imp 27738 89
all 27739
imp 27740 89
imp 27741 89
imp 619 27742
imp 27743 89
+ 3233 5
= 27745 621
imp 27746 89
all 27747
imp 27748 89
imp 27749 89
imp 619 27750
imp 27751 89
imp 633 27752
imp 27744 27753
all 27754
all 27755
all 27756
spec 647 671 2509
spec 27757 527 27758
spec 27737 5 27759
spec 27708 1 27760
spec 27678 27680 27761
mp 687 27762 2509
= 26771 27488
imp 27764 89
all 27765
imp 27766 89
* 932 678
s 27768
* 27769 142
s 27770
= 27664 27771
imp 27772 89
all 27773
imp 27774 89
* 27771 5
= 27664 27776
imp 27777 89
all 27778
imp 27779 89
imp 27775 27780
= 27693 17
imp 27782 89
all 27783
imp 27784 89
= 27693 69
imp 27786 89
all 27787
imp 27788 89
imp 27785 27789
all 27790
spec 427 27422 2509
spec 27791 27425 27792
spec 27781 27679 27793
* 6 678
s 27795
* 27796 1
= 27797 27771
imp 27798 89
all 27799
imp 27800 89
imp 21776 27801
spec 27802 5 2509
mp 670 27803 2509
mp 27767 27794 27804
mp 27663 27763 27805
intro 27806
intro 27807
gen 27808
gen 27809
mp 27503 27659 27810
intro 27811
mp 27506 27512 27812
intro 27813
mp 27474 2509 27814
intro 27815
gen 27816
mp 27433 27456 27817
intro 27818
dne 27819
intro 27820
intro 27821
intro 27822
gen 27823
gen 27824
gen 27825
gen 27826
mp 711 27420 27827
intro 27828
mp 619 2509 2509
intro 27830
intro 27831
mp 627 2509 27832
intro 27833
dne 27834
mp 619 2509 27835
mp 625 2509 2509
intro 27837
intro 27838
mp 627 2509 27839
intro 27840
dne 27841
= 22704 27457
imp 27843 89
all 27844
imp 27845 89
= 26693 17
imp 27847 89
all 27848
+ 26152 142
= 3117 27850
imp 27851 89
all 27852
imp 27853 89
* 8 26120
+ 27855 127
= 22704 27856
spec 27852 8 2509
* 18 26147
+ 27859 142
= 21734 27860
* 5 26120
+ 27862 127
= 1 678
refl 671
law 27865
subst 27864 671 27863 2509 27866
* 17 26147
+ 27868 142
+ 27869 1
= 27870 27860
* 26147 5
= 1 27872
refl 26693
law 27874
subst 27873 26693 17 2509 27875
subst 1708 17 26693 27876 4812
+ 27869 27872
= 27878 1
* 1 21237
* 5 21237
+ 21398 127
+ 27881 27882
+ 5 27883
+ 19374 27884
+ 27880 27885
+ 1 27886
= 1 27860
= 27860 1
+ 27881 21398
+ 5 27890
+ 19374 27891
+ 27880 27892
+ 1 27893
+ 27894 127
* 527 671
* 5 27896
* 17 27896
+ 27898 21401
+ 17 27899
+ 21295 27900
+ 27897 27901
+ 5 27902
+ 27903 142
= 27904 1
+ 27893 127
+ 1 27906
+ 27902 142
+ 5 27908
= 27909 8
= 27908 1
+ 27892 127
+ 27880 27912
+ 27901 142
+ 27897 27914
+ 27897 1
= 27915 27916
= 27914 1
+ 27891 127
+ 19374 27919
+ 27900 142
+ 21295 27921
= 27922 21369
= 27921 1
+ 27890 127
+ 5 27925
+ 27899 142
+ 17 27927
= 27928 25
+ 27899 1
+ 27898 21438
= 27930 27931
* 671 678
* 127 27933
+ 27934 5
+ 27935 1
+ 27934 8
= 27936 27937
all 27938
spec 23 27881 2509
spec 27939 21398 27940
spec 27932 127 27941
refl 27926
law 27943
subst 27929 27925 27883 27942 27944
+ 27900 1
+ 17 27930
= 27946 27947
spec 7093 27890 7094
spec 27948 127 27949
subst 27924 27926 27884 27945 27950
refl 27920
law 27952
subst 27923 27919 27884 27951 27953
+ 27901 1
+ 21295 27946
= 27955 27956
+ 21588 1
+ 21587 8
= 27958 27959
all 27960
spec 23 19374 2509
spec 27961 27891 27962
spec 27957 127 27963
subst 27918 27920 27885 27954 27964
refl 27913
law 27966
subst 27917 27912 27885 27965 27967
+ 27902 1
+ 27897 27955
= 27969 27970
* 17 27933
+ 27972 5
+ 27973 1
+ 27972 8
= 27974 27975
all 27976
spec 23 27880 2509
spec 27977 27892 27978
spec 27971 127 27979
subst 27911 27913 27886 27968 27980
refl 27907
law 27982
subst 27910 27906 27886 27981 27983
+ 27903 1
+ 5 27969
= 27985 27986
spec 23 1 2509
spec 22 27893 27988
spec 27987 127 27989
subst 27905 27907 27887 27984 27990
= 27860 3989
= 27859 1
+ 21237 527
+ 51 27994
* 13 27995
+ 27896 671
+ 51 27997
* 22564 27998
= 27999 1
+ 27880 19374
+ 1 28001
+ 28002 27891
+ 27897 21295
+ 5 28004
+ 28005 27900
= 28006 1
+ 28001 27891
+ 1 28008
+ 28004 27900
+ 5 28010
= 28011 8
+ 28004 1
+ 27897 21369
= 28013 28014
spec 27977 19374 27978
spec 28015 27891 28016
refl 28009
law 28018
subst 28012 28008 27893 28017 28019
+ 28005 1
+ 5 28013
= 28021 28022
spec 22 28001 27988
spec 28023 27891 28024
subst 28007 28009 27894 28020 28025
* 1 27995
* 5 27995
+ 28027 28028
* 5 27998
* 17 27998
+ 28030 28031
= 28032 1
+ 28002 28028
+ 28005 28031
= 28035 28021
= 28031 1
* 5 27994
+ 19480 28038
* 17 27997
+ 8211 28040
= 28041 1
+ 5 28038
+ 17 28040
= 28044 25
+ 27896 1
* 17 28046
+ 27898 70
= 28047 28048
* 127 8
+ 163 416
= 28050 28051
all 28052
spec 74 5 2509
spec 28053 21237 28054
spec 28049 527 28055
refl 28043
law 28057
subst 28045 28038 27890 28056 28058
+ 1 28040
= 28041 28060
spec 53 5 2509
refl 28039
law 28063
subst 28061 19480 5 28062 28064
subst 28042 28043 27891 28059 28065
* 17 231
+ 8211 70
= 28067 28068
spec 28053 51 28054
spec 28069 27994 28070
subst 28037 28039 27891 28066 28071
refl 28034
law 28073
subst 28036 28028 27891 28072 28074
+ 1 28031
= 28032 28076
= 28030 1
* 1 27994
+ 52 28079
* 5 27997
+ 19480 28081
= 28082 1
+ 1 28079
+ 5 28081
= 28085 8
* 5 28046
+ 27897 59
= 28087 28088
spec 73 21237 19490
spec 28089 527 28090
refl 28084
law 28092
subst 28086 28079 28001 28091 28093
+ 1 28081
= 28082 28095
refl 28080
law 28097
subst 28096 52 1 19498 28098
subst 28083 28084 28002 28094 28099
spec 19505 27994 19506
subst 28078 28080 28002 28100 28101
refl 28029
law 28103
subst 28077 28027 28002 28102 28104
subst 28033 28034 28003 28075 28105
* 22564 1
+ 59 70
= 28107 28108
spec 80 1 2509
spec 79 5 28110
spec 28109 27995 28111
subst 28000 28029 28003 28106 28112
subst 28000 28003 27894 28026 28113
* 13 26120
* 22564 26147
= 28116 28107
= 26147 1
+ 27994 51
+ 27997 51
= 28120 1
+ 51 527
+ 21237 28122
+ 27896 231
+ 51 28046
= 28124 28125
+ 27933 8
+ 27933 1
+ 5 28128
= 28127 28129
all 28130
spec 34 21237 2509
spec 28131 51 28132
spec 28126 527 28133
+ 21237 3917
+ 671 51
+ 27896 28136
= 28137 28046
spec 22217 51 22218
refl 28135
law 28140
subst 28138 3917 28122 28139 28141
+ 27997 1
+ 27896 3978
= 28143 28144
+ 27933 5
+ 28146 1
= 28147 28127
all 28148
spec 23 21237 2509
spec 28149 527 28150
spec 28145 51 28151
subst 28121 28135 28123 28142 28152
subst 28121 28123 27995 28134 28153
s 27994
= 1 28120
+ 27994 0
s 28157
+ 27997 0
s 28159
= 28160 208
add0 27994
law 28162
refl 28158
law 28164
subst 28161 28157 27994 28163 28165
addS 27994 0
law 28167
subst 28121 28158 28155 28166 28168
refl 28119
law 28170
subst 28156 28119 28155 28169 28171
= 26147 208
= 26146 1
* 3903 527
* 28122 671
= 28176 1
+ 527 21237
spec 22217 21237 22218
+ 27546 21237
* 51 671
+ 28181 27896
+ 1 27896
= 28182 28183
spec 56 527 2509
refl 28180
law 28186
subst 28184 27546 527 28185 28187
* 28122 1
+ 55 1222
= 28189 28190
spec 7759 142 7760
spec 28191 527 28192
subst 28177 28180 28178 28188 28193
subst 28177 28178 27994 28179 28194
= 26146 21287
= 722 1
= 1 3917
= 3917 1
= 3487 208
add0 142
law 28201
refl 3998
law 28203
subst 28200 3997 142 28202 28204
addS 142 0
law 28206
subst 28199 3998 720 28205 28207
refl 3915
law 28209
subst 28198 3915 720 28208 28210
subst 28197 3915 3903 3923 28211
refl 26119
law 28213
subst 28196 720 3903 28212 28214
subst 28174 28175 27994 28195 28215
refl 26120
law 28217
subst 28173 26119 27994 28216 28218
subst 28118 28155 28119 28172 28219
subst 28118 28119 27995 28154 28220
refl 28115
law 28222
subst 28117 26120 27995 28221 28223
= 27859 26152
refl 27855
law 28226
subst 28225 8 13 23352 28227
subst 27993 28115 27996 28224 28228
subst 27993 27996 27894 28114 28229
refl 27856
law 28231
subst 27992 27855 27894 28230 28232
subst 27889 27895 27887 27991 28233
subst 27888 27856 27887 28234 28232
+ 27884 28002
+ 21401 142
+ 27898 28237
+ 17 28238
+ 28239 28005
= 28240 1
+ 19374 27883
+ 27880 28242
+ 1 28243
+ 5 28244
+ 21295 28238
+ 27897 28246
+ 5 28247
+ 17 28248
= 28249 1
+ 5 28243
+ 1 28251
+ 17 28247
+ 5 28253
= 28254 8
= 28253 1
+ 5 28242
+ 27880 28257
+ 17 28246
+ 27897 28259
= 28260 27916
+ 17 21369
+ 21295 25
= 28262 28263
spec 7038 19374 7039
spec 28264 27883 28265
refl 28258
law 28267
subst 28261 28257 27885 28266 28268
+ 17 27916
+ 27897 25
= 28270 28271
spec 7038 27880 7039
spec 28272 28242 28273
subst 28256 28258 27886 28269 28274
refl 28252
law 28276
subst 28255 28251 27886 28275 28277
spec 7038 1 7039
spec 32 28243 28279
subst 28250 28252 27887 28278 28280
+ 27883 28002
+ 5 28282
+ 28238 28005
+ 17 28284
= 28285 25
= 28284 1
+ 19374 27882
+ 27880 28288
+ 1 28289
+ 27881 28290
+ 21295 28237
+ 27897 28292
+ 5 28293
+ 27898 28294
= 28295 1
+ 27881 28289
+ 1 28297
+ 27898 28293
+ 5 28299
= 28300 8
= 28299 1
+ 27881 28288
+ 27880 28303
+ 27898 28292
+ 27897 28305
= 28306 27916
+ 27898 21369
+ 27898 1
+ 21295 28309
= 28308 28310
+ 27934 1
+ 5 28312
= 27937 28313
all 28314
spec 34 27881 2509
spec 28315 19374 28316
spec 28311 27882 28317
refl 28304
law 28319
subst 28307 28303 28242 28318 28320
+ 27898 27916
+ 27897 28309
= 28322 28323
spec 28315 27880 28316
spec 28324 28288 28325
subst 28302 28304 28243 28321 28326
refl 28298
law 28328
subst 28301 28297 28243 28327 28329
+ 27898 8
+ 5 28309
= 28331 28332
spec 28315 1 28316
spec 28333 28289 28334
subst 28296 28298 28244 28330 28335
+ 27882 28002
+ 27881 28337
+ 28237 28005
+ 27898 28339
= 28340 28309
= 28339 1
+ 27880 21331
+ 1 28343
+ 21398 28344
+ 27897 21333
+ 5 28346
+ 21401 28347
= 28348 1
+ 21398 28343
+ 1 28350
+ 21401 28346
+ 5 28352
= 28353 8
= 28352 1
+ 21398 21331
+ 27880 28356
+ 21401 21333
+ 27897 28358
= 28359 27916
+ 21401 21369
+ 21295 21438
= 28361 28362
+ 21637 8
+ 21637 1
+ 5 28365
= 28364 28366
all 28367
spec 34 21398 2509
spec 28368 19374 28369
spec 28363 127 28370
refl 28357
law 28372
subst 28360 28356 28288 28371 28373
+ 21401 27916
+ 27897 21438
= 28375 28376
spec 28368 27880 28369
spec 28377 21331 28378
subst 28355 28357 28289 28374 28379
refl 28351
law 28381
subst 28354 28350 28289 28380 28382
+ 21401 8
+ 5 21438
= 28384 28385
spec 28368 1 28369
spec 28386 28343 28387
subst 28349 28351 28290 28383 28388
+ 127 28002
+ 21398 28390
+ 142 28005
+ 21401 28392
= 28393 21438
= 28392 1
+ 127 28001
+ 1 28396
+ 142 28004
+ 5 28398
= 28399 8
= 28398 1
+ 27880 21378
+ 27897 23076
= 28403 27916
refl 28402
law 28405
subst 28404 21378 21331 21379 28406
+ 142 27916
+ 27897 143
= 28408 28409
spec 3911 27880 3912
spec 28410 19374 28411
subst 28401 28402 28343 28407 28412
refl 28397
law 28414
subst 28400 28396 28343 28413 28415
spec 3911 1 3912
spec 19426 28001 28417
subst 28395 28397 28344 28416 28418
refl 28391
law 28420
subst 28394 28390 28344 28419 28421
+ 28237 1
+ 21401 143
= 28423 28424
+ 21638 1
= 28426 28364
all 28427
spec 23 21398 2509
spec 28428 127 28429
spec 28425 28002 28430
subst 28342 28391 28345 28422 28431
subst 28342 28345 28290 28389 28432
refl 28338
law 28434
subst 28341 28337 28290 28433 28435
+ 28238 1
+ 27898 28423
= 28437 28438
spec 27939 27882 27940
spec 28439 28002 28440
subst 28287 28338 28291 28436 28441
subst 28287 28291 28244 28336 28442
refl 28283
law 28444
subst 28286 28282 28244 28443 28445
+ 28239 1
+ 17 28437
= 28447 28448
spec 7093 27883 7094
spec 28449 28002 28450
subst 28241 28283 28245 28446 28451
subst 28241 28245 27887 28281 28452
+ 27884 26693
+ 28239 27872
= 28455 28447
= 27872 1
* 27995 1
* 27998 5
= 28459 1
* 27994 1
+ 55 28461
* 27997 5
+ 232 28463
= 28464 1
+ 1 28461
+ 5 28463
= 28467 8
= 28463 1
* 21237 1
+ 28470 1222
* 27896 5
+ 28472 1390
= 28473 1
+ 27880 1222
+ 27897 1390
= 28476 27916
refl 28475
law 28478
subst 28477 1222 19374 21305 28479
= 28473 23610
= 28472 1
* 142 19374
* 527 21295
= 28484 1
* 19345 527
* 21398 1
* 5 1222
= 28487 28488
spec 85 142 21299
spec 28489 527 28490
* 1247 527
* 1219 671
= 28493 21287
refl 28492
law 28495
subst 28494 1247 19345 19377 28496
= 1 28493
* 1219 1
* 527 59
= 28499 28500
spec 20237 1 20238
spec 28501 527 28502
subst 28498 28492 28483 28503 28496
subst 28485 28492 28486 28497 28504
subst 28485 28486 27880 28491 28505
* 142 1222
* 527 1390
= 28508 1222
refl 28507
law 28510
subst 28509 1222 19374 21305 28511
* 27896 1
* 527 1392
= 28513 28514
spec 20237 527 20238
spec 28515 1 28516
subst 28482 28507 28483 28512 28517
subst 28482 28483 27880 28506 28518
refl 28471
law 28520
subst 28481 28470 27880 28519 28521
subst 28474 28475 28001 28480 28522
* 27997 1
+ 28513 1392
= 28524 28525
* 28146 1
* 27933 1
+ 28528 59
= 28527 28529
all 28530
spec 80 21237 2509
spec 28531 527 28532
spec 28526 1 28533
subst 28469 28471 28001 28523 28534
refl 28466
law 28536
subst 28468 28461 28001 28535 28537
+ 1 28463
= 28464 28539
refl 28462
law 28541
subst 28540 55 1 19405 28542
subst 28465 28466 28002 28538 28543
* 27998 1
+ 55 28524
= 28545 28546
spec 7759 27994 7760
spec 28547 1 28548
subst 28460 28462 28002 28544 28549
= 27872 64
subst 28551 26120 27995 28221 27875
subst 28457 28458 28002 28550 28552
refl 28454
law 28554
subst 28456 26693 28002 28553 28555
+ 1 27872
= 27878 28557
= 27869 1
= 27869 3989
= 27868 1
= 27868 70
refl 27862
law 28563
subst 28562 26120 27995 28221 28564
subst 28561 28028 27891 28072 28565
refl 27863
law 28567
subst 28560 27862 27891 28566 28568
subst 28559 27919 27884 27951 28569
+ 27863 26693
refl 28571
law 28572
subst 28558 27863 27884 28570 28573
subst 27879 28454 28236 28556 28574
subst 27879 28236 27887 28453 28575
subst 27879 27887 27856 28235 28576
subst 27871 26693 17 27877 28577
subst 27861 27863 671 27867 28578
mp 27857 27858 28579
intro 28580
mp 27854 2509 28581
intro 28582
gen 28583
mp 27849 2509 28584
intro 28585
dne 28586
mp 27846 2509 28587
intro 28588
gen 28589
mp 624 27842 28590
intro 28591
dne 28592
mp 638 27836 28593
intro 28594
intro 28595
intro 28596
gen 28597
gen 28598
gen 28599
gen 28600
gen 28601
mp 648 27829 28602
intro 28603
* 825 1343
+ 127 28605
= 28606 1
* 1 19370
* 1 1376
* 127 127
* 17 28610
* 1 28611
+ 17 1376
+ 5 28613
+ 28612 28614
+ 28609 28615
+ 28608 28616
+ 64 28617
* 5 1343
+ 28619 127
* 28620 720
+ 28621 17
= 1 28622
= 28622 1
+ 28612 28613
+ 28609 28625
+ 28608 28626
+ 64 28627
+ 28628 5
* 5 1374
* 5 21226
* 142 142
* 127 28632
* 5 28633
+ 127 21226
+ 28634 28635
+ 28631 28636
+ 28630 28637
+ 8653 28638
+ 28639 17
= 28640 1
+ 28627 5
+ 64 28642
+ 28638 17
+ 8653 28644
= 28645 21980
= 28644 1
+ 28626 5
+ 28608 28648
+ 28637 17
+ 28630 28650
+ 28630 1
= 28651 28652
= 28650 1
+ 28625 5
+ 28609 28655
+ 28636 17
+ 28631 28657
+ 28631 1
= 28658 28659
= 28657 1
+ 28613 5
+ 28612 28662
+ 28635 17
+ 28634 28664
+ 28634 1
= 28665 28666
= 28664 1
+ 17 21968
+ 127 25
+ 17 128
= 28670 28671
spec 19427 5 19428
spec 28672 1376 28673
+ 1376 5
+ 17 28675
+ 21226 17
+ 127 28677
= 28678 128
spec 21275 5 21276
refl 28676
law 28681
subst 28679 28675 21968 28680 28682
+ 28635 1
+ 127 21273
= 28684 28685
spec 19441 1376 19442
spec 28686 5 28687
subst 28668 28676 28669 28683 28688
subst 28668 28669 28614 28674 28689
refl 28663
law 28691
subst 28667 28662 28614 28690 28692
+ 28636 1
+ 28634 28684
= 28694 28695
* 527 527
* 142 28697
* 17 28698
+ 28699 5
+ 28700 1
+ 28699 8
= 28701 28702
all 28703
spec 23 28612 2509
spec 28704 28613 28705
spec 28696 5 28706
subst 28661 28663 28615 28693 28707
refl 28656
law 28709
subst 28660 28655 28615 28708 28710
+ 28637 1
+ 28631 28694
= 28712 28713
* 17 21237
+ 28715 5
+ 28716 1
+ 28715 8
= 28717 28718
all 28719
spec 23 28609 2509
spec 28720 28625 28721
spec 28714 5 28722
subst 28654 28656 28616 28711 28723
refl 28649
law 28725
subst 28653 28648 28616 28724 28726
+ 28638 1
+ 28630 28712
= 28728 28729
* 17 21224
+ 28731 5
+ 28732 1
+ 28731 8
= 28733 28734
all 28735
spec 23 28608 2509
spec 28736 28626 28737
spec 28730 5 28738
subst 28647 28649 28617 28727 28739
refl 28643
law 28741
subst 28646 28642 28617 28740 28742
+ 28639 1
+ 8653 28728
= 28744 28745
+ 28675 1
+ 1376 8
= 28747 28748
all 28749
spec 23 64 2509
spec 28750 28627 28751
spec 28746 5 28752
subst 28641 28643 28618 28743 28753
= 28622 42
= 28621 1
+ 28609 17
+ 64 28757
* 28758 3964
+ 28631 127
+ 8653 28760
* 28761 3903
= 28762 1
+ 64 28608
+ 28764 28626
+ 8653 28630
+ 28766 1
+ 8653 28652
= 28767 28768
spec 28750 28608 28751
spec 28769 28626 28770
* 64 3964
* 28757 3964
+ 28772 28773
* 8653 3903
* 28760 3903
+ 28775 28776
= 28777 1
+ 28764 28773
+ 28766 28776
= 28780 28767
= 28776 1
+ 28609 28612
+ 28783 28613
+ 28631 28634
+ 28785 1
+ 28631 28666
= 28786 28787
spec 28720 28612 28721
spec 28788 28613 28789
* 28609 3964
* 17 3964
+ 28791 28792
* 28631 3903
* 127 3903
+ 28794 28795
= 28796 1
+ 28783 28792
+ 28785 28795
= 28799 28786
= 28795 1
+ 8211 1376
+ 8214 21226
= 28803 21274
refl 28802
law 28805
subst 28804 8211 17 8255 28806
spec 8267 127 8273
subst 28801 28802 28613 28807 28808
refl 28798
law 28810
subst 28800 28792 28613 28809 28811
+ 1 28795
= 28796 28813
= 28794 1
* 28609 51
* 28609 127
+ 28816 28817
* 28631 51
* 28631 142
+ 28819 28820
= 28821 1
+ 28609 28817
+ 28631 28820
= 28824 28659
= 28820 1
* 1376 127
* 1 28827
* 21226 142
* 5 28829
= 28830 59
* 21226 1
* 127 1247
= 28832 28833
spec 21359 127 21360
spec 28834 127 28835
refl 28828
law 28837
subst 28831 28827 28611 28836 28838
* 28631 1
* 5 28832
= 28840 28841
spec 85 1376 21299
spec 28842 127 28843
subst 28826 28828 28612 28839 28844
refl 28823
law 28846
subst 28825 28817 28612 28845 28847
+ 1 28820
= 28821 28849
spec 53 28609 2509
refl 28818
law 28852
subst 28850 28816 28609 28851 28853
subst 28822 28823 28783 28848 28854
* 28631 231
+ 28819 28840
= 28856 28857
* 28715 8
* 28715 5
* 28715 1
+ 28860 28861
= 28859 28862
all 28863
spec 74 28609 2509
spec 28864 51 28865
spec 28858 127 28866
subst 28815 28818 28783 28855 28867
refl 28793
law 28869
subst 28814 28791 28783 28868 28870
subst 28797 28798 28784 28812 28871
* 28760 1
+ 28840 416
= 28873 28874
* 28716 1
+ 28861 59
= 28876 28877
all 28878
spec 80 28609 2509
spec 28879 17 28880
spec 28875 3964 28881
subst 28782 28793 28784 28872 28882
subst 28782 28784 28626 28790 28883
refl 28779
law 28885
subst 28781 28773 28626 28884 28886
+ 1 28776
= 28777 28888
= 28775 1
* 64 51
* 64 127
+ 28891 28892
* 8653 51
* 8653 142
+ 28894 28895
= 28896 1
+ 64 28892
+ 8653 28895
= 28899 21980
* 8653 1
* 5 70
= 28901 28902
spec 85 5 21299
spec 28903 127 28904
refl 28898
law 28906
subst 28900 28892 28608 28905 28907
+ 1 28895
= 28896 28909
spec 53 64 2509
refl 28893
law 28912
subst 28910 28891 64 28911 28913
subst 28897 28898 28764 28908 28914
* 8653 231
+ 28894 28901
= 28916 28917
* 1376 8
* 1376 5
+ 28920 21413
= 28919 28921
all 28922
spec 74 64 2509
spec 28923 51 28924
spec 28918 127 28925
subst 28890 28893 28764 28915 28926
refl 28774
law 28928
subst 28889 28772 28764 28927 28929
subst 28778 28779 28765 28887 28930
* 28761 1
+ 28901 28873
= 28932 28933
* 28675 1
+ 21413 59
= 28935 28936
all 28937
spec 80 64 2509
spec 28938 28757 28939
spec 28934 3964 28940
subst 28763 28774 28765 28931 28941
subst 28763 28765 28628 28771 28942
* 28758 461
* 28761 720
= 28945 28932
refl 28944
law 28947
subst 28946 461 3964 4011 28948
* 1 720
= 28621 28950
= 28620 1
+ 64 28609
+ 28953 17
+ 8653 28631
+ 28955 1
+ 8653 28659
= 28956 28957
spec 28750 28609 28751
spec 28958 17 28959
= 28620 21734
= 28619 1
* 1 21968
* 5 25
+ 8653 59
= 28964 28965
spec 73 5 19490
spec 28966 1376 28967
= 28619 59
= 1343 1
= 1343 42
refl 604
law 28972
subst 28971 511 1376 21553 28973
subst 28970 28675 21968 28680 28974
refl 607
law 28976
subst 28969 604 21968 28975 28977
subst 28962 28963 28953 28968 28978
refl 608
law 28980
subst 28961 607 28953 28979 28981
subst 28952 28954 28758 28960 28982
refl 609
law 28984
subst 28951 608 28758 28983 28985
subst 28756 28944 28759 28949 28986
subst 28756 28759 28628 28943 28987
refl 610
law 28989
subst 28755 609 28628 28988 28990
subst 28624 28629 28618 28754 28991
subst 28623 610 28618 28992 28990
+ 28612 21968
+ 28609 28994
+ 28608 28995
+ 64 28996
+ 17 28997
+ 17 21226
+ 28634 28999
+ 28631 29000
+ 28630 29001
+ 8653 29002
+ 127 29003
= 29004 1
+ 17 28996
+ 64 29006
+ 127 29002
+ 8653 29008
= 29009 21980
= 29008 1
+ 17 28995
+ 28608 29012
+ 127 29001
+ 28630 29014
= 29015 28652
= 29014 1
+ 17 28994
+ 28609 29018
+ 127 29000
+ 28631 29020
= 29021 28659
= 29020 1
+ 28612 28669
+ 127 28999
+ 28634 29025
= 29026 28666
refl 29024
law 29028
subst 29027 28669 28614 28674 29029
+ 127 28666
+ 28634 128
= 29031 29032
spec 19427 28612 19428
spec 29033 21968 29034
subst 29023 29024 28615 29030 29035
refl 29019
law 29037
subst 29022 29018 28615 29036 29038
+ 127 28659
+ 28631 128
= 29040 29041
spec 19427 28609 19428
spec 29042 28994 29043
subst 29017 29019 28616 29039 29044
refl 29013
law 29046
subst 29016 29012 28616 29045 29047
+ 127 28652
+ 28630 128
= 29049 29050
spec 19427 28608 19428
spec 29051 28995 29052
subst 29011 29013 28617 29048 29053
refl 29007
law 29055
subst 29010 29006 28617 29054 29056
+ 127 21980
+ 8653 128
= 29058 29059
spec 19427 64 19428
spec 29060 28996 29061
subst 29005 29007 28618 29057 29062
= 28606 128
= 28605 1
+ 1 8203
+ 51 29066
* 29067 21968
+ 5 21731
+ 51 29069
* 29070 28999
= 29071 1
+ 28608 28783
+ 64 29073
+ 21968 29074
+ 28630 28785
+ 8653 29076
+ 28999 29077
= 29078 1
+ 28612 1376
+ 28609 29080
+ 28608 29081
+ 64 29082
+ 5 29083
+ 28634 21226
+ 28631 29085
+ 28630 29086
+ 8653 29087
+ 17 29088
= 29089 1
+ 5 29082
+ 64 29091
+ 17 29087
+ 8653 29093
= 29094 21980
= 29093 1
+ 5 29081
+ 28608 29097
+ 17 29086
+ 28630 29099
= 29100 28652
= 29099 1
+ 5 29080
+ 28609 29103
+ 17 29085
+ 28631 29105
= 29106 28659
+ 17 28666
+ 28634 25
= 29108 29109
spec 7038 28612 7039
spec 29110 1376 29111
refl 29104
law 29113
subst 29107 29103 28994 29112 29114
+ 17 28659
+ 28631 25
= 29116 29117
spec 7038 28609 7039
spec 29118 29080 29119
subst 29102 29104 28995 29115 29120
refl 29098
law 29122
subst 29101 29097 28995 29121 29123
+ 17 28652
+ 28630 25
= 29125 29126
spec 7038 28608 7039
spec 29127 29081 29128
subst 29096 29098 28996 29124 29129
refl 29092
law 29131
subst 29095 29091 28996 29130 29132
+ 17 21980
+ 8653 25
= 29134 29135
spec 7038 64 7039
spec 29136 29082 29137
subst 29090 29092 28997 29133 29138
+ 1376 29074
+ 5 29140
+ 21226 29077
+ 17 29142
= 29143 25
= 29142 1
+ 1376 29073
+ 64 29146
+ 21226 29076
+ 8653 29148
= 29149 21980
= 29148 1
+ 1376 28783
+ 28608 29152
+ 21226 28785
+ 28630 29154
= 29155 28652
= 29154 1
+ 1376 28612
+ 28609 29158
+ 21226 28634
+ 28631 29160
= 29161 28659
spec 21275 28612 21276
refl 29159
law 29164
subst 29162 29158 29080 29163 29165
+ 21226 28659
+ 28631 21273
= 29167 29168
+ 21237 8
+ 21237 1
+ 5 29171
= 29170 29172
all 29173
spec 34 1376 2509
spec 29174 28609 29175
spec 29169 28612 29176
subst 29157 29159 29081 29166 29177
refl 29153
law 29179
subst 29156 29152 29081 29178 29180
+ 21226 28652
+ 28630 21273
= 29182 29183
spec 29174 28608 29175
spec 29184 28783 29185
subst 29151 29153 29082 29181 29186
refl 29147
law 29188
subst 29150 29146 29082 29187 29189
+ 21226 21980
+ 8653 21273
= 29191 29192
spec 29174 64 29175
spec 29193 29073 29194
subst 29145 29147 29083 29190 29195
refl 29141
law 29197
subst 29144 29140 29083 29196 29198
+ 28999 1
+ 17 21273
= 29200 29201
spec 7093 1376 7094
spec 29202 29074 29203
subst 29079 29141 29084 29199 29204
subst 29079 29084 28997 29139 29205
* 51 21968
* 29066 21968
+ 29207 29208
* 51 28999
* 29069 28999
+ 29210 29211
= 29212 1
+ 21968 29208
+ 28999 29211
= 29215 29200
= 29211 1
+ 28608 28612
+ 28953 29218
+ 28630 28634
+ 28955 29220
= 29221 1
+ 28609 29218
+ 64 29223
+ 28631 29220
+ 8653 29225
= 29226 21980
+ 28631 28652
+ 28630 28659
= 29228 29229
+ 28715 1
+ 5 29231
= 28718 29232
all 29233
spec 34 28609 2509
spec 29234 28608 29235
spec 29230 28612 29236
refl 29224
law 29238
subst 29227 29223 29073 29237 29239
spec 28958 29218 28959
subst 29222 29224 29074 29240 29241
* 8203 21968
+ 28963 29243
* 5 28999
* 21731 28999
+ 29245 29246
= 29247 1
+ 28953 29243
+ 28955 29246
= 29250 28956
= 29246 1
* 8203 5
* 8203 1376
+ 29253 29254
* 21731 17
* 21731 21226
+ 29256 29257
= 29258 1
+ 28608 29254
+ 28630 29257
= 29261 28652
= 29257 1
* 127 1376
* 1 29264
* 142 21226
* 5 29266
= 29267 59
= 29266 1
* 511 127
* 1342 142
= 29271 19345
refl 29270
law 29273
subst 29272 511 1376 21553 29274
= 1 29271
* 1342 1
* 142 416
= 29277 29278
all 28501
spec 86 127 2509
spec 29280 17 29281
spec 29279 127 29282
subst 29276 29270 29264 29283 29274
subst 29269 29270 28827 29275 29284
subst 29269 28827 28611 28836 29285
refl 29265
law 29287
subst 29268 29264 28611 29286 29288
* 21731 1
* 5 1247
= 29290 29291
spec 85 127 21299
spec 29292 1376 29293
subst 29263 29265 28612 29289 29294
refl 29260
law 29296
subst 29262 29254 28612 29295 29297
+ 1 29257
= 29258 29299
= 29256 1
* 1 163
* 5 161
= 29303 59
refl 29302
law 29305
subst 29304 163 19370 24183 29306
spec 29292 5 29293
subst 29301 29302 28608 29307 29308
refl 29255
law 29310
subst 29300 29253 28608 29309 29311
subst 29259 29260 29218 29298 29312
* 21731 25
+ 29256 29290
= 29314 29315
* 21185 8
* 21185 5
* 21185 1
+ 29318 29319
= 29317 29320
all 29321
spec 74 8203 2509
spec 29322 5 29323
spec 29316 1376 29324
subst 29252 29255 29218 29313 29325
refl 29249
law 29327
subst 29251 29243 29218 29326 29328
+ 1 29246
= 29247 29330
refl 29244
law 29332
subst 29331 28963 28953 28968 29333
subst 29248 29249 29219 29329 29334
* 29069 1
+ 59 29290
= 29336 29337
spec 79 8203 28110
spec 29338 21968 29339
subst 29217 29244 29219 29335 29340
subst 29217 29219 29074 29242 29341
refl 29214
law 29343
subst 29216 29208 29074 29342 29344
+ 1 29211
= 29212 29346
= 29210 1
* 51 1376
+ 232 29349
* 51 21226
+ 5087 29351
= 29352 1
+ 5 29349
+ 17 29351
= 29355 25
spec 56 1376 2509
refl 29354
law 29358
subst 29356 29349 1376 29357 29359
+ 1 29351
= 29352 29361
refl 29350
law 29363
subst 29362 232 5 7743 29364
subst 29353 29354 21968 29360 29365
* 51 25
+ 5087 55
= 29367 29368
spec 8014 5 8015
spec 29369 1376 29370
subst 29348 29350 21968 29366 29371
refl 29209
law 29373
subst 29347 29207 21968 29372 29374
subst 29213 29214 29075 29345 29375
* 29070 1
+ 55 29336
= 29377 29378
spec 7759 29066 7760
spec 29379 21968 29380
subst 29072 29209 29075 29376 29381
subst 29072 29075 28997 29206 29382
* 29067 604
* 29070 1343
= 29385 29377
refl 29384
law 29387
subst 29386 604 21968 28975 29388
* 1 1343
= 28605 29390
= 825 1
+ 29066 51
+ 29069 51
= 29394 1
+ 51 8203
+ 1 29396
+ 5 231
= 29398 7146
spec 34 1 2509
spec 33 51 29400
spec 29399 8203 29401
+ 8203 51
+ 1 29403
+ 21731 51
+ 5 29405
= 29406 8
+ 21731 1
+ 1 21731
= 29408 29409
spec 15 8203 2509
spec 29410 51 29411
refl 29404
law 29413
subst 29407 29403 29396 29412 29414
+ 29069 1
+ 5 29408
= 29416 29417
spec 22 8203 27988
spec 29418 51 29419
subst 29395 29404 29397 29415 29420
subst 29395 29397 29067 29402 29421
s 29066
= 1 29394
+ 29066 0
s 29425
+ 29069 0
s 29427
= 29428 208
add0 29066
law 29430
refl 29426
law 29432
subst 29429 29425 29066 29431 29433
addS 29066 0
law 29435
subst 29395 29426 29423 29434 29436
refl 29393
law 29438
subst 29424 29393 29423 29437 29439
= 825 208
= 727 1
* 3964 1
* 3903 5
= 29444 1
+ 55 416
+ 232 1245
= 29447 1
+ 1 416
+ 5 1245
= 29450 8
refl 29449
law 29452
subst 29451 416 8203 23303 29453
+ 1 1245
= 29447 29455
refl 29446
law 29457
subst 29456 55 1 19405 29458
subst 29448 29449 29066 29454 29459
spec 24339 1 24340
subst 29445 29446 29066 29460 29461
= 727 64
refl 466
law 29464
subst 29463 461 3964 4011 29465
subst 29442 29443 29066 29462 29466
refl 603
law 29468
subst 29441 466 29066 29467 29469
subst 29392 29423 29393 29440 29470
subst 29392 29393 29067 29422 29471
refl 605
law 29473
subst 29391 603 29067 29472 29474
subst 29065 29384 29068 29389 29475
subst 29065 29068 28997 29383 29476
refl 606
law 29478
subst 29064 605 28997 29477 29479
subst 28607 28998 28618 29063 29480
subst 28607 28618 610 28993 29481
gen 29482
gen 29483
gen 29484
gen 29485
mp 615 28604 29486
intro 29487
imp 582 27429
all 29489
imp 29490 89
all 29491
imp 29492 89
imp 219 29493
all 29494
spec 29494 1 2509
mp 107 29496 23974
intro 29497
imp 465 27429
all 29499
imp 29500 89
all 29501
imp 29502 89
imp 542 29503
imp 29494 29504
all 29505
imp 8477 593
all 29507
imp 29508 89
all 29509
imp 29510 89
imp 112 29511
ind 29494
* 6 127
s 29514
* 29515 1
* 252 0
s 29517
= 29516 29518
imp 29519 89
all 29520
imp 29521 89
imp 8477 29522
all 29523
spec 29509 0 2509
mp 29524 29525 8496
intro 29526
intro 29527
mp 29512 29513 29528
spec 26652 5 26653
mp 117 29530 26655
mp 542 29531 2509
mp 219 2509 29532
* 26147 17
s 29534
= 27439 29535
imp 29536 89
all 29537
imp 29538 89
imp 23723 29539
all 29540
imp 29541 89
all 29542
imp 29543 89
* 547 5
= 29545 27628
imp 29546 89
all 29547
imp 29548 89
imp 29549 89
all 29550
* 673 5
= 29552 27639
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
imp 8610 29559
imp 22680 29560
imp 26145 29561
imp 18775 29562
imp 4499 4393
imp 407 29564
all 29565
* 844 5
s 27664
= 29567 29568
imp 29569 89
all 29570
imp 29571 89
imp 29572 89
all 29573
imp 29574 89
imp 542 29575
imp 26268 29576
imp 29566 29577
imp 26191 29578
all 29579
= 231 678
imp 29581 89
all 29582
imp 29583 89
= 59 849
imp 29585 89
all 29586
imp 29587 89
imp 526 29588
imp 407 29589
all 29590
* 877 5
* 25480 1
s 29593
= 29592 29594
imp 29595 89
all 29596
imp 29597 89
imp 29598 89
all 29599
imp 29600 89
imp 542 29601
imp 538 29602
imp 29591 29603
imp 29584 29604
all 29605
all 29606
spec 563 127 2509
spec 29607 17 29608
spec 29580 17 29609
spec 29563 5 29610
mp 522 29611 2509
mp 534 29612 2509
mp 22676 29613 22718
mp 899 29614 2509
* 27769 17
s 29616
= 27797 29617
imp 29618 89
all 29619
imp 29620 89
imp 23738 29621
all 29622
imp 29623 89
all 29624
imp 29625 89
= 7 932
imp 29627 89
all 29628
imp 29629 89
* 26407 1
* 26438 17
s 29632
= 29631 29633
imp 29634 89
all 29635
imp 29636 89
imp 29630 29637
all 29638
imp 29639 89
all 29640
imp 29641 89
* 142 29617
+ 29643 17
* 27769 29644
s 29645
= 27797 29646
imp 29647 89
all 29648
imp 29649 89
imp 23738 29650
all 29651
* 17 27628
+ 29653 1
spec 29640 29654 2509
* 877 1
= 29656 5
imp 29657 89
all 29658
imp 29659 89
s 27872
* 27488 29661
* 127 29661
+ 29663 5
* 26147 29664
s 29665
= 1 29646
* 27769 1
s 29668
* 142 29669
+ 29670 1
* 27769 29671
s 29672
* 27771 29669
= 29673 29674
* 26438 1
s 29676
* 5 29677
+ 29678 1
* 26438 29679
s 29680
* 26438 5
s 29682
* 29683 29677
= 29681 29684
all 29685
spec 574 26147 2509
spec 29686 127 29687
spec 29675 5 29688
refl 29666
law 29690
subst 29667 29666 29662 29689 29691
imp 4064 89
* 27771 29617
= 27797 29694
imp 29695 89
all 29696
imp 29697 89
* 26438 527
s 29699
= 29656 29700
imp 29701 89
all 29702
imp 29703 89
* 29700 5
= 29656 29705
imp 29706 89
all 29707
imp 29708 89
imp 29704 29709
= 27721 17
imp 29711 89
all 29712
imp 29713 89
= 27721 69
imp 29715 89
all 29716
imp 29717 89
imp 29714 29718
all 29719
* 208 671
s 29721
spec 427 29722 2509
spec 29720 27488 29723
spec 29710 29661 29724
= 29631 29700
imp 29726 89
all 29727
imp 29728 89
imp 21776 29729
spec 29730 1 2509
spec 224 142 24444
spec 430 1 2509
spec 429 142 29733
mp 23738 29734 2509
mp 4491 29732 29735
mp 29693 29736 2509
mp 21686 29731 29737
mp 27801 29725 29738
mp 29698 2509 29739
intro 29740
* 26438 127
s 29742
* 29700 29743
= 29631 29744
imp 29745 89
all 29746
imp 29747 89
subst 1080 1 142 2509 4173
* 932 849
s 29750
* 29751 1
= 29752 5
imp 29753 89
all 29754
imp 29755 89
* 29661 27488
= 1 29694
* 27771 1
* 1 27771
= 29759 29760
spec 66 27488 2509
spec 29761 29661 29762
refl 29662
law 29764
subst 29758 29662 29757 29763 29765
* 25450 1
= 29767 29617
imp 29768 89
all 29769
imp 29770 89
= 29752 29743
imp 29772 89
all 29773
imp 29774 89
* 29743 5
= 29752 29776
imp 29777 89
all 29778
imp 29779 89
imp 29775 29780
* 1757 882
s 29782
* 29783 1
= 29784 17
imp 29785 89
all 29786
imp 29787 89
= 29784 69
imp 29789 89
all 29790
imp 29791 89
imp 29788 29792
all 29793
spec 427 25421 2509
spec 29794 29661 29795
spec 29781 27488 29796
* 25421 17
= 29798 29661
spec 29769 17 2509
mp 29799 29800 2509
intro 29801
mp 29771 29797 29802
subst 29756 29757 29662 29766 29803
subst 29748 142 1 29749 29804
mp 29698 2509 29805
intro 29806
mp 29693 29741 29807
intro 29808
dne 29809
subst 29660 29662 29666 29692 29810
intro 29811
gen 29812
mp 29652 29655 29813
intro 29814
mp 29642 2509 29815
intro 29816
gen 29817
mp 29548 2509 29818
intro 29819
dne 29820
mp 29626 2509 29821
intro 29822
gen 29823
mp 29551 29615 29824
intro 29825
dne 29826
mp 29544 2509 29827
intro 29828
gen 29829
mp 29492 29533 29830
intro 29831
dne 29832
intro 29833
intro 29834
gen 29835
mp 29506 29529 29836
mp 29495 29498 29837
intro 29838
intro 29839
gen 29840
gen 29841
mp 602 29488 29842
intro 29843
* 17 24139
+ 29845 5
* 127 29846
s 29847
= 29848 1
* 17 17
* 5 29850
* 1 29851
+ 7824 8653
+ 29852 29853
+ 51 29854
s 511
* 29856 24139
= 1 29857
= 29857 1
+ 51 8653
+ 51 7824
* 29860 29861
+ 51 1376
* 29863 24173
= 29864 1
+ 29852 8653
+ 29861 29866
* 5 28611
+ 29868 1376
+ 24173 29869
= 29870 1
+ 7824 29866
+ 51 29872
+ 19370 29869
+ 51 29874
= 29875 231
+ 29868 1
+ 19370 29877
+ 29868 19372
= 29878 29879
+ 1374 8
+ 5 24177
= 29881 29882
all 29883
spec 34 7824 2509
spec 29884 29852 29885
spec 29880 8653 29886
refl 29873
law 29888
subst 29876 29872 29854 29887 29889
+ 24173 1
+ 51 19372
= 29891 29892
spec 7148 7824 7149
spec 29893 29866 29894
subst 29871 29873 29855 29890 29895
* 51 29861
* 8653 29861
+ 29897 29898
* 51 24173
* 1376 24173
+ 29900 29901
= 29902 1
+ 29861 29898
+ 24173 29901
= 29905 29891
= 29901 1
+ 8653 29852
spec 21983 29852 21984
* 8653 7824
+ 28894 29910
* 1376 51
* 1376 19370
+ 29912 29913
= 29914 1
+ 8653 29910
+ 1376 29913
= 29917 21981
= 29913 1
* 1 29850
* 5 29920
* 5 28610
* 17 29922
= 29923 1
* 64 29850
spec 28903 29850 28904
* 59 29850
* 69 28610
* 1 28610
= 29928 29929
refl 29927
law 29931
subst 29930 59 64 23956 29932
= 1 29928
spec 21416 1 21417
spec 84 29850 29935
subst 29934 29927 29921 29936 29932
subst 29924 29927 29925 29933 29937
subst 29924 29925 29852 29926 29938
* 17 7824
* 5 29940
* 127 19370
* 17 29942
= 29943 70
= 29942 1
* 7824 17
spec 21345 17 21346
* 70 17
* 163 127
= 29949 8203
refl 29948
law 29951
subst 29950 70 7824 19383 29952
= 1 29949
spec 21357 17 21361
subst 29954 29948 29940 29955 29952
subst 29945 29948 29946 29953 29956
subst 29945 29946 29920 29947 29957
refl 29941
law 29959
subst 29944 29940 29920 29958 29960
spec 21415 7824 21418
subst 29919 29941 29921 29961 29962
subst 29919 29921 29852 29939 29963
refl 29916
law 29965
subst 29918 29910 29852 29964 29966
+ 1 29913
= 29914 29968
spec 53 8653 2509
refl 29911
law 29971
subst 29969 28894 8653 29970 29972
subst 29915 29916 29908 29967 29973
* 1376 231
+ 29912 21413
= 29975 29976
* 21226 8
* 21226 5
+ 29979 28832
= 29978 29980
all 29981
spec 74 8653 2509
spec 29982 51 29983
spec 29977 7824 29984
subst 29907 29911 29908 29974 29985
subst 29907 29908 29866 29909 29986
refl 29904
law 29988
subst 29906 29898 29866 29987 29989
+ 1 29901
= 29902 29991
= 29900 1
* 51 7824
+ 7992 29994
* 51 19370
+ 7992 29996
= 29997 1
+ 51 29994
+ 51 29996
= 30000 231
spec 56 7824 2509
refl 29999
law 30003
subst 30001 29994 7824 30002 30004
+ 1 29996
= 29997 30006
refl 29995
law 30008
subst 30007 7992 51 8003 30009
subst 29998 29999 29861 30005 30010
spec 8010 7824 8016
subst 29993 29995 29861 30011 30012
refl 29899
law 30014
subst 29992 29897 29861 30013 30015
subst 29903 29904 29867 29990 30016
* 29863 1
+ 55 21413
= 30018 30019
spec 7759 8653 7760
spec 30020 29861 30021
subst 29865 29899 29867 30017 30022
subst 29865 29867 29855 29896 30023
* 29860 565
* 29863 24139
= 30026 30018
= 24139 1
+ 7824 51
+ 1 19370
= 19372 30030
spec 15 7824 2509
spec 30031 51 30032
s 7824
= 1 24176
= 24176 1
+ 7824 0
s 30037
= 24194 208
add0 7824
law 30040
refl 30038
law 30042
subst 30039 30037 7824 30041 30043
addS 7824 0
law 30045
subst 30036 30038 30034 30044 30046
refl 30029
law 30048
subst 30035 30029 30034 30047 30049
= 24139 208
refl 565
law 30052
subst 30051 70 7824 19383 30053
subst 30028 30034 30029 30050 30054
subst 30028 30029 29861 30033 30055
refl 30025
law 30057
subst 30027 565 29861 30056 30058
* 1 24139
= 29857 30060
= 29856 1
+ 8653 51
spec 21983 51 21984
s 8653
+ 1376 51
= 1 30066
= 30066 1
+ 8653 0
s 30069
+ 1376 0
s 30071
= 30072 208
add0 8653
law 30074
refl 30070
law 30076
subst 30073 30069 8653 30075 30077
addS 8653 0
law 30079
subst 30068 30070 30065 30078 30080
refl 30063
law 30082
subst 30067 30063 30065 30081 30083
= 29856 208
refl 570
law 30086
subst 30085 69 8653 8661 30087
subst 30062 30065 30063 30084 30088
subst 30062 30063 29860 30064 30089
refl 571
law 30091
subst 30061 570 29860 30090 30092
subst 29859 30025 29862 30059 30093
subst 29859 29862 29855 30024 30094
subst 29858 571 29855 30095 30092
+ 29854 51
+ 19370 1376
+ 29868 30098
+ 30099 51
= 30100 1
+ 51 29853
+ 29852 30102
+ 29868 231
+ 51 29877
= 30104 30105
* 17 28633
+ 30107 8
+ 30107 1
+ 5 30109
= 30108 30110
all 30111
spec 34 29852 2509
spec 30112 51 30113
spec 30106 29853 30114
+ 29853 51
+ 29852 30116
+ 30098 51
+ 29868 30118
= 30119 29877
= 30118 1
+ 7824 29860
+ 19370 231
= 30123 29892
spec 29884 51 29885
spec 30124 8653 30125
+ 7824 30063
+ 19370 30066
= 30128 19372
refl 30127
law 30130
subst 30129 30063 29860 30064 30131
+ 30098 1
+ 19370 21981
= 30133 30134
+ 1374 5
+ 30136 1
= 30137 29881
all 30138
spec 23 7824 2509
spec 30139 8653 30140
spec 30135 51 30141
subst 30121 30127 30122 30132 30142
subst 30121 30122 30102 30126 30143
refl 30117
law 30145
subst 30120 30116 30102 30144 30146
+ 30099 1
+ 29868 30133
= 30148 30149
+ 30107 5
+ 30151 1
= 30152 30108
all 30153
spec 23 29852 2509
spec 30154 29853 30155
spec 30150 51 30156
subst 30101 30117 30103 30147 30157
subst 30101 30103 29855 30115 30158
s 29854
= 1 30100
+ 29854 0
s 30162
+ 30099 0
s 30164
= 30165 208
add0 29854
law 30167
refl 30163
law 30169
subst 30166 30162 29854 30168 30170
addS 29854 0
law 30172
subst 30101 30163 30160 30171 30173
refl 30097
law 30175
subst 30161 30097 30160 30174 30176
= 29848 208
= 29847 1
* 1 8653
+ 30180 5
+ 1 30181
* 17 30182
* 5 1376
+ 30184 17
+ 5 30185
* 127 30186
= 30187 1
* 17 30181
+ 70 30189
* 127 30185
+ 163 30191
= 30192 1
+ 7824 30189
+ 19370 30191
= 30195 19372
= 30191 1
* 17 30180
+ 30198 69
* 127 30184
+ 30200 511
= 30201 1
+ 29852 69
+ 29868 511
= 30204 29877
refl 30203
law 30206
subst 30205 69 8653 8661 30207
+ 1 511
= 30201 30209
= 30200 1
* 17 8653
* 1 30212
* 5 29264
= 30214 59
= 29264 1
* 8653 17
spec 21415 17 21418
* 69 17
= 29270 8203
refl 30219
law 30221
subst 30220 69 8653 8661 30222
= 1 29270
spec 21429 17 21430
subst 30224 30219 30212 30225 30222
subst 30216 30219 30217 30223 30226
subst 30216 30217 29851 30218 30227
refl 30213
law 30229
subst 30215 30212 29851 30228 30230
* 7824 8653
spec 21345 8653 21346
* 70 8653
* 163 1376
= 30235 28609
refl 30234
law 30237
subst 30236 70 7824 19383 30238
= 1 30235
spec 21357 8653 21361
subst 30240 30234 30198 30241 30238
subst 30211 30234 30232 30239 30242
subst 30211 30232 30213 30233 30243
subst 30211 30213 29852 30231 30244
refl 30199
law 30246
subst 30210 30198 29852 30245 30247
subst 30202 30203 29866 30208 30248
+ 30184 1
* 127 30250
+ 30200 416
= 30251 30252
spec 8271 30180 8272
spec 30253 5 30254
subst 30197 30199 29866 30249 30255
refl 30194
law 30257
subst 30196 30189 29866 30256 30258
+ 1 30191
= 30192 30260
refl 30190
law 30262
subst 30261 70 7824 19383 30263
subst 30193 30194 29872 30259 30264
spec 8271 1 8272
spec 28052 30181 30266
subst 30188 30190 29872 30265 30267
subst 30188 29872 29854 29887 30268
= 29847 416
= 29846 1
+ 30181 1
+ 30185 5
= 30273 1
+ 30180 13
+ 30184 8
+ 5 30250
= 30276 30277
* 17 21226
+ 30279 8
+ 30279 1
+ 5 30281
= 30280 30282
all 30283
spec 34 30180 2509
spec 30284 1 30285
spec 30278 5 30286
+ 30180 8
+ 30184 18
= 30289 30250
refl 30288
law 30291
subst 30290 8 13 23352 30292
+ 30185 1
+ 30184 25
= 30294 30295
+ 30279 5
+ 30297 1
= 30298 30280
all 30299
spec 23 30180 2509
spec 30300 5 30301
spec 30296 1 30302
subst 30274 30288 30275 30293 30303
subst 30274 30275 30182 30287 30304
= 29846 13
= 29845 1
* 5 29861
* 17 24173
= 30309 1
+ 5 30180
spec 7083 30180 7084
* 5 7824
+ 19480 30313
* 17 19370
+ 8211 30315
= 30316 1
+ 5 30313
+ 17 30315
= 30319 25
= 30315 1
* 64 17
spec 28903 17 28904
* 59 17
* 69 127
= 30325 8203
refl 30324
law 30327
subst 30326 59 64 23956 30328
= 1 30325
spec 84 17 29935
subst 30330 30324 30313 30331 30328
subst 30321 30324 30322 30329 30332
subst 30321 30322 30180 30323 30333
refl 30318
law 30335
subst 30320 30313 30180 30334 30336
+ 1 30315
= 30316 30338
refl 30314
law 30340
subst 30339 19480 5 28062 30341
subst 30317 30318 30311 30337 30342
spec 28069 7824 28070
subst 30310 30314 30311 30343 30344
subst 30310 30311 30181 30312 30345
= 29845 70
refl 566
law 30348
subst 30347 565 29861 30056 30349
subst 30307 30308 30181 30346 30350
refl 567
law 30352
subst 30306 566 30181 30351 30353
subst 30271 30272 30182 30305 30354
refl 568
law 30356
subst 30270 567 30182 30355 30357
subst 30179 30183 29854 30269 30358
refl 569
law 30360
subst 30178 568 29854 30359 30361
subst 29849 30160 30097 30177 30362
subst 29849 30097 29855 30159 30363
subst 29849 29855 571 30096 30364
gen 30365
gen 30366
gen 30367
mp 575 29844 30368
intro 30369
* 6054 5
* 25421 1
s 30372
= 30371 30373
imp 30374 89
all 30375
imp 30376 89
imp 30377 89
all 30378
imp 30379 89
= 58 527
imp 30381 89
all 30382
spec 26144 208 2509
spec 398 1 2509
mp 398 30384 30385
spec 22563 127 22565
+ 208 5
= 30388 17
spec 580 5 2509
+ 6 17
= 30391 1
+ 51 13
+ 183 5
= 1 30394
= 30394 1
+ 7444 5
= 30397 1
+ 51 18
= 30399 231
refl 7146
law 30401
subst 30400 8 13 23352 30402
spec 7923 1 7924
subst 30398 7146 30393 30403 30404
= 30394 13
refl 7
law 30407
subst 30406 6 7075 8099 30408
subst 30396 7145 30393 30405 30409
subst 30395 7 30393 30410 30408
+ 231 5
spec 7148 1 7149
spec 7147 5 30413
= 30391 42
refl 30388
law 30416
subst 30415 208 231 23891 30417
subst 30392 30412 30393 30414 30418
subst 30392 30393 7 30411 30419
subst 30392 7 17 2509 30420
mp 30389 30390 30421
intro 30422
mp 582 30387 30423
mp 21716 30424 2509
mp 8610 30386 30425
* 26289 5
s 29767
= 30427 30428
imp 30429 89
all 30430
imp 30431 89
imp 30432 89
all 30433
imp 30434 89
* 6054 1
* 6053 6053
* 6053 30437
s 30438
= 30436 30439
imp 30440 89
all 30441
= 231 6053
imp 30443 89
all 30444
imp 30445 89
spec 509 543 2509
spec 24646 527 24647
mp 24636 30448 24649
mp 26191 30449 2509
mp 30446 30447 30450
* 722 849
s 30452
* 30453 5
s 29752
= 30454 30455
imp 30456 89
all 30457
imp 30458 89
imp 30459 89
all 30460
imp 30461 89
* 720 26288
* 24098 30463
+ 30464 5
* 26289 30465
= 30466 30428
imp 30467 89
all 30468
imp 30469 89
* 461 6053
* 1807 30471
+ 30472 1
spec 30460 30473 2509
* 6054 30473
* 25421 30472
s 30476
= 30475 30477
spec 30468 30472 2509
= 30466 1
* 6054 30472
+ 30481 30436
* 26289 30464
+ 30483 30427
= 30484 1
+ 30481 30439
* 26288 26288
* 26288 30487
s 30488
+ 30483 30489
= 30490 1
* 672 30472
s 30492
+ 30481 30493
* 25359 30464
s 30495
+ 30483 30496
= 30497 1
+ 6054 672
* 30499 30472
s 30500
+ 26289 25359
* 30502 30464
s 30503
* 1 30464
s 30505
= 30504 30506
= 1 25450
= 25450 1
+ 461 183
* 30510 671
s 30511
+ 720 461
* 30513 678
s 30514
= 30515 1
+ 6053 672
s 30517
= 1 30502
+ 26289 1
+ 26288 1
s 30521
= 30520 30522
spec 11 6053 2509
spec 30523 672 30524
refl 30499
law 30526
subst 30519 30499 30518 30525 30527
= 30515 208
* 30513 1
+ 730 466
= 30530 30531
+ 722 5
* 30533 1
+ 19689 59
= 30534 30535
all 30536
spec 80 461 2509
spec 30537 183 30538
spec 30532 671 30539
refl 30512
law 30541
subst 30529 30511 30517 30540 30542
subst 30516 30518 30499 30528 30543
s 22080
= 25450 30545
+ 461 17
s 30547
= 1 30513
addS 461 17
law 30550
refl 30510
law 30552
subst 30549 30510 30548 30551 30553
= 722 208
+ 720 127
= 1 30556
refl 30547
law 30558
subst 30557 30547 142 2509 30559
refl 720
law 30561
subst 30555 142 30547 30560 30562
subst 28197 30548 30510 30554 30563
refl 25421
law 30565
subst 30546 720 30510 30564 30566
subst 30509 30512 30499 30544 30567
subst 30508 25421 30499 30568 30566
refl 30501
law 30570
subst 30507 30499 25421 30569 30571
+ 30481 30492
s 30573
+ 30483 30495
s 30575
= 30576 208
= 1 30503
* 30502 1
* 26289 1
* 25359 1
+ 30580 30581
= 30579 30582
+ 30453 5
* 30584 1
* 30453 1
+ 30586 59
= 30585 30587
all 30588
spec 80 6054 2509
spec 30589 672 30590
spec 30583 30472 30591
refl 30500
law 30593
subst 30578 30500 30573 30592 30594
refl 30574
law 30596
subst 30577 30573 30500 30595 30597
addS 30481 30492
law 30599
subst 30498 30574 30501 30598 30600
subst 30498 30501 30477 30572 30601
+ 30483 208
= 30490 30603
= 1 30495
= 30495 1
* 183 1807
* 671 30471
* 30607 30608
* 678 30463
* 1 30610
= 30611 30488
* 461 24098
= 1 30613
= 30613 1
* 461 364
* 720 25076
= 30617 730
refl 30616
law 30619
subst 30618 364 671 2509 30620
+ 30184 19370
+ 8653 30622
+ 5 30623
= 1 30617
= 30617 1
+ 5 8653
* 3964 30627
* 3903 28613
= 30629 1
+ 30627 30622
+ 28613 1
+ 17 21981
= 30632 30633
spec 7093 8653 7094
spec 30634 30622 30635
* 51 30627
* 127 30627
+ 30637 30638
* 51 28613
* 142 28613
+ 30640 30641
= 30642 1
+ 30627 30638
+ 28613 30641
= 30645 30632
= 30641 1
+ 19370 30184
spec 24179 30184 24180
* 127 8653
+ 163 30650
* 142 1376
+ 161 30652
= 30653 1
+ 19370 30650
+ 1374 30652
= 30656 24177
= 30652 1
* 5 511
* 17 1342
= 30660 70
refl 30659
law 30662
subst 30661 511 1376 21553 30663
* 19370 17
* 1374 1
* 17 1247
= 30666 30667
spec 21416 127 21417
spec 30668 17 30669
* 163 17
* 161 127
= 30672 8203
refl 30671
law 30674
subst 30673 163 19370 24183 30675
= 1 30672
* 161 1
* 142 70
= 30678 30679
spec 29280 5 29281
spec 30680 17 30681
subst 30677 30671 30650 30682 30675
subst 30658 30671 30665 30676 30683
subst 30658 30665 30659 30670 30684
subst 30658 30659 30184 30664 30685
refl 30655
law 30687
subst 30657 30650 30184 30686 30688
+ 1 30652
= 30653 30690
refl 30651
law 30692
subst 30691 163 19370 24183 30693
subst 30654 30655 30648 30689 30694
* 142 25
+ 161 1247
= 30696 30697
* 527 8
+ 1219 1222
= 30699 30700
all 30701
spec 74 127 2509
spec 30702 5 30703
spec 30698 8653 30704
subst 30647 30651 30648 30695 30705
subst 30647 30648 30622 30649 30706
refl 30644
law 30708
subst 30646 30638 30622 30707 30709
+ 1 30641
= 30642 30711
= 30640 1
* 51 8653
+ 232 30714
+ 5087 29349
= 30716 1
+ 5 30714
+ 17 29349
= 30719 25
spec 56 8653 2509
refl 30718
law 30722
subst 30720 30714 8653 30721 30723
+ 1 29349
= 30716 30725
refl 30715
law 30727
subst 30726 232 5 7743 30728
subst 30717 30718 30627 30724 30729
spec 29369 8653 29370
subst 30713 30715 30627 30730 30731
refl 30639
law 30733
subst 30712 30637 30627 30732 30734
subst 30643 30644 30631 30710 30735
spec 24339 30627 24340
subst 30630 30639 30631 30736 30737
subst 30630 30631 30624 30636 30738
* 3964 364
* 3903 25076
= 30741 24337
= 25076 1
* 7444 5
* 3964 17
= 30745 1
+ 232 69
+ 5087 511
= 30748 1
+ 5 69
+ 17 511
= 30751 25
refl 30750
law 30753
subst 30752 69 8653 8661 30754
= 30748 30209
refl 30747
law 30757
subst 30756 232 5 7743 30758
subst 30749 30750 30627 30755 30759
= 29443 29446
spec 7759 17 7760
spec 30761 5 30762
subst 30746 30747 30627 30760 30763
= 25076 7824
= 461 1
spec 21740 51 21741
= 1 3988
= 3988 1
= 3996 208
refl 8086
law 30771
subst 30770 3583 17 3585 30772
addS 17 0
law 30774
subst 30769 8086 183 30773 30775
refl 7080
law 30777
subst 30768 7080 183 30776 30778
subst 30766 7080 7444 30767 30779
refl 364
law 30781
subst 30765 183 7444 30780 30782
subst 30743 30744 30627 30764 30783
refl 30740
law 30785
subst 30742 364 30627 30784 30786
* 1 25076
= 30617 30788
subst 30789 461 3964 4011 30620
subst 30626 30740 30628 30787 30790
subst 30626 30628 30624 30739 30791
subst 30625 30616 30624 30792 30620
* 7444 24316
+ 17 1374
* 3964 30795
= 30796 1
+ 8653 30184
+ 24316 30798
+ 1376 30279
+ 30795 30800
= 30801 1
+ 19370 30798
+ 5 30803
+ 1374 30800
+ 17 30805
= 30806 25
= 30805 1
+ 8653 30648
+ 1374 30279
+ 1376 30810
= 30811 21981
refl 30809
law 30813
subst 30812 30648 30622 30649 30814
+ 1374 21981
+ 1376 24177
= 30816 30817
+ 21224 8
+ 5 21458
= 30819 30820
all 30821
spec 34 19370 2509
spec 30822 8653 30823
spec 30818 30184 30824
subst 30808 30809 30623 30815 30825
refl 30804
law 30827
subst 30807 30803 30623 30826 30828
+ 30795 1
+ 17 24177
= 30830 30831
spec 7093 19370 7094
spec 30832 30798 30833
subst 30802 30804 30624 30829 30834
* 51 24316
* 17 24316
+ 30836 30837
* 51 30795
* 127 30795
+ 30839 30840
= 30841 1
+ 24316 30837
+ 30795 30840
= 30844 30830
= 30840 1
+ 69 30315
* 127 1374
+ 511 30848
= 30849 1
+ 8653 30315
+ 1376 30848
= 30852 21981
= 30848 1
* 8653 127
spec 21415 127 21418
* 511 142
= 30857 19345
refl 30325
law 30859
subst 30858 69 8653 8661 30860
= 1 30857
spec 21429 127 21430
subst 30862 30325 30315 30863 30860
subst 30854 30325 30855 30861 30864
subst 30854 30855 30184 30856 30865
refl 30851
law 30867
subst 30853 30315 30184 30866 30868
+ 1 30848
= 30849 30870
refl 30847
law 30872
subst 30871 69 8653 8661 30873
subst 30850 30851 30798 30869 30874
* 127 25
+ 511 416
= 30876 30877
spec 8271 5 8272
spec 30878 19370 30879
subst 30846 30847 30798 30875 30880
refl 30843
law 30882
subst 30845 30837 30798 30881 30883
+ 1 30840
= 30841 30885
= 30839 1
+ 232 29996
* 51 1374
+ 5087 30889
= 30890 1
+ 5 29996
+ 17 30889
= 30893 25
spec 56 19370 2509
refl 30892
law 30896
subst 30894 29996 19370 30895 30897
+ 1 30889
= 30890 30899
refl 30888
law 30901
subst 30900 232 5 7743 30902
subst 30891 30892 24316 30898 30903
spec 29369 19370 29370
subst 30887 30888 24316 30904 30905
refl 30838
law 30907
subst 30886 30836 24316 30906 30908
subst 30842 30843 30799 30884 30909
spec 30761 24316 30762
subst 30797 30838 30799 30910 30911
subst 30797 30799 30624 30835 30912
* 7444 1807
* 3964 24098
= 30915 29443
refl 30914
law 30917
subst 30916 1807 24316 24347 30918
* 1 24098
= 30613 30920
refl 30607
law 30922
subst 30921 183 7444 30780 30923
subst 30615 30914 30794 30919 30924
subst 30615 30794 30624 30913 30925
subst 30615 30624 30616 30793 30926
subst 30615 30616 6053 30621 30927
subst 30614 30607 6053 30928 30923
* 26288 1
= 30930 30488
= 1 30610
= 30610 1
* 671 461
* 30934 6053
* 678 720
* 30936 26288
* 1 26288
= 30937 30938
= 21007 22080
spec 66 671 2509
spec 30940 461 30941
refl 30935
law 30943
subst 30939 30934 6053 30942 30944
= 1 30937
* 30936 1
* 678 730
= 30947 30948
* 21035 1
* 849 59
= 30950 30951
all 30952
spec 86 671 2509
spec 30953 461 30954
spec 30949 6053 30955
subst 30946 30935 30608 30956 30944
subst 30933 30935 30437 30945 30957
refl 30608
law 30959
subst 30932 30608 30437 30958 30960
refl 30438
law 30962
subst 30931 30437 30608 30961 30963
subst 30612 6053 30607 30929 30964
* 24098 1
* 25359 30966
* 30613 21007
= 30967 30968
* 25405 59
* 727 21037
= 30970 30971
all 30972
* 4984 59
* 1035 70
= 30974 30975
all 30976
all 30977
spec 517 183 2509
spec 30978 671 30979
spec 30973 1807 30980
spec 30969 30471 30981
subst 30606 30609 30438 30965 30982
refl 30492
law 30984
subst 30605 30492 30438 30983 30985
refl 30486
law 30987
subst 30604 30438 30492 30986 30988
subst 30491 30494 30477 30602 30989
+ 30483 1
= 30484 30991
refl 30482
law 30993
subst 30992 30436 30439 2509 30994
subst 30485 30486 30477 30990 30995
+ 30464 1
* 26289 30997
+ 30483 30580
= 30998 30999
* 30453 8
+ 30454 30586
= 31001 31002
all 31003
spec 74 6054 2509
spec 31004 30472 31005
spec 31000 1 31006
subst 30480 30482 30477 30996 31007
mp 30478 30479 31008
intro 31009
mp 30470 30474 31010
intro 31011
mp 30462 2509 31012
intro 31013
gen 31014
mp 30442 30451 31015
intro 31016
dne 31017
mp 30435 2509 31018
intro 31019
gen 31020
mp 30383 30426 31021
intro 31022
dne 31023
mp 30380 2509 31024
intro 31025
gen 31026
mp 541 2509 31027
intro 31028
dne 31029
intro 31030
intro 31031
intro 31032
intro 31033
gen 31034
gen 31035
gen 31036
gen 31037
mp 564 30370 31038
intro 31039
* 1342 69
= 31041 1
* 127 83
* 127 69
* 142 31044
= 31045 1
* 127 28902
* 161 163
= 1 31048
spec 30680 70 30681
refl 513
law 31051
subst 31049 513 31047 31050 31052
= 31045 1247
= 31044 1
* 17 163
= 1 31056
= 31056 1
= 31056 70
refl 28902
law 31060
subst 31059 70 7824 19383 31061
subst 31058 30313 30180 30334 31062
subst 31057 28902 30180 31063 31061
* 17 64
= 30650 1
* 1 69
= 30659 59
refl 31067
law 31069
subst 31068 69 8653 8661 31070
* 7824 5
spec 21345 5 21346
* 70 5
= 30671 7824
refl 31074
law 31076
subst 31075 70 7824 19383 31077
= 1 30671
spec 21357 5 21361
subst 31079 31074 31065 31080 31077
subst 31066 31074 31072 31078 31081
subst 31066 31072 31067 31073 31082
subst 31066 31067 30180 31071 31083
= 31044 416
refl 83
law 31086
subst 31085 59 64 23956 31087
subst 31055 31065 30180 31084 31088
subst 31055 30180 28902 31064 31089
refl 31043
law 31091
subst 31054 83 28902 31090 31092
subst 31046 31047 513 31053 31093
spec 29279 59 29282
subst 31042 31043 513 31094 31095
gen 31096
gen 31097
gen 31098
gen 31099
mp 518 31040 31100
intro 31101
* 17 29850
s 31103
= 1062 31104
imp 31105 89
all 31106
imp 31107 89
s 59
* 6 31109
= 31110 504
spec 31106 31109 2509
s 64
* 208 31113
* 1 1
* 1 31115
s 31116
= 31114 31117
* 6 5
s 31119
* 300 31120
= 31121 1
+ 31115 31116
+ 31115 31123
+ 31115 31124
+ 1 31125
+ 1 31126
+ 1 31127
+ 51 31128
+ 51 31129
* 208 208
* 208 31131
s 31132
* 6 6
* 6 31134
s 31135
= 1 31136
= 31136 1
+ 31129 51
+ 502 503
+ 502 31140
+ 502 31141
+ 5 31142
+ 5 31143
+ 5 31144
+ 51 31145
+ 31146 51
= 31147 1
+ 31128 51
+ 51 31149
+ 31145 51
+ 51 31151
= 31152 231
= 31151 1
+ 51 31127
+ 1 31155
spec 29399 31127 29401
+ 31127 51
+ 1 31158
+ 31144 51
+ 5 31160
= 31161 8
= 31160 1
+ 51 31126
+ 1 31164
spec 29399 31126 29401
+ 31126 51
+ 1 31167
+ 31143 51
+ 5 31169
= 31170 8
= 31169 1
+ 51 31125
+ 1 31173
spec 29399 31125 29401
+ 31125 51
+ 1 31176
+ 31142 51
+ 5 31178
= 31179 8
= 31178 1
+ 51 31124
+ 31115 31182
+ 502 231
+ 502 1
+ 51 31185
= 31184 31186
+ 29850 8
+ 29850 1
+ 5 31189
= 31188 31190
all 31191
spec 34 31115 2509
spec 31192 51 31193
spec 31187 31124 31194
+ 31124 51
+ 31115 31196
+ 31141 51
+ 502 31198
= 31199 31185
= 31198 1
+ 51 31123
+ 31115 31202
spec 31187 31123 31194
+ 31123 51
+ 31115 31205
+ 31140 51
+ 502 31207
= 31208 31185
= 31207 1
+ 51 31116
+ 31115 31211
spec 31187 31116 31194
+ 31116 51
+ 31115 31214
+ 503 51
+ 502 31216
= 31217 31185
+ 503 1
+ 1 503
= 31219 31220
spec 15 31116 2509
spec 31221 51 31222
refl 31215
law 31224
subst 31218 31214 31211 31223 31225
+ 31140 1
+ 502 31219
= 31227 31228
+ 29850 5
+ 31230 1
= 31231 31188
all 31232
spec 23 31115 2509
spec 31233 31116 31234
spec 31229 51 31235
subst 31210 31215 31212 31226 31236
subst 31210 31212 31202 31213 31237
refl 31206
law 31239
subst 31209 31205 31202 31238 31240
+ 31141 1
+ 502 31227
= 31242 31243
spec 31233 31123 31234
spec 31244 51 31245
subst 31201 31206 31203 31241 31246
subst 31201 31203 31182 31204 31247
refl 31197
law 31249
subst 31200 31196 31182 31248 31250
+ 31142 1
+ 502 31242
= 31252 31253
spec 31233 31124 31234
spec 31254 51 31255
subst 31181 31197 31183 31251 31256
subst 31181 31183 31173 31195 31257
refl 31177
law 31259
subst 31180 31176 31173 31258 31260
+ 31143 1
+ 5 31252
= 31262 31263
spec 22 31125 27988
spec 31264 51 31265
subst 31172 31177 31174 31261 31266
subst 31172 31174 31164 31175 31267
refl 31168
law 31269
subst 31171 31167 31164 31268 31270
+ 31144 1
+ 5 31262
= 31272 31273
spec 22 31126 27988
spec 31274 51 31275
subst 31163 31168 31165 31271 31276
subst 31163 31165 31155 31166 31277
refl 31159
law 31279
subst 31162 31158 31155 31278 31280
+ 31145 1
+ 5 31272
= 31282 31283
spec 22 31127 27988
spec 31284 51 31285
subst 31154 31159 31156 31281 31286
subst 31154 31156 31129 31157 31287
refl 31150
law 31289
subst 31153 31149 31129 31288 31290
+ 31146 1
+ 51 31282
= 31292 31293
spec 7148 31128 7149
spec 31294 51 31295
subst 31148 31150 31130 31291 31296
s 31129
= 1 31147
+ 31129 0
s 31300
+ 31146 0
s 31302
= 31303 208
add0 31129
law 31305
refl 31301
law 31307
subst 31304 31300 31129 31306 31308
addS 31129 0
law 31310
subst 31148 31301 31298 31309 31311
refl 31139
law 31313
subst 31299 31139 31298 31312 31314
= 31136 208
= 31135 1
+ 1 31115
+ 1 31318
+ 51 31319
* 231 31320
+ 5 502
+ 5 31322
+ 51 31323
* 7075 31324
= 31325 1
+ 1 31124
+ 31320 31327
+ 5 31141
+ 31324 31329
= 31330 1
+ 31319 31327
+ 51 31332
+ 31323 31329
+ 51 31334
= 31335 231
= 31334 1
+ 31318 31327
+ 1 31338
+ 31322 31329
+ 5 31340
= 31341 8
= 31340 1
+ 31115 31327
+ 1 31344
+ 502 31329
+ 5 31346
= 31347 8
+ 502 8
+ 5 31185
= 31349 31350
spec 31192 1 31193
spec 31351 31124 31352
refl 31345
law 31354
subst 31348 31344 31126 31353 31355
+ 31322 1
= 31357 31350
spec 22 31115 27988
spec 31358 31327 31359
subst 31343 31345 31127 31356 31360
refl 31339
law 31362
subst 31342 31338 31127 31361 31363
+ 31323 1
+ 5 31357
= 31365 31366
spec 22 31318 27988
spec 31367 31327 31368
subst 31337 31339 31128 31364 31369
refl 31333
law 31371
subst 31336 31332 31128 31370 31372
+ 31324 1
+ 51 31365
= 31374 31375
spec 7148 31319 7149
spec 31376 31327 31377
subst 31331 31333 31129 31373 31378
* 51 31320
* 1 31320
+ 31380 31381
* 51 31324
* 5 31324
+ 31383 31384
= 31385 1
+ 31320 31381
+ 31324 31384
= 31388 31374
= 31384 1
* 1 31319
+ 52 31391
* 5 31323
+ 19480 31393
= 31394 1
+ 1 31391
+ 5 31393
= 31397 8
= 31393 1
* 1 31318
+ 31115 31400
* 5 31322
+ 502 31402
= 31403 31185
* 5 8
+ 502 59
= 31405 31406
spec 73 1 19490
spec 31407 31115 31408
refl 31401
law 31410
subst 31404 31400 31123 31409 31411
spec 31407 31318 31408
subst 31399 31401 31124 31412 31413
refl 31396
law 31415
subst 31398 31391 31124 31414 31416
+ 1 31393
= 31394 31418
refl 31392
law 31420
subst 31419 52 1 19498 31421
subst 31395 31396 31327 31417 31422
spec 19505 31319 19506
subst 31390 31392 31327 31423 31424
refl 31387
law 31426
subst 31389 31381 31327 31425 31427
+ 1 31384
= 31385 31429
= 31383 1
* 51 31319
+ 7992 31432
* 51 31323
+ 7992 31434
= 31435 1
+ 51 31432
+ 51 31434
= 31438 231
= 31434 1
* 51 31318
+ 55 31441
* 51 31322
+ 232 31443
= 31444 1
+ 1 31441
+ 5 31443
= 31447 8
= 31443 1
* 51 31115
+ 55 31450
* 51 502
+ 232 31452
= 31453 1
+ 1 31450
+ 5 31452
= 31456 8
spec 56 31115 2509
refl 31455
law 31459
subst 31457 31450 31115 31458 31460
+ 1 31452
= 31453 31462
refl 31451
law 31464
subst 31463 55 1 19405 31465
subst 31454 31455 31318 31461 31466
spec 8014 1 8015
spec 8013 31115 31468
subst 31449 31451 31318 31467 31469
refl 31446
law 31471
subst 31448 31441 31318 31470 31472
+ 1 31443
= 31444 31474
refl 31442
law 31476
subst 31475 55 1 19405 31477
subst 31445 31446 31319 31473 31478
spec 8013 31318 31468
subst 31440 31442 31319 31479 31480
refl 31437
law 31482
subst 31439 31432 31319 31481 31483
+ 1 31434
= 31435 31485
refl 31433
law 31487
subst 31486 7992 51 8003 31488
subst 31436 31437 31320 31484 31489
spec 8010 31319 8016
subst 31431 31433 31320 31490 31491
refl 31382
law 31493
subst 31430 31380 31320 31492 31494
subst 31386 31387 31328 31428 31495
spec 7759 1 7760
spec 7758 31320 31497
subst 31326 31382 31328 31496 31498
subst 31326 31328 31129 31379 31499
* 231 31131
* 7075 31134
= 31502 7756
= 31134 1
* 231 231
* 7075 7075
= 31506 1
+ 231 31318
spec 7147 31318 30413
* 1 231
+ 8008 31510
* 5 7075
+ 7927 31512
= 31513 1
+ 231 31510
+ 7075 31512
= 31516 7145
= 31512 1
+ 52 31115
+ 19480 502
+ 1 502
= 31520 31521
refl 31519
law 31523
subst 31522 52 1 19498 31524
spec 19505 1 19506
subst 31518 31519 31318 31525 31526
refl 31515
law 31528
subst 31517 31510 31318 31527 31529
+ 1 31512
= 31513 31531
= 7927 1
= 7993 1
+ 51 55
= 7996 231
refl 31535
law 31537
subst 31536 55 1 19405 31538
+ 1 232
= 7993 31540
refl 8009
law 31542
subst 31541 7992 51 8003 31543
subst 31534 31535 231 31539 31544
spec 8010 1 8016
subst 31533 8009 231 31545 31546
refl 31511
law 31548
subst 31532 8008 231 31547 31549
subst 31514 31515 31508 31530 31550
spec 7758 231 31497
subst 31507 31511 31508 31551 31552
subst 31507 31508 31320 31509 31553
* 231 208
* 7075 6
= 31556 7756
refl 31555
law 31558
subst 31557 208 231 23891 31559
* 1 6
= 31134 31561
refl 31131
law 31563
subst 31562 208 231 23891 31564
subst 31504 31555 31505 31560 31565
subst 31504 31505 31320 31554 31566
refl 31501
law 31568
subst 31503 31131 31320 31567 31569
* 1 31134
= 31135 31571
refl 31132
law 31573
subst 31572 208 231 23891 31574
subst 31317 31501 31321 31570 31575
subst 31317 31321 31129 31500 31576
refl 31133
law 31578
subst 31316 31132 31129 31577 31579
subst 31138 31298 31139 31315 31580
subst 31138 31139 31130 31297 31581
subst 31137 31133 31130 31582 31579
+ 51 31318
* 7584 31584
+ 51 31322
* 7439 31586
= 31587 1
+ 1 31327
+ 51 31589
+ 31584 31590
+ 5 31329
+ 51 31592
+ 31586 31593
= 31594 1
+ 31318 31590
+ 51 31596
+ 31322 31593
+ 51 31598
= 31599 231
= 31598 1
+ 31115 31590
+ 1 31602
+ 502 31593
+ 5 31604
= 31605 8
= 31604 1
+ 31115 31589
+ 51 31608
+ 502 31592
+ 51 31610
= 31611 231
= 31610 1
spec 31351 31327 31352
subst 31613 31345 31127 31356 31614
refl 31609
law 31616
subst 31612 31608 31127 31615 31617
spec 31187 31589 31194
subst 31607 31609 31155 31618 31619
refl 31603
law 31621
subst 31606 31602 31155 31620 31622
spec 31358 31590 31359
subst 31601 31603 31156 31623 31624
subst 31601 31156 31129 31157 31625
refl 31597
law 31627
subst 31600 31596 31129 31626 31628
+ 31586 1
+ 51 31357
= 31630 31631
spec 7148 31318 7149
spec 31632 31590 31633
subst 31595 31597 31130 31629 31634
* 51 31584
* 231 31584
+ 31636 31637
* 51 31586
* 7075 31586
+ 31639 31640
= 31641 1
+ 31584 31637
+ 31586 31640
= 31644 31630
= 31640 1
+ 1 31123
+ 31584 31647
+ 5 31140
+ 31586 31649
= 31650 1
+ 31318 31647
+ 51 31652
+ 31322 31649
+ 51 31654
= 31655 231
= 31654 1
+ 31115 31647
+ 1 31658
+ 502 31649
+ 5 31660
= 31661 8
spec 31351 31123 31352
refl 31659
law 31664
subst 31662 31658 31327 31663 31665
spec 31358 31647 31359
subst 31657 31659 31589 31666 31667
refl 31653
law 31669
subst 31656 31652 31589 31668 31670
spec 31632 31647 31633
subst 31651 31653 31590 31671 31672
* 1 31584
+ 31636 31674
* 5 31586
+ 31639 31676
= 31677 1
+ 31584 31674
+ 31586 31676
= 31680 31630
= 31676 1
+ 52 31400
+ 19480 31402
= 31684 1
+ 1 31400
+ 5 31402
= 31687 8
refl 31686
law 31689
subst 31688 31400 31123 31409 31690
+ 1 31402
= 31684 31692
refl 31683
law 31694
subst 31693 52 1 19498 31695
subst 31685 31686 31647 31691 31696
spec 19505 31318 19506
subst 31682 31683 31647 31697 31698
refl 31679
law 31700
subst 31681 31674 31647 31699 31701
+ 1 31676
= 31677 31703
= 31639 1
+ 7992 31441
+ 7992 31443
= 31707 1
+ 51 31441
+ 51 31443
= 31710 231
refl 31709
law 31712
subst 31711 31441 31318 31470 31713
= 31707 31474
refl 31706
law 31716
subst 31715 7992 51 8003 31717
subst 31708 31709 31584 31714 31718
spec 8010 31318 8016
subst 31705 31706 31584 31719 31720
refl 31675
law 31722
subst 31704 31636 31584 31721 31723
subst 31678 31679 31648 31702 31724
spec 7758 31584 31497
subst 31646 31675 31648 31725 31726
subst 31646 31648 31590 31673 31727
refl 31643
law 31729
subst 31645 31637 31590 31728 31730
+ 1 31640
= 31641 31732
refl 31638
law 31734
subst 31733 31636 31584 31721 31735
subst 31642 31643 31591 31731 31736
* 7439 1
+ 55 7756
= 31738 31739
spec 7759 231 7760
spec 31740 31584 31741
subst 31588 31638 31591 31737 31742
subst 31588 31591 31130 31635 31743
* 208 1
s 31745
* 7584 31746
* 7439 31120
= 31748 31738
= 31120 1
+ 31318 51
+ 31322 51
= 31752 1
+ 51 31115
+ 1 31754
spec 29399 31115 29401
+ 31115 51
+ 1 31757
+ 502 51
+ 5 31759
= 31760 8
= 31185 31521
spec 15 31115 2509
spec 31762 51 31763
refl 31758
law 31765
subst 31761 31757 31754 31764 31766
spec 31358 51 31359
subst 31753 31758 31755 31767 31768
subst 31753 31755 31584 31756 31769
s 31318
= 1 31752
+ 31318 0
s 31773
+ 31322 0
s 31775
= 31776 208
add0 31318
law 31778
refl 31774
law 31780
subst 31777 31773 31318 31779 31781
addS 31318 0
law 31783
subst 31753 31774 31771 31782 31784
refl 31751
law 31786
subst 31772 31751 31771 31785 31787
= 31120 208
= 31119 1
* 231 1
* 7075 5
= 31792 1
+ 55 31115
+ 232 502
= 31795 31521
refl 31794
law 31797
subst 31796 55 1 19405 31798
spec 7758 1 31497
subst 31793 31794 31318 31799 31800
= 31119 64
refl 31745
law 31803
subst 31802 208 231 23891 31804
subst 31790 31791 31318 31801 31805
refl 31746
law 31807
subst 31789 31745 31318 31806 31808
subst 31750 31771 31751 31788 31809
subst 31750 31751 31584 31770 31810
refl 31747
law 31812
subst 31749 31746 31584 31811 31813
* 1 31120
= 31121 31815
s 208
= 300 1
+ 231 51
+ 7075 51
= 31820 1
+ 51 7189
= 7517 231
refl 31822
law 31824
subst 31823 7189 231 23868 31825
spec 7147 51 30413
subst 31821 31822 7584 31826 31827
s 231
= 1 31820
+ 231 0
s 31831
+ 7075 0
s 31833
= 31834 208
add0 231
law 31836
refl 31832
law 31838
subst 31835 31831 231 31837 31839
addS 231 0
law 31841
subst 31821 31832 31829 31840 31842
refl 31819
law 31844
subst 31830 31819 31829 31843 31845
= 300 208
refl 31817
law 31848
subst 31847 208 231 23891 31849
subst 31818 31829 31819 31846 31850
subst 31818 31819 7584 31828 31851
* 31817 31746
refl 31853
law 31854
subst 31816 31817 7584 31852 31855
subst 31122 31747 31585 31814 31856
subst 31122 31585 31130 31744 31857
subst 31122 31130 31133 31583 31858
subst 31118 208 5 23707 31859
mp 31111 31112 31860
intro 31861
mp 31108 2509 31862
intro 31863
gen 31864
mp 211 23695 31865
intro 31866
dne 31867
intro 31868
gen 31869
mp 510 31102 31870
intro 31871
spec 213 1 2509
spec 10348 1 10349
mp 407 31874 2509
mp 9163 31875 19949
intro 31876
mp 207 31873 31877
intro 31878
gen 31879
mp 501 31872 31880
intro 31881
imp 488 89
all 31883
= 26673 17
imp 31885 89
all 31886
imp 31887 89
imp 31888 89
imp 775 31889
imp 31890 89
imp 31891 89
all 31892
imp 31893 89
* 208 5
spec 478 31895 2509
spec 31894 17 31896
imp 783 89
all 31898
imp 31899 89
spec 31898 1 2509
imp 26680 783
* 544 1
+ 31903 5
= 31904 671
imp 31905 89
all 31906
imp 31907 89
imp 31908 89
imp 5756 31909
imp 31910 89
imp 31911 5765
all 31912
= 481 678
imp 31914 89
all 31915
imp 31916 89
imp 31917 89
imp 256 31918
imp 31919 89
= 678 258
imp 31921 89
all 31922
imp 31923 89
imp 31924 89
imp 256 31925
imp 31926 89
imp 31920 31927
all 31928
all 31929
spec 492 127 2509
spec 31930 17 31931
spec 31913 5 31932
spec 31902 1 31933
mp 488 31934 2509
mp 265 31901 31935
intro 31936
mp 31900 2509 31937
intro 31938
gen 31939
mp 31884 31897 31940
intro 31941
dne 31942
gen 31943
gen 31944
gen 31945
mp 499 31882 31946
intro 31947
mp 487 2509 26819
intro 31949
dne 31950
mp 256 2509 31951
mp 485 2509 2509
intro 31953
intro 31954
mp 487 2509 31955
intro 31956
dne 31957
spec 623 1 2509
= 527 1
= 1 26832
subst 31961 481 142 2509 26842
subst 31960 481 258 26843 31962
mp 259 31959 31963
intro 31964
mp 625 2509 31965
intro 31966
gen 31967
mp 484 31958 31968
intro 31969
dne 31970
mp 262 31952 31971
intro 31972
intro 31973
gen 31974
gen 31975
gen 31976
gen 31977
mp 493 31948 31978
intro 31979
= 467 183
imp 31981 89
all 31982
imp 31983 89
imp 31984 89
imp 465 31985
imp 31986 89
imp 31987 89
all 31988
imp 31989 89
imp 477 31990
all 31991
= 23708 0
imp 31993 89
all 31994
imp 31995 89
imp 31996 89
imp 8463 31997
imp 31998 89
imp 31999 89
all 32000
imp 32001 89
ind 477
+ 58 0
= 32004 0
imp 32005 89
all 32006
imp 32007 89
imp 32008 89
imp 398 32009
imp 32010 89
spec 32000 0 2509
mp 398 2509 30385
* 208 0
+ 32014 0
= 32015 0
spec 32006 0 2509
* 6 0
+ 32018 0
= 32019 1
mul0 208
law 32021
add0 32014
law 32023
subst 32020 32014 0 32022 32024
mp 32016 32017 32025
intro 32026
mp 32008 32013 32027
intro 32028
mp 32011 32012 32029
intro 32030
mp 32002 32003 32031
+ 730 5
= 32033 461
imp 32034 89
all 32035
imp 32036 89
imp 32037 89
imp 23723 32038
imp 32039 89
imp 32040 89
all 32041
imp 32042 89
mp 471 2509 2509
intro 32044
intro 32045
mp 473 2509 32046
intro 32047
dne 32048
+ 19689 5
= 32050 720
imp 32051 89
all 32052
imp 32053 89
imp 32054 89
imp 23738 32055
imp 32056 89
imp 32057 89
all 32058
imp 32059 89
= 6 461
imp 32061 89
= 5978 720
imp 32063 89
all 32064
imp 32065 89
+ 730 183
= 32067 461
imp 32068 89
all 32069
imp 32070 89
imp 32071 89
imp 32066 32072
imp 32073 89
spec 32058 6 2509
imp 4195 89
= 1644 5
imp 32077 89
all 32078
imp 32079 89
imp 32076 32080
imp 4185 32081
spec 225 6 2509
spec 32082 461 32083
mp 26058 32084 2509
mp 32062 32085 2509
mp 32066 2509 32086
+ 466 6
= 32088 183
spec 32069 1 2509
+ 727 183
= 32091 1
s 467
s 26864
= 32094 208
refl 32093
law 32096
subst 32095 467 17 2509 32097
addS 466 5
law 32099
subst 32092 32093 183 32098 32100
mp 32089 32090 32101
intro 32102
mp 32071 32087 32103
intro 32104
mp 32074 32075 32105
intro 32106
mp 32060 2509 32107
intro 32108
+ 730 0
= 32110 461
imp 32111 89
all 32112
imp 32113 89
imp 32114 89
imp 24640 32115
imp 32116 89
spec 32058 0 2509
spec 398 127 2509
mp 24640 2509 32119
* 461 208
+ 32121 0
= 32122 183
spec 32112 208 2509
+ 27294 0
= 32125 1
+ 466 461
= 27140 1
+ 64 1
+ 64 183
= 32129 32130
= 1 720
subst 4082 6 461 2509 4898
refl 461
law 32134
subst 32132 461 6 32133 32135
+ 58 6
refl 32137
law 32138
subst 32131 6 461 32136 32139
subst 32128 32088 183 32101 32140
mulS 461 1
law 32142
add0 32121
law 32144
subst 32126 32121 32127 32143 32145
subst 32126 32127 183 32141 32146
mp 32123 32124 32147
intro 32148
mp 32114 32120 32149
intro 32150
mp 32117 32118 32151
intro 32152
mp 32060 2509 32153
intro 32154
mp 32062 32109 32155
intro 32156
dne 32157
mp 32060 2509 32158
intro 32159
gen 32160
mp 470 32049 32161
intro 32162
dne 32163
intro 32164
mp 473 2509 27032
intro 32166
dne 32167
mp 465 32165 32168
mp 32043 2509 32169
intro 32170
gen 32171
mp 476 2509 32172
intro 32173
dne 32174
intro 32175
gen 32176
mp 31992 32032 32177
gen 32178
mp 479 31980 32179
intro 32180
imp 2670 446
imp 407 32182
all 32183
imp 32184 450
imp 32185 89
imp 32186 89
imp 407 32187
imp 32188 89
imp 32189 89
all 32190
imp 32191 89
imp 458 32192
all 32193
imp 1185 446
imp 407 32195
all 32196
imp 32197 215
imp 32198 89
imp 32199 89
imp 407 32200
imp 32201 89
imp 32202 89
all 32203
imp 32204 89
ind 458
= 59 183
imp 32207 89
all 32208
imp 32209 89
imp 1185 32210
imp 407 32211
all 32212
imp 117 89
imp 32213 32214
imp 32215 89
imp 32216 89
imp 398 32217
imp 32218 89
spec 32203 208 2509
= 231 0
imp 32221 89
all 32222
imp 32223 89
spec 196 0 2509
spec 8375 1 8376
spec 8374 0 32226
mp 407 32227 2509
mp 1185 32228 2509
mp 32224 32225 32229
intro 32230
dne 32231
intro 32232
intro 32233
gen 32234
mp 32213 2509 32235
mp 117 32236 26655
intro 32237
mp 32216 32013 32238
intro 32239
mp 32219 32220 32240
intro 32241
mp 32205 32206 32242
imp 2710 446
imp 407 32244
all 32245
imp 794 89
imp 32246 32247
imp 32248 89
imp 32249 89
imp 407 32250
imp 32251 89
imp 32252 89
all 32253
imp 32254 89
* 5 183
= 231 32256
imp 32257 89
all 32258
imp 32259 89
* 17 461
= 59 32261
imp 32262 89
all 32263
imp 32264 89
imp 2670 32265
imp 407 32266
all 32267
= 128 32256
imp 32269 89
all 32270
imp 32271 89
imp 32272 89
imp 32268 32273
imp 32274 89
imp 32275 89
imp 32260 32276
imp 32277 89
spec 32253 31561 2509
spec 414 1 2509
spec 413 6 32280
mp 407 32281 2509
spec 398 5 2509
mp 21701 32282 32283
mp 32260 2509 32284
imp 4082 89
= 70 163
imp 32287 89
all 32288
imp 32289 89
imp 8646 32290
spec 426 5 8336
spec 32291 183 32292
imp 526 275
imp 407 32294
spec 32295 1 2509
mp 407 32296 2509
spec 429 17 29733
spec 224 183 24444
mp 2670 32299 2509
mp 32286 32300 2509
mp 465 32298 32301
mp 442 32297 32302
mp 446 32293 32303
mp 32265 2509 32304
intro 32305
= 64 32256
spec 32263 5 2509
= 7824 32261
subst 1080 1 183 2509 4173
* 1 461
= 466 32311
spec 66 183 2509
spec 32312 5 32313
subst 32309 183 1 32310 32314
mp 32307 32308 32315
intro 32316
mp 32265 2509 32317
intro 32318
mp 32286 32306 32319
intro 32320
dne 32321
intro 32322
intro 32323
gen 32324
mp 32268 2509 32325
= 8 32256
imp 32327 89
all 32328
imp 32329 89
spec 3639 31561 3640
mp 136 32331 2509
spec 437 1 2509
spec 436 6 32333
mp 21701 32334 32283
mp 32330 32332 32335
mp 32272 32326 32336
intro 32337
mp 32275 32285 32338
intro 32339
mp 32278 32279 32340
intro 32341
intro 32342
mp 136 2509 2509
intro 32344
intro 32345
mp 451 2509 32346
intro 32347
dne 32348
mp 136 32343 32349
intro 32350
mp 449 2509 2509
intro 32352
intro 32353
mp 451 2509 32354
intro 32355
dne 32356
mp 449 32351 32357
intro 32358
mp 452 2509 2509
intro 32360
intro 32361
mp 454 2509 32362
intro 32363
dne 32364
mp 452 32359 32365
intro 32366
mp 454 2509 26019
intro 32368
dne 32369
mp 407 32367 32370
intro 32371
mp 455 32372 2509
mp 32255 2509 32373
intro 32374
gen 32375
mp 457 2509 32376
intro 32377
dne 32378
intro 32379
gen 32380
mp 32194 32243 32381
gen 32382
mp 460 32181 32383
intro 32384
+ 8211 1
= 32386 69
imp 32387 89
all 32388
imp 32389 89
= 25 8211
imp 32391 89
all 32392
imp 32393 89
= 128 8214
imp 32395 89
all 32396
imp 32397 89
+ 8214 1
= 32399 5
imp 32400 89
all 32401
imp 32402 89
imp 32403 136
imp 32398 32404
spec 4188 19480 4189
spec 32405 59 32406
= 5 19480
spec 3521 19480 3522
= 1 8211
refl 19480
law 32411
subst 32410 19480 5 28062 32412
mp 32408 32409 32413
mp 32394 32407 32414
= 32399 163
imp 32416 89
all 32417
imp 32418 89
imp 407 32419
imp 22676 32420
= 162 1245
imp 32422 89
all 32423
imp 32424 89
imp 123 32425
imp 22680 32426
all 32427
= 2799 127
imp 32429 89
all 32430
imp 32431 89
= 21724 163
imp 32433 89
all 32434
imp 32435 89
imp 123 32436
imp 32432 32437
all 32438
all 32439
spec 172 5 2509
spec 32440 5 32441
spec 32428 51 32442
spec 32421 1 32443
mp 26050 32444 26052
mp 407 32445 2509
mp 32390 32415 32446
intro 32447
gen 32448
gen 32449
mp 438 32385 32450
intro 32451
+ 7080 1
= 32453 7078
imp 32454 89
all 32455
imp 32456 89
= 19439 18
imp 32458 89
all 32459
imp 32460 89
imp 32461 3637
all 32462
spec 181 5 2509
spec 32463 1 32464
spec 179 51 32465
= 184 7078
imp 32467 89
all 32468
imp 32469 89
= 32453 183
imp 32471 89
all 32472
imp 32473 89
+ 3988 1
= 32475 461
imp 32476 89
all 32477
imp 32478 89
= 32475 5
imp 32480 89
all 32481
imp 32482 89
imp 4185 32483
imp 32479 32484
+ 3915 1
= 32486 17
imp 32487 89
all 32488
imp 32489 89
= 32486 5
imp 32491 89
all 32492
imp 32493 89
imp 123 32494
imp 32490 32495
all 32496
spec 140 7078 2509
spec 32497 6 32498
spec 32485 7189 32499
= 7078 6
imp 8083 32483
spec 125 7078 2509
spec 32502 6 32503
subst 4082 6 7075 8099 4898
subst 8083 7075 6 32505 7085
mp 32501 32504 32506
mp 32474 32500 32507
= 7 7078
imp 32509 89
all 32510
imp 32511 89
= 824 183
imp 32513 89
all 32514
imp 32515 89
imp 201 4185
imp 32516 32517
spec 5255 208 5256
spec 32518 7189 32519
mp 188 32520 2509
= 208 7189
spec 23862 7189 23863
subst 23869 7189 231 23868 23882
subst 4194 231 7189 32524 23891
mp 32522 32523 32525
mp 32512 32521 32526
mp 32470 32508 32527
mp 32457 32466 32528
intro 32529
gen 32530
gen 32531
mp 431 32452 32532
intro 32533
= 1247 511
imp 32535 89
all 32536
imp 32537 89
* 127 64
= 32539 69
spec 32536 64 2509
* 142 8653
= 32542 1
* 416 5
* 1245 17
= 32545 7824
refl 32544
law 32547
subst 32546 416 17 2509 32548
= 1 32545
spec 29280 1 29281
spec 21358 5 32551
subst 32550 32544 32539 32552 32548
subst 32543 32544 69 32549 32553
mp 32540 32541 32554
intro 32555
mp 32538 2509 32556
intro 32557
gen 32558
mp 419 2509 32559
intro 32560
dne 32561
intro 32562
gen 32563
gen 32564
gen 32565
mp 428 32534 32566
intro 32567
+ 7992 1
= 32569 69
imp 32570 89
all 32571
imp 32572 89
= 231 7992
imp 32574 89
all 32575
imp 32576 89
= 32569 5
imp 32578 89
all 32579
imp 32580 89
imp 32581 407
imp 32577 32582
spec 8375 7992 8376
spec 32583 59 32584
= 51 7992
imp 9143 407
spec 125 51 2509
spec 32587 7992 32588
= 1 7992
refl 7992
law 32591
subst 32590 7992 51 8003 32592
mp 32586 32589 32593
mp 32577 32585 32594
= 32569 163
imp 32596 89
all 32597
imp 32598 89
imp 407 32599
imp 652 32600
= 27587 1245
imp 32602 89
all 32603
imp 32604 89
imp 123 32605
imp 522 32606
all 32607
spec 27602 5 27603
spec 32608 51 32609
spec 32601 1 32610
mp 403 32611 2509
mp 407 32612 2509
mp 32573 32595 32613
intro 32614
intro 32615
gen 32616
gen 32617
mp 415 32568 32618
intro 32619
gen 21709
mp 399 32620 32621
intro 32622
= 51 356
imp 32624 89
all 32625
imp 32626 89
imp 32627 89
imp 355 32628
imp 32629 89
= 51 258
imp 32631 89
all 32632
imp 32633 89
imp 32634 89
imp 256 32635
imp 32636 89
= 51 371
imp 32638 89
all 32639
imp 32640 89
imp 32641 89
imp 370 32642
imp 32643 89
imp 32637 32644
imp 250 32645
all 32646
all 32647
imp 32630 89
imp 32648 32649
imp 32650 89
imp 32651 89
imp 32630 32652
imp 32653 89
imp 32654 89
all 32655
imp 32656 89
spec 392 51 2509
s 7992
= 267 32659
imp 32660 89
all 32661
imp 32662 89
* 1 32659
+ 32664 51
= 51 32665
imp 32666 89
all 32667
imp 32668 89
imp 32669 89
imp 32663 32670
imp 32671 89
* 183 51
s 32673
= 7 32674
imp 32675 89
all 32676
imp 32677 89
* 1 32674
+ 32679 5
= 51 32680
imp 32681 89
all 32682
imp 32683 89
imp 32684 89
imp 32678 32685
imp 32686 89
* 302 51
s 32688
= 366 32689
imp 32690 89
all 32691
imp 32692 89
* 1 32689
+ 32694 364
= 51 32695
imp 32696 89
all 32697
imp 32698 89
imp 32699 89
imp 32693 32700
imp 32701 89
imp 32687 32702
imp 250 32703
all 32704
all 32705
imp 32672 89
imp 32706 32707
imp 32708 89
imp 32709 89
imp 32672 32710
imp 32711 89
spec 32655 51 2509
= 19991 32659
spec 32661 0 2509
= 1 32659
= 32659 1
= 32659 208
refl 32659
law 32719
subst 32718 7992 51 8003 32720
subst 32717 266 7192 7675 32721
subst 32716 32659 7192 32722 32720
subst 19994 7192 32659 32723 19999
mp 32714 32715 32724
intro 32725
mp 32663 2509 32726
* 0 32659
+ 32728 51
= 51 32729
spec 32667 0 2509
= 1 32729
= 32729 1
= 32729 7189
= 32728 1
= 32728 48
refl 32728
law 32737
subst 32736 32659 7192 32722 32738
subst 32735 12539 0 12540 32739
refl 32729
law 32741
subst 32734 32728 0 32740 32742
subst 32733 12306 51 12307 32743
subst 32732 32729 51 32744 32742
mp 32730 32731 32745
intro 32746
mp 32669 32727 32747
intro 32748
mp 32672 2509 32749
mp 32706 2509 12865
mp 32672 32751 32749
intro 32752
mp 32709 32750 32753
intro 32754
mp 32712 32713 32755
intro 32756
mp 32657 32658 32757
intro 32758
mp 394 32623 32759
intro 32760
imp 299 12704
imp 319 12712
imp 32763 89
imp 32762 32764
imp 32765 89
imp 12697 32766
imp 250 32767
all 32768
all 32769
imp 32770 12721
imp 32771 89
imp 32772 89
imp 12690 32773
imp 32774 89
imp 32775 89
all 32776
imp 32777 89
spec 349 0 2509
imp 299 12774
imp 319 12787
imp 32781 89
imp 32780 32782
imp 32783 89
imp 12759 32784
imp 250 32785
all 32786
all 32787
imp 32788 12796
imp 32789 89
imp 32790 89
imp 12744 32791
imp 32792 89
spec 32776 0 2509
mp 32788 2509 12865
mp 12744 32795 12837
intro 32796
mp 32790 12838 32797
intro 32798
mp 32793 32794 32799
intro 32800
mp 32778 32779 32801
intro 32802
mp 351 32761 32803
intro 32804
spec 5255 1 5256
spec 8485 5 32806
spec 6327 1 6328
mp 123 32808 2509
mp 202 32809 2509
mp 201 32807 32810
mp 219 32811 2509
mp 12842 12843 32812
intro 32813
dne 32814
intro 32815
intro 32816
gen 32817
gen 32818
mp 230 32805 32819
intro 32820
mp 207 31873 2509
spec 1134 1 2509
+ 720 5
= 32824 1
= 1 148
refl 150
law 32827
subst 32826 150 17 2509 32828
subst 1708 17 150 32829 4812
= 32824 143
+ 51 21734
+ 127 208
+ 142 6
= 1 32834
= 32834 1
+ 142 7075
= 32837 1
+ 51 19391
= 32839 231
spec 3990 1 3991
refl 19422
law 32842
subst 32840 128 21734 32841 32843
spec 3907 1 3913
subst 32838 19422 32832 32844 32845
= 32834 143
refl 32833
law 32848
subst 32847 208 231 23891 32849
subst 32836 19421 32832 32846 32850
subst 32835 32833 32832 32851 32849
+ 3964 1
+ 3903 5
= 32854 1
+ 3903 1
= 32856 3906
spec 7148 127 7149
spec 32857 1 32858
subst 32855 19422 32832 32844 32859
= 32824 13
refl 824
law 32862
subst 32861 461 3964 4011 32863
subst 32825 32853 32832 32860 32864
subst 32825 32832 32833 32852 32865
subst 32831 208 5 23707 32866
subst 32825 150 17 32830 32867
mp 2966 32823 32868
intro 32869
mp 1136 2509 32870
intro 32871
gen 32872
mp 211 32822 32873
intro 32874
dne 32875
mp 2969 2509 32876
intro 32877
= 127 128
subst 32879 0 1 19949 22801
subst 4449 25 5 2509 32880
mp 37 2509 32881
intro 32882
dne 32883
mp 2969 2509 32884
intro 32885
mp 207 32878 32886
intro 32887
dne 32888
mp 2969 2509 32889
intro 32890
gen 32891
mp 122 2509 32892
intro 32893
dne 32894
intro 32895
intro 32896
gen 32897
gen 32898
mp 226 32821 32899
intro 32900
imp 201 89
imp 32902 2706
all 32903
imp 221 32904
all 32905
imp 112 89
imp 32907 1185
all 32908
ind 221
mp 112 2509 4301
intro 32911
dne 32912
intro 32913
gen 32914
mp 32909 32910 32915
= 25 461
imp 32917 89
all 32918
imp 32919 89
spec 190 1 2509
spec 189 17 32921
imp 32247 526
spec 32923 1 2509
imp 794 2678
spec 190 17 2509
spec 32925 1 32926
mp 136 32927 2509
subst 2981 208 5 23707 32928
mp 2969 2509 32929
intro 32930
mp 450 32924 32931
mp 442 32922 32932
subst 2710 208 5 23707 32933
mp 32920 2509 32934
intro 32935
gen 32936
mp 211 32822 32937
intro 32938
dne 32939
mp 2706 2509 32940
intro 32941
spec 112 6 2509
subst 2670 0 1 19949 32943
mp 2706 2509 32944
intro 32945
mp 207 32942 32946
intro 32947
dne 32948
intro 32949
gen 32950
intro 32951
gen 32952
mp 32906 32916 32953
mp 222 32901 32954
intro 32955
= 208 0
imp 32957 89
= 6 208
imp 32959 89
all 32960
imp 32961 89
imp 32958 32962
imp 213 32963
all 32964
= 0 0
imp 32966 89
= 0 208
imp 32968 89
all 32969
imp 32970 89
imp 32967 32971
ind 213
mp 32966 2509 9171
intro 32974
dne 32975
intro 32976
mp 32972 32973 32977
= 208 208
spec 32960 1 2509
refl 208
law 32981
mp 32979 32980 32982
intro 32983
intro 32984
intro 32985
gen 32986
mp 32965 32978 32987
mp 214 32956 32988
intro 32989
mp 201 32807 2509
spec 125 1 2509
spec 124 5 32992
subst 278 5 1 2509 4473
mp 1080 32993 32994
mp 219 32991 32995
mp 12842 12843 32996
intro 32997
intro 32998
gen 32999
gen 33000
mp 205 32990 33001
intro 33002
nz 1
law 33004
+ 5 208
= 33006 8084
+ 1 6
= 33008 8571
= 6 0
imp 33009 33010
+ 1 183
= 33012 13
= 183 5
imp 33013 33014
all 33015
spec 46 208 2509
spec 33016 0 33017
spec 33011 5 33018
+ 17 6
= 33020 1
subst 30396 5 8084 22909 2509
+ 17 7075
= 33023 1
spec 7034 1 7040
subst 33024 7146 30393 30403 33025
= 33020 25
refl 33006
law 33028
subst 33027 208 231 23891 33029
subst 33021 29398 30393 33026 33030
subst 33021 30393 7 30411 33031
subst 33021 7 8084 33022 33032
mp 33007 33019 33033
mp 32957 33005 33034
mp 89 2509 33035
intro 33036
gen 33037
mp 194 2509 33038
intro 33039
dne 33040
intro 33041
gen 33042
mp 197 33003 33043
intro 33044
spec 32514 1 2509
+ 461 5
= 33047 208
subst 278 5 25 22775 4473
= 33047 1
+ 51 42
s 25
= 1 19272
= 19272 1
+ 42 51
= 19278 1
+ 1 7444
spec 29399 17 29401
+ 1 7080
= 19283 8
refl 33059
law 33061
subst 33060 7080 7444 30767 33062
= 22584 7036
spec 22 17 27988
spec 33064 51 33065
subst 33056 33059 33057 33063 33066
subst 33056 33057 33051 33058 33067
s 42
= 1 19278
+ 42 0
s 33071
= 19299 208
add0 42
law 33074
refl 33072
law 33076
subst 33073 33071 42 33075 33077
addS 42 0
law 33079
subst 33056 33072 33069 33078 33080
refl 33055
law 33082
subst 33070 33055 33069 33081 33083
= 19272 208
refl 33052
law 33086
subst 33085 25 42 22147 33087
subst 33054 33069 33055 33084 33088
subst 33054 33055 33051 33068 33089
subst 33053 33052 33051 33090 33087
+ 3964 5
= 33092 1
= 19325 231
refl 7033
law 33095
subst 33094 25 42 22147 33096
= 32853 19422
spec 7148 17 7149
spec 33098 1 33099
subst 33093 7033 33051 33097 33100
= 33047 13
refl 184
law 33103
subst 33102 183 7444 30780 33104
subst 33050 7922 33051 33101 33105
subst 33050 33051 33052 33091 33106
subst 33048 25 5 33049 33107
mp 185 33046 33108
intro 33109
mp 32516 2509 33110
intro 33111
gen 33112
mp 122 2509 33113
intro 33114
dne 33115
intro 33116
gen 33117
gen 33118
mp 191 33045 33119
intro 33120
spec 145 1 2509
+ 128 5
= 33123 18
= 19439 128
= 19391 127
imp 33125 33126
= 22692 8
= 22691 5
imp 33128 33129
all 33130
spec 40 128 2509
spec 33131 17 33132
spec 33127 5 33133
+ 19391 17
= 33135 1
+ 1 1304
+ 148 5
= 1 33138
= 33138 1
+ 1218 5
= 33141 1
+ 5 21734
spec 32 127 28279
+ 17 19391
= 33145 25
refl 7036
law 33147
subst 33146 128 21734 32841 33148
spec 19291 1 19292
subst 33142 7036 33143 33149 33150
subst 33142 33143 33137 33144 33151
= 33138 13
refl 174
law 33154
subst 33153 150 1304 19315 33155
subst 33140 22584 33137 33152 33156
subst 33139 174 33137 33157 33155
+ 21734 5
+ 22480 17
= 33160 1
+ 1 150
+ 5 148
= 33163 8
refl 33162
law 33165
subst 33164 150 1304 19315 33166
+ 22480 1
= 33168 19425
spec 22 127 27988
spec 33169 5 33170
subst 33161 33162 33137 33167 33171
= 33135 42
refl 33123
law 33174
subst 33173 128 21734 32841 33175
subst 33136 33159 33137 33172 33176
subst 33136 33137 174 33158 33177
subst 33136 174 18 2509 33178
mp 33124 33134 33179
mp 129 33122 33180
intro 33181
mp 147 2509 33182
intro 33183
gen 33184
mp 177 2509 33185
intro 33186
dne 33187
intro 33188
gen 33189
gen 33190
gen 33191
mp 182 33121 33192
intro 33193
= 24261 161
imp 33195 89
all 33196
imp 33197 89
= 24273 1410
imp 33199 89
all 33200
imp 33201 89
+ 19370 1247
+ 1410 33203
= 33204 161
spec 33200 33203 2509
+ 1374 64
+ 21004 33207
= 33208 8203
= 1 22704
refl 634
law 33211
subst 33210 634 142 2509 33212
subst 4133 142 634 33213 26835
* 22704 5
+ 1374 33215
+ 21004 33216
* 22704 1
= 33217 33218
= 1 19391
refl 128
law 33221
subst 33220 128 17 2509 33222
subst 1708 17 128 33223 4812
= 33217 1
+ 19370 21224
+ 19374 33226
+ 64 33227
* 634 128
* 22704 19391
= 1 33230
= 33230 1
* 22487 21734
+ 17 671
* 33234 22480
= 33235 1
+ 64 19370
+ 19374 21224
+ 33237 33238
+ 8653 1374
+ 21295 21235
+ 33240 33241
= 33242 1
+ 19370 33238
+ 64 33244
+ 1374 33241
+ 8653 33246
= 33247 21980
+ 1374 21369
+ 21295 24177
= 33249 33250
spec 30822 19374 30823
spec 33251 21224 33252
refl 33245
law 33254
subst 33248 33244 33227 33253 33255
+ 33240 1
+ 8653 24177
= 33257 33258
spec 28750 19370 28751
spec 33259 33238 33260
subst 33243 33245 33228 33256 33261
* 5 21734
* 527 21734
+ 33263 33264
* 17 22480
* 671 22480
+ 33266 33267
= 33268 1
+ 33237 33264
+ 33240 33267
= 33271 33257
= 33267 1
+ 1222 1410
+ 1390 21004
= 33275 1
+ 19374 1410
+ 21295 21004
= 33278 21369
spec 21288 127 21289
refl 33277
law 33281
subst 33279 1410 21224 33280 33282
+ 1 21004
= 33275 33284
refl 33274
law 33286
subst 33285 1222 19374 21305 33287
subst 33276 33277 33238 33283 33288
* 671 8
+ 1390 1392
= 33290 33291
spec 23641 1 23642
spec 33292 127 33293
subst 33273 33274 33238 33289 33294
refl 33270
law 33296
subst 33272 33264 33238 33295 33297
+ 1 33267
= 33268 33299
= 33266 1
+ 59 19370
+ 69 1374
= 33303 24178
refl 33302
law 33305
subst 33304 59 64 23956 33306
spec 28053 1 28054
spec 72 127 33308
subst 33301 33302 33237 33307 33309
refl 33265
law 33311
subst 33300 33263 33237 33310 33312
subst 33269 33270 33239 33298 33313
* 33234 1
+ 70 1392
= 33315 33316
* 150 1
+ 416 59
= 33318 33319
all 33320
spec 80 5 2509
spec 33321 527 33322
spec 33317 21734 33323
subst 33236 33265 33239 33314 33324
subst 33236 33239 33228 33262 33325
* 22487 128
* 33234 19391
= 33328 33315
refl 33327
law 33330
subst 33329 128 21734 32841 33331
* 1 19391
= 33230 33333
spec 22217 5 22218
refl 33229
law 33336
subst 33334 634 22487 33335 33337
subst 33232 33327 33233 33332 33338
subst 33232 33233 33228 33326 33339
subst 33231 33229 33228 33340 33337
+ 19374 19370
+ 64 33342
+ 21224 33343
+ 21295 1374
+ 8653 33345
+ 21235 33346
= 33347 1
+ 21224 33342
+ 64 33349
+ 21235 33345
+ 8653 33351
= 33352 21980
= 33351 1
+ 21224 19370
+ 19374 33355
+ 21235 1374
+ 21295 33357
= 33358 21369
+ 21235 1
+ 1 21235
= 33360 33361
spec 15 21224 2509
spec 33362 19370 33363
refl 33356
law 33365
subst 33359 33355 33226 33364 33366
+ 21235 21369
+ 21295 33360
= 33368 33369
* 527 678
+ 33371 8
+ 33371 1
+ 5 33373
= 33372 33374
all 33375
spec 34 21224 2509
spec 33376 19374 33377
spec 33370 19370 33378
subst 33354 33356 33227 33367 33379
refl 33350
law 33381
subst 33353 33349 33227 33380 33382
+ 21235 21980
+ 8653 33360
= 33384 33385
spec 33376 64 33377
spec 33386 33342 33387
subst 33348 33350 33228 33383 33388
* 634 1
+ 19370 33390
+ 21224 33391
+ 21235 33216
= 33393 33360
= 33216 1
+ 64 19374
+ 19370 33396
+ 8653 21295
+ 1374 33398
= 33399 1
+ 19370 19374
+ 64 33401
+ 1374 21295
+ 8653 33403
= 33404 21980
spec 24179 19374 24180
refl 33402
law 33407
subst 33405 33401 33342 33406 33408
+ 1374 21980
= 33410 33258
spec 30822 64 30823
spec 33411 19374 33412
subst 33400 33402 33343 33409 33413
= 33216 24177
= 33215 1
* 22487 1
* 33234 5
= 33418 1
+ 59 1222
+ 69 1390
= 33421 1
+ 64 1222
+ 8653 1390
= 33424 21980
refl 33423
law 33426
subst 33425 1222 19374 21305 33427
= 33421 23610
refl 33420
law 33430
subst 33429 59 64 23956 33431
subst 33422 33423 33396 33428 33432
spec 33317 1 33323
subst 33419 33420 33396 33433 33434
= 33215 64
refl 33390
law 33437
subst 33436 634 22487 33335 33438
subst 33416 33417 33396 33435 33439
refl 33391
law 33441
subst 33415 33390 33396 33440 33442
subst 33395 33397 33343 33414 33443
refl 33392
law 33445
subst 33394 33391 33343 33444 33446
+ 1 33216
= 33217 33448
+ 1410 33391
refl 33450
law 33451
subst 33449 1410 21224 33280 33452
subst 33225 33392 33344 33447 33453
subst 33225 33344 33228 33389 33454
subst 33225 33228 33229 33341 33455
subst 33219 128 17 33224 33456
subst 33209 634 142 33214 33457
mp 33205 33206 33458
intro 33459
mp 33202 2509 33460
intro 33461
gen 33462
mp 131 2509 33463
intro 33464
dne 33465
mp 33198 2509 33466
intro 33467
gen 33468
mp 146 2509 33469
intro 33470
dne 33471
intro 33472
intro 33473
gen 33474
gen 33475
gen 33476
gen 33477
mp 173 33194 33478
intro 33479
+ 19258 1
= 33481 148
imp 33482 89
all 33483
imp 33484 89
+ 1520 1
= 33486 19258
imp 33487 89
all 33488
imp 33489 89
+ 19258 8
= 33491 148
spec 33488 8 2509
+ 1520 18
= 33494 21734
= 33494 22705
= 33494 1
+ 5 19353
+ 1 33498
+ 634 128
+ 22704 19391
= 1 33501
= 33501 1
+ 22487 21734
+ 33234 22480
= 33505 1
+ 1 19353
+ 5 33507
spec 32 19353 28279
+ 527 21734
+ 5 33510
+ 671 22480
+ 17 33512
= 33513 25
= 33512 1
+ 1 19258
+ 5 1520
= 33517 8
spec 22217 127 22218
refl 33516
law 33520
subst 33518 19258 19353 33519 33521
+ 678 8
+ 5 5233
= 33523 33524
all 33525
spec 34 527 2509
spec 33526 1 33527
spec 3980 127 33528
subst 33515 33516 33507 33522 33529
refl 33511
law 33531
subst 33514 33510 33507 33530 33532
+ 33234 1
+ 17 3978
= 33534 33535
spec 7093 527 7094
spec 33536 21734 33537
subst 33506 33511 33508 33533 33538
subst 33506 33508 33499 33509 33539
+ 22487 128
+ 33234 19391
= 33542 33534
refl 33541
law 33544
subst 33543 128 21734 32841 33545
+ 1 19391
= 33501 33547
refl 33500
law 33549
subst 33548 634 22487 33335 33550
subst 33503 33541 33504 33546 33551
subst 33503 33504 33499 33540 33552
subst 33502 33500 33499 33553 33550
+ 19353 13
+ 23038 22564
= 33556 1
+ 1 22487
+ 127 33558
+ 5 33234
+ 142 33560
= 33561 1
+ 127 22487
+ 1 33563
+ 142 33234
+ 5 33565
= 33566 8
+ 142 25
= 33568 19290
spec 3911 5 3912
spec 33569 527 33570
refl 33564
law 33572
subst 33567 33563 33498 33571 33573
spec 19426 22487 28417
subst 33562 33564 33499 33574 33575
+ 527 13
+ 127 33577
+ 671 22564
+ 142 33579
= 33580 143
= 33579 1
+ 1 634
+ 5 22704
= 33584 8
refl 33583
law 33586
subst 33585 634 22487 33335 33587
spec 3980 5 33528
subst 33582 33583 33558 33588 33589
refl 33578
law 33591
subst 33581 33577 33558 33590 33592
+ 23038 1
+ 142 3978
= 33594 33595
spec 3932 527 3933
spec 33596 13 33597
subst 33557 33578 33559 33593 33598
subst 33557 33559 33499 33576 33599
+ 19353 8
+ 23038 18
= 33602 33594
refl 33601
law 33604
subst 33603 8 13 23352 33605
+ 1 18
= 33494 33607
refl 33491
law 33609
subst 33608 19258 19353 33519 33610
subst 33497 33601 33555 33606 33611
subst 33497 33555 33499 33600 33612
subst 33497 33499 33500 33554 33613
subst 33496 128 17 33224 33614
subst 33495 634 142 33214 33615
mp 33492 33493 33616
intro 33617
mp 33490 2509 33618
intro 33619
gen 33620
mp 131 2509 33621
intro 33622
dne 33623
mp 33485 2509 33624
intro 33625
gen 33626
mp 146 2509 33627
intro 33628
dne 33629
intro 33630
intro 33631
gen 33632
gen 33633
gen 33634
gen 33635
mp 160 33480 33636
intro 33637
= 19424 17
spec 32430 8 2509
+ 527 18
= 33641 1
= 33641 13
= 1 22691
subst 33644 19391 127 2509 25694
refl 127
law 33646
subst 4064 127 19391 33645 33647
+ 1 22480
+ 22691 5
= 1 33650
= 33650 1
+ 22604 5
= 33653 1
+ 5 3989
spec 32 142 28279
+ 17 634
= 33657 25
spec 3921 1 3922
refl 19425
law 33660
subst 33658 143 3989 33659 33661
+ 17 2799
= 22605 33663
spec 7093 142 7094
spec 33664 1 33665
subst 33654 19425 33655 33662 33666
subst 33654 33655 33649 33656 33667
= 33650 13
spec 3921 5 3922
refl 19439
law 33671
subst 33669 19391 22480 33670 33672
subst 33652 33168 33649 33668 33673
subst 33651 19439 33649 33674 33672
+ 142 13
+ 527 22564
= 33677 1
+ 5 22691
= 33679 8
refl 33547
law 33681
subst 33680 19391 22480 33670 33682
spec 3981 1 3982
spec 3910 5 33684
subst 33678 33547 33649 33683 33685
= 33641 2799
refl 19424
law 33688
subst 33687 8 13 23352 33689
subst 33642 33676 33649 33686 33690
subst 33642 33649 19439 33675 33691
subst 33643 19391 127 33648 33692
subst 33642 128 17 33224 33693
mp 33639 33640 33694
intro 33695
mp 32432 2509 33696
intro 33697
gen 33698
mp 131 2509 33699
intro 33700
dne 33701
mp 3637 2509 33702
intro 33703
gen 33704
mp 131 2509 33705
intro 33706
dne 33707
intro 33708
intro 33709
gen 33710
gen 33711
gen 33712
mp 141 33638 33713
intro 33714
= 8084 1
spec 121 0 2509
= 3583 1
subst 33718 5 1 2509 8089
mp 33716 33717 33719
intro 33720
intro 33721
gen 33722
gen 33723
mp 126 33715 33724
intro 33725
= 7189 208
spec 115 51 2509
subst 1793 208 231 23891 32982
subst 23870 231 208 33729 23868
mp 33727 33728 33730
intro 33731
gen 33732
mp 118 33726 33733
intro 33734
spec 110 1 2509
spec 3 1 2509
mp 3 33736 33737
intro 33738
gen 33739
mp 113 33735 33740
intro 33741
= 8571 1
spec 105 0 2509
mp 33743 33744 23874
intro 33745
gen 33746
mp 108 33742 33747
intro 33748
= 11016 0
spec 100 0 2509
mul0 1
law 33752
mp 33750 33751 33753
intro 33754
gen 33755
mp 103 33749 33756
intro 33757
spec 95 1 2509
mp 56 33759 19405
intro 33760
gen 33761
mp 98 33758 33762
intro 33763
spec 90 51 2509
mp 53 33765 19498
intro 33766
gen 33767
mp 93 33764 33768
intro 33769
* 69 208
* 5 208
* 17 33772
= 33771 33773
imp 84 33774
all 33775
* 59 0
* 5 11016
= 33777 33778
ind 84
* 69 0
= 33781 1
* 5 0
= 21950 70
= 1 33783
refl 11016
law 33786
subst 33785 11016 0 33753 33787
refl 33783
law 33789
subst 33784 0 11016 33788 33790
= 1 21950
mul0 5
law 33793
subst 33792 33783 0 33794 33790
subst 9163 33783 33778 33791 33795
mul0 59
law 33797
subst 33782 0 33778 33796 33798
mp 33779 33780 33799
* 511 6
= 33801 1
+ 82 69
* 511 5
+ 33804 511
= 33805 1
+ 83 69
+ 31044 511
= 33808 1
+ 59 5
* 17 33810
+ 69 17
* 127 33812
= 33813 416
* 17 6
= 1 33815
mulS 5 1
law 33817
refl 33772
law 33819
subst 33816 33772 33810 33818 33820
refl 33811
law 33822
subst 33814 33810 33772 33821 33823
= 1 33813
* 127 1168
+ 31044 416
= 33826 33827
spec 8271 59 8272
spec 33828 5 33829
subst 33825 33811 33807 33830 33823
subst 33809 33811 33773 33824 33831
= 33805 30209
refl 33803
law 33834
subst 33833 82 83 2509 33835
subst 33806 33807 33773 33832 33836
mulS 69 1
law 33838
subst 33802 33803 33773 33837 33839
intro 33840
gen 33841
mp 33776 33800 33842
gen 33843
gen 33844
mp 87 33770 33845
intro 33846
* 1277 5
= 33848 1
* 1 18
* 5 1277
= 33851 1
+ 7824 64
+ 19370 8653
= 33854 1
+ 70 64
+ 163 8653
= 33857 23696
spec 66 1 2509
spec 65 5 33859
refl 33856
law 33861
subst 33858 64 59 33860 33862
= 33854 21956
spec 65 17 33859
refl 33853
law 33866
subst 33864 7824 70 33865 33867
subst 33855 33856 77 33863 33868
spec 19489 5 19491
subst 33852 33853 77 33869 33870
* 1277 1
* 1 1277
= 33872 33873
spec 66 18 2509
spec 33874 1 33875
subst 33849 33850 77 33871 33876
gen 33877
gen 33878
gen 33879
mp 81 33847 33880
intro 33881
* 17 33006
* 17 208
+ 69 33884
= 33883 33885
imp 72 33886
all 33887
* 5 8571
+ 59 33783
= 33889 33890
ind 72
* 17 8084
= 33893 1
+ 59 0
+ 69 0
= 33896 1168
refl 33895
law 33898
subst 33897 0 33783 33795 33899
= 1 33896
add0 59
law 33902
subst 33901 33895 59 33903 33899
subst 23977 33895 33890 33900 33904
= 33893 70
refl 33889
law 33907
subst 33906 8571 1 23874 33908
subst 33894 59 33890 33905 33909
mp 33891 33892 33910
* 127 33020
= 33912 1
* 17 9
s 18
* 127 33915
= 33916 1
+ 68 17
* 127 18
+ 33919 127
= 33920 1
+ 71 17
+ 511 163
+ 33923 127
= 33924 1
+ 70 17
+ 69 33926
+ 163 127
+ 511 33928
= 33929 23905
* 127 6
= 1 33931
mulS 17 1
law 33933
refl 33884
law 33935
subst 33932 33884 33926 33934 33936
refl 33927
law 33938
subst 33930 33926 33884 33937 33939
+ 33923 1
+ 511 23696
= 33941 33942
+ 1342 5
+ 33944 1
+ 1342 8
= 33945 33946
all 33947
spec 23 69 2509
spec 33948 70 33949
spec 33943 17 33950
subst 33925 33927 33885 33940 33951
= 33920 21734
refl 33918
law 33954
subst 33953 68 71 2509 33955
subst 33921 33922 33885 33952 33956
mulS 17 8
law 33958
subst 33917 33918 33885 33957 33959
= 33912 416
addS 5 1
law 33962
refl 33883
law 33964
subst 33961 33006 9 33963 33965
subst 33913 33914 33885 33960 33966
intro 33967
gen 33968
mp 33888 33911 33969
gen 33970
gen 33971
mp 75 33882 33972
intro 33973
= 33772 31895
imp 65 33975
all 33976
= 11016 48
ind 65
= 33783 1
subst 24561 48 0 24559 24563
subst 33980 0 48 33981 33753
mp 33978 33979 33982
= 33815 1
= 33812 1
+ 64 5
= 1 25239
spec 62 1 2509
spec 61 5 33988
refl 31895
law 33990
subst 33987 31895 33986 33989 33991
= 33812 42
refl 33810
law 33994
subst 33993 59 64 2509 33995
subst 33985 33986 31895 33992 33996
subst 33984 33810 31895 33997 33818
intro 33998
gen 33999
mp 33977 33983 34000
gen 34001
mp 67 33974 34002
intro 34003
* 6 208
+ 33772 208
= 34005 34006
imp 61 34007
all 34008
+ 11016 0
= 32014 34010
ind 61
= 32018 1
+ 33783 0
= 1 34014
add0 11016
law 34016
refl 34010
law 34018
subst 34015 34010 11016 34017 34019
subst 9163 11016 34010 34020 33788
subst 34013 0 34010 34021 32022
mp 34011 34012 34022
* 183 6
= 34024 1
+ 364 183
= 34026 1
+ 60 6
+ 69 5
+ 34029 183
= 34030 1
+ 60 5
s 34032
+ 34029 17
s 34034
= 34035 1
+ 33810 1
s 34037
+ 33812 5
s 34039
= 34040 1
+ 33810 208
+ 33812 6
= 34043 33008
refl 34042
law 34045
subst 34044 33810 33772 33821 34046
= 1 34043
addS 33810 1
law 34049
subst 34048 34042 34038 34050 34046
subst 34041 34042 34006 34047 34051
= 34035 208
+ 34029 1
+ 1168 5
= 34054 34055
+ 604 1
+ 23905 5
= 34057 34058
all 34059
spec 29 59 2509
spec 34060 1 34061
spec 34056 5 34062
refl 34033
law 34064
subst 34053 34032 34037 34063 34065
subst 34036 34038 34006 34052 34066
addS 60 5
law 34068
subst 34031 34033 34006 34067 34069
= 34026 33012
subst 34071 58 60 2509 32139
subst 34027 34028 34006 34070 34072
mulS 6 1
law 34074
subst 34025 32137 34006 34073 34075
intro 34076
gen 34077
mp 34009 34023 34078
gen 34079
mp 63 34004 34080
intro 34081
* 51 208
= 34083 208
imp 56 34084
all 34085
= 12384 0
ind 56
mp 34087 34088 12386
* 51 6
= 34090 1
+ 55 51
+ 232 51
= 34093 1
+ 55 0
s 34095
+ 232 0
s 34097
= 34098 1
subst 23884 55 1 2509 23886
= 34098 208
add0 55
law 34102
refl 34096
law 34104
subst 34101 34095 55 34103 34105
subst 34099 23858 208 34100 34106
addS 55 0
law 34108
subst 34094 34096 208 34107 34109
mulS 51 1
law 34111
subst 34091 34092 208 34110 34112
intro 34113
gen 34114
mp 34086 34089 34115
mp 57 34082 34116
intro 34117
= 19480 1
+ 11016 1
+ 33783 5
= 34121 1
= 34121 13
refl 34120
law 34124
subst 34123 11016 0 33753 34125
subst 34122 2 1 33737 34126
mulS 1 0
law 34128
subst 34119 34120 1 34127 34129
gen 34130
mp 54 34118 34131
intro 34132
* 0 208
= 34134 0
imp 49 34135
all 34136
= 12594 0
ind 49
mp 34138 34139 12596
* 0 6
= 34141 1
+ 48 0
+ 24560 0
= 34144 1
add0 48
law 34146
subst 34145 48 0 2509 34147
mulS 0 1
law 34149
subst 34142 34143 0 34148 34150
intro 34151
gen 34152
mp 34137 34140 34153
mp 50 34133 34154
intro 34155
= 128 25
imp 34157 4802
= 143 8
= 142 5
imp 34159 34160
all 34161
spec 40 17 2509
spec 34162 5 34163
spec 34158 1 34164
= 1304 1
spec 14 5 23867
subst 34166 13 8 34167 2509
subst 22782 42 8 34168 22147
mp 36 34165 34169
intro 34170
gen 34171
gen 34172
gen 34173
mp 47 34156 34174
intro 34175
+ 17 208
= 34177 33006
imp 34178 37
imp 38 34179
all 34180
= 8084 8571
imp 34182 119
ind 38
subst 33718 8571 1 23874 2509
subst 3520 8084 1 34185 22909
intro 34186
mp 34183 34184 34187
= 33052 9
inj 25 8
law 34190
= 19271 1
subst 34192 33006 9 33963 2509
= 1 19271
addS 17 1
law 34195
refl 34177
law 34197
subst 34194 34177 33052 34196 34198
subst 33054 34177 9 34193 34199
mp 34189 34191 34200
mp 36 2509 34201
intro 34202
intro 34203
gen 34204
mp 34181 34188 34205
gen 34206
gen 34207
mp 41 34176 34208
intro 34209
+ 127 18
= 34211 1
+ 1277 5
= 34213 1
+ 22564 1
= 1294 28671
spec 7093 17 7094
spec 34216 1 34217
= 34213 13
refl 19
law 34220
subst 34219 18 22564 22570 34221
subst 34214 34215 31 34218 34222
= 1 34213
+ 1277 1
= 34225 28670
spec 19441 5 19442
spec 34226 1 34227
subst 34224 19 20 34228 34221
subst 34212 19 31 34223 34229
gen 34230
gen 34231
gen 34232
mp 35 34210 34233
intro 34234
+ 17 13
+ 150 17
= 1 34237
spec 19441 1 19442
spec 7092 5 34239
refl 26
law 34241
subst 34238 26 34236 34240 34242
= 34211 128
refl 20
law 34245
subst 34244 8 13 23352 34246
subst 34212 34236 26 34243 34247
subst 34214 20 26 34248 34228
gen 34249
gen 34250
gen 34251
mp 30 34235 34252
intro 34253
+ 18 208
+ 17 33006
= 34255 34256
imp 21 34257
all 34258
+ 8 0
+ 5 8571
= 34260 34261
ind 21
+ 18 0
= 34264 1
= 18 25
= 1 8084
refl 8571
law 34268
subst 34267 8571 1 23874 34269
subst 34266 1 8571 34270 22911
add0 8
law 34272
subst 34265 8 34261 34271 34273
mp 34262 34263 34274
+ 1277 6
= 34276 1
s 19
s 34213
= 34279 1
s 20
s 34211
= 34282 1
+ 17 9
+ 127 33915
= 34285 128
= 1 33020
subst 34287 33006 9 33963 33029
refl 34284
law 34289
subst 34286 9 33006 34288 34290
= 1 34285
addS 17 8
law 34293
subst 34292 34284 34281 34294 34290
subst 34283 34284 34256 34291 34295
= 34279 208
refl 34278
law 34298
subst 34297 19 20 2509 34299
subst 34280 34281 34256 34296 34300
addS 18 1
law 34302
subst 34277 34278 34256 34301 34303
intro 34304
gen 34305
mp 34259 34275 34306
gen 34307
gen 34308
mp 24 34254 34309
intro 34310
= 33006 30388
imp 14 34312
all 34313
= 8571 2
ind 14
= 1 23384
refl 2
law 34318
subst 34317 2 1 33737 34319
subst 33716 1 2 34320 23874
mp 34315 34316 34321
= 33915 1
s 13
= 1 30391
spec 11 1 2509
spec 10 5 34326
subst 34325 30388 34324 34327 30417
= 33915 208
refl 9
law 34330
subst 34329 8 13 2509 34331
subst 34323 34324 30388 34328 34332
subst 33021 9 30388 34333 33963
intro 34334
gen 34335
mp 34314 34322 34336
gen 34337
mp 16 34311 34338
intro 34339
+ 6 208
s 33006
= 34341 34342
imp 10 34343
all 34344
+ 208 0
= 34346 23871
ind 10
+ 6 0
= 34349 1
subst 32959 1 8571 34270 32982
add0 208
law 34352
subst 34350 208 23871 34351 34353
mp 34347 34348 34354
+ 183 6
= 34356 1
s 7
s 30394
= 34359 1
s 9
s 33915
= 34362 208
refl 34361
law 34364
subst 34363 9 33006 34288 34365
= 34359 208
refl 34358
law 34368
subst 34367 7 9 2509 34369
subst 34360 34361 34342 34366 34370
addS 6 1
law 34372
subst 34357 34358 34342 34371 34373
intro 34374
gen 34375
mp 34345 34355 34376
gen 34377
mp 12 34340 34378
intro 34379
+ 0 208
= 34381 208
imp 3 34382
all 34383
= 11124 0
ind 3
mp 34385 34386 11126
+ 0 6
= 34388 1
s 2
s 23384
= 34391 208
refl 34390
law 34393
subst 34392 2 1 2509 34394
addS 0 1
law 34396
subst 34389 34390 208 34395 34397
intro 34398
gen 34399
mp 34384 34387 34400
mp 4 34380 34401"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n6)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7)))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n1) * n3))) + n0)))))))))))) :=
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
