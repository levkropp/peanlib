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
+ 83 2
= 84 4
imp 85 10
all 86
imp 87 10
= 0 82
= 14 82
imp 89 90
v n5
= 32 92
imp 93 10
all 94
imp 95 10
* 4 0
+ 97 2
= 98 92
imp 99 10
imp 96 100
imp 101 10
imp 102 10
all 103
imp 104 10
imp 88 105
imp 106 10
imp 91 107
imp 108 10
+ 0 2
= 110 14
imp 111 10
all 112
imp 113 10
* 83 6
s 115
= 84 116
imp 117 10
all 118
imp 119 10
* 2 116
+ 121 82
= 14 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
* 24 40
+ 130 2
v n9
= 131 132
imp 133 10
all 134
imp 135 10
s 31
+ 137 2
s 24
* 139 0
s 140
= 138 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 31
= 4 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
imp 136 154
imp 136 10
= 32 141
imp 157 10
all 158
imp 159 10
+ 146 6
= 4 161
imp 162 10
all 163
imp 164 10
imp 165 10
imp 160 166
imp 167 10
imp 156 168
imp 169 10
imp 155 170
imp 171 10
imp 64 172
imp 30 173
all 174
all 175
imp 23 10
imp 176 177
imp 178 10
imp 179 10
imp 129 180
imp 181 10
imp 182 10
all 183
imp 184 10
imp 185 10
all 186
imp 187 10
= 14 2
imp 188 189
imp 114 190
imp 109 191
imp 88 192
all 193
all 194
all 195
all 196
all 197
imp 198 10
imp 81 199
imp 200 10"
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
* 51 5
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 17 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
= 169 0
imp 732 89
all 733
imp 734 89
+ 513 1
= 736 519
imp 737 89
all 738
imp 739 89
s 6
+ 741 1
s 168
* 743 112
s 744
= 742 745
imp 746 89
all 747
imp 748 89
* 1 745
+ 750 6
= 127 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
imp 740 758
imp 740 89
= 7 745
imp 761 89
all 762
imp 763 89
+ 750 5
= 127 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 760 772
imp 773 89
imp 759 774
imp 775 89
imp 325 776
imp 735 777
all 778
all 779
= 665 718
imp 781 89
all 782
imp 783 89
+ 723 112
= 17 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 784 790
imp 791 89
imp 792 89
imp 780 793
imp 794 89
imp 795 89
imp 731 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 191
all 805
all 806
all 807
+ 380 1
= 809 512
imp 810 89
all 811
imp 812 89
imp 813 758
imp 813 89
imp 815 772
imp 816 89
imp 814 817
imp 818 89
imp 325 819
imp 735 820
all 821
all 822
imp 731 89
imp 823 824
imp 825 89
imp 826 89
imp 731 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
all 835
all 836
* 168 690
s 838
= 7 839
imp 840 89
all 841
imp 842 89
v n9
* 1 839
+ 845 5
= 844 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 843 851
imp 852 89
imp 853 528
imp 511 854
all 855
all 856
= 169 112
imp 858 89
all 859
imp 860 89
= 364 643
imp 862 89
all 863
imp 864 89
imp 865 89
imp 641 866
imp 867 89
imp 868 528
imp 861 869
imp 857 870
all 871
all 872
all 873
all 874
all 875
all 876
all 877
+ 684 1
= 879 690
imp 880 89
all 881
imp 882 89
imp 883 758
imp 883 89
imp 885 772
imp 886 89
imp 884 887
imp 888 89
imp 325 889
imp 683 890
all 891
all 892
imp 679 89
imp 893 894
imp 895 89
imp 896 89
imp 731 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
+ 302 1
= 906 127
imp 907 89
all 908
imp 909 89
imp 910 89
s 512
= 169 912
imp 913 89
all 914
imp 915 89
imp 916 890
all 917
all 918
s 561
* 920 5
s 921
= 665 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 919 936
imp 937 89
imp 938 89
imp 731 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 911 947
imp 905 948
all 949
all 950
all 951
all 952
s 283
+ 954 1
= 955 922
imp 956 89
all 957
imp 958 89
+ 927 283
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 919 968
imp 969 89
imp 970 89
imp 731 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 910 979
imp 905 980
all 981
all 982
all 983
all 984
imp 905 89
all 986
imp 987 89
all 988
all 989
all 990
imp 186 89
imp 992 204
all 993
all 994
= 169 519
imp 996 89
all 997
imp 998 89
+ 838 1
= 1000 844
imp 1001 89
all 1002
imp 1003 89
imp 1004 758
imp 1004 89
imp 1006 772
imp 1007 89
imp 1005 1008
imp 1009 89
imp 325 1010
imp 999 1011
all 1012
all 1013
* 563 5
s 1015
= 665 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
imp 1029 89
imp 1014 1030
imp 1031 89
imp 1032 89
imp 731 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
+ 427 1
= 1042 364
imp 1043 89
all 1044
imp 1045 89
imp 1046 194
imp 1046 89
imp 1048 104
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
imp 1041 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 947 1058
all 1059
all 1060
all 1061
all 1062
= 562 1016
imp 1064 89
all 1065
imp 1066 89
+ 1021 127
= 17 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1067 1073
imp 1074 89
imp 1075 89
imp 1014 1076
imp 1077 89
imp 1078 89
imp 731 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1041 104
imp 1087 1088
all 1089
all 1090
all 1091
all 1092
all 1093
s 519
= 169 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 1011
all 1100
all 1101
s 563
* 1103 5
s 1104
= 665 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 112
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1102 1119
imp 1120 89
imp 1121 89
imp 731 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 1 6
imp 1046 1131
= 1 5
imp 1048 1133
imp 1134 89
imp 1132 1135
imp 1136 89
imp 1130 1137
imp 1087 1138
all 1139
all 1140
all 1141
all 1142
all 1143
+ 69 1
= 1145 112
imp 1146 89
imp 423 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 229 1155
all 1156
all 1157
= 17 0
= 1 112
imp 1159 1160
+ 238 5
= 1162 127
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 423 1167
imp 1168 89
imp 493 1169
imp 1170 89
imp 1161 1171
imp 1172 89
imp 1149 1173
all 1174
all 1175
all 1176
all 1177
= 5 0
= 1 17
imp 1179 1180
+ 70 5
= 1182 112
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 379 1187
imp 1188 89
imp 225 1189
imp 1190 89
imp 1181 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
all 1196
all 1197
= 665 364
imp 1199 89
all 1200
imp 1201 89
* 127 112
+ 1203 17
= 1204 364
imp 1205 89
imp 1202 1206
imp 1207 89
= 7 364
imp 1209 89
all 1210
imp 1211 89
* 127 5
+ 1213 1
= 1214 364
imp 1215 89
imp 1212 1216
imp 1217 89
= 112 5
= 17 1
imp 1220 89
imp 1219 1221
imp 1222 89
imp 1218 1223
imp 1208 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
imp 1159 1179
= 7 127
imp 1233 89
all 1234
imp 1235 89
+ 348 1
= 1237 127
imp 1238 89
imp 1236 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 493 1244
imp 1245 89
imp 1232 1246
imp 1247 89
imp 1173 1149
imp 1248 1249
imp 493 1250
all 1251
all 1252
all 1253
all 1254
imp 1173 1146
imp 1248 1256
all 1257
all 1258
all 1259
all 1260
imp 1179 191
imp 225 1152
imp 1263 89
imp 1262 1264
imp 1265 89
all 1147
imp 1267 89
imp 1266 1268
all 1269
all 1270
all 1271
= 562 112
imp 1273 89
all 1274
imp 1275 89
s 133
+ 1277 1
= 1278 135
imp 1279 89
all 1280
imp 1281 89
imp 108 1282
imp 1276 1283
all 1284
all 1285
all 1286
all 1287
* 17 6
= 665 1289
imp 1290 89
all 1291
imp 1292 89
imp 1266 1293
imp 225 1294
all 1295
all 1296
all 1297
+ 148 1
= 1299 127
imp 1300 89
all 1301
imp 1302 89
imp 204 1303
imp 1303 204
imp 1305 89
imp 1304 1306
imp 1307 89
imp 1248 1308
imp 493 1309
all 1310
all 1311
all 1312
all 1313
* 6 112
+ 1315 1
= 1316 127
imp 1317 89
all 1318
imp 1319 89
imp 1320 379
imp 379 1320
imp 1322 89
imp 1321 1323
imp 1324 89
imp 1248 1325
imp 493 1326
all 1327
all 1328
all 1329
all 1330
imp 683 1011
all 1332
all 1333
imp 1334 894
imp 1335 89
imp 1336 89
imp 731 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 375 1133
imp 117 1180
imp 1347 89
imp 1346 1348
imp 1349 89
imp 1345 1350
all 1351
all 1352
imp 1266 1353
imp 225 1354
all 1355
all 1356
all 1357
= 112 0
imp 1359 1159
+ 1203 1
= 1361 364
imp 1362 89
imp 1212 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 359 1368
imp 1369 89
imp 1360 1370
imp 1371 89
imp 1345 1220
imp 117 1373
imp 1372 1374
imp 359 1375
all 1376
all 1377
all 1378
all 1379
all 1380
hyp
imp 853 325
imp 999 1383
all 1384
all 1385
imp 1386 89
imp 1029 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
* 168 844
s 1396
= 7 1397
imp 1398 89
all 1399
imp 1400 89
v n10
* 1 1397
+ 1403 5
= 1402 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1401 1409
imp 1410 89
imp 1411 325
imp 683 1412
all 1413
all 1414
imp 1415 89
imp 679 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
all 1424
v n11
= 1426 692
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 689 1431
imp 1432 89
imp 1433 325
imp 683 1434
all 1435
all 1436
imp 1437 89
imp 679 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
all 1446
all 1447
spec 715 112 1382
spec 1448 17 1449
spec 1425 5 1450
spec 1395 1 1451
gen 1452
gen 1453
gen 1454
gen 1455
mp 716 1382 1456
= 216 364
imp 1458 89
all 1459
imp 1460 89
= 127 0
imp 1462 1359
= 7 512
imp 1464 89
all 1465
imp 1466 89
* 364 127
+ 1468 1
= 1469 512
imp 1470 89
imp 1467 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1461 1476
imp 1477 89
imp 1463 1478
imp 1479 89
+ 1396 1
= 1481 1402
imp 1482 89
all 1483
imp 1484 89
imp 1485 758
imp 1485 89
imp 1487 772
imp 1488 89
imp 1486 1489
imp 1490 89
imp 325 1491
imp 999 1492
all 1493
all 1494
imp 1495 1030
imp 1496 89
imp 1497 89
imp 731 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
= 112 1
imp 1506 1507
imp 132 1508
imp 1480 1509
imp 1461 1510
= 216 512
imp 1512 89
all 1513
imp 1514 89
= 364 0
imp 1516 1462
= 7 519
imp 1518 89
all 1519
imp 1520 89
* 512 364
+ 1522 1
= 1523 519
imp 1524 89
imp 1521 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1515 1530
imp 1531 89
imp 1517 1532
imp 1533 89
+ 364 1
= 1535 17
imp 1536 89
all 1537
imp 1538 89
* 168 1402
+ 1540 1
= 1541 1426
imp 1542 89
all 1543
imp 1544 89
imp 1545 758
imp 1545 89
imp 1547 772
imp 1548 89
imp 1546 1549
imp 1550 89
imp 325 1551
imp 683 1552
all 1553
all 1554
imp 1555 894
imp 1556 89
imp 1557 89
imp 731 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 127 1
imp 1566 1567
imp 1539 1568
imp 1534 1569
imp 1515 1570
all 1571
= 216 519
imp 1573 89
all 1574
imp 1575 89
= 512 0
imp 1577 1159
= 7 690
imp 1579 89
all 1580
imp 1581 89
* 519 112
+ 1583 1
= 1584 690
imp 1585 89
imp 1582 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1576 1591
imp 1592 89
imp 1578 1593
imp 1594 89
* 168 1426
+ 1596 1
v n12
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 758
imp 1602 89
imp 1604 772
imp 1605 89
imp 1603 1606
imp 1607 89
imp 325 1608
imp 683 1609
all 1610
all 1611
imp 1612 894
imp 1613 89
imp 1614 89
imp 731 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 1220
imp 117 1624
imp 1595 1625
imp 1576 1626
all 1627
all 1628
= 1361 844
imp 1630 89
imp 1212 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 359 1636
imp 1637 89
imp 1360 1638
imp 1639 89
v n13
= 1000 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 758
imp 1645 89
imp 1647 772
imp 1648 89
imp 1646 1649
imp 1650 89
imp 325 1651
imp 683 1652
all 1653
all 1654
imp 1655 894
imp 1656 89
imp 1657 89
imp 731 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 1220
imp 117 1667
imp 1640 1668
imp 359 1669
all 1670
all 1671
all 1672
spec 1380 127 1382
spec 1673 112 1674
spec 1629 17 1675
spec 1572 5 1676
spec 1511 1 1677
mp 359 1678 1382
mp 1372 1679 1382
mp 117 1680 1382
mp 1345 1681 1382
intro 1682
intro 1683
intro 1684
intro 1685
gen 1686
gen 1687
gen 1688
gen 1689
gen 1690
mp 1381 1457 1691
intro 1692
intro 1693
= 113 127
imp 1695 89
all 1696
imp 1697 89
imp 1698 1180
imp 132 1160
imp 1700 89
imp 1699 1701
imp 1702 89
imp 1506 1703
= 25 364
imp 1705 89
all 1706
imp 1707 89
imp 1708 1133
= 1 127
imp 1539 1710
imp 1711 89
imp 1709 1712
imp 1713 89
imp 1566 1714
all 1715
imp 1462 191
* 364 5
+ 1718 1
= 1719 512
imp 1720 89
imp 1467 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1461 1726
imp 1727 89
imp 1717 1728
imp 1729 89
imp 1623 1350
all 1731
all 1732
imp 1730 1733
imp 1461 1734
= 1145 519
imp 1736 89
imp 423 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 225 1742
imp 1743 89
imp 1262 1744
imp 1745 89
imp 1666 1350
all 1747
all 1748
imp 1746 1749
imp 225 1750
all 1751
spec 1357 127 1382
spec 1752 112 1753
spec 1735 17 1754
mp 359 1755 1382
mp 1372 1756 1382
spec 1716 5 1757
spec 1704 1 1758
mp 1345 1759 1382
mp 1347 1382 1382
intro 1761
intro 1762
mp 1349 1760 1763
intro 1764
dne 1765
mp 117 1766 1382
refl 1
law 1768
subst 1133 1 17 1767 1769
intro 1770
intro 1771
intro 1772
intro 1773
gen 1774
gen 1775
gen 1776
gen 1777
gen 1778
mp 1381 1694 1779
intro 1780
imp 916 1011
all 1782
all 1783
imp 1784 936
imp 1785 89
imp 1786 89
imp 731 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 861 1131
= 113 168
imp 1797 89
all 1798
imp 1799 89
imp 1800 1180
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1795 1804
all 1805
imp 1352 1806
all 1807
imp 735 890
all 1809
all 1810
imp 1811 793
imp 1812 89
imp 1813 89
imp 731 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
= 2 17
imp 1823 89
all 1824
imp 1825 89
imp 1826 191
= 25 0
imp 1828 89
all 1829
imp 1830 89
imp 1831 1133
imp 1832 89
imp 1827 1833
imp 1834 89
imp 1822 1835
all 1836
ind 1352
imp 735 1011
all 1839
all 1840
imp 1841 793
imp 1842 89
imp 1843 89
imp 731 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 191
= 736 1402
imp 1854 89
all 1855
imp 1856 89
imp 1857 758
imp 1857 89
imp 1859 772
imp 1860 89
imp 1858 1861
imp 1862 89
imp 325 1863
imp 735 1864
all 1865
all 1866
imp 1867 793
imp 1868 89
imp 1869 89
imp 731 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 191
all 1879
spec 807 112 1382
spec 1880 17 1881
spec 1853 1 1882
mp 1822 1883 1382
intro 1884
mp 1827 1382 1885
imp 264 1220
imp 121 1887
spec 214 5 1382
spec 1888 0 1889
mp 1831 1890 1382
spec 97 5 1382
mp 1826 1891 1892
refl 5
law 1894
subst 1180 5 0 1893 1895
subst 104 0 5 1896 1884
intro 1897
mp 1832 1886 1898
intro 1899
intro 1900
gen 1901
mp 1837 1838 1902
imp 1506 89
all 1904
imp 1566 89
all 1906
imp 1907 89
= 879 1598
imp 1909 89
all 1910
imp 1911 89
imp 1912 758
imp 1912 89
imp 1914 772
imp 1915 89
imp 1913 1916
imp 1917 89
imp 325 1918
imp 683 1919
all 1920
all 1921
imp 1922 894
imp 1923 89
imp 1924 89
imp 731 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
all 1936
spec 990 127 1382
spec 1937 112 1938
spec 1908 5 1939
= 665 127
imp 1941 89
all 1942
imp 1943 89
= 5 168
imp 1944 1945
= 128 283
imp 1947 89
all 1948
imp 1949 89
= 5 112
imp 1950 1951
imp 1952 89
imp 1946 1953
imp 1954 89
imp 1944 89
= 665 112
imp 1957 89
all 1958
imp 1959 89
spec 181 17 1382
= 562 364
imp 1962 89
all 1963
imp 1964 89
= 1535 5
imp 1966 89
all 1967
imp 1968 89
= 562 5
imp 1970 89
all 1971
imp 1972 89
imp 1969 1973
imp 1965 1974
+ 563 1
= 1976 17
imp 1977 89
all 1978
imp 1979 89
= 1976 5
imp 1981 89
all 1982
imp 1983 89
imp 108 1984
imp 1980 1985
all 1986
spec 125 168 1382
spec 1987 112 1988
spec 1975 17 1989
mp 1944 1990 1382
imp 1973 89
imp 1992 363
spec 994 17 1382
spec 1993 112 1994
mp 1956 1995 1382
mp 132 1991 1996
mp 1960 1961 1997
intro 1998
dne 1999
intro 2000
mp 1946 1382 2001
= 169 690
imp 2003 89
all 2004
imp 2005 89
imp 2006 1552
all 2007
all 2008
* 912 5
s 2010
= 665 2011
imp 2012 89
all 2013
imp 2014 89
* 1 2011
+ 2016 112
= 17 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2015 2022
imp 2023 89
imp 2024 89
imp 2009 2025
imp 2026 89
imp 2027 89
imp 731 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
= 128 364
imp 2037 89
all 2038
imp 2039 89
imp 2040 1160
= 1535 127
imp 2042 89
all 2043
imp 2044 89
imp 2045 1710
imp 2046 89
imp 2041 2047
imp 2048 89
imp 2036 2049
spec 2050 1 1382
mp 1506 2051 1382
mp 1700 1382 1382
intro 2053
intro 2054
mp 1702 2052 2055
intro 2056
dne 2057
mp 132 2058 1996
+ 383 1
= 2060 512
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2064 194
imp 2065 104
imp 2067 89
imp 2066 2068
imp 1099 1492
all 2070
all 2071
= 562 1105
imp 2073 89
all 2074
imp 2075 89
+ 1110 127
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 2072 2085
imp 2086 89
imp 2087 89
imp 731 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 562 2011
imp 2097 89
all 2098
imp 2099 89
+ 2016 127
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 2108 89
imp 2009 2109
imp 2110 89
imp 2111 89
imp 731 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
s 690
= 169 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 1552
all 2126
all 2127
s 912
* 2129 5
s 2130
= 665 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 112
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 89
imp 2128 2145
imp 2146 89
imp 2147 89
imp 731 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
* 561 512
+ 2157 1
= 2158 519
imp 2159 89
all 2160
imp 2161 89
imp 2162 1131
imp 2162 89
imp 2164 1133
imp 2165 89
imp 2163 2166
imp 2167 89
imp 2156 2168
imp 2120 2169
= 169 844
imp 2171 89
all 2172
imp 2173 89
imp 2174 1609
all 2175
all 2176
* 1095 5
s 2178
= 562 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 127
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 2192 89
imp 2177 2193
imp 2194 89
imp 2195 89
imp 731 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
s 844
= 169 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 1609
all 2210
all 2211
s 1095
* 2213 5
s 2214
= 665 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 112
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2212 2229
imp 2230 89
imp 2231 89
imp 731 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
* 563 519
+ 2241 1
= 2242 690
imp 2243 89
all 2244
imp 2245 89
imp 2246 1131
imp 2246 89
imp 2248 1133
imp 2249 89
imp 2247 2250
imp 2251 89
imp 2240 2252
imp 2204 2253
all 2254
* 168 1598
+ 2256 1
= 2257 1641
imp 2258 89
all 2259
imp 2260 89
imp 2261 758
imp 2261 89
imp 2263 772
imp 2264 89
imp 2262 2265
imp 2266 89
imp 325 2267
imp 999 2268
all 2269
all 2270
imp 2271 1076
imp 2272 89
imp 2273 89
imp 731 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 1099 2268
all 2283
all 2284
imp 2285 1119
imp 2286 89
imp 2287 89
imp 731 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
* 283 690
+ 2297 1
= 2298 844
imp 2299 89
all 2300
imp 2301 89
imp 2302 1131
imp 2302 89
imp 2304 1133
imp 2305 89
imp 2303 2306
imp 2307 89
imp 2296 2308
imp 2282 2309
all 2310
all 2311
v n14
= 1000 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 758
imp 2317 89
imp 2319 772
imp 2320 89
imp 2318 2321
imp 2322 89
imp 325 2323
imp 999 2324
all 2325
all 2326
imp 2327 1076
imp 2328 89
imp 2329 89
imp 731 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 1099 2324
all 2339
all 2340
imp 2341 1119
imp 2342 89
imp 2343 89
imp 731 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
= 1042 1402
imp 2353 89
all 2354
imp 2355 89
imp 2356 1131
imp 2356 89
imp 2358 1133
imp 2359 89
imp 2357 2360
imp 2361 89
imp 2352 2362
imp 2338 2363
all 2364
all 2365
all 2366
spec 1143 364 1382
spec 2367 127 2368
spec 2312 17 2369
spec 2255 1 2370
spec 2170 5 2371
mp 1506 2372 1382
mp 2096 2373 1382
mp 2067 1382 1382
intro 2375
intro 2376
mp 2069 2374 2377
intro 2378
dne 2379
imp 2064 1944
imp 1944 2064
imp 2382 89
imp 2381 2383
* 6 512
+ 2385 1
= 2386 519
imp 2387 89
all 2388
imp 2389 89
imp 2390 1212
imp 1212 2390
imp 2392 89
imp 2391 2393
imp 2394 89
imp 1534 2395
imp 1515 2396
imp 1577 1179
* 519 17
+ 2399 1
= 2400 690
imp 2401 89
imp 1582 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 1576 2407
imp 2408 89
imp 2398 2409
imp 2410 89
* 6 519
+ 2412 1
= 2413 690
imp 2414 89
all 2415
imp 2416 89
imp 2417 379
imp 379 2417
imp 2419 89
imp 2418 2420
imp 2421 89
imp 2411 2422
imp 1576 2423
all 2424
= 1237 844
imp 2426 89
imp 1236 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 493 2432
imp 2433 89
imp 1232 2434
imp 2435 89
= 1316 844
imp 2437 89
all 2438
imp 2439 89
imp 2440 379
imp 379 2440
imp 2442 89
imp 2441 2443
imp 2444 89
imp 2436 2445
imp 493 2446
all 2447
all 2448
spec 1330 364 1382
spec 2449 127 2450
spec 2425 112 2451
spec 2397 17 2452
mp 1461 2453 1382
mp 1480 2454 1382
mp 2381 1382 1382
intro 2456
intro 2457
mp 2384 2455 2458
intro 2459
dne 2460
mp 2064 2461 1382
mp 1944 1382 2462
intro 2463
mp 2065 2380 2464
subst 1220 1 112 2059 2465
intro 2466
mp 1952 2002 2467
intro 2468
mp 1955 1382 2469
intro 2470
= 6 193
mp 1699 1382 1382
intro 2473
intro 2474
mp 1702 2052 2475
intro 2476
dne 2477
= 113 283
imp 2479 89
all 2480
imp 2481 89
= 128 561
imp 2483 89
all 2484
imp 2485 89
imp 1973 635
imp 2486 2487
imp 108 1969
imp 1539 2489
all 2490
spec 125 17 1382
spec 2491 168 2492
spec 2488 112 2493
spec 102 17 1382
mp 2482 2494 2495
mp 1944 2496 1382
mp 1698 2478 2497
refl 193
law 2499
subst 2472 1 17 2498 2500
mp 2066 1382 1382
intro 2502
intro 2503
mp 2069 2374 2504
intro 2505
dne 2506
mp 2382 1382 1382
intro 2508
intro 2509
mp 2384 2455 2510
intro 2511
dne 2512
mp 1944 2513 1382
mp 2064 2507 2514
subst 1220 193 168 2501 2515
intro 2516
mp 1946 1382 2517
= 6 1
= 8 561
imp 2520 89
all 2521
imp 2522 89
= 283 1
imp 2523 2524
imp 1973 2525
spec 214 168 1382
spec 2526 112 2527
mp 1944 2528 1382
mp 1950 2529 1382
subst 2519 168 112 2530 2501
subst 1220 193 112 2531 2515
intro 2532
mp 1952 2518 2533
intro 2534
mp 1955 1382 2535
intro 2536
mp 1956 2471 2537
intro 2538
dne 2539
mp 1955 1382 2540
intro 2541
gen 2542
mp 1905 1940 2543
intro 2544
dne 2545
intro 2546
gen 2547
intro 2548
gen 2549
mp 1808 1903 2550
intro 2551
intro 2552
gen 2553
gen 2554
gen 2555
mp 1358 1781 2556
intro 2557
* 112 6
+ 2559 1
= 2560 127
imp 2561 89
all 2562
imp 2563 89
imp 379 2564
imp 2564 379
imp 2566 89
imp 2565 2567
all 1216
imp 2569 89
imp 264 2570
imp 2570 264
imp 2572 89
imp 2571 2573
imp 2574 89
imp 1372 2575
imp 359 2576
imp 1462 1179
* 364 17
+ 2579 1
= 2580 512
imp 2581 89
imp 1467 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 1461 2587
imp 2588 89
imp 2578 2589
imp 2590 89
all 1721
imp 2592 89
imp 204 2593
imp 2593 204
imp 2595 89
imp 2594 2596
imp 2597 89
imp 2591 2598
imp 1461 2599
all 2600
= 1237 519
imp 2602 89
imp 1236 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 493 2608
imp 2609 89
imp 1232 2610
imp 2611 89
= 1299 519
imp 2613 89
all 2614
imp 2615 89
imp 204 2616
imp 2616 204
imp 2618 89
imp 2617 2619
imp 2620 89
imp 2612 2621
imp 493 2622
all 2623
all 2624
spec 1313 112 1382
spec 2625 17 2626
spec 2601 5 2627
spec 2577 193 2628
mp 493 2629 1382
mp 1248 2630 1382
mp 2566 1382 1382
intro 2632
intro 2633
mp 2568 2631 2634
intro 2635
dne 2636
= 2560 1315
imp 2638 89
all 2639
imp 2640 89
* 127 168
+ 2642 1
= 2643 636
imp 2644 89
all 2645
imp 2646 89
+ 636 1
= 2648 5
imp 2649 89
all 2650
imp 2651 89
= 2643 5
imp 2653 89
all 2654
imp 2655 89
imp 2652 2656
imp 2647 2657
* 364 283
+ 2659 1
= 2660 17
imp 2661 89
all 2662
imp 2663 89
= 2660 5
imp 2665 89
all 2666
imp 2667 89
imp 108 2668
imp 2664 2669
all 2670
* 193 17
* 17 193
spec 125 2673 1382
spec 2671 2672 2674
spec 2658 112 2675
= 2673 2672
= 2559 1
imp 2678 2656
spec 110 2673 1382
spec 2679 2672 2680
* 1 17
+ 2682 17
= 1 1315
= 1315 1
* 216 17
+ 51 5
* 2687 112
= 2688 1
+ 17 2682
+ 1 112
= 113 2691
spec 15 17 1382
spec 2692 2682 2693
* 51 17
+ 2695 2682
* 51 112
* 5 112
+ 2697 2698
+ 1 2698
= 2699 2700
spec 56 17 1382
refl 2696
law 2703
subst 2701 2695 17 2702 2704
* 2687 1
+ 55 59
= 2706 2707
all 2708
spec 80 51 1382
spec 2709 1 2710
spec 2708 17 2711
subst 2689 2696 2690 2705 2712
subst 2689 2690 2683 2694 2713
* 1 112
= 1315 2715
+ 1 51
spec 15 1 1382
spec 14 51 2718
+ 5 51
= 1 2720
= 2720 1
+ 1 0
s 2723
+ 5 0
s 2725
= 2726 193
add0 1
law 2728
refl 2724
law 2730
subst 2727 2723 1 2729 2731
addS 1 0
law 2733
subst 2722 2724 193 2732 2734
refl 2717
law 2736
subst 2721 2717 193 2735 2737
subst 2519 2717 216 2719 2738
refl 2672
law 2740
subst 2716 193 216 2739 2741
subst 2685 2686 2683 2714 2742
subst 2684 2672 2683 2743 2741
* 17 216
* 112 2687
= 2746 1
* 17 51
+ 2748 70
* 112 51
+ 2750 148
= 2751 1
+ 17 70
+ 112 148
= 2754 113
= 238 2715
spec 66 17 1382
spec 2756 1 2757
refl 2753
law 2759
subst 2755 70 2682 2758 2760
+ 1 148
= 2751 2762
spec 53 17 1382
refl 2749
law 2765
subst 2763 2748 17 2764 2766
subst 2752 2753 2690 2761 2767
* 112 216
+ 2750 238
= 2769 2770
* 127 8
* 127 1
+ 1213 2773
= 2772 2774
all 2775
spec 74 17 1382
spec 2776 51 2777
spec 2771 1 2778
subst 2747 2749 2690 2768 2779
subst 2747 2690 2683 2694 2780
= 2559 238
refl 2673
law 2783
subst 2782 193 216 2739 2784
subst 2678 2745 2683 2781 2785
subst 2678 2683 2672 2744 2786
mp 2677 2681 2787
mp 2641 2676 2788
= 128 127
imp 2790 89
all 2791
imp 2792 89
= 2648 364
imp 2794 89
all 2795
imp 2796 89
imp 1969 2652
imp 2797 2798
= 2060 17
imp 2800 89
all 2801
imp 2802 89
= 2060 5
imp 2804 89
all 2805
imp 2806 89
imp 108 2807
imp 2803 2808
all 2809
spec 125 2672 1382
spec 2810 112 2811
spec 2799 112 2812
mp 1320 2813 1382
= 112 112
imp 1567 1969
spec 110 112 1382
spec 2816 112 2817
refl 112
law 2819
mp 2815 2818 2820
mp 2793 2814 2821
mp 1320 2789 2822
mp 2564 2637 2823
intro 2824
mp 1321 1382 2825
= 1316 2559
imp 2827 89
all 2828
imp 2829 89
= 2648 2642
imp 2831 89
all 2832
imp 2833 89
imp 2656 2652
imp 2834 2835
spec 2810 2673 2811
spec 2836 112 2837
= 2672 2673
imp 2685 2652
spec 110 2672 1382
spec 2840 2673 2841
= 1 2559
subst 2843 2673 2683 2786 2784
subst 2685 2683 2673 2844 2743
mp 2839 2842 2845
mp 2830 2838 2846
= 2643 364
imp 2848 89
all 2849
imp 2850 89
imp 1969 2656
imp 2851 2852
spec 2671 112 2674
spec 2853 112 2854
mp 2565 1382 1382
intro 2856
intro 2857
mp 2568 2631 2858
intro 2859
dne 2860
mp 379 2861 1382
mp 2564 2855 2862
mp 2793 2863 2821
mp 2564 2847 2864
intro 2865
mp 1322 2826 2866
intro 2867
intro 2868
intro 2869
gen 2870
gen 2871
gen 2872
gen 2873
mp 1331 2558 2874
intro 2875
all 1239
imp 2877 89
= 1299 348
imp 2879 89
all 2880
imp 2881 89
= 147 1203
imp 2883 89
all 2884
imp 2885 89
= 1361 5
imp 2887 89
all 2888
imp 2889 89
= 147 5
imp 2891 89
all 2892
imp 2893 89
imp 2890 2894
imp 2886 2895
* 364 112
+ 2897 1
= 2898 17
imp 2899 89
all 2900
imp 2901 89
= 2898 5
imp 2903 89
all 2904
imp 2905 89
imp 108 2906
imp 2902 2907
all 2908
spec 125 70 1382
spec 2909 69 2910
spec 2896 112 2911
= 113 112
imp 2913 89
all 2914
imp 2915 89
= 147 1213
imp 2917 89
all 2918
imp 2919 89
imp 108 2920
imp 2793 2921
= 1535 364
imp 2923 89
all 2924
imp 2925 89
= 2580 1718
imp 2927 89
all 2928
imp 2929 89
imp 108 2930
imp 2926 2931
all 2932
+ 512 1
= 2934 112
imp 2935 89
all 2936
imp 2937 89
* 512 17
+ 2939 1
= 2940 148
imp 2941 89
all 2942
imp 2943 89
imp 108 2944
imp 2938 2945
all 2946
all 2947
spec 157 17 1382
spec 2948 17 2949
spec 2933 1 2950
spec 2922 5 2951
spec 92 17 1382
mp 2916 2952 2953
mp 204 2954 1382
mp 2882 2912 2955
imp 1359 191
imp 1218 89
all 2958
imp 2959 89
imp 359 2960
imp 2961 89
imp 2957 2962
imp 2963 89
imp 2964 2570
= 1145 512
imp 2966 89
imp 423 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 225 2972
imp 2973 89
imp 1262 2974
imp 2975 89
all 2967
imp 2977 89
imp 2976 2978
all 2979
spec 1271 112 1382
spec 2980 17 2981
spec 2965 5 2982
mp 1248 2983 1382
mp 2878 2956 2984
intro 2985
mp 1304 1382 2986
= 562 127
imp 2988 89
all 2989
imp 2990 89
spec 181 112 1382
= 562 148
imp 2993 89
all 2994
imp 2995 89
= 1976 146
imp 2997 89
all 2998
imp 2999 89
imp 2894 1984
imp 3000 3001
+ 912 1
= 3003 17
imp 3004 89
all 3005
imp 3006 89
= 3003 5
imp 3008 89
all 3009
imp 3010 89
imp 108 3011
imp 3007 3012
all 3013
spec 125 283 1382
spec 3014 70 3015
spec 3002 112 3016
* 112 168
+ 3018 1
= 3019 148
imp 3020 89
all 3021
imp 3022 89
= 562 3018
imp 3024 89
all 3025
imp 3026 89
* 127 283
= 1976 3028
imp 3029 89
all 3030
imp 3031 89
+ 3028 1
= 3033 5
imp 3034 89
all 3035
imp 3036 89
imp 3037 1984
imp 3032 3038
spec 3014 1289 3015
spec 3039 70 3040
* 127 6
= 1976 3042
imp 3043 89
all 3044
imp 3045 89
imp 2964 3046
imp 359 3047
= 3003 1289
imp 3049 89
all 3050
imp 3051 89
imp 2976 3052
imp 225 3053
all 3054
spec 1297 112 1382
spec 3055 17 3056
spec 3048 5 3057
mp 493 3058 1382
mp 1248 3059 1382
mp 3027 3041 3060
= 665 5
imp 3062 89
all 3063
imp 3064 89
= 3033 1213
imp 3066 89
all 3067
imp 3068 89
imp 3065 3069
imp 2793 3070
spec 2933 6 2950
spec 3071 1 3072
mp 2916 3073 2953
imp 204 89
spec 559 1 1382
spec 558 5 3076
mp 3075 3077 1382
mp 186 3074 3078
mp 3023 3061 3079
mp 2996 3017 3080
mp 1303 3081 1382
mp 2991 2992 3082
intro 3083
dne 3084
intro 3085
mp 1305 2987 3086
intro 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
gen 3093
mp 1314 2876 3094
intro 3095
mp 1263 1382 1382
intro 3097
intro 3098
mp 1265 1382 3099
intro 3100
dne 3101
mp 225 3102 1382
+ 5 348
s 3104
+ 3105 1
= 3106 3018
imp 3107 89
all 3108
imp 3109 89
= 562 3105
imp 3111 89
all 3112
imp 3113 89
+ 17 1203
s 3115
= 1976 3116
imp 3117 89
all 3118
imp 3119 89
+ 3116 1
= 3121 5
imp 3122 89
all 3123
imp 3124 89
imp 3125 1984
imp 3120 3126
+ 1 69
s 3128
spec 3014 3129 3015
spec 3127 1289 3130
= 283 3129
= 561 1
imp 3133 1984
spec 110 283 1382
spec 3134 3129 3135
= 561 193
= 445 1
* 5 17
+ 1 3139
= 1 3104
= 3104 8
spec 2756 5 2757
refl 3128
law 3144
subst 3142 69 3139 3143 3145
subst 3141 3128 3140 3146 3145
+ 3139 1
* 17 112
+ 3149 1
+ 1 3149
= 3150 3151
spec 15 3139 1382
spec 3152 1 3153
= 445 13
refl 1145
law 3156
subst 3155 69 3139 3143 3157
subst 3138 3148 3140 3154 3158
subst 3138 3140 3128 3147 3159
= 1 445
subst 3161 1145 112 1382 3157
subst 1567 1145 3128 3160 3162
refl 283
law 3164
subst 3137 112 3128 3163 3165
mp 3132 3136 3166
mp 3114 3131 3167
+ 112 348
+ 3169 1
= 3170 3018
imp 3171 89
all 3172
imp 3173 89
= 3106 3169
imp 3175 89
all 3176
imp 3177 89
+ 127 1203
= 3121 3179
imp 3180 89
all 3181
imp 3182 89
+ 3179 1
= 3184 5
imp 3185 89
all 3186
imp 3187 89
imp 3188 3125
imp 3183 3189
+ 112 1468
s 3191
+ 3192 1
= 3193 17
imp 3194 89
all 3195
imp 3196 89
= 3193 5
imp 3198 89
all 3199
imp 3200 89
imp 108 3201
imp 3197 3202
all 3203
+ 17 69
spec 125 3129 1382
spec 3204 3205 3206
spec 3190 1289 3207
= 1237 348
imp 3209 89
all 3210
imp 3211 89
= 169 127
imp 3213 89
all 3214
imp 3215 89
+ 127 5
= 3121 3217
imp 3218 89
all 3219
imp 3220 89
imp 2890 3221
imp 3216 3222
+ 112 17
s 3224
+ 3225 1
= 3226 475
imp 3227 89
all 3228
imp 3229 89
imp 108 3230
imp 1202 3231
all 3232
spec 1287 1 1382
spec 1286 17 3234
spec 3233 69 3235
spec 3223 69 3236
mp 423 3237 1382
spec 92 69 1382
mp 3212 3238 3239
mp 3178 3208 3240
= 3205 1289
= 3169 1
imp 3243 3188
spec 110 3205 1382
spec 3244 1289 3245
+ 3139 17
= 1 3018
= 3018 1
* 17 2687
+ 51 17
* 112 3251
= 3252 1
+ 17 3139
spec 2692 3139 2693
+ 2748 69
+ 2750 348
= 3257 1
= 3169 113
refl 3205
law 3260
subst 3259 69 3139 3143 3261
+ 1 348
= 3257 3263
refl 3256
law 3265
subst 3264 2748 17 2764 3266
subst 3258 3205 3254 3262 3267
spec 2771 5 2778
subst 3253 3256 3254 3268 3269
subst 3253 3254 3247 3255 3270
= 3018 238
= 168 1
= 25 42
spec 15 5 1382
spec 3274 51 3275
+ 17 51
= 1 3277
= 3277 1
+ 17 0
s 3280
= 3281 193
add0 5
law 3283
refl 2726
law 3285
subst 3282 2725 5 3284 3286
addS 5 0
law 3288
subst 3279 2726 6 3287 3289
refl 2720
law 3291
subst 3278 2720 6 3290 3292
subst 3273 2720 2687 3276 3293
refl 1289
law 3295
subst 3272 6 2687 3294 3296
subst 3249 3250 3247 3271 3297
subst 3248 1289 3247 3298 3296
subst 3243 3254 3247 3255 3262
subst 3243 3247 1289 3299 3300
mp 3242 3246 3301
mp 3174 3241 3302
mp 3110 3168 3303
intro 3304
mp 1146 1382 1382
intro 3306
intro 3307
mp 1148 1382 3308
intro 3309
dne 3310
mp 1146 3305 3311
intro 3312
mp 423 1382 1382
intro 3314
intro 3315
mp 1148 1382 3316
intro 3317
dne 3318
mp 423 3313 3319
intro 3320
mp 1149 3321 1382
mp 3027 1382 3322
intro 3323
gen 3324
mp 1151 3103 3325
intro 3326
dne 3327
intro 3328
intro 3329
gen 3330
gen 3331
gen 3332
mp 1298 3096 3333
intro 3334
+ 561 17
+ 3336 1
= 3337 135
imp 3338 89
all 3339
imp 3340 89
= 1278 3336
imp 3342 89
all 3343
imp 3344 89
+ 364 112
s 3346
+ 3347 1
+ 563 112
= 3348 3349
imp 3350 89
all 3351
imp 3352 89
+ 3349 1
= 3354 5
imp 3355 89
all 3356
imp 3357 89
= 3348 5
imp 3359 89
all 3360
imp 3361 89
imp 3358 3362
imp 3353 3363
+ 512 127
s 3365
+ 3366 1
= 3367 17
imp 3368 89
all 3369
imp 3370 89
= 3367 5
imp 3372 89
all 3373
imp 3374 89
imp 108 3375
imp 3371 3376
all 3377
+ 283 5
s 135
spec 125 3380 1382
spec 3378 3379 3381
spec 3364 25 3382
= 3380 3379
= 1277 1
imp 3385 3362
spec 110 3380 1382
spec 3386 3379 3387
= 1 3336
s 128
= 562 3390
spec 11 112 1382
spec 3391 5 3392
refl 3379
law 3394
subst 3389 3379 3380 3393 3395
mp 3384 3388 3396
mp 3345 3383 3397
= 1976 127
imp 3399 89
all 3400
imp 3401 89
= 3354 3217
imp 3403 89
all 3404
imp 3405 89
imp 121 3406
imp 3402 3407
= 3003 364
imp 3409 89
all 3410
imp 3411 89
+ 912 17
+ 3413 1
= 3414 475
imp 3415 89
all 3416
imp 3417 89
imp 108 3418
imp 3412 3419
all 3420
+ 1095 1
= 3422 112
imp 3423 89
all 3424
imp 3425 89
+ 1095 17
+ 3427 1
= 3428 135
imp 3429 89
all 3430
imp 3431 89
imp 108 3432
imp 3426 3433
all 3434
all 3435
spec 144 283 1382
spec 3436 17 3437
spec 3421 5 3438
spec 3408 1 3439
mp 1276 3440 1382
mp 108 3441 1382
mp 3341 3398 3442
intro 3443
intro 3444
gen 3445
gen 3446
gen 3447
gen 3448
mp 1288 3335 3449
intro 3450
imp 1173 89
all 3452
imp 1179 1710
= 1182 364
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 379 3459
imp 3460 89
imp 225 3461
imp 3462 89
imp 3454 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
spec 1197 17 1382
spec 3468 5 3469
spec 1239 1 1382
imp 1359 1710
+ 2773 5
= 3473 364
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 1236 3478
imp 3479 89
imp 359 3480
imp 3481 89
imp 3472 3482
imp 3483 89
imp 3484 1238
imp 1372 3485
= 1 364
imp 1462 3487
* 364 1
+ 3489 5
= 3490 512
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 1212 3495
imp 3496 89
imp 1461 3497
imp 3498 89
imp 3488 3499
imp 3500 89
imp 3501 1215
imp 2591 3502
all 3503
= 1 512
imp 1159 3505
= 1162 519
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 423 3511
imp 3512 89
imp 493 3513
imp 3514 89
imp 3506 3515
imp 3516 89
imp 3517 2966
imp 2612 3518
all 3519
all 3520
spec 1260 112 1382
spec 3521 17 3522
spec 3504 5 3523
spec 3486 1 3524
mp 1248 3525 1382
mp 1173 3526 1382
mp 1146 3471 3527
intro 3528
mp 2878 1382 3529
intro 3530
gen 3531
mp 3453 3470 3532
intro 3533
dne 3534
intro 3535
gen 3536
gen 3537
gen 3538
mp 1272 3451 3539
intro 3540
imp 1159 89
imp 3484 1241
imp 1372 3543
imp 359 3544
imp 3501 1218
imp 2591 3546
imp 1461 3547
all 3548
imp 3517 2969
imp 2612 3550
imp 493 3551
all 3552
all 3553
spec 1254 112 1382
spec 3554 17 3555
spec 3549 5 3556
spec 3545 1 3557
= 0 17
imp 3559 89
= 2 112
imp 3561 89
all 3562
imp 3563 89
= 0 1
imp 3565 89
imp 3566 229
imp 97 3567
spec 210 0 1382
spec 3568 17 3569
spec 97 17 1382
mp 3564 3570 3571
refl 0
law 3573
subst 191 0 17 1382 3574
mp 1159 1382 3575
intro 3576
mp 3560 3572 3577
mp 493 3558 3578
mp 1248 3579 1382
mp 1173 3580 1382
mp 1148 3581 3308
intro 3582
dne 3583
mp 1146 1382 3584
intro 3585
mp 1161 1382 1382
intro 3587
intro 3588
mp 1172 1382 3589
intro 3590
dne 3591
mp 1159 3592 1382
spec 3 1 1382
= 348 1
* 0 5
spec 49 5 1382
= 348 2682
refl 69
law 3599
subst 3598 17 0 1382 3600
subst 3595 3596 0 3597 3601
subst 3155 69 0 3602 3157
subst 3138 2 1 3594 3603
subst 3138 1 112 3593 3604
mp 1146 1382 3605
intro 3606
mp 3542 3586 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
gen 3615
mp 1261 3541 3616
intro 3617
mp 1245 1382 1382
intro 3619
intro 3620
mp 1247 1382 3621
intro 3622
dne 3623
mp 493 3624 1382
= 445 127
imp 3626 89
imp 3216 3627
imp 3628 89
+ 2773 17
= 3630 364
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3216 3635
imp 3636 89
imp 1202 3632
imp 3638 89
= 5 17
imp 3640 89
imp 1507 3641
+ 1203 5
= 3643 364
imp 3644 89
imp 511 3645
imp 3646 89
= 665 512
imp 3648 89
all 3649
imp 3650 89
+ 1468 17
= 3652 512
imp 3653 89
imp 3651 3654
imp 3655 89
= 127 5
imp 3657 1221
imp 3658 89
imp 1723 3659
imp 3656 3660
= 562 519
imp 3662 89
all 3663
imp 3664 89
+ 1522 112
= 3666 519
imp 3667 89
imp 3665 3668
imp 3669 89
* 512 5
+ 3671 1
= 3672 519
imp 3673 89
imp 1521 3674
imp 3675 89
= 364 5
imp 1507 89
imp 3677 3678
imp 3679 89
imp 3676 3680
imp 3670 3681
all 3682
= 665 690
imp 3684 89
all 3685
imp 3686 89
* 519 512
+ 3688 17
= 3689 690
imp 3690 89
imp 3687 3691
imp 3692 89
* 519 5
+ 3694 1
= 3695 690
imp 3696 89
imp 1582 3697
imp 3698 89
= 512 5
imp 3700 1221
imp 3701 89
imp 3699 3702
imp 3693 3703
all 3704
all 3705
= 665 844
imp 3707 89
all 3708
imp 3709 89
* 690 112
+ 3711 17
= 3712 844
imp 3713 89
imp 3710 3714
imp 3715 89
= 7 844
imp 3717 89
all 3718
imp 3719 89
* 690 5
+ 3721 1
= 3722 844
imp 3723 89
imp 3720 3724
imp 3725 89
imp 3726 1223
imp 3716 3727
all 3728
all 3729
all 3730
= 1204 1402
imp 3732 89
imp 1202 3733
imp 3734 89
= 1214 1402
imp 3736 89
imp 1212 3737
imp 3738 89
imp 3739 1223
imp 3735 3740
all 3741
all 3742
all 3743
all 3744
spec 1230 364 1382
spec 3745 127 3746
spec 3731 112 3747
spec 3706 5 3748
spec 3683 1 3749
spec 3661 17 3750
mp 3647 3751 1382
mp 3639 3752 1382
mp 3640 1382 1382
intro 3754
intro 3755
mp 3642 3753 3756
intro 3757
dne 3758
subst 1473 5 17 3759 1382
intro 3760
mp 1202 1382 1382
mp 3631 3762 1382
intro 3763
mp 3639 3761 3764
mp 1208 1382 3765
intro 3766
gen 3767
mp 3633 1382 3768
intro 3769
dne 3770
intro 3771
mp 3634 1382 1382
intro 3773
intro 3774
mp 3636 1382 3775
intro 3776
dne 3777
mp 3634 3772 3778
intro 3779
mp 3216 1382 1382
intro 3781
intro 3782
mp 3636 1382 3783
intro 3784
dne 3785
mp 3216 3780 3786
intro 3787
= 5 127
imp 1359 3789
imp 359 3637
imp 3791 89
imp 3790 3792
mp 3791 1382 1382
intro 3794
intro 3795
mp 3793 1382 3796
intro 3797
dne 3798
mp 359 3799 1382
mp 3637 3788 3800
intro 3801
mp 1238 1382 1382
intro 3803
intro 3804
mp 1240 1382 3805
intro 3806
dne 3807
mp 1238 3802 3808
intro 3809
mp 1236 1382 1382
intro 3811
intro 3812
mp 1240 1382 3813
intro 3814
dne 3815
mp 1236 3810 3816
intro 3817
mp 1241 3818 1382
mp 3629 1382 3819
intro 3820
gen 3821
mp 1243 3625 3822
intro 3823
dne 3824
intro 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 1255 3618 3832
intro 3833
= 364 193
imp 3835 89
all 3836
spec 337 127 1382
= 216 283
imp 3839 89
all 3840
imp 3841 89
= 216 561
imp 3843 89
all 3844
imp 3845 89
imp 1973 229
imp 3846 3847
imp 108 229
imp 225 3849
all 3850
spec 125 51 1382
spec 3851 168 3852
spec 3848 127 3853
imp 97 220
spec 175 0 1382
spec 3855 17 3856
mp 3564 3857 3571
mp 3842 3854 3858
intro 3762
intro 3860
mp 1207 1382 3861
intro 3862
dne 3863
mp 1202 3859 3864
mp 1461 3838 3865
= 127 17
imp 1219 89
imp 3867 3868
imp 3869 89
= 562 6
imp 3871 89
all 3872
imp 3873 89
* 193 127
+ 3875 112
= 3876 512
imp 3877 89
imp 3874 3878
imp 3879 89
+ 2672 5
= 3881 512
imp 3882 89
imp 173 3883
imp 3884 89
= 113 364
imp 3886 89
all 3887
imp 3888 89
= 1535 112
imp 3890 89
all 3891
imp 3892 89
= 2934 5
imp 3894 89
all 3895
imp 3896 89
= 8 512
imp 3898 89
all 3899
imp 3900 89
= 364 1
imp 3901 3902
imp 3897 3903
spec 214 127 1382
spec 3904 17 3905
= 665 168
imp 3907 89
all 3908
imp 3909 89
+ 1315 17
= 3911 519
+ 58 127
= 3913 519
imp 3914 363
imp 3912 3915
imp 3910 3916
= 562 283
imp 3918 89
all 3919
imp 3920 89
* 168 5
+ 3922 112
= 3923 690
* 168 1
+ 3925 364
= 3926 690
imp 3927 204
imp 3924 3928
imp 3921 3929
all 3930
= 1976 561
imp 3932 89
all 3933
imp 3934 89
* 283 5
+ 3936 127
= 3937 844
= 587 844
imp 3939 204
imp 3938 3940
imp 3935 3941
all 3942
all 3943
= 569 1402
= 572 1402
imp 3946 204
imp 3945 3947
imp 567 3948
all 3949
all 3950
all 3951
= 569 1426
= 572 1426
imp 3954 204
imp 3953 3955
imp 567 3956
all 3957
all 3958
all 3959
all 3960
spec 581 512 1382
spec 3961 1 3962
spec 3952 5 3963
spec 3944 112 3964
spec 3931 17 3965
spec 3917 127 3966
mp 173 3967 1382
mp 3882 3968 1382
mp 3877 3969 1382
mp 3893 3906 3970
= 1976 168
imp 3972 89
all 3973
imp 3974 89
* 6 364
+ 3976 127
= 3977 519
+ 58 17
= 3979 519
imp 3980 3901
imp 3978 3981
imp 3975 3982
= 3003 283
imp 3984 89
all 3985
imp 3986 89
+ 3922 364
= 3988 690
+ 3925 112
= 3990 690
imp 3991 204
imp 3989 3992
imp 3987 3993
all 3994
= 3422 561
imp 3996 89
all 3997
imp 3998 89
+ 3936 512
= 4000 844
imp 4001 3940
imp 3999 4002
all 4003
all 4004
spec 3952 112 3963
spec 4005 5 4006
spec 3995 127 4007
spec 3983 17 4008
mp 3874 4009 1382
mp 3877 4010 1382
mp 3882 4011 1382
mp 3889 3971 4012
mp 3867 1382 4013
+ 3875 5
= 3876 4015
+ 1 127
= 4017 42
imp 4018 3867
+ 1 364
= 4020 13
imp 4021 3677
all 4022
spec 46 112 1382
spec 4023 5 4024
spec 4019 3875 4025
= 3977 1
= 519 1
= 3911 3979
refl 127
law 4030
subst 3487 127 17 4013 4031
refl 3881
law 4033
subst 4029 17 127 4032 4034
= 1 3911
subst 4036 3881 512 1382 4034
subst 4028 3881 4015 4035 4037
subst 4027 512 4015 4038 1382
mp 4016 4026 4039
mp 1219 4014 4040
intro 4041
intro 4042
mp 3882 1382 1382
intro 4044
intro 4045
mp 3884 1382 4046
intro 4047
dne 4048
mp 3882 4043 4049
intro 4050
mp 173 1382 1382
intro 4052
intro 4053
mp 3884 1382 4054
intro 4055
dne 4056
mp 173 4051 4057
intro 4058
+ 2715 17
= 4060 519
imp 4061 89
imp 3065 4062
imp 4063 89
subst 4064 364 193 1382 1382
mp 3885 4059 4065
intro 4066
mp 3877 1382 1382
intro 4068
intro 4069
mp 3879 1382 4070
intro 4071
dne 4072
mp 3877 4067 4073
intro 4074
mp 3874 1382 1382
intro 4076
intro 4077
mp 3879 1382 4078
intro 4079
dne 4080
mp 3874 4075 4081
intro 4082
* 1 364
+ 4084 127
= 4085 519
imp 4086 89
imp 1984 4087
imp 4088 89
subst 4089 364 193 1382 1382
mp 3880 4083 4090
mp 3870 1382 4091
intro 4092
gen 4093
mp 3837 3866 4094
intro 4095
dne 4096
intro 4097
intro 4098
gen 4099
gen 4100
gen 4101
gen 4102
gen 4103
gen 4104
mp 1231 3834 4105
intro 4106
= 1145 127
imp 4108 89
imp 423 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 229 4117
spec 1157 5 1382
spec 4118 1 4119
spec 3568 1 3569
spec 97 1 1382
mp 97 4121 4122
subst 191 0 1 1382 3574
mp 191 1382 4124
intro 4125
mp 3566 4123 4126
mp 229 4120 4127
imp 3453 89
imp 3484 89
all 4130
imp 4131 89
spec 4130 1 1382
imp 1241 3484
imp 1218 3501
all 4135
imp 2969 3517
all 4137
all 4138
spec 1177 112 1382
spec 4139 17 4140
spec 4136 5 4141
spec 4134 1 4142
mp 1149 4143 1382
mp 1173 4133 4144
intro 4145
mp 4132 1382 4146
intro 4147
gen 4148
mp 1151 1382 4149
intro 4150
dne 4151
mp 4129 1382 4152
intro 4153
gen 4154
mp 1154 4128 4155
intro 4156
dne 4157
mp 1196 1382 4158
intro 4159
= 5 5
imp 191 4161
+ 59 17
= 4163 17
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 186 4168
imp 4169 89
imp 229 4170
imp 4171 89
imp 4162 4172
imp 4173 89
spec 1194 5 1382
intro 1895
mp 4162 1382 4176
imp 229 3566
spec 189 0 1382
spec 4178 1 4179
mp 229 4180 1382
subst 1133 1 0 1382 1769
mp 3565 4181 4182
intro 4183
dne 4184
intro 4185
mp 4171 4177 4186
intro 4187
mp 4174 4175 4188
intro 4189
mp 1196 1382 4190
intro 4191
mp 192 4160 4192
intro 4193
dne 4194
gen 4195
gen 4196
mp 1198 4107 4197
intro 4198
spec 4178 17 4179
= 216 168
imp 4201 89
all 4202
imp 4203 89
imp 186 229
imp 4204 4205
spec 3851 193 3852
spec 4206 17 4207
spec 3855 1 3856
mp 97 4209 4122
mp 220 4208 4210
mp 423 4211 3319
mp 493 4200 4212
refl 17
law 4214
subst 1160 17 0 1382 4215
mp 3559 4213 4216
intro 4217
dne 4218
intro 4219
mp 1161 1382 4220
mp 423 1382 3319
spec 1164 5 1382
mp 1146 4223 3311
intro 4224
mp 1166 4222 4225
intro 4226
intro 4227
mp 1170 4221 4228
intro 4229
intro 4230
gen 4231
gen 4232
gen 4233
gen 4234
mp 1178 4199 4235
intro 4236
spec 337 1 1382
mp 229 4238 1382
imp 1236 1301
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
= 1145 364
imp 4248 89
imp 423 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
subst 1180 5 193 1382 1895
= 7 168
imp 4259 89
all 4260
imp 4261 89
+ 3925 5
= 4263 127
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
all 4271
spec 300 1 1382
spec 299 17 4273
= 7 561
imp 4275 89
all 4276
imp 4277 89
+ 3936 1
= 4279 364
imp 4280 89
imp 4278 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
= 7 563
imp 4290 89
all 4291
imp 4292 89
+ 568 1
= 4294 512
imp 4295 89
imp 4293 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
spec 4302 1 1382
imp 586 4265
imp 4306 89
spec 4284 5 1382
mp 586 1382 1382
mp 4264 4309 1382
intro 4310
mp 4307 4308 4311
intro 4312
mp 4286 4305 4313
intro 4314
mp 4304 1382 4315
intro 4316
gen 4317
mp 4266 1382 4318
intro 4319
dne 4320
intro 4321
mp 4267 1382 1382
intro 4323
intro 4324
mp 4269 1382 4325
intro 4326
dne 4327
mp 4267 4322 4328
intro 4329
mp 4262 1382 1382
intro 4331
intro 4332
mp 4269 1382 4333
intro 4334
dne 4335
mp 4262 4330 4336
intro 4337
mp 4270 4338 1382
mp 4289 1382 4339
intro 4340
gen 4341
mp 4272 4274 4342
intro 4343
dne 4344
subst 4257 193 5 4258 4345
mp 4247 1382 4346
intro 4347
gen 4348
mp 196 4239 4349
intro 4350
dne 4351
intro 4352
gen 4353
gen 4354
mp 1158 4237 4355
intro 4356
+ 920 1
= 4358 1105
imp 4359 89
all 4360
imp 4361 89
+ 1110 561
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4362 4368
imp 4369 89
imp 4370 89
imp 1102 4371
imp 4372 89
imp 4373 89
imp 731 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 2125 1492
all 4383
all 4384
= 562 2131
imp 4386 89
all 4387
imp 4388 89
+ 2136 127
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 4385 4398
imp 4399 89
imp 4400 89
imp 731 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4385 2145
imp 4410 89
imp 4411 89
imp 731 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 104
imp 4409 4421
imp 2209 1552
all 4423
all 4424
= 562 2215
imp 4426 89
all 4427
imp 4428 89
+ 2220 127
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4437 89
imp 4425 4438
imp 4439 89
imp 4440 89
imp 731 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4425 2229
imp 4450 89
imp 4451 89
imp 731 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 104
imp 4449 4461
all 4462
imp 999 1609
all 4464
all 4465
imp 4466 1076
imp 4467 89
imp 4468 89
imp 731 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4466 1030
imp 4478 89
imp 4479 89
imp 731 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 104
imp 4477 4489
all 4490
all 4491
imp 999 1652
all 4493
all 4494
imp 4495 1076
imp 4496 89
imp 4497 89
imp 731 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4495 1030
imp 4507 89
imp 4508 89
imp 731 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 104
imp 4506 4518
all 4519
all 4520
all 4521
spec 1093 127 1382
spec 4522 112 4523
spec 4492 168 4524
spec 4463 1 4525
spec 4422 6 4526
mp 1130 4527 1382
imp 2006 1492
all 4529
all 4530
imp 4531 2025
imp 4532 89
imp 4533 89
imp 731 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
* 561 364
+ 4543 1
= 4544 512
imp 4545 89
all 4546
imp 4547 89
= 955 2131
imp 4549 89
all 4550
imp 4551 89
+ 2136 283
= 17 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4552 4558
imp 4559 89
imp 4560 89
imp 4385 4561
imp 4562 89
imp 4563 89
imp 731 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4548 4572
imp 4542 4573
imp 916 1552
all 4575
all 4576
imp 4577 968
imp 4578 89
imp 4579 89
imp 731 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 740 4588
imp 1566 4589
all 4590
= 906 690
imp 4592 89
all 4593
imp 4594 89
imp 916 1919
all 4596
all 4597
imp 4598 968
imp 4599 89
imp 4600 89
imp 731 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4595 4609
imp 1933 4610
all 4611
all 4612
spec 984 127 1382
spec 4613 112 4614
spec 4591 17 4615
spec 4574 5 4616
mp 1087 4617 1382
mp 1046 4618 1382
mp 4382 4528 4619
intro 4620
mp 1132 1382 4621
imp 1102 2085
imp 4623 89
imp 4624 89
imp 731 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
spec 4422 5 4526
mp 1130 4634 1382
imp 4548 89
imp 4636 4420
imp 4542 4637
imp 4577 936
imp 4639 89
imp 4640 89
imp 731 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 760 4649
imp 1566 4650
all 4651
imp 4595 89
imp 4598 936
imp 4654 89
imp 4655 89
imp 731 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4653 4664
imp 1933 4665
all 4666
all 4667
spec 952 127 1382
spec 4668 112 4669
spec 4652 17 4670
spec 4638 5 4671
mp 1087 4672 1382
mp 1048 4673 1382
mp 4633 4635 4674
intro 4675
mp 1134 4622 4676
intro 4677
intro 4678
intro 4679
gen 4680
gen 4681
gen 4682
gen 4683
gen 4684
mp 1144 4357 4685
intro 4686
imp 1130 104
imp 4633 4688
all 4689
all 4690
imp 1091 4691
all 4692
= 562 718
imp 4694 89
all 4695
imp 4696 89
+ 723 127
= 17 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
imp 4705 89
imp 1811 4706
imp 4707 89
imp 4708 89
imp 731 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 1822 104
imp 4717 4718
all 4719
all 4720
ind 1091
subst 1133 1 0 1884 1769
spec 1853 5 1882
mp 4717 4724 1382
subst 1220 0 1 4723 4725
intro 4726
intro 4727
gen 4728
gen 4729
mp 4721 4722 4730
= 17 193
imp 4548 4732
imp 4636 1220
imp 4734 89
imp 4733 4735
imp 4736 89
imp 4737 89
imp 4542 4738
imp 4739 89
imp 4740 89
all 4741
imp 2174 1552
all 4743
all 4744
= 665 2179
imp 4746 89
all 4747
imp 4748 89
+ 2184 112
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 89
imp 4745 4758
imp 4759 89
imp 4760 89
imp 731 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
* 563 512
+ 4770 1
= 4771 519
imp 4772 89
all 4773
imp 4774 89
imp 4775 194
imp 4775 89
imp 4777 104
imp 4778 89
imp 4776 4779
imp 4780 89
imp 4781 89
imp 4769 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4420 4787
* 283 519
+ 4789 1
= 4790 690
imp 4791 89
all 4792
imp 4793 89
imp 4794 194
imp 4794 89
imp 4796 104
imp 4797 89
imp 4795 4798
imp 4799 89
imp 4800 89
imp 4488 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4649 4806
all 4807
= 1042 844
imp 4809 89
all 4810
imp 4811 89
imp 4812 194
imp 4812 89
imp 4814 104
imp 4815 89
imp 4813 4816
imp 4817 89
imp 4818 89
imp 4517 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4664 4824
all 4825
all 4826
spec 1062 127 1382
spec 4827 112 4828
spec 4808 17 4829
spec 4788 5 4830
mp 4633 4831 1382
imp 4775 4732
imp 4777 1220
imp 4834 89
imp 4833 4835
imp 4836 89
imp 4837 89
imp 4769 4838
imp 4839 89
imp 4840 89
all 4841
= 169 1402
imp 4843 89
all 4844
imp 4845 89
imp 4846 1609
all 4847
all 4848
* 2121 5
s 4850
= 665 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 112
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
imp 4864 89
imp 4849 4865
imp 4866 89
imp 4867 89
imp 731 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
* 912 519
+ 4877 1
= 4878 690
imp 4879 89
all 4880
imp 4881 89
imp 4882 194
imp 4882 89
imp 4884 104
imp 4885 89
imp 4883 4886
imp 4887 89
imp 4888 89
imp 4876 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4460 4894
imp 916 1609
all 4896
all 4897
imp 4898 936
imp 4899 89
imp 4900 89
imp 731 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 2271 1030
imp 4910 89
imp 4911 89
imp 731 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 2302 194
imp 2304 104
imp 4922 89
imp 4921 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4909 4931
all 4932
= 879 1641
imp 4934 89
all 4935
imp 4936 89
imp 4937 758
imp 4937 89
imp 4939 772
imp 4940 89
imp 4938 4941
imp 4942 89
imp 325 4943
imp 916 4944
all 4945
all 4946
imp 4947 936
imp 4948 89
imp 4949 89
imp 731 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 2327 1030
imp 4959 89
imp 4960 89
imp 731 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 2356 194
imp 2358 104
imp 4971 89
imp 4970 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4958 4980
all 4981
all 4982
spec 1062 364 1382
spec 4983 127 4984
spec 4933 112 4985
spec 4895 5 4986
mp 4409 4987 1382
= 112 17
mp 4834 1382 1382
intro 4990
intro 4991
mp 4836 1382 4992
intro 4993
dne 4994
mp 4777 4995 1382
subst 1160 17 1 4996 4215
imp 4745 2193
imp 4998 89
imp 4999 89
imp 731 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 1976 4851
imp 5009 89
all 5010
imp 5011 89
+ 4856 364
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 4849 5021
imp 5022 89
imp 5023 89
imp 731 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 4876 1220
imp 5032 5033
= 169 1426
imp 5035 89
all 5036
imp 5037 89
imp 5038 2268
all 5039
all 5040
* 2205 5
s 5042
= 562 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 127
= 17 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
imp 5056 89
imp 5041 5057
imp 5058 89
imp 5059 89
imp 731 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
= 665 5043
imp 5069 89
all 5070
imp 5071 89
+ 5048 112
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5080 89
imp 5041 5081
imp 5082 89
imp 5083 89
imp 731 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 104
imp 5068 5093
all 5094
spec 5095 5 1382
spec 5034 1 5096
mp 5008 5097 1382
mp 4769 5098 1382
subst 1220 1 17 4997 5099
= 112 6
imp 4775 5101
imp 4777 1219
imp 5103 89
imp 5102 5104
mp 5103 1382 1382
intro 5106
intro 5107
mp 5105 1382 5108
intro 5109
dne 5110
mp 4777 5111 1382
subst 1567 5 17 5100 5112
mp 4989 1382 5113
intro 5114
mp 4833 1382 1382
intro 5116
intro 5117
mp 4836 1382 5118
intro 5119
dne 5120
mp 4775 5121 1382
subst 1160 17 193 5122 4215
= 168 193
refl 6
law 5125
subst 5124 5 1 5099 5126
subst 3273 193 17 5123 5127
mp 5102 1382 1382
intro 5129
intro 5130
mp 5105 1382 5131
intro 5132
dne 5133
mp 4775 5134 1382
subst 1567 6 17 5128 5135
mp 4989 1382 5136
intro 5137
mp 4777 5115 5138
intro 5139
dne 5140
intro 5141
mp 4837 1382 1382
intro 5143
intro 5144
mp 4839 1382 5145
intro 5146
dne 5147
mp 4837 5142 5148
intro 5149
mp 4769 1382 1382
intro 5151
intro 5152
mp 4839 1382 5153
intro 5154
dne 5155
mp 4769 5150 5156
intro 5157
mp 4840 5158 1382
mp 4989 1382 5159
intro 5160
gen 5161
mp 4842 4988 5162
intro 5163
dne 5164
intro 5165
mp 4737 1382 1382
intro 5167
intro 5168
mp 4739 1382 5169
intro 5170
dne 5171
mp 4737 5166 5172
intro 5173
mp 4542 1382 1382
intro 5175
intro 5176
mp 4739 1382 5177
intro 5178
dne 5179
mp 4542 5174 5180
intro 5181
mp 4740 5182 1382
mp 37 1382 5183
intro 5184
gen 5185
mp 4742 4832 5186
intro 5187
dne 5188
intro 5189
intro 5190
gen 5191
gen 5192
intro 5193
gen 5194
mp 4693 4731 5195
gen 5196
gen 5197
mp 1094 4687 5198
intro 5199
imp 4742 89
= 112 193
imp 4775 5202
imp 4777 1507
imp 5204 89
imp 5203 5205
imp 5206 89
imp 5207 89
imp 4769 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
* 563 17
s 5214
= 7 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 5
= 112 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 89
all 5229
= 364 318
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 307 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
all 5240
spec 335 5 1382
spec 5241 1 5242
spec 333 112 5243
= 127 193
imp 4882 5245
imp 4884 1567
imp 5247 89
imp 5246 5248
imp 5249 89
imp 5250 89
imp 4876 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
spec 5254 1 1382
= 127 724
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 722 5262
imp 5263 89
= 512 318
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 307 5269
imp 5270 89
= 512 751
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 749 5276
imp 5277 89
imp 1485 5278
= 512 765
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 764 5284
imp 5285 89
imp 1487 5286
imp 5287 89
imp 5279 5288
imp 5289 89
imp 5271 5290
imp 2006 5291
all 5292
all 5293
= 169 2011
imp 5295 89
all 5296
imp 5297 89
+ 2016 17
= 127 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 89
imp 5294 5307
imp 5308 89
imp 5309 89
imp 5264 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
spec 4767 17 1382
s 2695
= 216 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 0
= 112 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
* 743 127
s 5331
= 742 5332
imp 5333 89
all 5334
imp 5335 89
* 1 5332
+ 5337 6
= 364 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5336 5343
imp 5344 89
imp 1004 5345
= 7 5332
imp 5347 89
all 5348
imp 5349 89
+ 5337 5
= 364 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 1006 5358
imp 5359 89
imp 5346 5360
imp 5361 89
imp 868 5362
imp 999 5363
all 5364
all 5365
imp 5366 5229
imp 5367 89
imp 5368 89
imp 5330 5369
imp 5370 89
spec 5313 5 1382
mp 5330 1382 1382
= 665 2121
imp 5374 89
all 5375
imp 5376 89
= 7 384
imp 5378 89
all 5379
imp 5380 89
* 1 384
+ 5382 5
= 512 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
* 283 844
+ 5391 1
= 5392 1402
imp 5393 89
all 5394
imp 5395 89
* 954 364
s 5397
= 742 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 6
= 512 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5396 5411
imp 5396 89
= 7 5398
imp 5414 89
all 5415
imp 5416 89
+ 5403 5
= 512 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5413 5425
imp 5426 89
imp 5412 5427
imp 5428 89
imp 5390 5429
imp 5377 5430
* 743 512
s 5432
= 742 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 6
= 519 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
imp 1545 5446
= 7 5433
imp 5448 89
all 5449
imp 5450 89
+ 5438 5
= 519 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
imp 1547 5459
imp 5460 89
imp 5447 5461
imp 5462 89
imp 528 5463
imp 2209 5464
all 5465
spec 5466 5 1382
spec 5431 1 5467
+ 519 1
= 5469 1095
imp 5470 89
all 5471
imp 5472 89
+ 690 1
= 5474 5
imp 5475 89
all 5476
imp 5477 89
imp 5478 3065
imp 3687 5479
= 562 17
imp 5481 89
all 5482
imp 5483 89
imp 108 1973
imp 5484 5485
all 5486
spec 125 6 1382
spec 5487 512 5488
spec 5480 912 5489
mp 999 5490 1382
spec 102 512 1382
mp 5473 5491 5492
mp 1099 5468 5493
mp 868 5494 1382
intro 5495
intro 5496
gen 5497
gen 5498
mp 5366 1382 5499
mp 5228 5500 1382
intro 5501
mp 5368 5373 5502
intro 5503
mp 5371 5372 5504
intro 5505
mp 5315 5316 5506
intro 5507
mp 4769 1382 5508
* 1103 17
s 5510
= 742 5511
imp 5512 89
all 5513
imp 5514 89
* 1 5511
+ 5516 6
= 112 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 5515 5522
imp 5523 89
= 562 5511
imp 5525 89
all 5526
imp 5527 89
+ 5516 127
= 112 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
* 2129 112
s 5537
= 1976 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 364
= 127 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
= 7 5538
imp 5552 89
all 5553
imp 5554 89
+ 5543 5
= 127 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
imp 5563 1567
imp 5551 5564
* 2213 127
s 5566
= 169 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 17
= 364 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
= 7 5567
imp 5581 89
all 5582
imp 5583 89
+ 5572 5
= 364 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 104
imp 5580 5593
all 5594
= 169 384
imp 5596 89
all 5597
imp 5598 89
+ 5382 17
= 512 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5390 104
imp 5607 5608
all 5609
all 5610
= 519 462
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 460 5616
imp 5617 89
= 519 617
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 616 5623
imp 5624 89
imp 5625 104
imp 5618 5626
all 5627
all 5628
all 5629
spec 630 17 1382
spec 5630 5 5631
spec 5611 561 5632
spec 5595 112 5633
spec 5565 193 5634
mp 5536 5635 1382
imp 4775 5524
= 7 5511
imp 5638 89
all 5639
imp 5640 89
+ 5516 5
= 112 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 4777 5649
imp 5650 89
imp 5637 5651
= 1976 563
imp 5653 89
all 5654
imp 5655 89
= 3003 912
imp 5657 89
all 5658
imp 5659 89
* 912 112
s 5661
= 7 5662
imp 5663 89
all 5664
imp 5665 89
* 1 5662
+ 5667 5
= 127 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5666 5673
imp 5674 89
= 742 5538
imp 5676 89
all 5677
imp 5678 89
+ 5543 6
= 127 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 4882 5687
imp 4884 5563
imp 5689 89
imp 5688 5690
imp 5691 89
imp 5675 5692
imp 5660 5693
imp 1099 5363
all 5695
spec 5696 127 1382
spec 5694 1 5697
spec 92 561 1382
mp 5656 5698 5699
mp 5228 5700 1382
mp 5637 1382 1382
intro 5702
intro 5703
mp 5652 5701 5704
intro 5705
dne 5706
mp 4775 5707 1382
mp 5524 5636 5708
intro 5709
mp 5203 1382 5710
spec 5565 1 5634
mp 5536 5712 1382
mp 5650 1382 1382
intro 5714
intro 5715
mp 5652 5701 5716
intro 5717
dne 5718
mp 4777 5719 1382
mp 5649 5713 5720
intro 5721
mp 5204 5711 5722
intro 5723
mp 5207 5509 5724
intro 5725
mp 5210 5257 5726
intro 5727
mp 5256 1382 5728
intro 5729
gen 5730
mp 5230 5244 5731
intro 5732
dne 5733
intro 5734
mp 935 1382 1382
intro 5736
intro 5737
mp 937 1382 5738
intro 5739
dne 5740
mp 935 5735 5741
intro 5742
mp 919 1382 1382
intro 5744
intro 5745
mp 937 1382 5746
intro 5747
dne 5748
mp 919 5743 5749
intro 5750
mp 938 1382 1382
intro 5752
intro 5753
mp 940 1382 5754
intro 5755
dne 5756
mp 938 5751 5757
intro 5758
mp 731 1382 1382
intro 5760
intro 5761
mp 940 1382 5762
intro 5763
dne 5764
mp 731 5759 5765
intro 5766
mp 941 5767 1382
mp 5213 1382 5768
intro 5769
gen 5770
mp 943 1382 5771
intro 5772
dne 5773
mp 5201 1382 5774
intro 5775
gen 5776
mp 946 1382 5777
intro 5778
dne 5779
intro 5780
gen 5781
gen 5782
gen 5783
gen 5784
mp 1063 5200 5785
intro 5786
mp 186 1382 3078
intro 5788
dne 5789
intro 5790
gen 5791
gen 5792
mp 995 5787 5793
intro 5794
imp 947 89
all 5796
imp 5797 89
imp 988 5798
all 5799
imp 804 89
all 5801
imp 5802 89
ind 988
spec 5801 0 1382
= 809 519
imp 5806 89
all 5807
imp 5808 89
imp 5809 758
imp 5809 89
imp 5811 772
imp 5812 89
imp 5810 5813
imp 5814 89
imp 325 5815
imp 735 5816
all 5817
all 5818
imp 5819 824
imp 5820 89
imp 5821 89
imp 731 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
spec 836 5 1382
spec 5830 1 5831
mp 835 5805 5832
intro 5833
mp 5803 5804 5834
imp 1130 89
all 5836
imp 5837 89
spec 5836 1 1382
imp 1048 1130
imp 1041 5840
imp 683 1492
all 5842
all 5843
imp 5844 894
imp 5845 89
imp 5846 89
imp 731 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 916 1492
all 5856
all 5857
imp 5858 936
imp 5859 89
imp 5860 89
imp 731 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 815 5869
imp 5855 5870
all 5871
= 879 1426
imp 5873 89
all 5874
imp 5875 89
imp 5876 758
imp 5876 89
imp 5878 772
imp 5879 89
imp 5877 5880
imp 5881 89
imp 325 5882
imp 683 5883
all 5884
all 5885
imp 5886 894
imp 5887 89
imp 5888 89
imp 731 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
= 906 519
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 916 5883
all 5903
all 5904
imp 5905 936
imp 5906 89
imp 5907 89
imp 731 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5902 5916
imp 5897 5917
all 5918
all 5919
spec 952 112 1382
spec 5920 17 5921
spec 5872 5 5922
spec 5841 1 5923
mp 905 5924 1382
mp 911 5925 1382
mp 947 5839 5926
intro 5927
mp 5838 1382 5928
intro 5929
spec 5836 193 1382
= 955 1105
imp 5932 89
all 5933
imp 5934 89
+ 1110 283
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5935 5941
imp 5942 89
imp 5943 89
imp 1102 5944
imp 5945 89
imp 5946 89
imp 731 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 1046 5955
imp 1041 5956
imp 5858 968
imp 5958 89
imp 5959 89
imp 731 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 813 5968
imp 5855 5969
all 5970
imp 5905 968
imp 5972 89
imp 5973 89
imp 731 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5901 5982
imp 5897 5983
all 5984
all 5985
spec 984 112 1382
spec 5986 17 5987
spec 5971 5 5988
spec 5957 1 5989
mp 905 5990 1382
mp 910 5991 1382
mp 979 5931 5992
intro 5993
mp 5838 1382 5994
intro 5995
mp 911 5930 5996
intro 5997
dne 5998
mp 5838 1382 5999
intro 6000
gen 6001
mp 987 1382 6002
intro 6003
dne 6004
intro 6005
gen 6006
mp 5800 5835 6007
gen 6008
gen 6009
mp 991 5795 6010
intro 6011
+ 1103 1
= 6013 2131
imp 6014 89
all 6015
imp 6016 89
+ 2136 563
= 17 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
imp 6025 89
imp 4385 6026
imp 6027 89
imp 6028 89
imp 731 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
= 7 381
imp 6038 89
all 6039
imp 6040 89
* 1 381
+ 6042 5
= 512 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
imp 6050 325
imp 2125 6051
all 6052
all 6053
imp 6054 89
imp 6025 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 528 325
imp 2209 6063
all 6064
all 6065
imp 6066 89
imp 2228 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
= 844 692
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 689 6080
imp 6081 89
imp 6082 325
imp 683 6083
all 6084
all 6085
imp 6086 89
imp 679 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
all 6095
all 6096
spec 715 5 1382
spec 6097 1 6098
spec 713 283 6099
spec 6075 168 6100
+ 2129 1
= 6102 2215
imp 6103 89
all 6104
imp 6105 89
+ 2220 912
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
imp 6114 89
imp 4425 6115
imp 6116 89
imp 6117 89
imp 731 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
s 1402
= 169 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 1609
all 6132
all 6133
+ 2213 1
s 2121
* 6136 5
s 6137
= 6135 6138
imp 6139 89
all 6140
imp 6141 89
* 1 6138
+ 6143 1095
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6142 6149
imp 6150 89
imp 6151 89
imp 6134 6152
imp 6153 89
imp 6154 89
imp 731 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 4882 6025
= 1976 2131
imp 6165 89
all 6166
imp 6167 89
+ 2136 364
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 4884 6176
imp 6177 89
imp 6164 6178
imp 6179 89
= 112 724
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 722 6185
imp 6186 89
= 364 751
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 749 6192
imp 6193 89
imp 1545 6194
= 364 765
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 764 6200
imp 6201 89
imp 1547 6202
imp 6203 89
imp 6195 6204
imp 6205 89
imp 5237 6206
imp 2209 6207
all 6208
all 6209
= 112 6107
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6106 6215
imp 6216 89
imp 6217 89
imp 6210 6218
imp 6219 89
imp 6220 89
imp 6187 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
spec 6161 5 1382
spec 6224 1 1382
s 2697
= 216 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 0
= 127 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
= 216 912
imp 6243 89
all 6244
imp 6245 89
= 216 1095
imp 6247 89
all 6248
imp 6249 89
* 51 127
s 6251
= 7 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 5
= 364 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
= 7 5317
imp 6266 89
all 6267
imp 6268 89
+ 5322 5
= 112 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6265 6277
imp 6250 6278
spec 6053 0 1382
spec 6279 0 6280
spec 220 364 1382
mp 6246 6281 6282
mp 6242 6283 1382
mp 731 1382 6284
= 5 519
imp 6286 89
* 743 364
s 6288
= 742 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 6
= 512 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
+ 743 1
= 6303 2121
imp 6304 89
all 6305
imp 6306 89
= 955 2205
imp 6308 89
all 6309
imp 6310 89
* 954 512
s 6312
= 7 6313
imp 6314 89
all 6315
imp 6316 89
* 1 6313
+ 6318 5
= 519 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6317 6324
imp 6325 89
* 954 127
s 6327
= 7 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 5
= 364 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
imp 6326 6341
imp 6311 6342
imp 699 6050
imp 6131 6344
all 6345
spec 6346 6 1382
spec 6343 193 6347
= 955 6
imp 6349 89
all 6350
imp 6351 89
imp 3065 6352
spec 175 6 1382
spec 6353 519 6354
mp 2006 6355 1382
mp 6307 6348 6356
imp 1485 6302
= 7 6289
imp 6359 89
all 6360
imp 6361 89
+ 6294 5
= 512 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6362 6368
imp 6369 89
imp 1487 6370
imp 6371 89
imp 6358 6372
* 283 512
s 6374
= 7 6375
imp 6376 89
all 6377
imp 6378 89
* 1 6375
+ 6380 5
= 519 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6379 6386
imp 6387 89
* 283 1402
+ 6389 1
= 6390 1426
imp 6391 89
all 6392
imp 6393 89
= 742 6313
imp 6395 89
all 6396
imp 6397 89
+ 6318 6
= 519 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6394 6406
imp 6394 89
imp 6408 6326
imp 6409 89
imp 6407 6410
imp 6411 89
imp 6388 6412
imp 3710 6413
* 743 519
s 6415
= 742 6416
imp 6417 89
all 6418
imp 6419 89
* 1 6416
+ 6421 6
= 690 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6420 6427
imp 6428 89
imp 1602 6429
= 7 6416
imp 6431 89
all 6432
imp 6433 89
+ 6421 5
= 690 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6434 6440
imp 6441 89
imp 1604 6442
imp 6443 89
imp 6430 6444
imp 6445 89
imp 699 6446
imp 4846 6447
all 6448
spec 6449 5 1382
spec 6414 1 6450
mp 2006 6451 1382
all 6346
s 1426
= 169 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 854
all 6459
all 6460
= 665 2205
imp 6462 89
all 6463
imp 6464 89
imp 624 6388
imp 6465 6466
imp 6461 6467
s 1598
= 169 6469
imp 6470 89
all 6471
imp 6472 89
imp 1411 699
imp 6473 6474
all 6475
all 6476
imp 6050 699
imp 6131 6478
imp 6477 6479
all 6480
s 1540
= 7 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 5
= 1426 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
imp 6495 853
imp 511 6496
all 6497
all 6498
imp 528 853
imp 861 6500
imp 6499 6501
all 6502
all 6503
s 1596
= 7 6505
imp 6506 89
all 6507
imp 6508 89
* 1 6505
+ 6510 5
= 1598 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6509 6516
imp 6517 89
= 1402 521
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 518 6523
imp 6524 89
imp 6518 6525
imp 511 6526
all 6527
all 6528
= 690 643
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 641 6534
imp 6535 89
imp 6536 1411
imp 861 6537
imp 6529 6538
all 6539
all 6540
all 6541
s 2256
= 7 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 5
= 1641 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
imp 6556 528
imp 511 6557
all 6558
all 6559
imp 868 6495
imp 861 6561
imp 6560 6562
all 6563
all 6564
all 6565
all 6566
= 2313 846
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 843 6572
imp 6573 89
imp 6574 528
imp 511 6575
all 6576
all 6577
= 1598 521
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 518 6583
imp 6584 89
imp 868 6585
imp 861 6586
imp 6578 6587
all 6588
all 6589
all 6590
all 6591
all 6592
spec 877 364 1382
spec 6593 127 6594
spec 6567 112 6595
spec 6542 17 6596
spec 6504 1095 6597
spec 6481 5 6598
spec 6468 1 6599
mp 6453 6600 1382
mp 2125 6601 1382
mp 325 6602 1382
mp 6050 6452 6603
mp 6358 1382 1382
intro 6605
intro 6606
mp 6373 6604 6607
intro 6608
dne 6609
mp 1485 6610 1382
mp 6302 6357 6611
intro 6612
mp 1486 1382 6613
spec 6343 1 6347
mp 6307 6615 6356
mp 6371 1382 1382
intro 6617
intro 6618
mp 6373 6604 6619
intro 6620
dne 6621
mp 1487 6622 1382
mp 6370 6616 6623
intro 6624
mp 1488 6614 6625
intro 6626
intro 6627
= 25 690
imp 6629 89
all 6630
imp 6631 89
imp 1221 3065
imp 121 6633
spec 210 5 1382
spec 6634 519 6635
= 665 6
imp 6637 89
all 6638
imp 6639 89
imp 6640 121
spec 252 5 1382
spec 6641 519 6642
mp 2125 6643 1382
mp 6632 6636 6644
mp 6287 6645 1382
mp 2006 6628 6646
mp 1491 1382 6647
intro 6648
* 6 1402
+ 6650 1
= 6651 1426
imp 6652 89
all 6653
imp 6654 89
* 741 127
s 6656
= 6303 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 168
= 364 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
imp 6655 6670
imp 6655 89
= 169 6657
imp 6673 89
all 6674
imp 6675 89
+ 6662 17
= 364 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
imp 6672 6684
imp 6685 89
imp 6671 6686
imp 6687 89
subst 1180 5 519 1382 1895
* 2205 1402
+ 6690 1
= 6691 1426
imp 6692 89
all 6693
imp 6694 89
s 2205
* 6696 127
s 6697
= 742 6698
imp 6699 89
all 6700
imp 6701 89
* 1 6698
+ 6703 6
= 364 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
imp 6695 6711
imp 6695 89
= 7 6698
imp 6714 89
all 6715
imp 6716 89
+ 6703 5
= 364 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6713 6725
imp 6726 89
imp 6712 6727
imp 6728 89
* 2121 112
s 6730
= 7 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 5
= 127 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
= 3422 6731
imp 6745 89
all 6746
imp 6747 89
+ 6736 519
= 127 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
+ 2121 1
* 2205 127
s 6758
= 6757 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 690
= 364 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
= 7 6759
imp 6773 89
all 6774
imp 6775 89
+ 6764 5
= 364 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6776 6782
imp 6783 89
imp 6784 4028
imp 6772 6785
* 6127 364
s 6787
= 169 6788
imp 6789 89
all 6790
imp 6791 89
* 1 6788
+ 6793 17
= 512 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6792 6799
imp 6800 89
= 7 6788
imp 6802 89
all 6803
imp 6804 89
+ 6793 5
= 512 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 104
imp 6801 6814
all 6815
= 169 6375
imp 6817 89
all 6818
imp 6819 89
+ 6380 17
= 519 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
imp 6388 104
imp 6828 6829
all 6830
all 6831
= 690 462
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 460 6837
imp 6838 89
= 690 617
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 616 6844
imp 6845 89
imp 6846 104
imp 6839 6847
all 6848
all 6849
all 6850
spec 630 112 1382
spec 6851 17 6852
spec 6832 519 6853
spec 6816 512 6854
spec 6786 1 6855
* 2121 364
s 6857
= 3422 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 519
= 512 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
= 6757 2121
imp 6872 89
all 6873
imp 6874 89
+ 2205 1
= 6876 2205
imp 6877 89
all 6878
imp 6879 89
* 2205 512
s 6881
= 7 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 5
= 519 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 6784
imp 6880 6896
spec 6346 519 1382
spec 6897 512 6898
spec 92 1095 1382
mp 6875 6899 6900
mp 6871 6901 1382
mp 6756 6856 6902
= 169 425
imp 6904 89
all 6905
imp 6906 89
* 1 425
+ 6908 17
= 364 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6907 6914
imp 6915 89
subst 6916 5 519 1382 1382
mp 6744 6903 6917
subst 6729 512 1 6918 1382
subst 6688 519 5 6689 6919
mp 1491 1382 6920
intro 6921
mp 6287 6649 6922
intro 6923
dne 6924
intro 6925
intro 6926
gen 6927
gen 6928
mp 4385 1382 6929
mp 6025 6930 1382
intro 6931
mp 6028 6285 6932
intro 6933
mp 6031 6228 6934
intro 6935
mp 6226 6227 6936
intro 6937
intro 6938
intro 1382
mp 6164 1382 6940
mp 4882 1382 1382
intro 6942
dne 6943
intro 6944
mp 6177 6941 6945
intro 6946
mp 6180 6939 6947
intro 6948
mp 6054 1382 1382
intro 6950
intro 6951
mp 6056 1382 6952
intro 6953
dne 6954
mp 6054 6949 6955
intro 6956
mp 6025 1382 1382
intro 6958
intro 6959
mp 6056 1382 6960
intro 6961
dne 6962
mp 6025 6957 6963
intro 6964
mp 6057 6965 1382
mp 6163 1382 6966
intro 6967
gen 6968
mp 6059 1382 6969
intro 6970
dne 6971
mp 6126 1382 6972
intro 6973
gen 6974
mp 6062 6101 6975
intro 6976
dne 6977
intro 6978
mp 679 1382 1382
intro 6980
intro 6981
mp 895 1382 6982
intro 6983
dne 6984
mp 679 6979 6985
intro 6986
mp 893 1382 1382
intro 6988
intro 6989
mp 895 1382 6990
intro 6991
dne 6992
mp 893 6987 6993
intro 6994
mp 896 1382 1382
intro 6996
intro 6997
mp 898 1382 6998
intro 6999
dne 7000
mp 896 6995 7001
intro 7002
mp 898 1382 5762
intro 7004
dne 7005
mp 731 7003 7006
intro 7007
mp 899 7008 1382
mp 6037 1382 7009
intro 7010
gen 7011
mp 901 1382 7012
intro 7013
dne 7014
mp 4382 1382 7015
intro 7016
gen 7017
mp 904 1382 7018
intro 7019
dne 7020
intro 7021
intro 7022
gen 7023
gen 7024
gen 7025
gen 7026
mp 985 6012 7027
intro 7028
imp 6176 89
imp 4385 7030
imp 7031 89
imp 7032 89
imp 731 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 6176 6055
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
spec 6075 17 6100
= 3003 2215
imp 7050 89
all 7051
imp 7052 89
+ 2220 512
= 17 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7053 7059
imp 7060 89
imp 7061 89
imp 4425 7062
imp 7063 89
imp 7064 89
imp 731 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 3422 6138
imp 7074 89
all 7075
imp 7076 89
+ 6143 519
= 17 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
imp 7085 89
imp 6134 7086
imp 7087 89
imp 7088 89
imp 731 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
= 112 7054
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7053 7102
imp 7103 89
imp 7104 89
imp 6210 7105
imp 7106 89
imp 7107 89
imp 6187 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
spec 7095 5 1382
spec 7111 1 1382
mp 6176 6930 1382
intro 7116
mp 7032 6285 7117
intro 7118
mp 7035 7115 7119
intro 7120
mp 7113 7114 7121
intro 7122
intro 7123
mp 6164 1382 6945
mp 6177 7125 6940
intro 7126
mp 6180 7124 7127
intro 7128
mp 7042 1382 6952
intro 7130
dne 7131
mp 6054 7129 7132
intro 7133
mp 6176 1382 1382
intro 7135
intro 7136
mp 7042 1382 7137
intro 7138
dne 7139
mp 6176 7134 7140
intro 7141
mp 7043 7142 1382
mp 7097 1382 7143
intro 7144
gen 7145
mp 7045 1382 7146
intro 7147
dne 7148
mp 7073 1382 7149
intro 7150
gen 7151
mp 7048 7049 7152
intro 7153
dne 7154
intro 7155
mp 679 7156 6985
intro 7157
mp 893 7158 6993
intro 7159
mp 896 7160 7001
intro 7161
mp 731 7162 7006
intro 7163
mp 899 7164 1382
mp 7041 1382 7165
intro 7166
gen 7167
mp 901 1382 7168
intro 7169
dne 7170
mp 4633 1382 7171
intro 7172
gen 7173
mp 904 1382 7174
intro 7175
dne 7176
intro 7177
intro 7178
gen 7179
gen 7180
gen 7181
gen 7182
mp 953 7029 7183
intro 7184
s 4789
= 7 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 5
= 690 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 7199 89
all 7200
imp 853 89
all 7202
imp 7203 89
= 1402 318
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 307 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
all 7214
spec 335 512 1382
spec 7215 364 7216
spec 7204 5 7217
= 169 7186
imp 7219 89
all 7220
imp 7221 89
+ 7191 17
= 690 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7222 7228
imp 7229 89
* 561 690
s 7231
= 7 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 5
= 844 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
s 2157
= 169 7246
imp 7247 89
all 7248
imp 7249 89
* 1 7246
+ 7251 17
= 519 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7250 7257
imp 7258 89
= 7 7246
imp 7260 89
all 7261
imp 7262 89
+ 7251 5
= 519 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
imp 7271 104
imp 7259 7272
s 2241
= 169 7274
imp 7275 89
all 7276
imp 7277 89
* 1 7274
+ 7279 17
= 690 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7278 7285
imp 7286 89
= 7 7274
imp 7288 89
all 7289
imp 7290 89
+ 7279 5
= 690 7292
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 7291 7297
imp 7298 89
imp 7299 104
imp 7287 7300
all 7301
s 2297
= 169 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 17
= 844 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
= 7 7303
imp 7317 89
all 7318
imp 7319 89
+ 7308 5
= 844 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 7328 104
imp 7316 7329
all 7330
all 7331
= 1402 462
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 460 7337
imp 7338 89
= 1402 617
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 616 7344
imp 7345 89
imp 7346 104
imp 7339 7347
all 7348
all 7349
all 7350
spec 630 364 1382
spec 7351 127 7352
spec 7332 17 7353
spec 7302 1 7354
spec 7273 5 7355
imp 7245 7271
imp 1965 7357
imp 683 6474
all 7359
spec 7360 17 1382
spec 7358 1 7361
mp 1944 7362 1382
mp 7199 7363 1382
mp 5390 7356 7364
mp 5607 7365 1382
subst 7245 1 5 7366 1382
mp 7230 1382 7367
intro 7368
gen 7369
mp 7201 7218 7370
intro 7371
dne 7372
intro 7373
intro 7374
intro 7375
gen 7376
gen 7377
gen 7378
gen 7379
gen 7380
gen 7381
gen 7382
mp 878 7185 7383
intro 7384
= 0 724
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 722 7390
imp 7391 89
= 0 318
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 307 7397
imp 7398 89
= 0 751
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 749 7404
imp 7405 89
imp 2797 7406
imp 2797 89
= 0 765
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 764 7413
imp 7414 89
imp 7408 7415
imp 7416 89
imp 7407 7417
imp 7418 89
imp 7399 7419
imp 735 7420
all 7421
all 7422
imp 7392 89
imp 7423 7424
imp 7425 89
imp 7426 89
imp 7392 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
spec 833 0 1382
* 51 0
s 7434
= 216 7435
imp 7436 89
all 7437
imp 7438 89
* 1 7435
+ 7440 0
= 0 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7439 7446
imp 7447 89
* 168 0
s 7449
= 7 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 5
= 0 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
* 743 0
s 7464
= 742 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 6
= 0 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 910 7478
= 7 7465
imp 7480 89
all 7481
imp 7482 89
+ 7470 5
= 0 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7483 7489
imp 7490 89
imp 911 7491
imp 7492 89
imp 7479 7493
imp 7494 89
imp 7463 7495
imp 735 7496
all 7497
all 7498
imp 7448 89
imp 7499 7500
imp 7501 89
imp 7502 89
imp 7448 7503
imp 7504 89
spec 7430 0 1382
+ 51 0
= 7507 7435
spec 7437 0 1382
= 7507 1
= 1 7435
= 7435 193
mul0 51
law 7513
refl 7435
law 7515
subst 7512 7434 0 7514 7516
subst 7511 7435 51 7517 7516
add0 51
law 7519
subst 7510 51 7435 7518 7520
mp 7508 7509 7521
intro 7522
mp 7439 1382 7523
* 0 7435
+ 7525 0
= 0 7526
spec 7443 0 1382
= 1 7526
= 7526 1
+ 0 0
add0 0
law 7532
= 7526 2723
= 7525 1
* 0 51
spec 49 51 1382
= 7525 48
refl 7525
law 7539
subst 7538 7435 51 7517 7540
subst 7535 7536 0 7537 7541
refl 7526
law 7543
subst 7534 7525 0 7542 7544
subst 7530 7531 0 7533 7545
subst 7529 7526 0 7546 7544
mp 7527 7528 7547
intro 7548
mp 7445 7524 7549
intro 7550
mp 7448 1382 7551
= 169 17
imp 7553 89
all 7554
imp 7555 89
spec 181 5 1382
= 665 0
imp 7558 89
all 7559
imp 7560 89
imp 97 3065
imp 7561 7562
spec 5487 0 5488
spec 7563 5 7564
mp 735 7565 1382
mp 1826 7566 1892
mp 7556 7557 7567
intro 7568
dne 7569
intro 7570
intro 7571
gen 7572
gen 7573
mp 7499 1382 7574
mp 7448 7575 7551
intro 7576
mp 7502 7552 7577
intro 7578
mp 7505 7506 7579
intro 7580
mp 7432 7433 7581
intro 7582
gen 7583
gen 7584
mp 837 7385 7585
intro 7586
= 562 5317
imp 7588 89
all 7589
imp 7590 89
+ 5322 127
= 112 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 6277 1507
imp 7599 7600
= 169 6229
imp 7602 89
all 7603
imp 7604 89
+ 6234 17
= 127 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
= 7 6229
imp 7614 89
all 7615
imp 7616 89
+ 6234 5
= 127 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7617 7623
imp 7624 89
imp 7625 104
imp 7613 7626
all 7627
= 512 462
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 460 7633
imp 7634 89
= 512 617
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
imp 616 7640
imp 7641 89
imp 7642 104
imp 7635 7643
all 7644
all 7645
all 7646
spec 630 5 1382
spec 7647 1 7648
spec 628 0 7649
spec 7628 17 7650
spec 7601 0 7651
mp 792 7652 1382
mp 731 7653 1382
intro 7654
mp 792 1382 1382
intro 7656
intro 7657
mp 794 1382 7658
intro 7659
dne 7660
mp 792 7655 7661
intro 7662
mp 780 1382 1382
intro 7664
intro 7665
mp 794 1382 7666
intro 7667
dne 7668
mp 780 7663 7669
intro 7670
mp 795 1382 1382
intro 7672
intro 7673
mp 797 1382 7674
intro 7675
dne 7676
mp 795 7671 7677
intro 7678
mp 797 1382 5762
intro 7680
dne 7681
mp 731 7679 7682
intro 7683
mp 798 7684 1382
mp 1159 1382 7685
intro 7686
gen 7687
mp 800 1382 7688
intro 7689
dne 7690
mp 1179 1382 7691
intro 7692
gen 7693
mp 803 1382 7694
intro 7695
dne 7696
intro 7697
gen 7698
gen 7699
gen 7700
mp 808 7587 7701
intro 7702
imp 363 268
imp 229 7704
all 7705
+ 364 17
+ 7707 1
= 7708 5
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7706 7713
imp 7714 89
imp 7715 89
imp 229 7716
imp 7717 89
imp 7718 89
all 7719
+ 512 112
+ 7721 1
= 7722 5
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 271 7727
imp 7728 89
imp 7729 89
imp 229 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
spec 281 113 1382
spec 7735 5 7736
imp 1075 1387
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 699 650
imp 683 7746
all 7747
all 7748
imp 7749 89
all 7750
= 8 364
imp 7752 89
all 7753
imp 7754 89
imp 7755 268
imp 229 7756
all 7757
imp 853 650
imp 999 7759
all 7760
all 7761
imp 7762 89
all 7763
imp 7764 89
imp 3897 7765
imp 7758 7766
imp 229 7767
= 5469 5
imp 7769 89
all 7770
imp 7771 89
imp 1411 650
imp 511 7773
all 7774
all 7775
imp 7776 89
all 7777
imp 7778 89
imp 7772 7779
imp 271 7780
imp 229 7781
all 7782
= 1426 521
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 518 7788
imp 7789 89
imp 7790 650
imp 511 7791
all 7792
all 7793
imp 7794 89
all 7795
imp 7796 89
imp 5478 7797
imp 271 7798
imp 229 7799
all 7800
all 7801
spec 663 127 1382
spec 7802 112 7803
spec 7783 17 7804
spec 7768 1 7805
mp 229 7806 1382
mp 7706 7807 1382
= 1535 7707
imp 7809 89
all 7810
imp 7811 89
= 2934 7721
imp 7813 89
all 7814
imp 7815 89
imp 7726 3897
imp 7816 7817
= 5469 17
imp 7819 89
all 7820
imp 7821 89
imp 108 7772
imp 7822 7823
all 7824
spec 125 127 1382
spec 7825 3217 7826
spec 7818 1 7827
= 3217 3217
spec 7810 5 1382
refl 3217
law 7831
mp 7829 7830 7832
intro 7833
mp 7812 7828 7834
mp 7712 7835 1382
mp 1969 7808 7836
= 1976 2011
imp 7838 89
all 7839
imp 7840 89
+ 2016 364
= 17 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7841 7847
imp 7848 89
imp 2006 1412
all 7850
all 7851
imp 7852 89
imp 7849 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
* 563 112
s 7862
= 562 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 127
= 5 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
= 127 6043
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 6041 7881
imp 7882 89
= 112 6043
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 6041 7888
imp 7889 89
imp 7883 7890
imp 999 7891
all 7892
all 7893
imp 7894 89
imp 7876 7895
imp 7896 89
imp 7897 89
all 7898
imp 7755 416
imp 229 7900
all 7901
imp 3901 497
imp 229 7903
all 7904
* 912 127
s 7906
= 169 7907
imp 7908 89
all 7909
imp 7910 89
* 1 7907
+ 7912 17
= 5 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7911 7918
imp 7919 89
= 364 521
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 518 7925
imp 7926 89
imp 7927 535
imp 2006 7928
all 7929
all 7930
imp 7931 89
imp 7920 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 264 7937
imp 7905 7938
imp 493 7939
imp 264 368
imp 229 7941
all 7942
= 5 5600
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 5599 7948
imp 7949 89
= 512 692
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 689 7955
imp 7956 89
= 112 692
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 689 7962
imp 7963 89
imp 7957 7964
imp 511 7965
all 7966
all 7967
imp 7968 89
imp 7950 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 363 7974
imp 7943 7975
imp 359 7976
all 7977
spec 551 1 1382
spec 550 5 7979
spec 7978 112 7980
spec 7940 17 7981
mp 225 7982 1382
mp 7902 7983 1382
= 7722 17
imp 7985 89
all 7986
imp 7987 89
= 113 7721
imp 7989 89
all 7990
imp 7991 89
+ 519 127
= 128 7993
imp 7994 89
all 7995
imp 7996 89
+ 7993 1
= 7998 5
imp 7999 89
all 8000
imp 8001 89
imp 8002 635
imp 7997 8003
spec 2491 7707 2492
spec 8004 5 8005
+ 17 364
= 8007 7707
spec 7990 364 1382
spec 2692 364 2693
mp 8008 8009 8010
intro 8011
mp 7992 8006 8012
mp 7988 8013 1382
mp 117 7984 8014
= 3003 2179
imp 8016 89
all 8017
imp 8018 89
+ 2184 512
= 17 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8019 8025
imp 8026 89
imp 6495 325
imp 2174 8028
all 8029
all 8030
imp 8031 89
imp 8027 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
spec 8038 1 1382
imp 853 7890
imp 999 8042
all 8043
all 8044
imp 8045 89
imp 7876 8046
imp 8047 89
spec 7856 17 1382
mp 7876 1382 1382
= 364 6381
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 6379 8055
imp 8056 89
= 127 6381
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 6379 8062
imp 8063 89
imp 8057 8064
imp 3687 8065
= 364 692
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 689 8071
imp 8072 89
imp 7957 8073
imp 2174 8074
all 8075
spec 8076 5 1382
spec 8066 1 8077
mp 999 8078 1382
s 5391
= 7 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 5
= 1402 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
imp 8093 8057
imp 3687 8094
imp 6495 7957
imp 2174 8096
all 8097
spec 8098 5 1382
spec 8095 1 8099
mp 999 8100 1382
mp 853 8101 1382
mp 7883 8079 8102
intro 8103
intro 8104
gen 8105
gen 8106
mp 8045 8050 8107
intro 8108
mp 8048 8049 8109
intro 8110
mp 7858 8041 8111
intro 8112
intro 8113
mp 7894 1382 1382
intro 8115
intro 8116
mp 7896 1382 8117
intro 8118
dne 8119
mp 7894 8114 8120
intro 8121
intro 8050
intro 8123
mp 7896 1382 8124
intro 8125
dne 8126
mp 7876 8122 8127
intro 8128
mp 7897 8129 1382
mp 8040 1382 8130
intro 8131
gen 8132
mp 7899 8015 8133
intro 8134
dne 8135
mp 7861 1382 8136
intro 8137
gen 8138
mp 7751 7837 8139
intro 8140
dne 8141
intro 8142
mp 7712 1382 1382
intro 8144
intro 8145
mp 7714 1382 8146
intro 8147
dne 8148
mp 7712 8143 8149
intro 8150
mp 7706 1382 1382
intro 8152
intro 8153
mp 7714 1382 8154
intro 8155
dne 8156
mp 7706 8151 8157
intro 8158
mp 7715 1382 1382
intro 8160
intro 8161
mp 7717 1382 8162
intro 8163
dne 8164
mp 7715 8159 8165
intro 8166
mp 229 1382 1382
intro 8168
intro 8169
mp 7717 1382 8170
intro 8171
dne 8172
mp 229 8167 8173
intro 8174
mp 7718 8175 1382
mp 7745 1382 8176
intro 8177
gen 8178
mp 7720 7737 8179
intro 8180
dne 8181
gen 8182
gen 8183
gen 8184
gen 8185
mp 716 7703 8186
intro 8187
imp 699 7890
imp 3216 8189
all 8190
all 8191
imp 8192 89
all 8193
imp 8194 89
imp 264 8195
all 8196
= 25 17
imp 8198 89
all 8199
imp 8200 89
spec 8196 5 1382
spec 92 5 1382
mp 8201 8202 8203
intro 8204
= 169 561
imp 8206 89
all 8207
imp 8208 89
imp 8209 8189
all 8210
all 8211
imp 8212 89
all 8213
imp 8214 89
imp 423 8215
imp 8196 8216
all 8217
imp 735 651
all 8219
all 8220
imp 8221 89
all 8222
imp 8223 89
imp 1826 8224
ind 8196
imp 6050 7399
imp 735 8227
all 8228
all 8229
spec 8222 0 1382
mp 8230 8231 7574
intro 8232
intro 8233
mp 8225 8226 8234
mp 264 1382 1382
= 169 563
imp 8237 89
all 8238
imp 8239 89
imp 853 535
imp 8240 8241
all 8242
all 8243
imp 8244 89
all 8245
imp 8246 89
imp 6388 89
all 8248
imp 699 89
all 8250
imp 8251 89
= 844 318
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 307 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
all 8262
spec 335 364 1382
spec 8263 127 8264
spec 8252 5 8265
imp 1411 7964
imp 916 8267
all 8268
all 8269
imp 8270 89
all 8271
imp 8272 89
s 4543
= 169 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 17
= 5 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
imp 8073 7964
imp 683 8288
all 8289
all 8290
imp 8291 89
imp 8287 8292
imp 8293 89
imp 8294 89
all 8295
= 59 512
imp 8297 89
all 8298
imp 8299 89
imp 7755 8300
imp 229 8301
all 8302
s 4770
= 169 8304
imp 8305 89
all 8306
imp 8307 89
* 1 8304
+ 8309 17
= 5 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8308 8315
imp 8316 89
= 512 846
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 843 8322
imp 8323 89
= 112 846
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 843 8329
imp 8330 89
imp 8324 8331
imp 999 8332
all 8333
all 8334
imp 8335 89
imp 8317 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 7755 8341
imp 8303 8342
imp 1461 8343
= 59 519
imp 8345 89
all 8346
imp 8347 89
imp 264 8348
imp 229 8349
all 8350
= 5 7223
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 7222 8356
imp 8357 89
= 519 1404
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 1401 8363
imp 8364 89
= 112 1404
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 1401 8370
imp 8371 89
imp 8365 8372
imp 511 8373
all 8374
all 8375
imp 8376 89
imp 8358 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 3901 8382
imp 8351 8383
imp 1515 8384
all 8385
= 690 521
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 518 8391
imp 8392 89
imp 8393 535
imp 511 8394
all 8395
all 8396
imp 8397 89
imp 507 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 264 8403
imp 500 8404
imp 493 8405
all 8406
all 8407
spec 551 5 1382
spec 8408 112 8409
spec 8386 17 8410
spec 8344 1 8411
mp 359 8412 1382
= 8 519
imp 8414 89
all 8415
imp 8416 89
imp 8417 8300
imp 229 8418
spec 8419 1 1382
mp 229 8420 1382
= 128 512
imp 8422 89
all 8423
imp 8424 89
imp 1969 108
imp 1708 8426
spec 125 1 1382
spec 124 112 8428
spec 8427 364 8429
mp 363 8430 1382
mp 8425 8431 1382
mp 3901 8421 8432
intro 8433
intro 8434
gen 8435
mp 371 8413 8436
= 5469 127
imp 8438 89
all 8439
imp 8440 89
imp 5478 108
imp 6632 8442
spec 124 512 8428
spec 8443 112 8444
* 561 519
s 8446
= 7 8447
imp 8448 89
all 8449
imp 8450 89
* 1 8447
+ 8452 5
= 690 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8451 8458
imp 8459 89
= 8 690
imp 8461 89
all 8462
imp 8463 89
imp 8460 8464
= 8 844
imp 8466 89
all 8467
imp 8468 89
imp 853 8469
all 8470
= 8 1402
imp 8472 89
all 8473
imp 8474 89
imp 7211 8475
all 8476
all 8477
spec 556 512 1382
spec 8478 364 8479
spec 8471 17 8480
spec 8465 1 8481
mp 6388 8482 1382
mp 8417 8445 8483
mp 8441 8484 1382
mp 363 8437 8485
imp 6495 8331
imp 1099 8487
all 8488
all 8489
imp 8490 89
all 8491
imp 8492 89
spec 8491 1 1382
= 5 364
imp 8495 89
= 665 519
imp 8497 89
all 8498
imp 8499 89
= 512 7321
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 7320 8505
imp 8506 89
= 127 7321
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 7320 8512
imp 8513 89
imp 8507 8514
imp 8500 8515
= 364 1404
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 1401 8521
imp 8522 89
imp 8365 8523
imp 2006 8524
all 8525
spec 8526 5 1382
spec 8516 1 8527
mp 683 8528 1382
s 6389
= 7 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 5
= 1426 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
imp 8543 8507
imp 8500 8544
imp 6518 8365
imp 2006 8546
all 8547
spec 8548 5 1382
spec 8545 1 8549
mp 683 8550 1382
mp 1411 8551 1382
mp 8073 8529 8552
intro 8553
= 25 512
imp 8555 89
all 8556
imp 8557 89
spec 6634 364 6635
spec 6641 364 6642
mp 916 8560 1382
mp 8558 8559 8561
mp 8496 8562 1382
mp 683 8554 8563
mp 7964 1382 8564
intro 8565
* 6 690
s 8567
= 169 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 17
= 127 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
subst 1180 5 364 1382 1895
* 912 844
s 8583
= 7 8584
imp 8585 89
all 8586
imp 8587 89
* 1 8584
+ 8589 5
= 1402 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8588 8595
imp 8596 89
* 1095 690
s 8598
= 7 8599
imp 8600 89
all 8601
imp 8602 89
* 1 8599
+ 8604 5
= 127 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8603 8610
imp 8611 89
= 562 8584
imp 8613 89
all 8614
imp 8615 89
+ 8589 127
= 1402 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
* 1095 1402
s 8625
= 1976 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 364
= 1426 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
= 7 8626
imp 8640 89
all 8641
imp 8642 89
+ 8631 5
= 1426 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 8651 1567
imp 8639 8652
* 2121 1426
s 8654
= 169 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 17
= 1598 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
= 7 8655
imp 8669 89
all 8670
imp 8671 89
+ 8660 5
= 1598 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
imp 8680 104
imp 8668 8681
all 8682
* 283 1598
s 8684
= 169 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 17
= 1641 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
= 7 8685
imp 8699 89
all 8700
imp 8701 89
+ 8690 5
= 1641 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 8710 104
imp 8698 8711
all 8712
all 8713
= 2313 462
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 460 8719
imp 8720 89
= 2313 617
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 616 8726
imp 8727 89
imp 8728 104
imp 8721 8729
all 8730
all 8731
all 8732
spec 630 844 1382
spec 8733 690 8734
spec 8714 364 8735
spec 8683 112 8736
spec 8653 1 8737
mp 8624 8738 1382
mp 8597 8739 1382
subst 8612 112 1 8740 1382
intro 8741
s 6650
= 169 8743
imp 8744 89
all 8745
imp 8746 89
* 1 8743
+ 8748 17
= 1426 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8747 8754
imp 8755 89
refl 364
law 8757
subst 3505 364 5 8582 8758
subst 8756 5 364 8759 1382
mp 8597 8742 8760
subst 8581 364 5 8582 8761
mp 7964 1382 8762
intro 8763
mp 8496 8566 8764
intro 8765
dne 8766
intro 8767
intro 8768
gen 8769
gen 8770
mp 8270 8494 8771
intro 8772
intro 8773
mp 8291 1382 1382
intro 8775
intro 8776
mp 8293 1382 8777
intro 8778
dne 8779
mp 8291 8774 8780
intro 8781
mp 8287 1382 1382
intro 8783
intro 8784
mp 8293 1382 8785
intro 8786
dne 8787
mp 8287 8782 8788
intro 8789
mp 8294 8790 1382
mp 8493 1382 8791
intro 8792
gen 8793
mp 8296 8486 8794
intro 8795
dne 8796
mp 8273 1382 8797
intro 8798
gen 8799
mp 8249 8266 8800
intro 8801
dne 8802
mp 8247 1382 8803
intro 8804
gen 8805
mp 8194 8236 8806
intro 8807
dne 8808
intro 8809
= 25 168
imp 8811 89
all 8812
imp 8813 89
imp 186 108
imp 8814 8815
spec 124 193 8428
spec 8816 17 8817
spec 102 1 1382
mp 102 8818 8819
mp 423 8820 1382
mp 264 8810 8821
intro 8822
intro 8823
gen 8824
mp 8218 8235 8825
mp 8197 8205 8826
intro 8827
intro 8828
intro 8829
gen 8830
gen 8831
gen 8832
gen 8833
mp 664 8188 8834
intro 8835
+ 470 5
= 8837 364
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 616 8842
imp 8843 89
+ 470 17
= 8845 364
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 460 8850
imp 8851 89
= 665 8274
imp 8853 89
all 8854
imp 8855 89
* 8274 1
+ 8857 112
= 8858 512
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8856 8863
imp 8864 89
= 7 8274
imp 8866 89
all 8867
imp 8868 89
+ 8857 5
= 8870 512
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 8869 8875
imp 8876 89
imp 8877 1220
imp 8865 8878
* 8304 1
+ 8880 17
= 8881 519
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8308 8886
imp 8887 89
= 7 8304
imp 8889 89
all 8890
imp 8891 89
+ 8880 5
= 8893 519
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 104
imp 8888 8901
all 8902
= 587 690
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 586 8908
imp 8909 89
= 289 690
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 287 8915
imp 8916 89
imp 8917 104
imp 8910 8918
all 8919
all 8920
spec 606 127 1382
spec 8921 302 8922
spec 8903 5 8923
spec 8879 1 8924
+ 8279 5
= 512 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8869 8931
imp 8932 89
imp 8933 8877
* 514 1
+ 8935 5
= 8936 519
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 518 8941
imp 8942 89
imp 528 8943
all 8944
= 690 318
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 307 8950
imp 8951 89
= 309 690
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 307 8957
imp 8958 89
imp 8952 8959
all 8960
all 8961
spec 611 127 1382
spec 8962 112 8963
spec 8945 17 8964
spec 8934 5 8965
mp 469 8966 1382
mp 8852 8925 8967
spec 8934 1 8965
mp 624 8969 1382
mp 8844 8968 8970
intro 8971
intro 8972
gen 8973
gen 8974
gen 8975
gen 8976
gen 8977
mp 631 8836 8978
intro 8979
mp 307 1382 1382
intro 8981
intro 8982
mp 324 1382 8983
intro 8984
dne 8985
mp 307 1382 8986
mp 322 1382 1382
intro 8988
intro 8989
mp 324 1382 8990
intro 8991
dne 8992
spec 8847 1 1382
* 428 5
+ 8995 17
= 8996 1
subst 3487 127 318 1382 4031
= 8996 42
= 470 461
spec 66 303 1382
spec 9000 1 9001
refl 309
law 9003
subst 8999 308 317 9002 9004
subst 8997 318 127 8998 9005
mp 310 8994 9006
intro 9007
mp 8849 1382 9008
intro 9009
gen 9010
mp 321 8993 9011
intro 9012
dne 9013
mp 313 8987 9014
intro 9015
intro 9016
gen 9017
gen 9018
gen 9019
gen 9020
mp 612 8980 9021
intro 9022
imp 573 89
all 9024
+ 568 17
= 569 9026
= 4017 2691
= 127 112
imp 9028 9029
spec 4023 17 4024
spec 9030 568 9031
+ 5214 127
= 9033 1
= 512 1
* 563 1
+ 9036 112
+ 5214 112
= 9037 9038
spec 1888 1 1889
= 665 563
imp 9041 89
all 9042
imp 9043 89
= 562 912
imp 9045 89
all 9046
imp 9047 89
+ 1015 112
= 9049 512
+ 9036 127
= 9051 512
imp 9052 204
imp 9050 9053
imp 9048 9054
= 1976 1095
imp 9056 89
all 9057
imp 9058 89
+ 2010 127
= 9060 519
* 912 1
+ 9062 364
= 9063 519
imp 9064 204
imp 9061 9065
imp 9059 9066
all 9067
= 3003 2121
imp 9069 89
all 9070
imp 9071 89
+ 2178 364
= 9073 690
* 1095 1
+ 9075 17
= 9076 690
imp 9077 204
imp 9074 9078
imp 9072 9079
all 9080
all 9081
= 562 2205
imp 9083 89
all 9084
imp 9085 89
+ 4850 112
= 9087 844
* 2121 1
+ 9089 17
= 9090 844
imp 9091 204
imp 9088 9092
imp 9086 9093
all 9094
all 9095
all 9096
all 3952
spec 581 364 1382
spec 9098 127 9099
spec 9097 17 9100
spec 9082 112 9101
spec 9068 1 9102
spec 9055 5 9103
mp 9044 9104 1382
mp 573 9105 1382
mp 570 9106 1382
mp 108 9040 9107
= 1976 912
imp 9109 89
all 9110
imp 9111 89
= 9033 512
= 9037 512
imp 9114 264
imp 9113 9115
imp 9112 9116
= 3003 1095
imp 9118 89
all 9119
imp 9120 89
+ 2010 364
= 9122 519
+ 9062 127
= 9124 519
imp 9125 204
imp 9123 9126
imp 9121 9127
all 9128
= 3422 2121
imp 9130 89
all 9131
imp 9132 89
+ 2178 512
= 9134 690
imp 9135 9078
imp 9133 9136
all 9137
all 9138
spec 9097 112 9100
spec 9139 17 9140
spec 9129 5 9141
spec 9117 1 9142
mp 567 9143 1382
mp 570 9144 1382
mp 573 9145 1382
mp 204 9108 9146
subst 1180 5 1 9147 1895
subst 1133 1 5 9148 1769
refl 9026
law 9150
subst 9039 5 1 9149 9151
= 1 9049
refl 572
law 9154
subst 9153 572 364 1382 9155
subst 9035 572 9026 9152 9156
subst 9034 364 9026 9157 1382
mp 9027 9032 9158
mp 4989 1382 9159
intro 9160
gen 9161
mp 9025 1382 9162
intro 9163
dne 9164
mp 37 1382 9165
intro 9166
gen 9167
mp 590 1382 9168
intro 9169
dne 9170
intro 9171
mp 598 1382 1382
intro 9173
intro 9174
mp 600 1382 9175
intro 9176
dne 9177
mp 598 9172 9178
intro 9179
mp 287 1382 1382
intro 9181
intro 9182
mp 600 1382 9183
intro 9184
dne 9185
mp 287 9180 9186
intro 9187
mp 601 9188 1382
intro 9189
mp 591 1382 1382
intro 9191
intro 9192
mp 593 1382 9193
intro 9194
dne 9195
mp 591 9190 9196
intro 9197
intro 4309
intro 9199
mp 593 1382 9200
intro 9201
dne 9202
mp 586 9198 9203
intro 9204
mp 594 9205 1382
intro 9206
intro 9207
gen 9208
gen 9209
gen 9210
gen 9211
mp 607 9023 9212
intro 9213
s 9033
+ 9215 1
= 9216 9033
imp 9217 89
all 9218
imp 9219 89
spec 181 569 1382
+ 9049 1
= 9222 9033
imp 9223 89
all 9224
imp 9225 89
= 9216 9049
imp 9227 89
all 9228
imp 9229 89
+ 5661 364
s 9231
+ 9232 1
* 912 17
+ 9234 127
= 9233 9235
imp 9236 89
all 9237
imp 9238 89
+ 9235 1
= 9240 5
imp 9241 89
all 9242
imp 9243 89
= 9233 5
imp 9245 89
all 9246
imp 9247 89
imp 9244 9248
imp 9239 9249
* 1095 127
+ 9251 512
s 9252
+ 9253 1
= 9254 17
imp 9255 89
all 9256
imp 9257 89
= 9254 5
imp 9259 89
all 9260
imp 9261 89
imp 108 9262
imp 9258 9263
all 9264
s 569
spec 125 9266 1382
spec 9265 572 9267
spec 9250 569 9268
+ 5214 563
+ 9270 1
= 9271 9049
imp 9272 89
all 9273
imp 9274 89
= 9216 9270
imp 9276 89
all 9277
imp 9278 89
+ 5661 912
= 9233 9280
imp 9281 89
all 9282
imp 9283 89
+ 9280 1
= 9285 5
imp 9286 89
all 9287
imp 9288 89
imp 9289 9248
imp 9284 9290
+ 568 561
spec 9265 9292 9267
spec 9291 572 9293
+ 5214 561
+ 9295 1
= 9296 9270
imp 9297 89
all 9298
imp 9299 89
= 9216 9295
imp 9301 89
all 9302
imp 9303 89
+ 5661 563
= 9233 9305
imp 9306 89
all 9307
imp 9308 89
+ 9305 1
= 9310 5
imp 9311 89
all 9312
imp 9313 89
imp 9314 9248
imp 9309 9315
+ 568 283
spec 9265 9317 9267
spec 9316 9292 9318
= 9266 9317
= 9215 1
imp 9321 9248
spec 110 9266 1382
spec 9322 9317 9323
= 1 9295
addS 568 112
law 9326
refl 9317
law 9328
subst 9325 9317 9266 9327 9329
mp 9320 9324 9330
mp 9304 9319 9331
+ 5214 1
= 9333 5214
imp 9334 89
all 9335
imp 9336 89
+ 5661 1
= 9338 5661
imp 9339 89
all 9340
imp 9341 89
+ 5661 5
= 9310 9343
imp 9344 89
all 9345
imp 9346 89
imp 1984 9347
imp 9342 9348
+ 9251 1
= 9350 9251
imp 9351 89
all 9352
imp 9353 89
+ 9251 17
+ 9355 1
+ 9251 5
= 9356 9357
imp 9358 89
all 9359
imp 9360 89
imp 108 9361
imp 9354 9362
all 9363
+ 6857 1
= 9365 112
imp 9366 89
all 9367
imp 9368 89
+ 6857 17
+ 9370 1
= 9371 135
imp 9372 89
all 9373
imp 9374 89
imp 108 9375
imp 9369 9376
all 9377
all 9378
spec 144 568 1382
spec 9379 568 9380
spec 9364 283 9381
spec 9349 561 9382
spec 92 568 1382
mp 9337 9383 9384
mp 567 9385 1382
mp 9300 9332 9386
mp 9279 9294 9387
+ 1015 1
= 9389 9049
imp 9390 89
all 9391
imp 9392 89
= 9271 1015
imp 9394 89
all 9395
imp 9396 89
= 9285 9234
imp 9398 89
all 9399
imp 9400 89
+ 9234 1
= 9402 5
imp 9403 89
all 9404
imp 9405 89
imp 9406 9289
imp 9401 9407
+ 9251 1095
+ 9409 1
= 9410 17
imp 9411 89
all 9412
imp 9413 89
= 9410 5
imp 9415 89
all 9416
imp 9417 89
imp 108 9418
imp 9414 9419
all 9420
spec 125 9292 1382
spec 9421 571 9422
spec 9408 572 9423
* 563 168
+ 9425 1
= 9426 1015
imp 9427 89
all 9428
imp 9429 89
= 9271 9425
imp 9431 89
all 9432
imp 9433 89
* 912 283
= 9285 9435
imp 9436 89
all 9437
imp 9438 89
+ 9435 1
= 9440 5
imp 9441 89
all 9442
imp 9443 89
imp 9444 9289
imp 9439 9445
* 561 6
spec 9421 9447 9422
spec 9446 571 9448
= 9292 9447
= 9270 1
imp 9451 9289
spec 110 9292 1382
spec 9452 9447 9453
= 1 9425
mulS 561 5
law 9456
refl 9447
law 9458
subst 9455 9447 9292 9457 9459
mp 9450 9454 9460
mp 9434 9449 9461
= 9440 2010
imp 9463 89
all 9464
imp 9465 89
imp 3065 9466
imp 5660 9467
= 3422 1095
imp 9469 89
all 9470
imp 9471 89
* 1095 17
+ 9473 1
= 9474 2178
imp 9475 89
all 9476
imp 9477 89
imp 108 9478
imp 9472 9479
all 9480
= 6757 112
imp 9482 89
all 9483
imp 9484 89
* 2121 17
+ 9486 1
= 9487 148
imp 9488 89
all 9489
imp 9490 89
imp 108 9491
imp 9485 9492
all 9493
all 9494
spec 157 561 1382
spec 9495 561 9496
spec 9481 6 9497
spec 9468 1 9498
mp 5656 9499 5699
mp 186 9500 1382
mp 9430 9462 9501
mp 9397 9424 9502
= 572 572
spec 9391 17 1382
mp 9504 9505 9155
intro 9506
mp 9393 9503 9507
mp 9275 9388 9508
mp 9230 9269 9509
= 572 569
= 9049 1
imp 9512 9244
spec 110 572 1382
spec 9513 569 9514
= 1 9033
refl 569
law 9517
subst 9516 569 364 1382 9518
subst 9512 364 569 9519 1382
mp 9511 9515 9520
mp 9226 9510 9521
mp 9220 9221 9522
intro 9523
mp 186 9524 3078
intro 9525
dne 9526
intro 9527
intro 9528
intro 9529
gen 9530
gen 9531
gen 9532
gen 9533
gen 9534
gen 9535
mp 582 9214 9536
intro 9537
imp 1133 89
spec 210 1 1382
spec 209 5 9540
imp 272 264
spec 206 5 1382
spec 9542 1 9543
mp 200 9544 1382
mp 204 9541 9545
imp 1220 121
spec 110 5 1382
spec 9547 1 9548
subst 1133 1 5 1382 1769
mp 104 9549 9550
mp 108 1382 9551
intro 9552
mp 9539 9546 9553
intro 9554
gen 9555
gen 9556
mp 560 9538 9557
intro 9558
+ 5 317
= 9560 127
spec 1706 317 1382
* 5 428
+ 17 9563
= 9564 1
spec 3274 317 3275
subst 9565 318 127 8998 9566
mp 9561 9562 9567
intro 9568
mp 1708 1382 9569
intro 9570
gen 9571
mp 321 8993 9572
intro 9573
dne 9574
intro 9575
gen 9576
gen 9577
gen 9578
gen 9579
mp 557 9559 9580
intro 9581
s 3976
* 9583 1
* 8274 17
s 9585
= 9584 9586
imp 9587 89
all 9588
imp 9589 89
imp 1236 9590
all 9591
imp 9592 89
all 9593
imp 204 368
imp 229 9595
all 9596
s 2385
* 9598 1
* 6375 17
s 9600
= 9599 9601
imp 9602 89
all 9603
imp 9604 89
imp 423 9605
all 9606
imp 9607 89
all 9608
imp 9609 89
imp 9597 9610
imp 359 9611
spec 442 17 1382
spec 9612 5 9613
mp 493 9614 1382
mp 500 9615 1382
+ 8279 112
= 5 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 8856 9622
imp 9623 89
imp 699 7964
imp 683 9625
all 9626
all 9627
imp 9628 89
imp 9624 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
s 8995
* 427 364
+ 9636 17
* 9635 9637
+ 364 9638
= 9639 462
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 460 9644
imp 9645 89
* 8304 112
s 9647
* 4770 519
+ 9649 127
* 9648 9650
+ 519 9651
= 9652 521
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 518 9657
imp 9658 89
imp 528 9659
imp 511 9660
all 9661
all 9662
imp 9663 89
imp 9646 9664
imp 9665 89
s 308
* 302 127
+ 9668 5
* 9667 9669
+ 127 9670
spec 9632 9671 1382
= 25 427
imp 9673 89
all 9674
imp 9675 89
imp 121 6640
spec 175 5 1382
spec 9677 302 9678
= 128 427
imp 9680 89
all 9681
imp 9682 89
= 25 127
imp 9684 89
all 9685
imp 9686 89
imp 1969 121
imp 3889 9688
= 128 17
imp 9690 89
all 9691
imp 9692 89
imp 108 635
imp 9693 9694
all 9695
spec 125 5 1382
spec 9696 112 9697
spec 9689 302 9698
mp 9687 9699 1382
+ 6251 1
= 9701 427
imp 9702 89
all 9703
imp 9704 89
= 128 6251
imp 9706 89
all 9707
imp 9708 89
* 51 364
= 1535 9710
imp 9711 89
all 9712
imp 9713 89
+ 9710 1
= 9715 5
imp 9716 89
all 9717
imp 9718 89
imp 9719 1969
imp 9714 9720
= 2934 17
imp 9722 89
all 9723
imp 9724 89
imp 108 3897
imp 9725 9726
all 9727
spec 125 112 1382
spec 9728 2697 9729
spec 9721 302 9730
= 112 2697
spec 2816 2697 2817
= 1 6251
spec 56 112 1382
refl 2697
law 9736
subst 9734 2697 112 9735 9737
mp 9732 9733 9738
mp 9709 9731 9739
= 9715 568
imp 9741 89
all 9742
imp 9743 89
imp 1969 9744
imp 3846 9745
= 216 563
imp 9747 89
all 9748
imp 9749 89
+ 2695 1
= 9751 1015
imp 9752 89
all 9753
imp 9754 89
imp 108 9755
imp 9750 9756
all 9757
= 9751 148
imp 9759 89
all 9760
imp 9761 89
imp 108 9762
imp 493 9763
all 9764
all 9765
spec 157 51 1382
spec 9766 168 9767
spec 9758 112 9768
spec 9746 112 9769
spec 220 17 1382
mp 3842 9770 9771
spec 92 112 1382
mp 2793 9772 9773
mp 9705 9740 9774
mp 9683 9700 9775
mp 9676 9679 9776
mp 460 1382 9777
* 1 9669
+ 9779 127
* 9780 303
+ 9781 5
= 9671 9782
spec 9641 9780 1382
s 470
* 9785 9637
+ 364 9786
* 1 9637
+ 9788 364
* 9789 428
+ 9790 17
= 9787 9791
s 8857
* 4543 512
+ 9794 5
* 9793 9795
+ 512 9796
* 1 9795
+ 9798 512
* 9799 8274
+ 9800 5
= 9797 9801
all 9802
s 8880
* 4770 17
+ 9805 5
* 9804 9806
+ 17 9807
* 1 9806
+ 9809 17
* 9810 8304
+ 9811 5
= 9808 9812
all 9813
all 9814
spec 455 302 1382
spec 9815 127 9816
spec 9803 5 9817
spec 9792 1 9818
mp 9783 9784 9819
intro 9820
mp 9643 9778 9821
intro 9822
mp 9646 1382 9823
= 8935 9651
imp 9825 89
all 9826
imp 9827 89
* 7186 1
= 9829 5
imp 9830 89
all 9831
imp 9832 89
+ 690 5
= 9834 7223
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 7222 9839
imp 9840 89
imp 9833 9841
imp 7230 9842
+ 9794 112
* 9586 9844
= 169 7232
imp 9846 89
all 9847
imp 9848 89
+ 7237 17
= 844 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9849 9855
imp 9856 89
* 7232 1
= 9858 5
imp 9859 89
all 9860
imp 9861 89
+ 844 5
= 9863 9850
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9849 9868
imp 9869 89
imp 9862 9870
imp 9857 9871
all 9872
= 169 8080
imp 9874 89
all 9875
imp 9876 89
+ 8085 17
= 1402 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
* 8080 1
= 9886 5
imp 9887 89
all 9888
imp 9889 89
+ 1402 5
= 9891 9878
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9877 9896
imp 9897 89
imp 9890 9898
imp 9885 9899
all 9900
all 9901
= 1426 462
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 460 9907
imp 9908 89
+ 1426 5
= 9910 462
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 460 9915
imp 9916 89
imp 474 9917
imp 9909 9918
all 9919
all 9920
all 9921
spec 488 512 1382
spec 9922 364 9923
spec 9902 5 9924
spec 9873 1 9925
spec 9843 9845 9926
mp 528 9927 1382
= 8935 9648
imp 9929 89
all 9930
imp 9931 89
s 4877
* 9933 127
s 9934
= 9829 9935
imp 9936 89
all 9937
imp 9938 89
* 9935 5
= 9829 9940
imp 9941 89
all 9942
imp 9943 89
imp 9939 9944
= 9858 17
imp 9946 89
all 9947
imp 9948 89
= 9858 69
imp 9950 89
all 9951
imp 9952 89
imp 9949 9953
all 9954
spec 249 9583 1382
spec 9955 9586 9956
spec 9945 9844 9957
s 2412
* 9959 1
= 9960 9935
imp 9961 89
all 9962
imp 9963 89
imp 1467 9964
spec 9965 5 1382
mp 511 9966 1382
mp 9932 9958 9967
mp 9828 9928 9968
intro 9969
intro 9970
gen 9971
gen 9972
mp 9663 9824 9973
intro 9974
mp 9666 9672 9975
intro 9976
mp 9634 1382 9977
intro 9978
gen 9979
mp 9594 9616 9980
intro 9981
dne 9982
intro 9983
intro 9984
intro 9985
gen 9986
gen 9987
gen 9988
gen 9989
mp 552 9582 9990
intro 9991
mp 460 1382 1382
intro 9993
intro 9994
mp 468 1382 9995
intro 9996
dne 9997
mp 460 1382 9998
mp 466 1382 1382
intro 10000
intro 10001
mp 468 1382 10002
intro 10003
dne 10004
+ 512 17
= 10006 9617
imp 10007 89
all 10008
imp 10009 89
= 8857 17
imp 10011 89
all 10012
+ 519 112
+ 8309 127
= 10014 10015
imp 10016 89
all 10017
imp 10018 89
* 8 8274
+ 10020 112
= 10006 10021
spec 10017 8 1382
* 18 8304
+ 10024 127
= 2691 10025
* 5 8274
+ 10027 112
= 1 519
refl 512
law 10030
subst 10029 512 10028 1382 10031
* 17 8304
+ 10033 127
+ 10034 1
= 10035 10025
* 8304 5
= 1 10037
refl 8857
law 10039
subst 10038 8857 17 1382 10040
subst 1160 17 8857 10041 4215
+ 10034 10037
= 10043 1
* 127 364
* 1 10045
* 5 10045
* 5 364
+ 10048 112
+ 10047 10049
+ 5 10050
+ 4084 10051
+ 10046 10052
+ 1 10053
= 1 10025
= 10025 1
+ 10047 10048
+ 5 10057
+ 4084 10058
+ 10046 10059
+ 1 10060
+ 10061 112
* 364 512
* 5 10063
* 5 512
* 17 10063
* 17 512
+ 10066 10067
+ 17 10068
+ 10065 10069
+ 10064 10070
+ 5 10071
+ 10072 127
= 10073 1
+ 10060 112
+ 1 10075
+ 10071 127
+ 5 10077
= 10078 8
= 10077 1
+ 10059 112
+ 10046 10081
+ 10070 127
+ 10064 10083
+ 10064 1
= 10084 10085
= 10083 1
+ 10058 112
+ 4084 10088
+ 10069 127
+ 10065 10090
+ 10065 1
= 10091 10092
= 10090 1
+ 10057 112
+ 5 10095
+ 10068 127
+ 17 10097
= 10098 25
+ 10068 1
+ 10067 1
+ 10066 10101
= 10100 10102
* 512 519
* 112 10104
+ 10105 5
+ 10106 1
+ 10105 8
= 10107 10108
all 10109
spec 23 10047 1382
spec 10110 10048 10111
spec 10103 112 10112
refl 10096
law 10114
subst 10099 10095 10050 10113 10115
+ 10069 1
+ 17 10100
= 10117 10118
+ 112 8
= 159 10120
all 10121
spec 23 5 1382
spec 10122 10057 10123
spec 10119 112 10124
subst 10094 10096 10051 10116 10125
refl 10089
law 10127
subst 10093 10088 10051 10126 10128
+ 10070 1
+ 10065 10117
= 10130 10131
* 17 519
+ 10133 5
+ 10134 1
+ 10133 8
= 10135 10136
all 10137
spec 23 4084 1382
spec 10138 10058 10139
spec 10132 112 10140
subst 10087 10089 10052 10129 10141
refl 10082
law 10143
subst 10086 10081 10052 10142 10144
+ 10071 1
+ 10064 10130
= 10146 10147
* 17 10104
+ 10149 5
+ 10150 1
+ 10149 8
= 10151 10152
all 10153
spec 23 10046 1382
spec 10154 10059 10155
spec 10148 112 10156
subst 10080 10082 10053 10145 10157
refl 10076
law 10159
subst 10079 10075 10053 10158 10160
+ 10072 1
+ 5 10146
= 10162 10163
spec 23 1 1382
spec 22 10060 10165
spec 10164 112 10166
subst 10074 10076 10054 10161 10167
= 10025 4017
= 10024 1
+ 10045 364
+ 51 10171
* 13 10172
+ 5 17
+ 10063 512
+ 51 10175
* 10174 10176
= 10177 1
+ 10046 4084
+ 1 10179
+ 10180 10058
+ 10064 10065
+ 5 10182
+ 10183 10069
= 10184 1
+ 10179 10058
+ 1 10186
+ 10182 10069
+ 5 10188
= 10189 8
+ 10182 1
+ 10064 10092
= 10191 10192
spec 10154 4084 10155
spec 10193 10058 10194
refl 10187
law 10196
subst 10190 10186 10060 10195 10197
+ 10183 1
+ 5 10191
= 10199 10200
spec 22 10179 10165
spec 10201 10058 10202
subst 10185 10187 10061 10198 10203
* 1 10172
* 5 10172
+ 10205 10206
* 5 10176
* 17 10176
+ 10208 10209
= 10210 1
+ 10180 10206
+ 10183 10209
= 10213 10199
= 10209 1
* 5 51
* 5 10171
+ 10216 10217
* 17 10175
+ 2748 10219
= 10220 1
+ 5 10217
+ 17 10219
= 10223 25
+ 10063 1
* 17 10225
+ 10066 70
= 10226 10227
* 112 8
+ 148 238
= 10229 10230
all 10231
spec 74 5 1382
spec 10232 10045 10233
spec 10228 364 10234
refl 10222
law 10236
subst 10224 10217 10057 10235 10237
+ 1 10219
= 10220 10239
spec 53 5 1382
refl 10218
law 10242
subst 10240 10216 5 10241 10243
subst 10221 10222 10058 10238 10244
= 2745 2749
spec 10232 51 10233
spec 10246 10171 10247
subst 10215 10218 10058 10245 10248
refl 10212
law 10250
subst 10214 10206 10058 10249 10251
+ 1 10209
= 10210 10253
= 10208 1
* 1 10171
+ 52 10256
* 5 10175
+ 10216 10258
= 10259 1
+ 1 10256
+ 5 10258
= 10262 8
* 5 10225
+ 10064 59
= 10264 10265
spec 74 1 1382
spec 73 10045 10267
spec 10266 364 10268
refl 10261
law 10270
subst 10263 10256 10179 10269 10271
+ 1 10258
= 10259 10273
spec 53 1 1382
refl 10257
law 10276
subst 10274 52 1 10275 10277
subst 10260 10261 10180 10272 10278
* 5 216
+ 10216 59
= 10280 10281
spec 73 51 10267
spec 10282 10171 10283
subst 10255 10257 10180 10279 10284
refl 10207
law 10286
subst 10254 10205 10180 10285 10287
subst 10211 10212 10181 10252 10288
* 10174 1
+ 59 70
= 10290 10291
spec 80 1 1382
spec 79 5 10293
spec 10292 10172 10294
subst 10178 10207 10181 10289 10295
subst 10178 10181 10061 10204 10296
* 13 8274
* 10174 8304
= 10299 10290
= 8304 1
+ 10171 51
+ 10175 51
= 10303 1
+ 51 364
+ 10045 10305
+ 10063 216
+ 51 10225
= 10307 10308
+ 10104 8
+ 10104 1
+ 5 10311
= 10310 10312
all 10313
spec 34 10045 1382
spec 10314 51 10315
spec 10309 364 10316
+ 364 51
+ 10045 10318
+ 512 51
+ 10063 10320
= 10321 10225
+ 1 512
= 2934 10323
spec 15 364 1382
spec 10324 51 10325
refl 10319
law 10327
subst 10322 10318 10305 10326 10328
+ 10175 1
+ 10063 2934
= 10330 10331
+ 10104 5
+ 10333 1
= 10334 10310
all 10335
spec 23 10045 1382
spec 10336 364 10337
spec 10332 51 10338
subst 10304 10319 10306 10329 10339
subst 10304 10306 10172 10317 10340
s 10171
= 1 10303
+ 10171 0
s 10344
+ 10175 0
s 10346
= 10347 193
add0 10171
law 10349
refl 10345
law 10351
subst 10348 10344 10171 10350 10352
addS 10171 0
law 10354
subst 10304 10345 10342 10353 10355
refl 10302
law 10357
subst 10343 10302 10342 10356 10358
= 8304 193
= 4770 1
+ 51 127
* 10362 364
* 10305 512
= 10364 1
+ 364 10045
spec 10324 10045 10325
+ 9710 10045
* 51 512
+ 10369 10063
+ 1 10063
= 10370 10371
spec 56 364 1382
refl 10368
law 10374
subst 10372 9710 364 10373 10375
* 10305 1
+ 55 3489
= 10377 10378
spec 2709 127 2710
spec 10379 364 10380
subst 10365 10368 10366 10376 10381
subst 10365 10366 10171 10367 10382
* 1 512
= 4770 10384
= 563 1
+ 127 51
= 1535 4020
spec 15 127 1382
spec 10388 51 10389
= 1 10318
= 10318 1
+ 127 0
s 10393
+ 364 0
s 10395
= 10396 193
add0 127
law 10398
refl 10394
law 10400
subst 10397 10393 127 10399 10401
addS 127 0
law 10403
subst 10392 10394 561 10402 10404
refl 10387
law 10406
subst 10391 10387 561 10405 10407
subst 10386 10387 10362 10390 10408
refl 4543
law 10410
subst 10385 561 10362 10409 10411
subst 10361 10363 10171 10383 10412
refl 8274
law 10414
subst 10360 4543 10171 10413 10415
subst 10301 10342 10302 10359 10416
subst 10301 10302 10172 10341 10417
refl 10298
law 10419
subst 10300 8274 10172 10418 10420
= 10024 8309
spec 3274 1 3275
refl 10020
law 10424
subst 10422 8 13 10423 10425
subst 10170 10298 10173 10421 10426
subst 10170 10173 10061 10297 10427
refl 10021
law 10429
subst 10169 10020 10061 10428 10430
subst 10056 10062 10054 10168 10431
subst 10055 10021 10054 10432 10430
+ 10051 10180
+ 10067 127
+ 10066 10435
+ 17 10436
+ 10437 10183
= 10438 1
+ 4084 10050
+ 10046 10440
+ 1 10441
+ 5 10442
+ 10065 10436
+ 10064 10444
+ 5 10445
+ 17 10446
= 10447 1
+ 5 10441
+ 1 10449
+ 17 10445
+ 5 10451
= 10452 8
= 10451 1
+ 5 10440
+ 10046 10455
+ 17 10444
+ 10064 10457
= 10458 10085
+ 17 10092
+ 10065 25
= 10460 10461
+ 5 113
= 10120 10463
all 10464
spec 34 5 1382
spec 10465 4084 10466
spec 10462 10050 10467
refl 10456
law 10469
subst 10459 10455 10052 10468 10470
+ 17 10085
+ 10064 25
= 10472 10473
spec 10465 10046 10466
spec 10474 10440 10475
subst 10454 10456 10053 10471 10476
refl 10450
law 10478
subst 10453 10449 10053 10477 10479
spec 10465 1 10466
spec 32 10441 10481
subst 10448 10450 10054 10480 10482
+ 10050 10180
+ 5 10484
+ 10436 10183
+ 17 10486
= 10487 25
= 10486 1
+ 4084 10049
+ 10046 10490
+ 1 10491
+ 10047 10492
+ 10065 10435
+ 10064 10494
+ 5 10495
+ 10066 10496
= 10497 1
+ 10047 10491
+ 1 10499
+ 10066 10495
+ 5 10501
= 10502 8
= 10501 1
+ 10047 10490
+ 10046 10505
+ 10066 10494
+ 10064 10507
= 10508 10085
+ 10066 10092
+ 10066 1
+ 10065 10511
= 10510 10512
+ 10105 1
+ 5 10514
= 10108 10515
all 10516
spec 34 10047 1382
spec 10517 4084 10518
spec 10513 10049 10519
refl 10506
law 10521
subst 10509 10505 10440 10520 10522
+ 10066 10085
+ 10064 10511
= 10524 10525
spec 10517 10046 10518
spec 10526 10490 10527
subst 10504 10506 10441 10523 10528
refl 10500
law 10530
subst 10503 10499 10441 10529 10531
+ 10066 8
+ 5 10511
= 10533 10534
spec 10517 1 10518
spec 10535 10491 10536
subst 10498 10500 10442 10532 10537
+ 10049 10180
+ 10047 10539
+ 10435 10183
+ 10066 10541
= 10542 10511
= 10541 1
+ 4084 112
+ 10046 10545
+ 1 10546
+ 10048 10547
+ 10065 127
+ 10064 10549
+ 5 10550
+ 10067 10551
= 10552 1
+ 10048 10546
+ 1 10554
+ 10067 10550
+ 5 10556
= 10557 8
= 10556 1
+ 10048 10545
+ 10046 10560
+ 10067 10549
+ 10064 10562
= 10563 10085
+ 10067 10092
+ 10065 10101
= 10565 10566
* 112 519
+ 10568 8
+ 10568 1
+ 5 10570
= 10569 10571
all 10572
spec 34 10048 1382
spec 10573 4084 10574
spec 10567 112 10575
refl 10561
law 10577
subst 10564 10560 10490 10576 10578
+ 10067 10085
+ 10064 10101
= 10580 10581
spec 10573 10046 10574
spec 10582 10545 10583
subst 10559 10561 10491 10579 10584
refl 10555
law 10586
subst 10558 10554 10491 10585 10587
+ 10067 8
+ 5 10101
= 10589 10590
spec 10573 1 10574
spec 10591 10546 10592
subst 10553 10555 10492 10588 10593
+ 112 10180
+ 10048 10595
+ 127 10183
+ 10067 10597
= 10598 10101
= 10597 1
+ 112 10179
+ 1 10601
+ 127 10182
+ 5 10603
= 10604 8
= 10603 1
+ 112 4084
+ 10046 10607
+ 127 10065
+ 10064 10609
= 10610 10085
= 128 4017
spec 15 112 1382
spec 10612 4084 10613
refl 10608
law 10615
subst 10611 10607 10545 10614 10616
+ 127 10085
+ 10064 128
= 10618 10619
+ 364 8
+ 5 1535
= 10621 10622
all 10623
spec 34 112 1382
spec 10624 10046 10625
spec 10620 4084 10626
subst 10606 10608 10546 10617 10627
refl 10602
law 10629
subst 10605 10601 10546 10628 10630
+ 127 8
+ 5 128
= 10632 10633
spec 10624 1 10625
spec 10634 10179 10635
subst 10600 10602 10547 10631 10636
refl 10596
law 10638
subst 10599 10595 10547 10637 10639
+ 10435 1
+ 10067 128
= 10641 10642
+ 10568 5
+ 10644 1
= 10645 10569
all 10646
spec 23 10048 1382
spec 10647 112 10648
spec 10643 10180 10649
subst 10544 10596 10548 10640 10650
subst 10544 10548 10492 10594 10651
refl 10540
law 10653
subst 10543 10539 10492 10652 10654
+ 10436 1
+ 10066 10641
= 10656 10657
spec 10110 10049 10111
spec 10658 10180 10659
subst 10489 10540 10493 10655 10660
subst 10489 10493 10442 10538 10661
refl 10485
law 10663
subst 10488 10484 10442 10662 10664
+ 10437 1
+ 17 10656
= 10666 10667
spec 10122 10050 10123
spec 10668 10180 10669
subst 10439 10485 10443 10665 10670
subst 10439 10443 10054 10483 10671
+ 10051 8857
+ 10437 10037
= 10674 10666
= 10037 1
* 10172 1
* 10176 5
= 10678 1
* 10171 1
+ 55 10680
* 10175 5
+ 717 10682
= 10683 1
+ 1 10680
+ 5 10682
= 10686 8
= 10682 1
* 10045 1
+ 10689 3489
* 10063 5
+ 10691 3671
= 10692 1
+ 10046 3489
+ 10064 3671
= 10695 10085
* 512 1
= 10697 10384
spec 66 364 1382
spec 10698 1 10699
refl 10694
law 10701
subst 10696 3489 4084 10700 10702
+ 1 3671
= 10692 10704
= 10691 1
* 127 4084
* 364 10065
= 10708 1
* 1 127
* 10710 364
* 10048 1
* 5 3489
= 10712 10713
spec 86 1 1382
spec 85 127 10715
spec 10714 364 10716
* 2773 364
* 1718 512
= 10719 10384
= 3489 4084
spec 66 127 1382
spec 10721 1 10722
refl 10718
law 10724
subst 10720 2773 10710 10723 10725
= 1 10719
* 1718 1
* 364 59
= 10728 10729
* 3671 1
* 512 59
= 10731 10732
all 10733
spec 86 127 1382
spec 10734 1 10735
spec 10730 364 10736
subst 10727 10718 10707 10737 10725
subst 10709 10718 10711 10726 10738
subst 10709 10711 10046 10717 10739
* 127 3489
* 364 3671
= 10742 3489
refl 10741
law 10744
subst 10743 3489 4084 10700 10745
* 10063 1
* 364 10697
= 10747 10748
spec 10734 364 10735
spec 10749 1 10750
subst 10706 10741 10707 10746 10751
subst 10706 10707 10046 10740 10752
refl 10690
law 10754
subst 10705 10689 10046 10753 10755
subst 10693 10694 10179 10703 10756
* 10175 1
+ 10747 10697
= 10758 10759
* 10333 1
* 10104 1
+ 10762 59
= 10761 10763
all 10764
spec 80 10045 1382
spec 10765 364 10766
spec 10760 1 10767
subst 10688 10690 10179 10757 10768
refl 10685
law 10770
subst 10687 10680 10179 10769 10771
+ 1 10682
= 10683 10773
spec 56 1 1382
refl 10681
law 10776
subst 10774 55 1 10775 10777
subst 10684 10685 10180 10772 10778
* 10176 1
+ 55 10758
= 10780 10781
spec 2709 10171 2710
spec 10782 1 10783
subst 10679 10681 10180 10779 10784
= 10037 64
subst 10786 8274 10172 10418 10040
subst 10676 10677 10180 10785 10787
refl 10673
law 10789
subst 10675 8857 10180 10788 10790
+ 1 10037
= 10043 10792
= 10034 1
= 10034 4017
= 10033 1
= 10033 70
refl 10027
law 10798
subst 10797 8274 10172 10418 10799
subst 10796 10206 10058 10249 10800
refl 10028
law 10802
subst 10795 10027 10058 10801 10803
subst 10794 10088 10051 10126 10804
+ 10028 8857
refl 10806
law 10807
subst 10793 10028 10051 10805 10808
subst 10044 10673 10434 10791 10809
subst 10044 10434 10054 10672 10810
subst 10044 10054 10021 10433 10811
subst 10036 8857 17 10042 10812
subst 10026 10028 512 10032 10813
mp 10022 10023 10814
intro 10815
mp 10019 1382 10816
intro 10817
gen 10818
mp 10013 1382 10819
intro 10820
dne 10821
mp 10010 1382 10822
intro 10823
gen 10824
mp 465 10005 10825
intro 10826
dne 10827
mp 479 9999 10828
intro 10829
intro 10830
intro 10831
gen 10832
gen 10833
gen 10834
gen 10835
gen 10836
mp 489 9992 10837
intro 10838
* 666 1204
+ 112 10840
= 10841 1
* 1 2698
* 1 3149
* 112 112
* 17 10845
* 1 10846
+ 17 3149
+ 5 10848
+ 10847 10849
+ 10844 10850
+ 10843 10851
+ 64 10852
* 5 1204
+ 10854 112
* 10855 561
+ 10856 17
= 1 10857
= 10857 1
+ 10847 10848
+ 10844 10860
+ 10843 10861
+ 64 10862
+ 10863 5
* 17 127
* 5 10865
* 112 127
* 5 10867
* 127 127
* 112 10869
* 5 10870
+ 112 10867
+ 10871 10872
+ 10868 10873
+ 10866 10874
+ 3139 10875
+ 10876 17
= 10877 1
+ 10862 5
+ 64 10879
+ 10875 17
+ 3139 10881
= 10882 3148
= 10881 1
+ 10861 5
+ 10843 10885
+ 10874 17
+ 10866 10887
+ 10866 1
= 10888 10889
= 10887 1
+ 10860 5
+ 10844 10892
+ 10873 17
+ 10868 10894
+ 10868 1
= 10895 10896
= 10894 1
+ 10848 5
+ 10847 10899
+ 10872 17
+ 10871 10901
+ 10871 1
= 10902 10903
= 10901 1
+ 5 3149
+ 17 10906
+ 112 25
+ 17 113
= 10908 10909
all 10634
spec 34 17 1382
spec 10911 5 10912
spec 10910 3149 10913
+ 3149 5
+ 17 10915
+ 10867 17
+ 112 10917
= 10918 113
+ 10867 1
+ 1 10867
= 10920 10921
spec 15 3149 1382
spec 10922 5 10923
refl 10916
law 10925
subst 10919 10915 10906 10924 10926
+ 10872 1
+ 112 10920
= 10928 10929
+ 3217 1
= 10931 10632
all 10932
spec 23 17 1382
spec 10933 3149 10934
spec 10930 5 10935
subst 10905 10916 10907 10927 10936
subst 10905 10907 10849 10914 10937
refl 10900
law 10939
subst 10904 10899 10849 10938 10940
+ 10873 1
+ 10871 10928
= 10942 10943
* 364 364
* 127 10945
* 17 10946
+ 10947 5
+ 10948 1
+ 10947 8
= 10949 10950
all 10951
spec 23 10847 1382
spec 10952 10848 10953
spec 10944 5 10954
subst 10898 10900 10850 10941 10955
refl 10893
law 10957
subst 10897 10892 10850 10956 10958
+ 10874 1
+ 10868 10942
= 10960 10961
* 17 10045
+ 10963 5
+ 10964 1
+ 10963 8
= 10965 10966
all 10967
spec 23 10844 1382
spec 10968 10860 10969
spec 10962 5 10970
subst 10891 10893 10851 10959 10971
refl 10886
law 10973
subst 10890 10885 10851 10972 10974
+ 10875 1
+ 10866 10960
= 10976 10977
* 112 364
* 17 10979
+ 10980 5
+ 10981 1
+ 10980 8
= 10982 10983
all 10984
spec 23 10843 1382
spec 10985 10861 10986
spec 10978 5 10987
subst 10884 10886 10852 10975 10988
refl 10880
law 10990
subst 10883 10879 10852 10989 10991
+ 10876 1
+ 3139 10976
= 10993 10994
+ 10915 1
+ 3149 8
= 10996 10997
all 10998
spec 23 64 1382
spec 10999 10862 11000
spec 10995 5 11001
subst 10878 10880 10853 10992 11002
= 10857 42
= 10856 1
+ 10844 17
+ 64 11006
+ 51 112
* 11007 11008
+ 10868 112
+ 3139 11010
* 11011 10362
= 11012 1
+ 64 10843
+ 11014 10861
+ 3139 10866
+ 11016 1
+ 3139 10889
= 11017 11018
spec 10999 10843 11000
spec 11019 10861 11020
* 64 11008
* 11006 11008
+ 11022 11023
* 3139 10362
* 11010 10362
+ 11025 11026
= 11027 1
+ 11014 11023
+ 11016 11026
= 11030 11017
= 11026 1
+ 10844 10847
+ 11033 10848
+ 10868 10871
+ 11035 1
+ 10868 10903
= 11036 11037
spec 10968 10847 10969
spec 11038 10848 11039
* 10844 11008
* 17 11008
+ 11041 11042
* 10868 10362
* 112 10362
+ 11044 11045
= 11046 1
+ 11033 11042
+ 11035 11045
= 11049 11036
= 11045 1
+ 2748 3149
+ 2750 10867
= 11053 10921
refl 11052
law 11055
subst 11054 2748 17 2764 11056
spec 2771 112 2778
subst 11051 11052 10848 11057 11058
refl 11048
law 11060
subst 11050 11042 10848 11059 11061
+ 1 11045
= 11046 11063
= 11044 1
* 10844 51
* 10844 112
+ 11066 11067
* 10868 51
* 10868 127
+ 11069 11070
= 11071 1
+ 10844 11067
+ 10868 11070
= 11074 10896
= 11070 1
* 3149 112
* 1 11077
* 10867 127
* 5 11079
= 11080 59
* 10867 1
* 112 2773
= 11082 11083
* 1213 1
* 127 59
= 11085 11086
all 11087
spec 86 17 1382
spec 11088 112 11089
spec 11084 112 11090
refl 11078
law 11092
subst 11081 11077 10846 11091 11093
* 10868 1
* 5 11082
= 11095 11096
spec 85 3149 10715
spec 11097 112 11098
subst 11076 11078 10847 11094 11099
refl 11073
law 11101
subst 11075 11067 10847 11100 11102
+ 1 11070
= 11071 11104
spec 53 10844 1382
refl 11068
law 11107
subst 11105 11066 10844 11106 11108
subst 11072 11073 11033 11103 11109
* 10868 216
+ 11069 11095
= 11111 11112
* 10963 8
* 10963 5
* 10963 1
+ 11115 11116
= 11114 11117
all 11118
spec 74 10844 1382
spec 11119 51 11120
spec 11113 112 11121
subst 11065 11068 11033 11110 11122
refl 11043
law 11124
subst 11064 11041 11033 11123 11125
subst 11047 11048 11034 11062 11126
* 11010 1
+ 11095 238
= 11128 11129
* 10964 1
+ 11116 59
= 11131 11132
all 11133
spec 80 10844 1382
spec 11134 17 11135
spec 11130 11008 11136
subst 11032 11043 11034 11127 11137
subst 11032 11034 10861 11040 11138
refl 11029
law 11140
subst 11031 11023 10861 11139 11141
+ 1 11026
= 11027 11143
= 11025 1
* 64 51
* 64 112
+ 11146 11147
* 3139 51
* 3139 127
+ 11149 11150
= 11151 1
+ 64 11147
+ 3139 11150
= 11154 3148
* 3139 1
* 5 70
= 11156 11157
spec 85 5 10715
spec 11158 112 11159
refl 11153
law 11161
subst 11155 11147 10843 11160 11162
+ 1 11150
= 11151 11164
spec 53 64 1382
refl 11148
law 11167
subst 11165 11146 64 11166 11168
subst 11152 11153 11014 11163 11169
* 3139 216
+ 11149 11156
= 11171 11172
* 3149 8
* 3149 5
* 3149 1
+ 11175 11176
= 11174 11177
all 11178
spec 74 64 1382
spec 11179 51 11180
spec 11173 112 11181
subst 11145 11148 11014 11170 11182
refl 11024
law 11184
subst 11144 11022 11014 11183 11185
subst 11028 11029 11015 11142 11186
* 11011 1
+ 11156 11128
= 11188 11189
* 10915 1
+ 11176 59
= 11191 11192
all 11193
spec 80 64 1382
spec 11194 11006 11195
spec 11190 11008 11196
subst 11013 11024 11015 11187 11197
subst 11013 11015 10863 11021 11198
* 11007 283
* 11011 561
= 11201 11188
+ 112 51
spec 10612 51 10613
= 1 10387
= 10387 1
+ 112 0
s 11207
= 10394 193
add0 112
law 11210
refl 11208
law 11212
subst 11209 11207 112 11211 11213
addS 112 0
law 11215
subst 11206 11208 283 11214 11216
refl 11203
law 11218
subst 11205 11203 283 11217 11219
subst 3133 11203 11008 11204 11220
refl 11200
law 11222
subst 11202 283 11008 11221 11223
* 1 561
= 10856 11225
= 10855 1
+ 64 10844
+ 11228 17
+ 3139 10868
+ 11230 1
+ 3139 10896
= 11231 11232
spec 10999 10844 11000
spec 11233 17 11234
= 10855 2691
= 10854 1
* 1 10906
* 5 25
+ 3139 59
= 11239 11240
spec 73 5 10267
spec 11241 3149 11242
= 10854 59
= 1204 1
= 1204 42
= 2773 10710
spec 66 112 1382
spec 11247 17 11248
refl 445
law 11250
subst 11246 348 3149 11249 11251
subst 11245 10915 10906 10924 11252
refl 448
law 11254
subst 11244 445 10906 11253 11255
subst 11237 11238 11228 11243 11256
refl 449
law 11258
subst 11236 448 11228 11257 11259
subst 11227 11229 11007 11235 11260
refl 450
law 11262
subst 11226 449 11007 11261 11263
subst 11005 11200 11009 11224 11264
subst 11005 11009 10863 11199 11265
refl 451
law 11267
subst 11004 450 10863 11266 11268
subst 10859 10864 10853 11003 11269
subst 10858 451 10853 11270 11268
+ 10847 10906
+ 10844 11272
+ 10843 11273
+ 64 11274
+ 17 11275
+ 17 10867
+ 10871 11277
+ 10868 11278
+ 10866 11279
+ 3139 11280
+ 112 11281
= 11282 1
+ 17 11274
+ 64 11284
+ 112 11280
+ 3139 11286
= 11287 3148
= 11286 1
+ 17 11273
+ 10843 11290
+ 112 11279
+ 10866 11292
= 11293 10889
= 11292 1
+ 17 11272
+ 10844 11296
+ 112 11278
+ 10868 11298
= 11299 10896
= 11298 1
+ 10847 10907
+ 112 11277
+ 10871 11303
= 11304 10903
refl 11302
law 11306
subst 11305 10907 10849 10914 11307
+ 112 10903
+ 10871 113
= 11309 11310
spec 10911 10847 10912
spec 11311 10906 11312
subst 11301 11302 10850 11308 11313
refl 11297
law 11315
subst 11300 11296 10850 11314 11316
+ 112 10896
+ 10868 113
= 11318 11319
spec 10911 10844 10912
spec 11320 11272 11321
subst 11295 11297 10851 11317 11322
refl 11291
law 11324
subst 11294 11290 10851 11323 11325
+ 112 10889
+ 10866 113
= 11327 11328
spec 10911 10843 10912
spec 11329 11273 11330
subst 11289 11291 10852 11326 11331
refl 11285
law 11333
subst 11288 11284 10852 11332 11334
+ 112 3148
+ 3139 113
= 11336 11337
spec 10911 64 10912
spec 11338 11274 11339
subst 11283 11285 10853 11335 11340
= 10841 113
= 10840 1
+ 1 2715
+ 51 11344
* 11345 10906
* 5 127
+ 5 11347
+ 51 11348
* 11349 11277
= 11350 1
+ 10843 11033
+ 64 11352
+ 10906 11353
+ 10866 11035
+ 3139 11355
+ 11277 11356
= 11357 1
+ 10847 3149
+ 10844 11359
+ 10843 11360
+ 64 11361
+ 5 11362
+ 10871 10867
+ 10868 11364
+ 10866 11365
+ 3139 11366
+ 17 11367
= 11368 1
+ 5 11361
+ 64 11370
+ 17 11366
+ 3139 11372
= 11373 3148
= 11372 1
+ 5 11360
+ 10843 11376
+ 17 11365
+ 10866 11378
= 11379 10889
= 11378 1
+ 5 11359
+ 10844 11382
+ 17 11364
+ 10868 11384
= 11385 10896
+ 17 10903
+ 10871 25
= 11387 11388
spec 10465 10847 10466
spec 11389 3149 11390
refl 11383
law 11392
subst 11386 11382 11272 11391 11393
+ 17 10896
+ 10868 25
= 11395 11396
spec 10465 10844 10466
spec 11397 11359 11398
subst 11381 11383 11273 11394 11399
refl 11377
law 11401
subst 11380 11376 11273 11400 11402
+ 17 10889
+ 10866 25
= 11404 11405
spec 10465 10843 10466
spec 11406 11360 11407
subst 11375 11377 11274 11403 11408
refl 11371
law 11410
subst 11374 11370 11274 11409 11411
+ 17 3148
+ 3139 25
= 11413 11414
spec 10465 64 10466
spec 11415 11361 11416
subst 11369 11371 11275 11412 11417
+ 3149 11353
+ 5 11419
+ 10867 11356
+ 17 11421
= 11422 25
= 11421 1
+ 3149 11352
+ 64 11425
+ 10867 11355
+ 3139 11427
= 11428 3148
= 11427 1
+ 3149 11033
+ 10843 11431
+ 10867 11035
+ 10866 11433
= 11434 10889
= 11433 1
+ 3149 10847
+ 10844 11437
+ 10867 10871
+ 10868 11439
= 11440 10896
spec 10922 10847 10923
refl 11438
law 11443
subst 11441 11437 11359 11442 11444
+ 10867 10896
+ 10868 10920
= 11446 11447
+ 10045 8
+ 10045 1
+ 5 11450
= 11449 11451
all 11452
spec 34 3149 1382
spec 11453 10844 11454
spec 11448 10847 11455
subst 11436 11438 11360 11445 11456
refl 11432
law 11458
subst 11435 11431 11360 11457 11459
+ 10867 10889
+ 10866 10920
= 11461 11462
spec 11453 10843 11454
spec 11463 11033 11464
subst 11430 11432 11361 11460 11465
refl 11426
law 11467
subst 11429 11425 11361 11466 11468
+ 10867 3148
+ 3139 10920
= 11470 11471
spec 11453 64 11454
spec 11472 11352 11473
subst 11424 11426 11362 11469 11474
refl 11420
law 11476
subst 11423 11419 11362 11475 11477
+ 11277 1
+ 17 10920
= 11479 11480
spec 10122 3149 10123
spec 11481 11353 11482
subst 11358 11420 11363 11478 11483
subst 11358 11363 11275 11418 11484
* 51 10906
* 11344 10906
+ 11486 11487
* 51 11277
* 11348 11277
+ 11489 11490
= 11491 1
+ 10906 11487
+ 11277 11490
= 11494 11479
= 11490 1
+ 10843 10847
+ 11228 11497
+ 10866 10871
+ 11230 11499
= 11500 1
+ 10844 11497
+ 64 11502
+ 10868 11499
+ 3139 11504
= 11505 3148
+ 10868 10889
+ 10866 10896
= 11507 11508
+ 10963 1
+ 5 11510
= 10966 11511
all 11512
spec 34 10844 1382
spec 11513 10843 11514
spec 11509 10847 11515
refl 11503
law 11517
subst 11506 11502 11352 11516 11518
spec 11233 11497 11234
subst 11501 11503 11353 11519 11520
* 2715 10906
+ 11238 11522
* 5 11277
* 11347 11277
+ 11524 11525
= 11526 1
+ 11228 11522
+ 11230 11525
= 11529 11231
= 11525 1
* 2715 5
* 2715 3149
+ 11532 11533
* 11347 17
* 11347 10867
+ 11535 11536
= 11537 1
+ 10843 11533
+ 10866 11536
= 11540 10889
= 11536 1
* 112 3149
* 1 11543
* 127 10867
* 5 11545
= 11546 59
= 11545 1
* 348 112
* 1203 127
= 11550 10710
refl 11549
law 11552
subst 11551 348 3149 11249 11553
= 1 11550
* 1203 1
* 127 238
= 11556 11557
all 10730
spec 86 112 1382
spec 11559 17 11560
spec 11558 112 11561
subst 11555 11549 11543 11562 11553
subst 11548 11549 11077 11554 11563
subst 11548 11077 10846 11091 11564
refl 11544
law 11566
subst 11547 11543 10846 11565 11567
* 11347 1
* 5 2773
= 11569 11570
spec 85 112 10715
spec 11571 3149 11572
subst 11542 11544 10847 11568 11573
refl 11539
law 11575
subst 11541 11533 10847 11574 11576
+ 1 11536
= 11537 11578
= 11535 1
* 1 148
* 5 146
= 11582 59
spec 11247 5 11248
refl 11581
law 11585
subst 11583 148 2698 11584 11586
spec 11571 5 11572
subst 11580 11581 10843 11587 11588
refl 11534
law 11590
subst 11579 11532 10843 11589 11591
subst 11538 11539 11497 11577 11592
* 11347 25
+ 11535 11569
= 11594 11595
* 17 364
* 11597 8
* 11597 5
* 11597 1
+ 11599 11600
= 11598 11601
all 11602
spec 74 2715 1382
spec 11603 5 11604
spec 11596 3149 11605
subst 11531 11534 11497 11593 11606
refl 11528
law 11608
subst 11530 11522 11497 11607 11609
+ 1 11525
= 11526 11611
refl 11523
law 11613
subst 11612 11238 11228 11243 11614
subst 11527 11528 11498 11610 11615
* 11348 1
+ 59 11569
= 11617 11618
spec 79 2715 10293
spec 11619 10906 11620
subst 11496 11523 11498 11616 11621
subst 11496 11498 11353 11521 11622
refl 11493
law 11624
subst 11495 11487 11353 11623 11625
+ 1 11490
= 11491 11627
= 11489 1
* 51 3149
+ 717 11630
* 51 10867
+ 2695 11632
= 11633 1
+ 5 11630
+ 17 11632
= 11636 25
spec 56 3149 1382
refl 11635
law 11639
subst 11637 11630 3149 11638 11640
+ 1 11632
= 11633 11642
spec 56 5 1382
refl 11631
law 11645
subst 11643 717 5 11644 11646
subst 11634 11635 10906 11641 11647
* 51 25
+ 2695 55
= 11649 11650
* 51 8
+ 717 55
= 11652 11653
all 11654
spec 74 51 1382
spec 11655 5 11656
spec 11651 3149 11657
subst 11629 11631 10906 11648 11658
refl 11488
law 11660
subst 11628 11486 10906 11659 11661
subst 11492 11493 11354 11626 11662
* 11349 1
+ 55 11617
= 11664 11665
spec 2709 11344 2710
spec 11666 10906 11667
subst 11351 11488 11354 11663 11668
subst 11351 11354 11275 11485 11669
* 11345 445
* 11349 1204
= 11672 11664
refl 11671
law 11674
subst 11673 445 10906 11253 11675
* 1 1204
= 10840 11677
= 666 1
+ 11344 51
+ 11348 51
= 11681 1
+ 51 2715
+ 1 11683
+ 5 216
+ 51 8
= 11685 11686
spec 34 1 1382
spec 33 51 11688
spec 11687 2715 11689
+ 2715 51
+ 1 11691
+ 11347 51
+ 5 11693
= 11694 8
+ 11347 1
+ 1 11347
= 11696 11697
spec 15 2715 1382
spec 11698 51 11699
refl 11692
law 11701
subst 11695 11691 11683 11700 11702
+ 11348 1
+ 5 11696
= 11704 11705
spec 22 2715 10165
spec 11706 51 11707
subst 11682 11692 11684 11703 11708
subst 11682 11684 11345 11690 11709
s 11344
= 1 11681
+ 11344 0
s 11713
+ 11348 0
s 11715
= 11716 193
add0 11344
law 11718
refl 11714
law 11720
subst 11717 11713 11344 11719 11721
addS 11344 0
law 11723
subst 11682 11714 11711 11722 11724
refl 11680
law 11726
subst 11712 11680 11711 11725 11727
= 666 193
= 568 1
* 11008 1
* 10362 5
= 11732 1
+ 55 238
+ 717 1213
= 11735 1
+ 1 238
+ 5 1213
= 11738 8
spec 11247 1 11248
refl 11737
law 11741
subst 11739 238 2715 11740 11742
+ 1 1213
= 11735 11744
refl 11734
law 11746
subst 11745 55 1 10775 11747
subst 11736 11737 11344 11743 11748
* 10362 1
+ 55 2773
= 11750 11751
spec 2709 112 2710
spec 11752 1 11753
subst 11733 11734 11344 11749 11754
= 568 64
refl 288
law 11757
subst 11756 283 11008 11221 11758
subst 11730 11731 11344 11755 11759
refl 444
law 11761
subst 11729 288 11344 11760 11762
subst 11679 11711 11680 11728 11763
subst 11679 11680 11345 11710 11764
refl 446
law 11766
subst 11678 444 11345 11765 11767
subst 11343 11671 11346 11676 11768
subst 11343 11346 11275 11670 11769
refl 447
law 11771
subst 11342 446 11275 11770 11772
subst 10842 11276 10853 11341 11773
subst 10842 10853 451 11271 11774
gen 11775
gen 11776
gen 11777
gen 11778
mp 456 10839 11779
intro 11780
imp 423 9590
all 11782
imp 11783 89
all 11784
imp 11785 89
imp 204 11786
all 11787
spec 11787 1 1382
spec 92 1 1382
mp 92 11789 11790
intro 11791
imp 287 9590
all 11793
imp 11794 89
all 11795
imp 11796 89
imp 379 11797
imp 11787 11798
all 11799
= 7 0
imp 11801 89
all 11802
imp 11803 89
imp 11804 434
all 11805
imp 11806 89
all 11807
imp 11808 89
imp 97 11809
ind 11787
s 1315
* 11812 1
* 303 0
s 11814
= 11813 11815
imp 11816 89
all 11817
imp 11818 89
imp 11804 11819
all 11820
spec 11807 0 1382
spec 181 1 1382
imp 97 186
imp 735 11824
= 665 17
imp 11826 89
all 11827
imp 11828 89
imp 108 3065
imp 11829 11830
all 11831
spec 125 193 1382
spec 11832 0 11833
spec 11825 1 11834
mp 11804 11835 1382
mp 97 11836 4122
mp 180 11823 11837
intro 11838
dne 11839
intro 11840
gen 11841
mp 11821 11822 11842
intro 11843
intro 11844
mp 11810 11811 11845
spec 8816 5 8817
mp 102 11847 8819
mp 379 11848 1382
mp 204 1382 11849
* 8304 17
s 11851
= 9599 11852
imp 11853 89
all 11854
imp 11855 89
imp 4278 11856
all 11857
imp 11858 89
all 11859
imp 11860 89
* 384 5
= 11862 9793
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
* 514 5
= 11869 9804
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 1236 11876
imp 2793 11877
imp 8303 11878
imp 1461 11879
imp 3901 8348
imp 229 11881
all 11882
* 685 5
s 9829
= 11884 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 379 11892
imp 1708 11893
imp 11883 11894
imp 1515 11895
all 11896
= 59 690
imp 11898 89
all 11899
imp 11900 89
imp 363 11901
imp 229 11902
all 11903
* 839 5
* 7303 1
s 11906
= 11905 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 379 11914
imp 375 11915
imp 11904 11916
imp 1576 11917
all 11918
all 11919
spec 400 112 1382
spec 11920 17 11921
spec 11897 17 11922
spec 11880 5 11923
mp 359 11924 1382
mp 371 11925 1382
mp 2916 11926 2953
mp 861 11927 1382
* 9933 17
s 11929
= 9960 11930
imp 11931 89
all 11932
imp 11933 89
imp 4293 11934
all 11935
imp 11936 89
all 11937
imp 11938 89
= 7 912
imp 11940 89
all 11941
imp 11942 89
* 8568 1
* 8599 17
s 11945
= 11944 11946
imp 11947 89
all 11948
imp 11949 89
imp 11943 11950
all 11951
imp 11952 89
all 11953
imp 11954 89
* 127 11930
+ 11956 17
* 9933 11957
s 11958
= 9960 11959
imp 11960 89
all 11961
imp 11962 89
imp 4293 11963
all 11964
* 17 9793
+ 11966 1
spec 11953 11967 1382
* 839 1
= 11969 5
imp 11970 89
all 11971
imp 11972 89
s 10037
* 9648 11974
* 112 11974
+ 11976 5
* 8304 11977
s 11978
= 1 11959
* 9933 1
s 11981
* 127 11982
+ 11983 1
* 9933 11984
s 11985
* 9935 11982
= 11986 11987
* 8599 1
s 11989
* 5 11990
+ 11991 1
* 8599 11992
s 11993
* 8599 5
s 11995
* 11996 11990
= 11994 11997
all 11998
spec 411 8304 1382
spec 11999 112 12000
spec 11988 5 12001
refl 11979
law 12003
subst 11980 11979 11975 12002 12004
imp 1710 89
* 9935 11930
= 9960 12007
imp 12008 89
all 12009
imp 12010 89
* 8599 364
s 12012
= 11969 12013
imp 12014 89
all 12015
imp 12016 89
* 12013 5
= 11969 12018
imp 12019 89
all 12020
imp 12021 89
imp 12017 12022
= 9886 17
imp 12024 89
all 12025
imp 12026 89
= 9886 69
imp 12028 89
all 12029
imp 12030 89
imp 12027 12031
all 12032
* 193 512
s 12034
spec 249 12035 1382
spec 12033 9648 12036
spec 12023 11974 12037
= 11944 12013
imp 12039 89
all 12040
imp 12041 89
imp 1467 12042
spec 12043 1 1382
spec 209 127 9540
spec 252 1 1382
spec 251 127 12046
mp 4293 12047 1382
mp 7755 12045 12048
mp 12006 12049 1382
mp 1212 12044 12050
mp 9964 12038 12051
mp 12011 1382 12052
intro 12053
* 8599 112
s 12055
* 12013 12056
= 11944 12057
imp 12058 89
all 12059
imp 12060 89
subst 1133 1 127 1382 1769
* 912 690
s 12063
* 12064 1
= 12065 5
imp 12066 89
all 12067
imp 12068 89
* 11974 9648
= 1 12007
* 9935 1
* 1 9935
= 12072 12073
spec 66 9648 1382
spec 12074 11974 12075
refl 11975
law 12077
subst 12071 11975 12070 12076 12078
* 7274 1
= 12080 11930
imp 12081 89
all 12082
imp 12083 89
= 12065 12056
imp 12085 89
all 12086
imp 12087 89
* 12056 5
= 12065 12089
imp 12090 89
all 12091
imp 12092 89
imp 12088 12093
* 1095 844
s 12095
* 12096 1
= 12097 17
imp 12098 89
all 12099
imp 12100 89
= 12097 69
imp 12102 89
all 12103
imp 12104 89
imp 12101 12105
all 12106
spec 249 7246 1382
spec 12107 11974 12108
spec 12094 9648 12109
* 7246 17
= 12111 11974
spec 12082 17 1382
mp 12112 12113 1382
intro 12114
mp 12084 12110 12115
subst 12069 12070 11975 12079 12116
subst 12061 127 1 12062 12117
mp 12011 1382 12118
intro 12119
mp 12006 12054 12120
intro 12121
dne 12122
subst 11973 11975 11979 12005 12123
intro 12124
gen 12125
mp 11965 11968 12126
intro 12127
mp 11955 1382 12128
intro 12129
gen 12130
mp 11865 1382 12131
intro 12132
dne 12133
mp 11939 1382 12134
intro 12135
gen 12136
mp 11868 11928 12137
intro 12138
dne 12139
mp 11861 1382 12140
intro 12141
gen 12142
mp 11785 11850 12143
intro 12144
dne 12145
intro 12146
intro 12147
gen 12148
mp 11800 11846 12149
mp 11788 11792 12150
intro 12151
intro 12152
gen 12153
gen 12154
mp 443 11781 12155
intro 12156
s 148
* 17 12158
+ 12159 5
* 112 12160
s 12161
= 12162 1
* 17 17
* 5 12164
* 1 12165
+ 2682 3139
+ 12166 12167
+ 51 12168
s 348
* 12170 12158
= 1 12171
= 12171 1
+ 51 3139
+ 51 2682
* 12174 12175
+ 51 3149
+ 51 2698
* 12177 12178
= 12179 1
+ 12166 3139
+ 12175 12181
* 5 10846
+ 12183 3149
+ 12178 12184
= 12185 1
+ 2682 12181
+ 51 12187
+ 2698 12184
+ 51 12189
= 12190 216
+ 12183 1
+ 2698 12192
+ 2698 1
+ 12183 12194
= 12193 12195
+ 10865 8
+ 10865 1
+ 5 12198
= 12197 12199
all 12200
spec 34 2682 1382
spec 12201 12166 12202
spec 12196 3139 12203
refl 12188
law 12205
subst 12191 12187 12168 12204 12206
+ 12178 1
+ 51 12194
= 12208 12209
+ 2687 1
= 12211 11686
all 12212
spec 23 51 1382
spec 12213 2682 12214
spec 12210 12181 12215
subst 12186 12188 12169 12207 12216
* 51 12175
* 3139 12175
+ 12218 12219
* 51 12178
* 3149 12178
+ 12221 12222
= 12223 1
+ 12175 12219
+ 12178 12222
= 12226 12208
= 12222 1
+ 3139 12166
spec 3152 12166 3153
* 3139 2682
+ 11149 12231
* 3149 51
* 3149 2698
+ 12233 12234
= 12235 1
+ 3139 12231
+ 3149 12234
= 12238 3150
= 12234 1
* 1 12164
* 5 12241
* 5 10845
* 17 12243
= 12244 1
* 64 12164
spec 11158 12164 11159
* 59 12164
* 69 10845
* 1 10845
= 12249 12250
= 70 2682
spec 66 5 1382
spec 12252 1 12253
refl 12248
law 12255
subst 12251 59 64 12254 12256
= 1 12249
* 148 1
* 112 59
= 12259 12260
all 12261
spec 86 5 1382
spec 12262 1 12263
spec 84 12164 12264
subst 12258 12248 12242 12265 12256
subst 12245 12248 12246 12257 12266
subst 12245 12246 12166 12247 12267
* 17 2682
* 5 12269
* 112 2698
* 17 12271
= 12272 70
= 12271 1
* 2682 17
* 2698 1
* 5 238
= 12276 12277
spec 85 17 10715
spec 12278 17 12279
* 70 17
* 148 112
= 12282 2715
refl 12281
law 12284
subst 12283 70 2682 2758 12285
= 1 12282
spec 11088 1 11089
spec 12261 17 12288
subst 12287 12281 12269 12289 12285
subst 12274 12281 12275 12286 12290
subst 12274 12275 12241 12280 12291
refl 12270
law 12293
subst 12273 12269 12241 12292 12294
* 17 238
= 11176 12296
spec 12262 17 12263
spec 12297 2682 12298
subst 12240 12270 12242 12295 12299
subst 12240 12242 12166 12268 12300
refl 12237
law 12302
subst 12239 12231 12166 12301 12303
+ 1 12234
= 12235 12305
spec 53 3139 1382
refl 12232
law 12308
subst 12306 11149 3139 12307 12309
subst 12236 12237 12229 12304 12310
* 3149 216
+ 12233 11176
= 12312 12313
* 10867 8
* 10867 5
+ 12316 11082
= 12315 12317
all 12318
spec 74 3139 1382
spec 12319 51 12320
spec 12314 2682 12321
subst 12228 12232 12229 12311 12322
subst 12228 12229 12181 12230 12323
refl 12225
law 12325
subst 12227 12219 12181 12324 12326
+ 1 12222
= 12223 12328
= 12221 1
* 51 51
* 51 2682
+ 12331 12332
* 51 2698
+ 12331 12334
= 12335 1
+ 51 12332
+ 51 12334
= 12338 216
spec 56 2682 1382
refl 12337
law 12341
subst 12339 12332 2682 12340 12342
+ 1 12334
= 12335 12344
spec 56 51 1382
refl 12333
law 12347
subst 12345 12331 51 12346 12348
subst 12336 12337 12175 12343 12349
* 51 216
+ 12331 55
= 12351 12352
spec 11655 51 11656
spec 12353 2682 12354
subst 12330 12333 12175 12350 12355
refl 12220
law 12357
subst 12329 12218 12175 12356 12358
subst 12224 12225 12182 12327 12359
* 12177 1
+ 55 11176
= 12361 12362
spec 2709 3139 2710
spec 12363 12175 12364
subst 12180 12220 12182 12360 12365
subst 12180 12182 12169 12217 12366
* 12174 402
* 12177 12158
= 12369 12361
= 12158 1
+ 2682 51
= 12194 2700
spec 15 2682 1382
spec 12373 51 12374
s 2682
+ 2698 51
= 1 12377
= 12377 1
+ 2682 0
s 12380
+ 2698 0
s 12382
= 12383 193
add0 2682
law 12385
refl 12381
law 12387
subst 12384 12380 2682 12386 12388
addS 2682 0
law 12390
subst 12379 12381 12376 12389 12391
refl 12372
law 12393
subst 12378 12372 12376 12392 12394
= 12158 193
refl 402
law 12397
subst 12396 70 2682 2758 12398
subst 12371 12376 12372 12395 12399
subst 12371 12372 12175 12375 12400
refl 12368
law 12402
subst 12370 402 12175 12401 12403
* 1 12158
= 12171 12405
= 12170 1
+ 3139 51
spec 3152 51 3153
s 3139
+ 3149 51
= 1 12411
= 12411 1
+ 3139 0
s 12414
+ 3149 0
s 12416
= 12417 193
add0 3139
law 12419
refl 12415
law 12421
subst 12418 12414 3139 12420 12422
addS 3139 0
law 12424
subst 12413 12415 12410 12423 12425
refl 12408
law 12427
subst 12412 12408 12410 12426 12428
= 12170 193
refl 407
law 12431
subst 12430 69 3139 3143 12432
subst 12407 12410 12408 12429 12433
subst 12407 12408 12174 12409 12434
refl 408
law 12436
subst 12406 407 12174 12435 12437
subst 12173 12368 12176 12404 12438
subst 12173 12176 12169 12367 12439
subst 12172 408 12169 12440 12437
+ 12168 51
+ 2698 3149
+ 12183 12443
+ 12444 51
= 12445 1
+ 51 12167
+ 12166 12447
+ 12183 216
+ 51 12192
= 12449 12450
* 17 10870
+ 12452 8
+ 12452 1
+ 5 12454
= 12453 12455
all 12456
spec 34 12166 1382
spec 12457 51 12458
spec 12451 12167 12459
+ 12167 51
+ 12166 12461
+ 12443 51
+ 12183 12463
= 12464 12192
= 12463 1
+ 2682 12174
+ 2698 216
= 12468 12209
spec 12201 51 12202
spec 12469 3139 12470
+ 2682 12408
+ 2698 12411
= 12473 12194
refl 12472
law 12475
subst 12474 12408 12174 12409 12476
+ 12443 1
+ 2698 3150
= 12478 12479
+ 10865 5
+ 12481 1
= 12482 12197
all 12483
spec 23 2682 1382
spec 12484 3139 12485
spec 12480 51 12486
subst 12466 12472 12467 12477 12487
subst 12466 12467 12447 12471 12488
refl 12462
law 12490
subst 12465 12461 12447 12489 12491
+ 12444 1
+ 12183 12478
= 12493 12494
+ 12452 5
+ 12496 1
= 12497 12453
all 12498
spec 23 12166 1382
spec 12499 12167 12500
spec 12495 51 12501
subst 12446 12462 12448 12492 12502
subst 12446 12448 12169 12460 12503
s 12168
= 1 12445
+ 12168 0
s 12507
+ 12444 0
s 12509
= 12510 193
add0 12168
law 12512
refl 12508
law 12514
subst 12511 12507 12168 12513 12515
addS 12168 0
law 12517
subst 12446 12508 12505 12516 12518
refl 12442
law 12520
subst 12506 12442 12505 12519 12521
= 12162 193
= 12161 1
* 1 3139
+ 12525 5
+ 1 12526
* 17 12527
* 5 3149
+ 12529 17
+ 5 12530
* 112 12531
= 12532 1
* 17 12526
+ 70 12534
* 112 12530
+ 148 12536
= 12537 1
+ 2682 12534
+ 2698 12536
= 12540 12194
= 12536 1
* 17 12525
+ 12543 69
* 112 12529
+ 12545 348
= 12546 1
+ 12166 69
+ 12183 348
= 12549 12192
refl 12548
law 12551
subst 12550 69 3139 3143 12552
= 12546 3263
= 12545 1
* 17 3139
* 1 12556
* 5 11543
= 12558 59
= 11543 1
* 3139 17
spec 12297 17 12298
* 69 17
= 11549 2715
refl 12563
law 12565
subst 12564 69 3139 3143 12566
= 1 11549
* 348 1
* 112 70
= 12569 12570
spec 11088 5 11089
spec 12571 17 12572
subst 12568 12563 12556 12573 12566
subst 12560 12563 12561 12567 12574
subst 12560 12561 12165 12562 12575
refl 12557
law 12577
subst 12559 12556 12165 12576 12578
* 2682 3139
spec 12278 3139 12279
* 70 3139
* 148 3149
= 12583 10844
refl 12582
law 12585
subst 12584 70 2682 2758 12586
= 1 12583
spec 12261 3139 12288
subst 12588 12582 12543 12589 12586
subst 12555 12582 12580 12587 12590
subst 12555 12580 12557 12581 12591
subst 12555 12557 12166 12579 12592
refl 12544
law 12594
subst 12554 12543 12166 12593 12595
subst 12547 12548 12181 12553 12596
+ 12529 1
* 112 12598
+ 12545 238
= 12599 12600
spec 2776 12525 2777
spec 12601 5 12602
subst 12542 12544 12181 12597 12603
refl 12539
law 12605
subst 12541 12534 12181 12604 12606
+ 1 12536
= 12537 12608
refl 12535
law 12610
subst 12609 70 2682 2758 12611
subst 12538 12539 12187 12607 12612
spec 2776 1 2777
spec 10231 12526 12614
subst 12533 12535 12187 12613 12615
subst 12533 12187 12168 12204 12616
= 12161 238
= 12160 1
+ 12526 1
+ 12530 5
= 12621 1
+ 12525 13
+ 12529 8
+ 5 12598
= 12624 12625
* 17 10867
+ 12627 8
+ 12627 1
+ 5 12629
= 12628 12630
all 12631
spec 34 12525 1382
spec 12632 1 12633
spec 12626 5 12634
+ 12525 8
+ 12529 18
= 12637 12598
refl 12636
law 12639
subst 12638 8 13 10423 12640
+ 12530 1
+ 12529 25
= 12642 12643
+ 12627 5
+ 12645 1
= 12646 12628
all 12647
spec 23 12525 1382
spec 12648 5 12649
spec 12644 1 12650
subst 12622 12636 12623 12641 12651
subst 12622 12623 12527 12635 12652
= 12160 13
= 12159 1
* 5 12175
* 17 12178
= 12657 1
+ 5 12525
spec 3274 12525 3275
* 5 2682
+ 10216 12661
* 17 2698
+ 2748 12663
= 12664 1
+ 5 12661
+ 17 12663
= 12667 25
= 12663 1
* 64 17
spec 11158 17 11159
* 59 17
* 69 112
= 12673 2715
refl 12672
law 12675
subst 12674 59 64 12254 12676
= 1 12673
spec 84 17 12264
subst 12678 12672 12661 12679 12676
subst 12669 12672 12670 12677 12680
subst 12669 12670 12525 12671 12681
refl 12666
law 12683
subst 12668 12661 12525 12682 12684
+ 1 12663
= 12664 12686
refl 12662
law 12688
subst 12687 10216 5 10241 12689
subst 12665 12666 12659 12685 12690
spec 10246 2682 10247
subst 12658 12662 12659 12691 12692
subst 12658 12659 12526 12660 12693
= 12159 70
refl 403
law 12696
subst 12695 402 12175 12401 12697
subst 12655 12656 12526 12694 12698
refl 404
law 12700
subst 12654 403 12526 12699 12701
subst 12619 12620 12527 12653 12702
refl 405
law 12704
subst 12618 404 12527 12703 12705
subst 12524 12528 12168 12617 12706
refl 406
law 12708
subst 12523 405 12168 12707 12709
subst 12163 12505 12442 12522 12710
subst 12163 12442 12169 12504 12711
subst 12163 12169 408 12441 12712
gen 12713
gen 12714
gen 12715
mp 412 12157 12716
intro 12717
* 6375 5
* 7246 1
s 12720
= 12719 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
= 58 364
imp 12729 89
all 12730
spec 8302 193 1382
spec 220 1 1382
mp 220 12732 12733
imp 635 186
imp 3216 12735
spec 11832 17 11833
spec 12736 112 12737
+ 193 5
= 12739 17
spec 421 5 1382
+ 6 17
= 12742 1
+ 51 13
+ 168 5
= 1 12745
= 12745 1
+ 3251 5
= 12748 1
+ 51 18
= 12750 216
refl 11686
law 12752
subst 12751 8 13 10423 12753
+ 3251 1
+ 51 25
= 12755 12756
spec 12213 5 12214
spec 12757 1 12758
subst 12749 11686 12744 12754 12759
= 12745 13
refl 7
law 12762
subst 12761 6 2687 3294 12763
subst 12747 12211 12744 12760 12764
subst 12746 7 12744 12765 12763
+ 216 5
spec 12213 1 12214
spec 12212 5 12768
= 12742 42
refl 12739
law 12771
subst 12770 193 216 2739 12772
subst 12743 12767 12744 12769 12773
subst 12743 12744 7 12766 12774
subst 12743 7 17 1382 12775
mp 12740 12741 12776
intro 12777
mp 423 12738 12778
mp 1698 12779 1382
mp 1236 12734 12780
* 8447 5
s 12080
= 12782 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
* 6375 1
* 6374 6374
* 6374 12792
s 12793
= 12791 12794
imp 12795 89
all 12796
= 216 6374
imp 12798 89
all 12799
imp 12800 89
spec 346 380 1382
= 216 568
imp 12803 89
all 12804
imp 12805 89
imp 229 12806
imp 3846 12807
spec 236 168 1382
spec 12808 364 12809
mp 3842 12810 9771
mp 1515 12811 1382
mp 12801 12802 12812
* 563 690
s 12814
* 12815 5
s 12065
= 12816 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
* 561 17
* 561 8446
* 12825 12826
+ 12827 5
* 8447 12828
= 12829 12783
imp 12830 89
all 12831
imp 12832 89
* 283 6374
* 3936 12834
+ 12835 1
spec 12822 12836 1382
* 6375 12836
* 7246 12835
s 12839
= 12838 12840
spec 12831 12835 1382
= 12829 1
* 6375 12835
+ 12844 12791
* 8447 12827
+ 12846 12782
= 12847 1
+ 12844 12794
* 8446 8446
* 8446 12850
s 12851
+ 12846 12852
= 12853 1
* 513 12835
s 12855
+ 12844 12856
* 4789 12827
s 12858
+ 12846 12859
= 12860 1
+ 6375 513
* 12862 12835
s 12863
+ 8447 4789
* 12865 12827
s 12866
* 1 12827
s 12868
= 12867 12869
= 1 7274
= 7274 1
+ 283 168
* 12873 512
s 12874
+ 561 283
* 12876 519
s 12877
= 12878 1
+ 6374 513
s 12880
= 1 12865
+ 8447 1
+ 8446 1
s 12884
= 12883 12885
spec 11 6374 1382
spec 12886 513 12887
refl 12862
law 12889
subst 12882 12862 12881 12888 12890
= 12878 193
* 12876 1
+ 571 288
= 12893 12894
+ 563 5
* 12896 1
+ 9036 59
= 12897 12898
all 12899
spec 80 283 1382
spec 12900 168 12901
spec 12895 512 12902
refl 12875
law 12904
subst 12892 12874 12880 12903 12905
subst 12879 12881 12862 12891 12906
* 1 519
s 12908
= 7274 12909
+ 283 17
s 12911
= 1 12876
addS 283 17
law 12914
refl 12873
law 12916
subst 12913 12873 12912 12915 12917
= 563 193
+ 561 112
= 1 12920
refl 12911
law 12922
subst 12921 12911 127 1382 12923
refl 561
law 12925
subst 12919 127 12911 12924 12926
subst 10386 12912 12873 12918 12927
refl 7246
law 12929
subst 12910 561 12873 12928 12930
subst 12872 12875 12862 12907 12931
subst 12871 7246 12862 12932 12930
refl 12864
law 12934
subst 12870 12862 7246 12933 12935
+ 12844 12855
s 12937
+ 12846 12858
s 12939
= 12940 193
= 1 12866
* 12865 1
* 8447 1
* 4789 1
+ 12944 12945
= 12943 12946
+ 12815 5
* 12948 1
* 12815 1
+ 12950 59
= 12949 12951
all 12952
spec 80 6375 1382
spec 12953 513 12954
spec 12947 12835 12955
refl 12863
law 12957
subst 12942 12863 12937 12956 12958
refl 12938
law 12960
subst 12941 12937 12863 12959 12961
addS 12844 12855
law 12963
subst 12861 12938 12864 12962 12964
subst 12861 12864 12840 12936 12965
+ 12846 193
= 12853 12967
= 1 12858
= 12858 1
* 168 3936
* 512 12834
* 12971 12972
* 519 12826
* 1 12974
= 12975 12851
* 283 12825
= 1 12977
= 12977 1
* 283 3922
* 283 17
* 561 12981
= 12982 571
refl 12980
law 12984
subst 12983 3922 512 1382 12985
+ 12529 2698
+ 3139 12987
+ 5 12988
= 1 12982
= 12982 1
+ 5 3139
* 11008 12992
* 10362 10848
= 12994 1
+ 12992 12987
+ 10848 1
+ 17 3150
= 12997 12998
spec 10122 3139 10123
spec 12999 12987 13000
* 51 12992
* 112 12992
+ 13002 13003
* 51 10848
* 127 10848
+ 13005 13006
= 13007 1
+ 12992 13003
+ 10848 13006
= 13010 12997
= 13006 1
+ 2698 12529
+ 1 10865
= 12198 13014
spec 15 2698 1382
spec 13015 12529 13016
* 112 3139
+ 148 13018
* 127 3149
+ 146 13020
= 13021 1
+ 2698 13018
+ 10865 13020
= 13024 12198
= 13020 1
* 5 348
* 17 1203
= 13028 70
refl 13027
law 13030
subst 13029 348 3149 11249 13031
* 2698 17
* 10865 1
* 17 2773
= 13034 13035
spec 12262 112 12263
spec 13036 17 13037
* 148 17
* 146 112
= 13040 2715
refl 13039
law 13042
subst 13041 148 2698 11584 13043
= 1 13040
* 146 1
* 127 70
= 13046 13047
spec 11559 5 11560
spec 13048 17 13049
subst 13045 13039 13018 13050 13043
subst 13026 13039 13033 13044 13051
subst 13026 13033 13027 13038 13052
subst 13026 13027 12529 13032 13053
refl 13023
law 13055
subst 13025 13018 12529 13054 13056
+ 1 13020
= 13021 13058
refl 13019
law 13060
subst 13059 148 2698 11584 13061
subst 13022 13023 13013 13057 13062
* 127 25
+ 146 2773
= 13064 13065
* 364 8
+ 1718 3489
= 13067 13068
all 13069
spec 74 112 1382
spec 13070 5 13071
spec 13066 3139 13072
subst 13012 13019 13013 13063 13073
subst 13012 13013 12987 13017 13074
refl 13009
law 13076
subst 13011 13003 12987 13075 13077
+ 1 13006
= 13007 13079
= 13005 1
* 51 3139
+ 717 13082
+ 2695 11630
= 13084 1
+ 5 13082
+ 17 11630
= 13087 25
spec 56 3139 1382
refl 13086
law 13090
subst 13088 13082 3139 13089 13091
+ 1 11630
= 13084 13093
refl 13083
law 13095
subst 13094 717 5 11644 13096
subst 13085 13086 12992 13092 13097
spec 11651 3139 11657
subst 13081 13083 12992 13098 13099
refl 13004
law 13101
subst 13080 13002 12992 13100 13102
subst 13008 13009 12996 13078 13103
spec 11752 12992 11753
subst 12995 13004 12996 13104 13105
subst 12995 12996 12989 13001 13106
* 11008 3922
* 10362 12981
= 13109 11750
= 12981 1
* 3251 5
* 11008 17
= 13113 1
+ 717 69
+ 2695 348
= 13116 1
+ 5 69
+ 17 348
= 13119 25
refl 13118
law 13121
subst 13120 69 3139 3143 13122
= 13116 3263
refl 13115
law 13125
subst 13124 717 5 11644 13126
subst 13117 13118 12992 13123 13127
= 11731 11734
spec 2709 17 2710
spec 13129 5 13130
subst 13114 13115 12992 13128 13131
= 12981 2682
spec 2692 51 2693
= 1 11203
= 11203 1
= 11208 193
add0 17
law 13138
refl 3281
law 13140
subst 13137 3280 17 13139 13141
addS 17 0
law 13143
subst 13136 3281 168 13142 13144
refl 3277
law 13146
subst 13135 3277 168 13145 13147
subst 2524 3277 3251 13134 13148
refl 3922
law 13150
subst 13133 168 3251 13149 13151
subst 13111 13112 12992 13132 13152
refl 13108
law 13154
subst 13110 3922 12992 13153 13155
* 1 12981
= 12982 13157
subst 13158 283 11008 11221 12985
subst 12991 13108 12993 13156 13159
subst 12991 12993 12989 13107 13160
subst 12990 12980 12989 13161 12985
+ 5 2698
* 3251 13163
+ 17 10865
* 11008 13165
= 13166 1
+ 3139 12529
+ 13163 13168
+ 3149 12627
+ 13165 13170
= 13171 1
+ 2698 13168
+ 5 13173
+ 10865 13170
+ 17 13175
= 13176 25
= 13175 1
+ 3139 13013
+ 10865 12627
+ 3149 13180
= 13181 3150
refl 13179
law 13183
subst 13182 13013 12987 13017 13184
+ 10865 3150
+ 3149 12198
= 13186 13187
+ 10979 8
+ 10979 1
+ 5 13190
= 13189 13191
all 13192
spec 34 2698 1382
spec 13193 3139 13194
spec 13188 12529 13195
subst 13178 13179 12988 13185 13196
refl 13174
law 13198
subst 13177 13173 12988 13197 13199
+ 13165 1
+ 17 12198
= 13201 13202
spec 10122 2698 10123
spec 13203 13168 13204
subst 13172 13174 12989 13200 13205
* 51 13163
* 17 13163
+ 13207 13208
* 51 13165
* 112 13165
+ 13210 13211
= 13212 1
+ 13163 13208
+ 13165 13211
= 13215 13201
= 13211 1
+ 69 12663
* 112 10865
+ 348 13219
= 13220 1
+ 3139 12663
+ 3149 13219
= 13223 3150
= 13219 1
* 3139 112
spec 12297 112 12298
* 348 127
= 13228 10710
refl 12673
law 13230
subst 13229 69 3139 3143 13231
= 1 13228
spec 12571 112 12572
subst 13233 12673 12663 13234 13231
subst 13225 12673 13226 13232 13235
subst 13225 13226 12529 13227 13236
refl 13222
law 13238
subst 13224 12663 12529 13237 13239
+ 1 13219
= 13220 13241
refl 13218
law 13243
subst 13242 69 3139 3143 13244
subst 13221 13222 13168 13240 13245
* 112 25
+ 348 238
= 13247 13248
spec 2776 5 2777
spec 13249 2698 13250
subst 13217 13218 13168 13246 13251
refl 13214
law 13253
subst 13216 13208 13168 13252 13254
+ 1 13211
= 13212 13256
= 13210 1
+ 717 12334
* 51 10865
+ 2695 13260
= 13261 1
+ 5 12334
+ 17 13260
= 13264 25
spec 56 2698 1382
refl 13263
law 13267
subst 13265 12334 2698 13266 13268
+ 1 13260
= 13261 13270
refl 13259
law 13272
subst 13271 717 5 11644 13273
subst 13262 13263 13163 13269 13274
spec 11651 2698 11657
subst 13258 13259 13163 13275 13276
refl 13209
law 13278
subst 13257 13207 13163 13277 13279
subst 13213 13214 13169 13255 13280
spec 13129 13163 13130
subst 13167 13209 13169 13281 13282
subst 13167 13169 12989 13206 13283
* 3251 3936
* 11008 12825
= 13286 11731
= 12825 1
* 11008 5
* 10362 17
= 13290 1
+ 717 148
+ 2695 146
= 13293 1
+ 5 148
+ 17 146
= 13296 25
refl 13295
law 13298
subst 13297 148 2698 11584 13299
+ 1 146
= 13293 13301
refl 13292
law 13303
subst 13302 717 5 11644 13304
subst 13294 13295 13163 13300 13305
spec 11752 5 11753
subst 13291 13292 13163 13306 13307
= 12825 2682
refl 3936
law 13310
subst 13309 283 11008 11221 13311
subst 13288 13289 13163 13308 13312
refl 13285
law 13314
subst 13287 3936 13163 13313 13315
* 1 12825
= 12977 13317
refl 12971
law 13319
subst 13318 168 3251 13149 13320
subst 12979 13285 13164 13316 13321
subst 12979 13164 12989 13284 13322
subst 12979 12989 12980 13162 13323
subst 12979 12980 6374 12986 13324
subst 12978 12971 6374 13325 13320
* 8446 1
= 13327 12851
= 1 12974
= 12974 1
* 512 283
* 13331 6374
* 519 561
* 13333 8446
* 1 8446
= 13334 13335
* 519 1
= 13337 12908
spec 66 512 1382
spec 13338 283 13339
refl 13332
law 13341
subst 13336 13331 6374 13340 13342
= 1 13334
* 13333 1
* 519 571
= 13345 13346
* 3721 1
* 690 59
= 13348 13349
all 13350
spec 86 512 1382
spec 13351 283 13352
spec 13347 6374 13353
subst 13344 13332 12972 13354 13342
subst 13330 13332 12792 13343 13355
refl 12972
law 13357
subst 13329 12972 12792 13356 13358
refl 12793
law 13360
subst 13328 12792 12972 13359 13361
subst 12976 6374 12971 13326 13362
* 12825 1
* 4789 13364
* 12977 13337
= 13365 13366
* 7231 59
* 690 1
* 568 13369
= 13368 13370
all 13371
* 5214 59
* 1015 70
= 13373 13374
all 13375
all 13376
spec 354 168 1382
spec 13377 512 13378
spec 13372 3936 13379
spec 13367 12834 13380
subst 12970 12973 12793 13363 13381
refl 12855
law 13383
subst 12969 12855 12793 13382 13384
refl 12849
law 13386
subst 12968 12793 12855 13385 13387
subst 12854 12857 12840 12966 13388
+ 12846 1
= 12847 13390
refl 12845
law 13392
subst 13391 12791 12794 1382 13393
subst 12848 12849 12840 13389 13394
+ 12827 1
* 8447 13396
+ 12846 12944
= 13397 13398
* 12815 8
+ 12816 12950
= 13400 13401
all 13402
spec 74 6375 1382
spec 13403 12835 13404
spec 13399 1 13405
subst 12843 12845 12840 13395 13406
mp 12841 12842 13407
intro 13408
mp 12833 12837 13409
intro 13410
mp 12824 1382 13411
intro 13412
gen 13413
mp 12797 12813 13414
intro 13415
dne 13416
mp 12790 1382 13417
intro 13418
gen 13419
mp 12731 12781 13420
intro 13421
dne 13422
mp 12728 1382 13423
intro 13424
gen 13425
mp 378 1382 13426
intro 13427
dne 13428
intro 13429
intro 13430
intro 13431
intro 13432
gen 13433
gen 13434
gen 13435
gen 13436
mp 401 12718 13437
intro 13438
* 1203 69
= 13440 1
* 112 83
* 112 69
* 127 13443
= 13444 1
* 112 11157
* 146 148
= 1 13447
spec 13048 70 13049
refl 350
law 13450
subst 13448 350 13446 13449 13451
= 13444 2773
= 13443 1
* 17 148
= 1 13455
= 13455 1
= 13455 70
refl 11157
law 13459
subst 13458 70 2682 2758 13460
subst 13457 12661 12525 12682 13461
subst 13456 11157 12525 13462 13460
* 17 64
= 13018 1
* 1 69
= 13027 59
refl 13466
law 13468
subst 13467 69 3139 3143 13469
* 2682 5
spec 12278 5 12279
* 70 5
= 13039 2682
refl 13473
law 13475
subst 13474 70 2682 2758 13476
= 1 13039
spec 12261 5 12288
subst 13478 13473 13464 13479 13476
subst 13465 13473 13471 13477 13480
subst 13465 13471 13466 13472 13481
subst 13465 13466 12525 13470 13482
= 13443 238
refl 83
law 13485
subst 13484 59 64 12254 13486
subst 13454 13464 12525 13483 13487
subst 13454 12525 11157 13463 13488
refl 13442
law 13490
subst 13453 83 11157 13489 13491
subst 13445 13446 350 13452 13492
spec 11558 59 11561
subst 13441 13442 350 13493 13494
gen 13495
gen 13496
gen 13497
gen 13498
mp 355 13439 13499
intro 13500
* 17 12164
s 13502
= 3925 13503
imp 13504 89
all 13505
imp 13506 89
s 59
* 6 13508
= 13509 341
spec 13505 13508 1382
s 64
* 193 13512
* 1 1
* 1 13514
s 13515
= 13513 13516
* 6 5
s 13518
* 741 13519
= 13520 1
+ 13514 13515
+ 13514 13522
+ 13514 13523
+ 1 13524
+ 1 13525
+ 1 13526
+ 51 13527
+ 51 13528
* 193 193
* 193 13530
s 13531
* 6 6
* 6 13533
s 13534
= 1 13535
= 13535 1
+ 13528 51
+ 339 340
+ 339 13539
+ 339 13540
+ 5 13541
+ 5 13542
+ 5 13543
+ 51 13544
+ 13545 51
= 13546 1
+ 13527 51
+ 51 13548
+ 13544 51
+ 51 13550
= 13551 216
= 13550 1
+ 51 13526
+ 1 13554
spec 11687 13526 11689
+ 13526 51
+ 1 13557
+ 13543 51
+ 5 13559
= 13560 8
= 13559 1
+ 51 13525
+ 1 13563
spec 11687 13525 11689
+ 13525 51
+ 1 13566
+ 13542 51
+ 5 13568
= 13569 8
= 13568 1
+ 51 13524
+ 1 13572
spec 11687 13524 11689
+ 13524 51
+ 1 13575
+ 13541 51
+ 5 13577
= 13578 8
= 13577 1
+ 51 13523
+ 13514 13581
+ 339 216
+ 339 1
+ 51 13584
= 13583 13585
+ 12164 8
+ 12164 1
+ 5 13588
= 13587 13589
all 13590
spec 34 13514 1382
spec 13591 51 13592
spec 13586 13523 13593
+ 13523 51
+ 13514 13595
+ 13540 51
+ 339 13597
= 13598 13584
= 13597 1
+ 51 13522
+ 13514 13601
spec 13586 13522 13593
+ 13522 51
+ 13514 13604
+ 13539 51
+ 339 13606
= 13607 13584
= 13606 1
+ 51 13515
+ 13514 13610
spec 13586 13515 13593
+ 13515 51
+ 13514 13613
+ 340 51
+ 339 13615
= 13616 13584
+ 340 1
+ 1 340
= 13618 13619
spec 15 13515 1382
spec 13620 51 13621
refl 13614
law 13623
subst 13617 13613 13610 13622 13624
+ 13539 1
+ 339 13618
= 13626 13627
+ 12164 5
+ 13629 1
= 13630 13587
all 13631
spec 23 13514 1382
spec 13632 13515 13633
spec 13628 51 13634
subst 13609 13614 13611 13625 13635
subst 13609 13611 13601 13612 13636
refl 13605
law 13638
subst 13608 13604 13601 13637 13639
+ 13540 1
+ 339 13626
= 13641 13642
spec 13632 13522 13633
spec 13643 51 13644
subst 13600 13605 13602 13640 13645
subst 13600 13602 13581 13603 13646
refl 13596
law 13648
subst 13599 13595 13581 13647 13649
+ 13541 1
+ 339 13641
= 13651 13652
spec 13632 13523 13633
spec 13653 51 13654
subst 13580 13596 13582 13650 13655
subst 13580 13582 13572 13594 13656
refl 13576
law 13658
subst 13579 13575 13572 13657 13659
+ 13542 1
+ 5 13651
= 13661 13662
spec 22 13524 10165
spec 13663 51 13664
subst 13571 13576 13573 13660 13665
subst 13571 13573 13563 13574 13666
refl 13567
law 13668
subst 13570 13566 13563 13667 13669
+ 13543 1
+ 5 13661
= 13671 13672
spec 22 13525 10165
spec 13673 51 13674
subst 13562 13567 13564 13670 13675
subst 13562 13564 13554 13565 13676
refl 13558
law 13678
subst 13561 13557 13554 13677 13679
+ 13544 1
+ 5 13671
= 13681 13682
spec 22 13526 10165
spec 13683 51 13684
subst 13553 13558 13555 13680 13685
subst 13553 13555 13528 13556 13686
refl 13549
law 13688
subst 13552 13548 13528 13687 13689
+ 13545 1
+ 51 13681
= 13691 13692
spec 12213 13527 12214
spec 13693 51 13694
subst 13547 13549 13529 13690 13695
s 13528
= 1 13546
+ 13528 0
s 13699
+ 13545 0
s 13701
= 13702 193
add0 13528
law 13704
refl 13700
law 13706
subst 13703 13699 13528 13705 13707
addS 13528 0
law 13709
subst 13547 13700 13697 13708 13710
refl 13538
law 13712
subst 13698 13538 13697 13711 13713
= 13535 193
= 13534 1
+ 1 13514
+ 1 13717
+ 51 13718
* 216 13719
+ 5 339
+ 5 13721
+ 51 13722
* 2687 13723
= 13724 1
+ 1 13523
+ 13719 13726
+ 5 13540
+ 13723 13728
= 13729 1
+ 13718 13726
+ 51 13731
+ 13722 13728
+ 51 13733
= 13734 216
= 13733 1
+ 13717 13726
+ 1 13737
+ 13721 13728
+ 5 13739
= 13740 8
= 13739 1
+ 13514 13726
+ 1 13743
+ 339 13728
+ 5 13745
= 13746 8
+ 339 8
+ 5 13584
= 13748 13749
spec 13591 1 13592
spec 13750 13523 13751
refl 13744
law 13753
subst 13747 13743 13525 13752 13754
+ 13721 1
= 13756 13749
spec 22 13514 10165
spec 13757 13726 13758
subst 13742 13744 13526 13755 13759
refl 13738
law 13761
subst 13741 13737 13526 13760 13762
+ 13722 1
+ 5 13756
= 13764 13765
spec 22 13717 10165
spec 13766 13726 13767
subst 13736 13738 13527 13763 13768
refl 13732
law 13770
subst 13735 13731 13527 13769 13771
+ 13723 1
+ 51 13764
= 13773 13774
spec 12213 13718 12214
spec 13775 13726 13776
subst 13730 13732 13528 13772 13777
* 51 13719
* 1 13719
+ 13779 13780
* 51 13723
* 5 13723
+ 13782 13783
= 13784 1
+ 13719 13780
+ 13723 13783
= 13787 13773
= 13783 1
* 1 13718
+ 52 13790
* 5 13722
+ 10216 13792
= 13793 1
+ 1 13790
+ 5 13792
= 13796 8
= 13792 1
* 1 13717
+ 13514 13799
* 5 13721
+ 339 13801
= 13802 13584
* 5 8
+ 339 59
= 13804 13805
spec 73 1 10267
spec 13806 13514 13807
refl 13800
law 13809
subst 13803 13799 13522 13808 13810
spec 13806 13717 13807
subst 13798 13800 13523 13811 13812
refl 13795
law 13814
subst 13797 13790 13523 13813 13815
+ 1 13792
= 13793 13817
refl 13791
law 13819
subst 13818 52 1 10275 13820
subst 13794 13795 13726 13816 13821
spec 10282 13718 10283
subst 13789 13791 13726 13822 13823
refl 13786
law 13825
subst 13788 13780 13726 13824 13826
+ 1 13783
= 13784 13828
= 13782 1
* 51 13718
+ 12331 13831
* 51 13722
+ 12331 13833
= 13834 1
+ 51 13831
+ 51 13833
= 13837 216
= 13833 1
* 51 13717
+ 55 13840
* 51 13721
+ 717 13842
= 13843 1
+ 1 13840
+ 5 13842
= 13846 8
= 13842 1
* 51 13514
+ 55 13849
* 51 339
+ 717 13851
= 13852 1
+ 1 13849
+ 5 13851
= 13855 8
spec 56 13514 1382
refl 13854
law 13858
subst 13856 13849 13514 13857 13859
+ 1 13851
= 13852 13861
refl 13850
law 13863
subst 13862 55 1 10775 13864
subst 13853 13854 13717 13860 13865
spec 11655 1 11656
spec 11654 13514 13867
subst 13848 13850 13717 13866 13868
refl 13845
law 13870
subst 13847 13840 13717 13869 13871
+ 1 13842
= 13843 13873
refl 13841
law 13875
subst 13874 55 1 10775 13876
subst 13844 13845 13718 13872 13877
spec 11654 13717 13867
subst 13839 13841 13718 13878 13879
refl 13836
law 13881
subst 13838 13831 13718 13880 13882
+ 1 13833
= 13834 13884
refl 13832
law 13886
subst 13885 12331 51 12346 13887
subst 13835 13836 13719 13883 13888
spec 12353 13718 12354
subst 13830 13832 13719 13889 13890
refl 13781
law 13892
subst 13829 13779 13719 13891 13893
subst 13785 13786 13727 13827 13894
spec 2708 13719 2711
subst 13725 13781 13727 13895 13896
subst 13725 13727 13528 13778 13897
* 216 13530
* 2687 13533
= 13900 2706
= 13533 1
* 216 216
* 2687 2687
= 13904 1
+ 216 13717
spec 12212 13717 12768
* 1 216
+ 12351 13908
* 51 2687
* 5 2687
+ 13910 13911
= 13912 1
+ 216 13908
+ 2687 13911
= 13915 12211
= 13911 1
+ 52 13514
+ 10216 339
+ 1 339
= 13919 13920
refl 13918
law 13922
subst 13921 52 1 10275 13923
spec 10282 1 10283
subst 13917 13918 13717 13924 13925
refl 13914
law 13927
subst 13916 13908 13717 13926 13928
+ 1 13911
= 13912 13930
= 13910 1
+ 12331 717
= 13933 1
+ 51 55
+ 51 717
= 13936 216
refl 13935
law 13938
subst 13937 55 1 10775 13939
+ 1 717
= 13933 13941
refl 12352
law 13943
subst 13942 12331 51 12346 13944
subst 13934 13935 216 13940 13945
spec 12353 1 12354
subst 13932 12352 216 13946 13947
refl 13909
law 13949
subst 13931 12351 216 13948 13950
subst 13913 13914 13906 13929 13951
spec 2708 216 2711
subst 13905 13909 13906 13952 13953
subst 13905 13906 13719 13907 13954
* 216 193
* 2687 6
= 13957 2706
refl 13956
law 13959
subst 13958 193 216 2739 13960
* 1 6
= 13533 13962
refl 13530
law 13964
subst 13963 193 216 2739 13965
subst 13902 13956 13903 13961 13966
subst 13902 13903 13719 13955 13967
refl 13899
law 13969
subst 13901 13530 13719 13968 13970
* 1 13533
= 13534 13972
refl 13531
law 13974
subst 13973 193 216 2739 13975
subst 13716 13899 13720 13971 13976
subst 13716 13720 13528 13898 13977
refl 13532
law 13979
subst 13715 13531 13528 13978 13980
subst 13537 13697 13538 13714 13981
subst 13537 13538 13529 13696 13982
subst 13536 13532 13529 13983 13980
+ 51 216
+ 51 13717
* 13985 13986
+ 51 2687
+ 51 13721
* 13988 13989
= 13990 1
+ 1 13726
+ 51 13992
+ 13986 13993
+ 5 13728
+ 51 13995
+ 13989 13996
= 13997 1
+ 13717 13993
+ 51 13999
+ 13721 13996
+ 51 14001
= 14002 216
= 14001 1
+ 13514 13993
+ 1 14005
+ 339 13996
+ 5 14007
= 14008 8
= 14007 1
+ 13514 13992
+ 51 14011
+ 339 13995
+ 51 14013
= 14014 216
= 14013 1
spec 13750 13726 13751
subst 14016 13744 13526 13755 14017
refl 14012
law 14019
subst 14015 14011 13526 14018 14020
spec 13586 13992 13593
subst 14010 14012 13554 14021 14022
refl 14006
law 14024
subst 14009 14005 13554 14023 14025
spec 13757 13993 13758
subst 14004 14006 13555 14026 14027
subst 14004 13555 13528 13556 14028
refl 14000
law 14030
subst 14003 13999 13528 14029 14031
+ 13989 1
+ 51 13756
= 14033 14034
spec 12213 13717 12214
spec 14035 13993 14036
subst 13998 14000 13529 14032 14037
* 51 13986
* 216 13986
+ 14039 14040
* 51 13989
* 2687 13989
+ 14042 14043
= 14044 1
+ 13986 14040
+ 13989 14043
= 14047 14033
= 14043 1
+ 1 13522
+ 13986 14050
+ 5 13539
+ 13989 14052
= 14053 1
+ 13717 14050
+ 51 14055
+ 13721 14052
+ 51 14057
= 14058 216
= 14057 1
+ 13514 14050
+ 1 14061
+ 339 14052
+ 5 14063
= 14064 8
spec 13750 13522 13751
refl 14062
law 14067
subst 14065 14061 13726 14066 14068
spec 13757 14050 13758
subst 14060 14062 13992 14069 14070
refl 14056
law 14072
subst 14059 14055 13992 14071 14073
spec 14035 14050 14036
subst 14054 14056 13993 14074 14075
* 1 13986
+ 14039 14077
* 5 13989
+ 14042 14079
= 14080 1
+ 13986 14077
+ 13989 14079
= 14083 14033
= 14079 1
+ 52 13799
+ 10216 13801
= 14087 1
+ 1 13799
+ 5 13801
= 14090 8
refl 14089
law 14092
subst 14091 13799 13522 13808 14093
+ 1 13801
= 14087 14095
refl 14086
law 14097
subst 14096 52 1 10275 14098
subst 14088 14089 14050 14094 14099
spec 10282 13717 10283
subst 14085 14086 14050 14100 14101
refl 14082
law 14103
subst 14084 14077 14050 14102 14104
+ 1 14079
= 14080 14106
= 14042 1
+ 12331 13840
+ 12331 13842
= 14110 1
+ 51 13840
+ 51 13842
= 14113 216
refl 14112
law 14115
subst 14114 13840 13717 13869 14116
= 14110 13873
refl 14109
law 14119
subst 14118 12331 51 12346 14120
subst 14111 14112 13986 14117 14121
spec 12353 13717 12354
subst 14108 14109 13986 14122 14123
refl 14078
law 14125
subst 14107 14039 13986 14124 14126
subst 14081 14082 14051 14105 14127
spec 2708 13986 2711
subst 14049 14078 14051 14128 14129
subst 14049 14051 13993 14076 14130
refl 14046
law 14132
subst 14048 14040 13993 14131 14133
+ 1 14043
= 14044 14135
refl 14041
law 14137
subst 14136 14039 13986 14124 14138
subst 14045 14046 13994 14134 14139
* 13988 1
+ 55 2706
= 14141 14142
spec 2709 216 2710
spec 14143 13986 14144
subst 13991 14041 13994 14140 14145
subst 13991 13994 13529 14038 14146
* 193 1
s 14148
* 13985 14149
* 13988 13519
= 14151 14141
= 13519 1
+ 13717 51
+ 13721 51
= 14155 1
+ 51 13514
+ 1 14157
spec 11687 13514 11689
+ 13514 51
+ 1 14160
+ 339 51
+ 5 14162
= 14163 8
= 13584 13920
spec 15 13514 1382
spec 14165 51 14166
refl 14161
law 14168
subst 14164 14160 14157 14167 14169
spec 13757 51 13758
subst 14156 14161 14158 14170 14171
subst 14156 14158 13986 14159 14172
s 13717
= 1 14155
+ 13717 0
s 14176
+ 13721 0
s 14178
= 14179 193
add0 13717
law 14181
refl 14177
law 14183
subst 14180 14176 13717 14182 14184
addS 13717 0
law 14186
subst 14156 14177 14174 14185 14187
refl 14154
law 14189
subst 14175 14154 14174 14188 14190
= 13519 193
= 13518 1
* 216 1
* 2687 5
= 14195 1
+ 55 13514
+ 717 339
= 14198 13920
refl 14197
law 14200
subst 14199 55 1 10775 14201
spec 2708 1 2711
subst 14196 14197 13717 14202 14203
= 13518 64
refl 14148
law 14206
subst 14205 193 216 2739 14207
subst 14193 14194 13717 14204 14208
refl 14149
law 14210
subst 14192 14148 13717 14209 14211
subst 14153 14174 14154 14191 14212
subst 14153 14154 13986 14173 14213
refl 14150
law 14215
subst 14152 14149 13986 14214 14216
* 1 13519
= 13520 14218
s 193
= 741 1
+ 216 51
+ 2687 51
= 14223 1
+ 51 2717
+ 51 2720
= 14226 216
refl 14225
law 14228
subst 14227 2717 216 2719 14229
spec 12212 51 12768
subst 14224 14225 13985 14230 14231
s 216
= 1 14223
+ 216 0
s 14235
+ 2687 0
s 14237
= 14238 193
add0 216
law 14240
refl 14236
law 14242
subst 14239 14235 216 14241 14243
addS 216 0
law 14245
subst 14224 14236 14233 14244 14246
refl 14222
law 14248
subst 14234 14222 14233 14247 14249
= 741 193
refl 14220
law 14252
subst 14251 193 216 2739 14253
subst 14221 14233 14222 14250 14254
subst 14221 14222 13985 14232 14255
* 14220 14149
refl 14257
law 14258
subst 14219 14220 13985 14256 14259
subst 13521 14150 13987 14217 14260
subst 13521 13987 13529 14147 14261
subst 13521 13529 13532 13984 14262
subst 13517 193 5 4258 14263
mp 13510 13511 14264
intro 14265
mp 13507 1382 14266
intro 14267
gen 14268
mp 196 4239 14269
intro 14270
dne 14271
intro 14272
gen 14273
mp 347 13501 14274
intro 14275
spec 198 1 1382
mp 192 14277 4184
intro 14278
gen 14279
mp 338 14276 14280
intro 14281
imp 316 89
all 14283
= 8837 17
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 616 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
* 193 5
spec 300 14295 1382
spec 14294 17 14296
imp 624 89
all 14298
imp 14299 89
spec 14298 1 1382
imp 8844 624
* 381 1
+ 14303 5
= 14304 512
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 6041 14309
imp 14310 89
imp 14311 6050
all 14312
= 309 519
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 307 14318
imp 14319 89
= 519 318
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 307 14325
imp 14326 89
imp 14320 14327
all 14328
all 14329
spec 329 112 1382
spec 14330 17 14331
spec 14313 5 14332
spec 14302 1 14333
mp 316 14334 1382
mp 325 14301 14335
intro 14336
mp 14300 1382 14337
intro 14338
gen 14339
mp 14284 14297 14340
intro 14341
dne 14342
gen 14343
gen 14344
gen 14345
mp 336 14282 14346
intro 14347
mp 315 1382 8983
intro 14349
dne 14350
mp 307 1382 14351
mp 313 1382 1382
intro 14353
intro 14354
mp 315 1382 14355
intro 14356
dne 14357
spec 464 1 1382
= 1 8996
subst 14360 309 127 1382 9004
subst 3902 309 318 9005 14361
mp 319 14359 14362
intro 14363
mp 466 1382 14364
intro 14365
gen 14366
mp 312 14358 14367
intro 14368
dne 14369
mp 322 14352 14370
intro 14371
intro 14372
gen 14373
gen 14374
gen 14375
gen 14376
mp 330 14348 14377
intro 14378
= 289 168
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 287 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 299 14389
all 14390
= 4263 0
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 4262 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
ind 299
+ 58 0
= 14403 0
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 220 14408
imp 14409 89
spec 14399 0 1382
mp 220 1382 12733
* 193 0
+ 14413 0
= 14414 0
spec 14405 0 1382
* 6 0
+ 14417 0
= 14418 1
mul0 193
law 14420
add0 14413
law 14422
subst 14419 14413 0 14421 14423
mp 14415 14416 14424
intro 14425
mp 14407 14412 14426
intro 14427
mp 14410 14411 14428
intro 14429
mp 14401 14402 14430
+ 571 5
= 14432 283
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 4278 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
mp 293 1382 1382
intro 14443
intro 14444
mp 295 1382 14445
intro 14446
dne 14447
+ 9036 5
= 14449 561
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 4293 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
= 6 283
imp 14460 89
= 6303 561
imp 14462 89
all 14463
imp 14464 89
+ 571 168
= 14466 283
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14465 14471
imp 14472 89
spec 14457 6 1382
imp 3273 89
= 955 5
imp 14476 89
all 14477
imp 14478 89
imp 14475 14479
imp 3065 14480
spec 210 6 1382
spec 14481 283 14482
mp 8209 14483 1382
mp 14461 14484 1382
mp 14465 1382 14485
+ 288 6
= 14487 168
spec 14468 1 1382
+ 568 168
= 14490 1
s 289
s 9026
= 14493 193
refl 14492
law 14495
subst 14494 289 17 1382 14496
addS 288 5
law 14498
subst 14491 14492 168 14497 14499
mp 14488 14489 14500
intro 14501
mp 14470 14486 14502
intro 14503
mp 14473 14474 14504
intro 14505
mp 14459 1382 14506
intro 14507
+ 571 0
= 14509 283
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 3846 14514
imp 14515 89
spec 14457 0 1382
spec 220 112 1382
mp 3846 1382 14518
* 283 193
+ 14520 0
= 14521 168
spec 14511 193 1382
+ 9447 0
= 14524 1
+ 288 283
= 9292 1
+ 64 1
+ 64 168
= 14528 14529
= 1 561
= 1 168
subst 14532 6 283 1382 5126
subst 14531 283 6 14533 3165
+ 58 6
refl 14535
law 14536
subst 14530 6 283 14534 14537
subst 14527 14487 168 14500 14538
mulS 283 1
law 14540
add0 14520
law 14542
subst 14525 14520 14526 14541 14543
subst 14525 14526 168 14539 14544
mp 14522 14523 14545
intro 14546
mp 14513 14519 14547
intro 14548
mp 14516 14517 14549
intro 14550
mp 14459 1382 14551
intro 14552
mp 14461 14508 14553
intro 14554
dne 14555
mp 14459 1382 14556
intro 14557
gen 14558
mp 292 14448 14559
intro 14560
dne 14561
intro 14562
mp 295 1382 9183
intro 14564
dne 14565
mp 287 14563 14566
mp 14442 1382 14567
intro 14568
gen 14569
mp 298 1382 14570
intro 14571
dne 14572
intro 14573
gen 14574
mp 14391 14431 14575
gen 14576
mp 301 14379 14577
intro 14578
= 8 283
imp 14580 89
all 14581
imp 14582 89
imp 14583 268
imp 229 14584
all 14585
imp 14586 272
imp 14587 89
imp 14588 89
imp 229 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 280 14594
all 14595
= 8 0
imp 14597 89
all 14598
imp 14599 89
imp 14600 268
imp 229 14601
all 14602
imp 14603 200
imp 14604 89
imp 14605 89
imp 229 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
ind 280
= 59 168
imp 14613 89
all 14614
imp 14615 89
imp 14600 14616
imp 229 14617
all 14618
imp 102 89
imp 14619 14620
imp 14621 89
imp 14622 89
imp 220 14623
imp 14624 89
spec 14609 193 1382
= 216 0
imp 14627 89
all 14628
imp 14629 89
spec 181 0 1382
spec 3851 1 3852
spec 3850 0 14632
mp 229 14633 1382
mp 14600 14634 1382
mp 14630 14631 14635
intro 14636
dne 14637
intro 14638
intro 14639
gen 14640
mp 14619 1382 14641
mp 102 14642 8819
intro 14643
mp 14622 14412 14644
intro 14645
mp 14625 14626 14646
intro 14647
mp 14611 14612 14648
imp 2523 268
imp 229 14650
all 14651
imp 635 89
imp 14652 14653
imp 14654 89
imp 14655 89
imp 229 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
* 5 168
= 216 14662
imp 14663 89
all 14664
imp 14665 89
* 17 283
= 59 14667
imp 14668 89
all 14669
imp 14670 89
imp 14583 14671
imp 229 14672
all 14673
= 113 14662
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
imp 14674 14679
imp 14680 89
imp 14681 89
imp 14666 14682
imp 14683 89
spec 14659 13962 1382
spec 236 1 1382
spec 235 6 14686
mp 229 14687 1382
spec 220 5 1382
mp 4204 14688 14689
mp 14666 1382 14690
imp 14532 89
= 70 112
imp 14693 89
all 14694
imp 14695 89
= 70 148
imp 14697 89
all 14698
imp 14699 89
imp 14696 14700
spec 249 1 1382
spec 248 5 14702
spec 14701 168 14703
imp 363 416
imp 229 14705
spec 14706 1 1382
mp 229 14707 1382
spec 251 17 12046
spec 209 168 9540
mp 14583 14710 1382
mp 14692 14711 1382
mp 287 14709 14712
mp 264 14708 14713
mp 268 14704 14714
mp 14671 1382 14715
intro 14716
= 64 14662
spec 14669 5 1382
= 2682 14667
subst 1133 1 168 1382 1769
* 1 283
= 288 14722
spec 66 168 1382
spec 14723 5 14724
subst 14720 168 1 14721 14725
mp 14718 14719 14726
intro 14727
mp 14671 1382 14728
intro 14729
mp 14692 14717 14730
intro 14731
dne 14732
intro 14733
intro 14734
gen 14735
mp 14674 1382 14736
= 8 14662
imp 14738 89
all 14739
imp 14740 89
spec 2491 1 2492
spec 9695 13962 14742
mp 121 14743 1382
spec 259 1 1382
spec 258 6 14745
mp 4204 14746 14689
mp 14741 14744 14747
mp 14678 14737 14748
intro 14749
mp 14681 14691 14750
intro 14751
mp 14684 14685 14752
intro 14753
intro 14754
mp 121 1382 1382
intro 14756
intro 14757
mp 273 1382 14758
intro 14759
dne 14760
mp 121 14755 14761
intro 14762
mp 271 1382 1382
intro 14764
intro 14765
mp 273 1382 14766
intro 14767
dne 14768
mp 271 14763 14769
intro 14770
mp 274 1382 1382
intro 14772
intro 14773
mp 276 1382 14774
intro 14775
dne 14776
mp 274 14771 14777
intro 14778
mp 276 1382 8170
intro 14780
dne 14781
mp 229 14779 14782
intro 14783
mp 277 14784 1382
mp 14661 1382 14785
intro 14786
gen 14787
mp 279 1382 14788
intro 14789
dne 14790
intro 14791
gen 14792
mp 14596 14649 14793
gen 14794
mp 282 14579 14795
intro 14796
+ 2748 1
= 14798 69
imp 14799 89
all 14800
imp 14801 89
= 25 2748
imp 14803 89
all 14804
imp 14805 89
= 113 2750
imp 14807 89
all 14808
imp 14809 89
+ 2750 1
= 14811 5
imp 14812 89
all 14813
imp 14814 89
imp 14815 121
imp 14810 14816
spec 9696 10216 9697
spec 14817 59 14818
= 5 10216
spec 9547 10216 9548
= 1 2748
refl 10216
law 14823
subst 14822 10216 5 10241 14824
mp 14820 14821 14825
mp 14806 14819 14826
= 14811 148
imp 14828 89
all 14829
imp 14830 89
imp 229 14831
imp 2916 14832
all 2922
= 2580 148
imp 14835 89
all 14836
imp 14837 89
imp 108 14838
imp 3893 14839
all 14840
all 14841
spec 157 5 1382
spec 14842 5 14843
spec 14834 51 14844
spec 14833 1 14845
mp 8201 14846 8203
mp 229 14847 1382
mp 14802 14827 14848
intro 14849
gen 14850
gen 14851
mp 260 14797 14852
intro 14853
+ 3277 1
= 14855 2720
imp 14856 89
all 14857
imp 14858 89
= 10931 18
imp 14860 89
all 14861
imp 14862 89
imp 14863 9693
all 14864
spec 166 5 1382
spec 14865 1 14866
spec 164 51 14867
= 169 2720
imp 14869 89
all 14870
imp 14871 89
= 14855 168
imp 14873 89
all 14874
imp 14875 89
+ 11203 1
= 14877 283
imp 14878 89
all 14879
imp 14880 89
= 14877 5
imp 14882 89
all 14883
imp 14884 89
imp 3065 14885
imp 14881 14886
+ 10387 1
= 14888 17
imp 14889 89
all 14890
imp 14891 89
= 14888 5
imp 14893 89
all 14894
imp 14895 89
imp 108 14896
imp 14892 14897
all 14898
spec 125 2720 1382
spec 14899 6 14900
spec 14887 2717 14901
= 2720 6
imp 3279 14885
spec 110 2720 1382
spec 14904 6 14905
subst 14532 6 2687 3294 5126
subst 3279 2687 6 14907 3276
mp 14903 14906 14908
mp 14876 14902 14909
= 7 2720
imp 14911 89
all 14912
imp 14913 89
imp 186 3065
imp 3910 14915
spec 5487 193 5488
spec 14916 2717 14917
mp 173 14918 1382
= 193 2717
imp 2519 186
spec 110 193 1382
spec 14921 2717 14922
subst 2721 2717 216 2719 2737
subst 2519 216 2717 14924 2739
mp 14920 14923 14925
mp 14914 14919 14926
mp 14872 14910 14927
mp 14859 14868 14928
intro 14929
gen 14930
gen 14931
mp 253 14854 14932
intro 14933
= 2773 348
imp 14935 89
all 14936
imp 14937 89
* 112 64
= 14939 69
spec 14936 64 1382
* 127 3139
= 14942 1
* 238 5
* 1213 17
= 14945 2682
refl 14944
law 14947
subst 14946 238 17 1382 14948
= 1 14945
spec 11559 1 11560
spec 11087 5 14951
subst 14950 14944 14939 14952 14948
subst 14943 14944 69 14949 14953
mp 14940 14941 14954
intro 14955
mp 14938 1382 14956
intro 14957
gen 14958
mp 241 1382 14959
intro 14960
dne 14961
intro 14962
gen 14963
gen 14964
gen 14965
mp 250 14934 14966
intro 14967
+ 12331 1
= 14969 69
imp 14970 89
all 14971
imp 14972 89
= 216 12331
imp 14974 89
all 14975
imp 14976 89
= 14969 5
imp 14978 89
all 14979
imp 14980 89
imp 14981 229
imp 14977 14982
spec 3851 12331 3852
spec 14983 59 14984
= 51 12331
= 51 1
imp 14987 229
spec 110 51 1382
spec 14988 12331 14989
= 1 12331
refl 12331
law 14992
subst 14991 12331 51 12346 14993
mp 14986 14990 14994
mp 14977 14985 14995
= 14969 148
imp 14997 89
all 14998
imp 14999 89
imp 229 15000
imp 493 15001
= 9751 1213
imp 15003 89
all 15004
imp 15005 89
imp 108 15006
imp 359 15007
all 15008
spec 9766 5 9767
spec 15009 51 15010
spec 15002 1 15011
mp 225 15012 1382
mp 229 15013 1382
mp 14973 14996 15014
intro 15015
intro 15016
gen 15017
gen 15018
mp 237 14968 15019
intro 15020
gen 4210
mp 221 15021 15022
intro 15023
spec 5487 1 5488
spec 11831 5 15025
spec 6634 1 6635
mp 108 15027 1382
mp 187 15028 1382
mp 186 15026 15029
mp 204 15030 1382
mp 7556 7557 15031
intro 15032
dne 15033
intro 15034
intro 15035
gen 15036
gen 15037
mp 215 15024 15038
intro 15039
mp 192 14277 1382
spec 1274 1 1382
+ 561 5
= 15043 1
= 1 133
refl 135
law 15046
subst 15045 135 17 1382 15047
subst 1160 17 135 15048 4215
= 15043 128
+ 51 2691
+ 112 193
+ 127 6
= 1 15053
= 15053 1
+ 112 216
+ 127 2687
= 15057 1
+ 51 113
+ 51 3217
= 15060 216
spec 10612 1 10613
refl 15059
law 15063
subst 15061 113 2691 15062 15064
+ 127 216
+ 51 128
= 15066 15067
spec 10624 51 10625
spec 15068 1 15069
subst 15058 15059 15051 15065 15070
= 15053 128
refl 15052
law 15073
subst 15072 193 216 2739 15074
subst 15055 15056 15051 15071 15075
subst 15054 15052 15051 15076 15074
+ 11008 1
+ 10362 5
= 15079 1
+ 10362 1
= 15081 15067
spec 12213 112 12214
spec 15082 1 15083
subst 15080 15059 15051 15065 15084
= 15043 13
refl 665
law 15087
subst 15086 283 11008 11221 15088
subst 15044 15078 15051 15085 15089
subst 15044 15051 15052 15077 15090
subst 15050 193 5 4258 15091
subst 15044 135 17 15049 15092
mp 11826 15042 15093
intro 15094
mp 1276 1382 15095
intro 15096
gen 15097
mp 196 15041 15098
intro 15099
dne 15100
mp 11829 1382 15101
intro 15102
= 112 113
= 1 11207
refl 3280
law 15106
subst 15105 3280 17 13139 15107
subst 15104 0 1 4182 15108
subst 1507 25 5 1382 15109
mp 37 1382 15110
intro 15111
dne 15112
mp 11829 1382 15113
intro 15114
mp 192 15103 15115
intro 15116
dne 15117
mp 11829 1382 15118
intro 15119
gen 15120
mp 107 1382 15121
intro 15122
dne 15123
intro 15124
intro 15125
gen 15126
gen 15127
mp 211 15040 15128
intro 15129
= 8 168
imp 15131 89
all 15132
imp 15133 89
imp 992 15134
all 15135
imp 206 15136
all 15137
imp 97 89
imp 15139 14600
all 15140
ind 206
mp 97 1382 4122
intro 15143
dne 15144
intro 15145
gen 15146
mp 15141 15142 15147
= 25 283
imp 15149 89
all 15150
imp 15151 89
spec 175 1 1382
spec 174 17 15153
imp 14653 363
spec 15155 1 1382
imp 635 3874
spec 175 17 1382
spec 15157 1 15158
mp 121 15159 1382
subst 1973 193 5 4258 15160
mp 11829 1382 15161
intro 15162
mp 272 15156 15163
mp 264 15154 15164
subst 2523 193 5 4258 15165
mp 15152 1382 15166
intro 15167
gen 15168
mp 196 15041 15169
intro 15170
dne 15171
mp 15134 1382 15172
intro 15173
spec 97 6 1382
subst 14583 0 1 4182 15175
mp 15134 1382 15176
intro 15177
mp 192 15174 15178
intro 15179
dne 15180
intro 15181
gen 15182
intro 15183
gen 15184
mp 15138 15148 15185
mp 207 15130 15186
intro 15187
= 193 0
imp 15189 89
imp 2472 89
all 15191
imp 15192 89
imp 15190 15193
imp 198 15194
all 15195
= 0 0
imp 15197 89
= 0 193
imp 15199 89
all 15200
imp 15201 89
imp 15198 15202
ind 198
mp 15197 1382 3574
intro 15205
dne 15206
intro 15207
mp 15203 15204 15208
= 193 193
spec 15191 1 1382
mp 15210 15211 2500
intro 15212
intro 15213
intro 15214
gen 15215
mp 15196 15209 15216
mp 199 15188 15217
intro 15218
mp 186 15026 1382
spec 110 1 1382
spec 109 5 15221
subst 1180 5 1 1382 1895
mp 1133 15222 15223
mp 204 15220 15224
mp 7556 7557 15225
intro 15226
intro 15227
gen 15228
gen 15229
mp 190 15219 15230
intro 15231
nz 1
law 15233
+ 5 193
= 15235 2725
+ 1 6
= 15237 2723
= 6 0
imp 15238 15239
+ 1 168
= 15241 13
= 168 5
imp 15242 15243
all 15244
spec 46 193 1382
spec 15245 0 15246
spec 15240 5 15247
+ 17 6
= 15249 1
= 1 3280
refl 2725
law 15252
subst 15251 2725 5 3284 15253
subst 12747 5 2725 15254 1382
+ 17 2687
= 15256 1
+ 17 216
= 15258 12756
spec 10465 51 10466
spec 15259 1 15260
subst 15257 11686 12744 12754 15261
= 15249 25
refl 15235
law 15264
subst 15263 193 216 2739 15265
subst 15250 11685 12744 15262 15266
subst 15250 12744 7 12766 15267
subst 15250 7 2725 15255 15268
mp 15236 15248 15269
mp 15189 15234 15270
mp 89 1382 15271
intro 15272
gen 15273
mp 179 1382 15274
intro 15275
dne 15276
intro 15277
gen 15278
mp 182 15232 15279
intro 15280
spec 3908 1 1382
= 3379 193
= 1 135
refl 25
law 15285
subst 15284 25 5 1382 15286
subst 1180 5 25 15287 1895
= 3379 1
+ 51 42
s 25
= 1 3380
= 3380 1
+ 42 51
+ 5 112
+ 15295 51
= 15296 1
+ 1 3251
spec 11687 17 11689
+ 1 3277
+ 5 11203
= 15301 8
refl 15300
law 15303
subst 15302 3277 3251 13134 15304
+ 15295 1
= 15306 10463
spec 22 17 10165
spec 15307 51 15308
subst 15297 15300 15298 15305 15309
subst 15297 15298 15290 15299 15310
s 42
= 1 15296
+ 42 0
s 15314
+ 15295 0
s 15316
= 15317 193
add0 42
law 15319
refl 15315
law 15321
subst 15318 15314 42 15320 15322
addS 42 0
law 15324
subst 15297 15315 15312 15323 15325
refl 15294
law 15327
subst 15313 15294 15312 15326 15328
= 3380 193
spec 2692 1 2693
refl 15291
law 15332
subst 15330 25 42 15331 15333
subst 15293 15312 15294 15329 15334
subst 15293 15294 15290 15311 15335
subst 15292 15291 15290 15336 15333
+ 11008 5
= 15338 1
+ 51 135
= 15340 216
refl 12756
law 15342
subst 15341 25 42 15331 15343
= 15078 15059
spec 12213 17 12214
spec 15345 1 15346
subst 15339 12756 15290 15344 15347
= 3379 13
refl 169
law 15350
subst 15349 168 3251 13149 15351
subst 15289 12755 15290 15348 15352
subst 15289 15290 15291 15337 15353
subst 15283 25 5 15288 15354
mp 170 15282 15355
intro 15356
mp 3910 1382 15357
intro 15358
gen 15359
mp 107 1382 15360
intro 15361
dne 15362
intro 15363
gen 15364
gen 15365
mp 176 15281 15366
intro 15367
spec 130 1 1382
+ 113 5
= 15370 18
= 10931 113
= 3217 112
imp 15372 15373
= 7708 8
= 7707 5
imp 15375 15376
all 15377
spec 40 113 1382
spec 15378 17 15379
spec 15374 5 15380
+ 3217 17
= 15382 1
+ 1 15295
+ 133 5
= 1 15385
= 15385 1
+ 17 127
+ 15388 5
= 15389 1
+ 5 2691
spec 32 112 10481
+ 17 3217
= 15393 25
refl 10463
law 15395
subst 15394 113 2691 15062 15396
+ 15388 1
+ 17 128
= 15398 15399
spec 10122 112 10123
spec 15400 1 15401
subst 15390 10463 15391 15397 15402
subst 15390 15391 15384 15392 15403
= 15385 13
spec 10612 5 10613
refl 159
law 15407
subst 15405 135 15295 15406 15408
subst 15387 15306 15384 15404 15409
subst 15386 159 15384 15410 15408
+ 2691 5
+ 5 127
+ 15413 17
= 15414 1
+ 1 135
+ 5 133
= 15417 8
refl 15416
law 15419
subst 15418 135 15295 15406 15420
+ 15413 1
= 15422 10633
spec 22 112 10165
spec 15423 5 15424
subst 15415 15416 15384 15421 15425
= 15382 42
refl 15370
law 15428
subst 15427 113 2691 15062 15429
subst 15383 15412 15384 15426 15430
subst 15383 15384 159 15411 15431
subst 15383 159 18 1382 15432
mp 15371 15381 15433
mp 114 15369 15434
intro 15435
mp 132 1382 15436
intro 15437
gen 15438
mp 162 1382 15439
intro 15440
dne 15441
intro 15442
gen 15443
gen 15444
gen 15445
mp 167 15368 15446
intro 15447
= 2898 146
imp 15449 89
all 15450
imp 15451 89
* 512 127
+ 15453 1
= 15454 2897
imp 15455 89
all 15456
imp 15457 89
+ 2698 2773
+ 2897 15459
= 15460 146
spec 15456 15459 1382
+ 10865 64
+ 15453 15463
= 15464 2715
= 1 10006
refl 475
law 15467
subst 15466 475 127 1382 15468
subst 3487 127 475 15469 4031
* 10006 5
+ 10865 15471
+ 15453 15472
* 10006 1
= 15473 15474
= 1 3217
refl 113
law 15477
subst 15476 113 17 1382 15478
subst 1160 17 113 15479 4215
= 15473 1
+ 2698 10979
+ 4084 15482
+ 64 15483
* 475 113
* 10006 3217
= 1 15486
= 15486 1
+ 5 364
* 15489 2691
+ 17 512
* 15491 15413
= 15492 1
+ 64 2698
+ 4084 10979
+ 15494 15495
+ 3139 10865
* 127 512
+ 10065 15498
+ 15497 15499
= 15500 1
+ 2698 15495
+ 64 15502
+ 10865 15499
+ 3139 15504
= 15505 3148
+ 10865 10092
+ 10065 12198
= 15507 15508
spec 13193 4084 13194
spec 15509 10979 15510
refl 15503
law 15512
subst 15506 15502 15483 15511 15513
+ 15497 1
+ 3139 12198
= 15515 15516
spec 10999 2698 11000
spec 15517 15495 15518
subst 15501 15503 15484 15514 15519
* 5 2691
* 364 2691
+ 15521 15522
* 17 15413
* 512 15413
+ 15524 15525
= 15526 1
+ 15494 15522
+ 15497 15525
= 15529 15515
= 15525 1
+ 3489 2897
+ 3671 15453
= 15533 1
+ 4084 2897
+ 10065 15453
= 15536 10092
spec 10698 112 10699
refl 15535
law 15539
subst 15537 2897 10979 15538 15540
+ 1 15453
= 15533 15542
refl 15532
law 15544
subst 15543 3489 4084 10700 15545
subst 15534 15535 15495 15541 15546
* 512 8
+ 3671 10697
= 15548 15549
* 519 8
+ 3694 13337
= 15551 15552
all 15553
spec 74 364 1382
spec 15554 1 15555
spec 15550 112 15556
subst 15531 15532 15495 15547 15557
refl 15528
law 15559
subst 15530 15522 15495 15558 15560
+ 1 15525
= 15526 15562
= 15524 1
+ 59 2698
+ 69 10865
= 15566 13014
refl 15565
law 15568
subst 15567 59 64 12254 15569
spec 10232 1 10233
spec 72 112 15571
subst 15564 15565 15494 15570 15572
refl 15523
law 15574
subst 15563 15521 15494 15573 15575
subst 15527 15528 15496 15561 15576
* 15491 1
+ 70 10697
= 15578 15579
* 135 1
+ 238 59
= 15581 15582
all 15583
spec 80 5 1382
spec 15584 364 15585
spec 15580 2691 15586
subst 15493 15523 15496 15577 15587
subst 15493 15496 15484 15520 15588
* 15489 113
* 15491 3217
= 15591 15578
refl 15590
law 15593
subst 15592 113 2691 15062 15594
* 1 3217
= 15486 15596
spec 10324 5 10325
refl 15485
law 15599
subst 15597 475 15489 15598 15600
subst 15488 15590 15490 15595 15601
subst 15488 15490 15484 15589 15602
subst 15487 15485 15484 15603 15600
+ 4084 2698
+ 64 15605
+ 10979 15606
+ 10065 10865
+ 3139 15608
+ 15498 15609
= 15610 1
+ 10979 15605
+ 64 15612
+ 15498 15608
+ 3139 15614
= 15615 3148
= 15614 1
+ 10979 2698
+ 4084 15618
+ 15498 10865
+ 10065 15620
= 15621 10092
+ 15498 1
+ 1 15498
= 15623 15624
spec 15 10979 1382
spec 15625 2698 15626
refl 15619
law 15628
subst 15622 15618 15482 15627 15629
+ 15498 10092
+ 10065 15623
= 15631 15632
* 364 519
+ 15634 8
+ 15634 1
+ 5 15636
= 15635 15637
all 15638
spec 34 10979 1382
spec 15639 4084 15640
spec 15633 2698 15641
subst 15617 15619 15483 15630 15642
refl 15613
law 15644
subst 15616 15612 15483 15643 15645
+ 15498 3148
+ 3139 15623
= 15647 15648
spec 15639 64 15640
spec 15649 15605 15650
subst 15611 15613 15484 15646 15651
* 475 1
+ 2698 15653
+ 10979 15654
+ 15498 15472
= 15656 15623
= 15472 1
+ 64 4084
+ 2698 15659
+ 3139 10065
+ 10865 15661
= 15662 1
+ 2698 4084
+ 64 15664
+ 10865 10065
+ 3139 15666
= 15667 3148
spec 13015 4084 13016
refl 15665
law 15670
subst 15668 15664 15605 15669 15671
+ 10865 3148
= 15673 15516
spec 13193 64 13194
spec 15674 4084 15675
subst 15663 15665 15606 15672 15676
= 15472 12198
= 15471 1
* 15489 1
* 15491 5
= 15681 1
+ 59 3489
+ 69 3671
= 15684 1
+ 64 3489
+ 3139 3671
= 15687 3148
refl 15686
law 15689
subst 15688 3489 4084 10700 15690
= 15684 10704
refl 15683
law 15693
subst 15692 59 64 12254 15694
subst 15685 15686 15659 15691 15695
spec 15580 1 15586
subst 15682 15683 15659 15696 15697
= 15471 64
refl 15653
law 15700
subst 15699 475 15489 15598 15701
subst 15679 15680 15659 15698 15702
refl 15654
law 15704
subst 15678 15653 15659 15703 15705
subst 15658 15660 15606 15677 15706
refl 15655
law 15708
subst 15657 15654 15606 15707 15709
+ 1 15472
= 15473 15711
+ 2897 15654
refl 15713
law 15714
subst 15712 2897 10979 15538 15715
subst 15481 15655 15607 15710 15716
subst 15481 15607 15484 15652 15717
subst 15481 15484 15485 15604 15718
subst 15475 113 17 15480 15719
subst 15465 475 127 15470 15720
mp 15461 15462 15721
intro 15722
mp 15458 1382 15723
intro 15724
gen 15725
mp 116 1382 15726
intro 15727
dne 15728
mp 15452 1382 15729
intro 15730
gen 15731
mp 131 1382 15732
intro 15733
dne 15734
intro 15735
intro 15736
gen 15737
gen 15738
gen 15739
gen 15740
mp 158 15448 15741
intro 15742
+ 3346 1
= 15744 133
imp 15745 89
all 15746
imp 15747 89
+ 3365 1
= 15749 3346
imp 15750 89
all 15751
imp 15752 89
+ 3346 8
= 15754 133
spec 15751 8 1382
+ 3365 18
= 15757 2691
+ 10006 1
= 15757 15759
= 15757 1
+ 112 364
+ 5 15762
+ 1 15763
+ 475 113
+ 10006 3217
= 1 15766
= 15766 1
+ 15489 2691
+ 15491 15413
= 15770 1
+ 1 15762
+ 5 15772
spec 32 15762 10481
+ 364 2691
+ 5 15775
+ 512 15413
+ 17 15777
= 15778 25
= 15777 1
+ 1 3346
+ 5 3365
= 15782 8
spec 10324 112 10325
refl 15781
law 15785
subst 15783 3346 15762 15784 15786
+ 512 8
+ 5 2934
= 15788 15789
+ 519 8
+ 5 5469
= 15791 15792
all 15793
spec 34 364 1382
spec 15794 1 15795
spec 15790 112 15796
subst 15780 15781 15772 15787 15797
refl 15776
law 15799
subst 15779 15775 15772 15798 15800
+ 15491 1
+ 17 2934
= 15802 15803
spec 10122 364 10123
spec 15804 2691 15805
subst 15771 15776 15773 15801 15806
subst 15771 15773 15764 15774 15807
+ 15489 113
+ 15491 3217
= 15810 15802
refl 15809
law 15812
subst 15811 113 2691 15062 15813
+ 1 3217
= 15766 15815
refl 15765
law 15817
subst 15816 475 15489 15598 15818
subst 15768 15809 15769 15814 15819
subst 15768 15769 15764 15808 15820
subst 15767 15765 15764 15821 15818
+ 15762 13
+ 127 512
+ 15824 10174
= 15825 1
+ 1 15489
+ 112 15827
+ 5 15491
+ 127 15829
= 15830 1
+ 112 15489
+ 1 15832
+ 127 15491
+ 5 15834
= 15835 8
+ 127 25
= 15837 15399
spec 10624 5 10625
spec 15838 364 15839
refl 15833
law 15841
subst 15836 15832 15763 15840 15842
spec 10634 15489 10635
subst 15831 15833 15764 15843 15844
+ 364 13
+ 112 15846
+ 512 10174
+ 127 15848
= 15849 128
= 15848 1
+ 1 475
+ 5 10006
= 15853 8
refl 15852
law 15855
subst 15854 475 15489 15598 15856
spec 15790 5 15796
subst 15851 15852 15827 15857 15858
refl 15847
law 15860
subst 15850 15846 15827 15859 15861
+ 15824 1
+ 127 2934
= 15863 15864
+ 475 1
= 15866 10621
all 15867
spec 23 112 1382
spec 15868 364 15869
spec 15865 13 15870
subst 15826 15847 15828 15862 15871
subst 15826 15828 15764 15845 15872
+ 15762 8
+ 15824 18
= 15875 15863
refl 15874
law 15877
subst 15876 8 13 10423 15878
+ 1 18
= 15757 15880
refl 15754
law 15882
subst 15881 3346 15762 15784 15883
subst 15761 15874 15823 15879 15884
subst 15761 15823 15764 15873 15885
subst 15761 15764 15765 15822 15886
subst 15760 113 17 15480 15887
subst 15758 475 127 15470 15888
mp 15755 15756 15889
intro 15890
mp 15753 1382 15891
intro 15892
gen 15893
mp 116 1382 15894
intro 15895
dne 15896
mp 15748 1382 15897
intro 15898
gen 15899
mp 131 1382 15900
intro 15901
dne 15902
intro 15903
intro 15904
gen 15905
gen 15906
gen 15907
gen 15908
mp 145 15743 15909
intro 15910
= 10632 17
spec 3891 8 1382
+ 364 18
= 15914 1
= 15914 13
= 1 7707
subst 15917 3217 112 1382 7832
subst 1710 112 3217 15918 2820
+ 1 15413
+ 7707 5
= 1 15921
= 15921 1
+ 8007 5
= 15924 1
+ 5 4017
spec 32 127 10481
+ 17 475
= 15928 25
spec 10388 1 10389
refl 10633
law 15931
subst 15929 128 4017 15930 15932
+ 8007 1
+ 17 1535
= 15934 15935
spec 10122 127 10123
spec 15936 1 15937
subst 15925 10633 15926 15933 15938
subst 15925 15926 15920 15927 15939
= 15921 13
spec 10388 5 10389
refl 10931
law 15943
subst 15941 3217 15413 15942 15944
subst 15923 15422 15920 15940 15945
subst 15922 10931 15920 15946 15944
+ 127 13
+ 364 10174
= 15949 1
+ 5 7707
= 15951 8
refl 15815
law 15953
subst 15952 3217 15413 15942 15954
all 15790
spec 34 127 1382
spec 15956 1 15957
spec 10623 5 15958
subst 15950 15815 15920 15955 15959
= 15914 1535
refl 10632
law 15962
subst 15961 8 13 10423 15963
subst 15915 15948 15920 15960 15964
subst 15915 15920 10931 15947 15965
subst 15916 3217 112 15919 15966
subst 15915 113 17 15480 15967
mp 15912 15913 15968
intro 15969
mp 3893 1382 15970
intro 15971
gen 15972
mp 116 1382 15973
intro 15974
dne 15975
mp 9693 1382 15976
intro 15977
gen 15978
mp 116 1382 15979
intro 15980
dne 15981
intro 15982
intro 15983
gen 15984
gen 15985
gen 15986
mp 126 15911 15987
intro 15988
= 2725 1
spec 106 0 1382
= 3280 1
subst 15992 5 1 1382 3284
mp 15990 15991 15993
intro 15994
intro 15995
gen 15996
gen 15997
mp 111 15989 15998
intro 15999
= 2717 193
spec 100 51 1382
subst 1131 193 216 2739 2500
subst 2722 216 193 16003 2719
mp 16001 16002 16004
intro 16005
gen 16006
mp 103 16000 16007
intro 16008
spec 95 1 1382
mp 3 16010 3594
intro 16011
gen 16012
mp 98 16009 16013
intro 16014
= 2723 1
spec 90 0 1382
mp 16016 16017 2729
intro 16018
gen 16019
mp 93 16015 16020
intro 16021
* 69 193
* 5 193
* 17 16024
= 16023 16025
imp 84 16026
all 16027
* 59 0
* 1 0
* 5 16030
= 16029 16031
ind 84
* 69 0
= 16034 1
* 5 0
* 17 0
= 16037 70
= 1 16036
mul0 1
law 16040
refl 16030
law 16042
subst 16039 16030 0 16041 16043
refl 16036
law 16045
subst 16038 0 16030 16044 16046
= 1 16037
mul0 5
law 16049
subst 16048 16036 0 16050 16046
subst 3565 16036 16031 16047 16051
mul0 59
law 16053
subst 16035 0 16031 16052 16054
mp 16032 16033 16055
* 348 6
= 16057 1
+ 82 69
* 348 5
+ 16060 348
= 16061 1
+ 83 69
+ 13443 348
= 16064 1
+ 59 5
* 17 16066
+ 69 17
* 112 16068
= 16069 238
= 1 1289
mulS 5 1
law 16072
refl 16024
law 16074
subst 16071 16024 16066 16073 16075
refl 16067
law 16077
subst 16070 16066 16024 16076 16078
= 1 16069
* 112 1145
+ 13443 238
= 16081 16082
spec 2776 59 2777
spec 16083 5 16084
subst 16080 16067 16063 16085 16078
subst 16065 16067 16025 16079 16086
= 16061 3263
refl 16059
law 16089
subst 16088 82 83 1382 16090
subst 16062 16063 16025 16087 16091
mulS 69 1
law 16093
subst 16058 16059 16025 16092 16094
intro 16095
gen 16096
mp 16028 16056 16097
gen 16098
gen 16099
mp 87 16022 16100
intro 16101
* 3224 5
= 16103 1
* 1 18
* 5 3224
= 16106 1
+ 2682 64
+ 2698 3139
= 16109 1
+ 70 64
+ 148 3139
= 16112 1299
spec 66 1 1382
spec 65 5 16114
refl 16111
law 16116
subst 16113 64 59 16115 16117
= 16109 3140
spec 65 17 16114
refl 16108
law 16121
subst 16119 2682 70 16120 16122
subst 16110 16111 77 16118 16123
* 5 113
+ 2698 59
= 16125 16126
spec 73 17 10267
spec 16127 5 16128
subst 16107 16108 77 16124 16129
* 3224 1
* 1 3224
= 16131 16132
spec 66 18 1382
spec 16133 1 16134
subst 16104 16105 77 16130 16135
gen 16136
gen 16137
gen 16138
mp 81 16102 16139
intro 16140
* 17 15235
+ 69 2673
= 16142 16143
imp 72 16144
all 16145
* 5 2723
+ 59 16036
= 16147 16148
ind 72
* 17 2725
= 16151 1
= 69 1
+ 59 0
+ 69 0
= 16155 1145
refl 16154
law 16157
subst 16156 0 16036 16051 16158
= 1 16155
add0 59
law 16161
subst 16160 16154 59 16162 16158
subst 16153 16154 16148 16159 16163
= 16151 70
refl 16147
law 16166
subst 16165 2723 1 2729 16167
subst 16152 59 16148 16164 16168
mp 16149 16150 16169
* 112 15249
= 16171 1
* 17 9
s 18
* 112 16174
= 16175 1
+ 68 17
* 112 18
+ 16178 112
= 16179 1
+ 71 17
+ 348 148
+ 16182 112
= 16183 1
+ 70 17
+ 69 16185
+ 148 112
+ 348 16187
= 16188 1237
mulS 17 1
law 16190
subst 2843 2673 16185 16191 2784
refl 16186
law 16193
subst 16189 16185 2673 16192 16194
+ 16182 1
+ 348 1299
= 16196 16197
+ 3643 1
+ 1203 8
= 16199 16200
all 16201
spec 23 69 1382
spec 16202 70 16203
spec 16198 17 16204
subst 16184 16186 16143 16195 16205
= 16179 2691
refl 16177
law 16208
subst 16207 68 71 1382 16209
subst 16180 16181 16143 16206 16210
mulS 17 8
law 16212
subst 16176 16177 16143 16211 16213
= 16171 238
addS 5 1
law 16216
refl 16142
law 16218
subst 16215 15235 9 16217 16219
subst 16172 16173 16143 16214 16220
intro 16221
gen 16222
mp 16146 16170 16223
gen 16224
gen 16225
mp 75 16141 16226
intro 16227
= 16024 14295
imp 65 16229
all 16230
= 16030 48
ind 65
= 16036 1
= 1 3596
spec 49 1 1382
refl 48
law 16237
subst 16235 48 0 16236 16238
subst 16234 0 48 16239 16041
mp 16232 16233 16240
= 1289 1
= 16068 1
+ 64 5
* 6 17
= 1 16245
spec 62 1 1382
spec 61 5 16247
refl 14295
law 16249
subst 16246 14295 16244 16248 16250
= 16068 42
refl 16066
law 16253
subst 16252 59 64 1382 16254
subst 16243 16244 14295 16251 16255
subst 16242 16066 14295 16256 16073
intro 16257
gen 16258
mp 16231 16241 16259
gen 16260
mp 67 16228 16261
intro 16262
* 6 193
+ 16024 193
= 16264 16265
imp 61 16266
all 16267
+ 16030 0
= 14413 16269
ind 61
= 14417 1
+ 16036 0
= 1 16273
add0 16030
law 16275
refl 16269
law 16277
subst 16274 16269 16030 16276 16278
subst 3565 16030 16269 16279 16044
subst 16272 0 16269 16280 14421
mp 16270 16271 16281
* 168 6
= 16283 1
+ 3922 168
= 16285 1
+ 60 6
+ 69 5
+ 16288 168
= 16289 1
+ 60 5
s 16291
+ 16288 17
s 16293
= 16294 1
+ 16066 1
s 16296
+ 16068 5
s 16298
= 16299 1
+ 16066 193
+ 16068 6
= 16302 15237
refl 16301
law 16304
subst 16303 16066 16024 16076 16305
= 1 16302
addS 16066 1
law 16308
subst 16307 16301 16297 16309 16305
subst 16300 16301 16265 16306 16310
= 16294 193
+ 16288 1
+ 1145 5
= 16313 16314
+ 445 1
+ 1237 5
= 16316 16317
all 16318
spec 29 59 1382
spec 16319 1 16320
spec 16315 5 16321
refl 16292
law 16323
subst 16312 16291 16296 16322 16324
subst 16295 16297 16265 16311 16325
addS 60 5
law 16327
subst 16290 16292 16265 16326 16328
= 16285 15241
subst 16330 58 60 1382 14537
subst 16286 16287 16265 16329 16331
mulS 6 1
law 16333
subst 16284 14535 16265 16332 16334
intro 16335
gen 16336
mp 16268 16282 16337
gen 16338
mp 63 16263 16339
intro 16340
* 51 193
= 16342 193
imp 56 16343
all 16344
= 7434 0
ind 56
mp 16346 16347 7514
* 51 6
= 16349 1
+ 55 51
+ 717 51
= 16352 1
+ 55 0
s 16354
+ 717 0
s 16356
= 16357 1
s 55
= 718 193
refl 16359
law 16361
subst 16360 55 1 1382 16362
= 16357 193
add0 55
law 16365
refl 16355
law 16367
subst 16364 16354 55 16366 16368
subst 16358 16359 193 16363 16369
addS 55 0
law 16371
subst 16353 16355 193 16370 16372
mulS 51 1
law 16374
subst 16350 16351 193 16373 16375
intro 16376
gen 16377
mp 16345 16348 16378
mp 57 16341 16379
intro 16380
= 10216 1
+ 16030 1
+ 16036 5
= 16384 1
= 16384 13
refl 16383
law 16387
subst 16386 16030 0 16041 16388
subst 16385 2 1 3594 16389
mulS 1 0
law 16391
subst 16382 16383 1 16390 16392
gen 16393
mp 54 16381 16394
intro 16395
* 0 193
= 16397 0
imp 49 16398
all 16399
* 0 0
= 16401 0
ind 49
mul0 0
law 16404
mp 16402 16403 16405
* 0 6
= 16407 1
+ 48 0
+ 3596 0
= 16410 1
add0 48
law 16412
subst 16411 48 0 1382 16413
mulS 0 1
law 16415
subst 16408 16409 0 16414 16416
intro 16417
gen 16418
mp 16400 16406 16419
mp 50 16396 16420
intro 16421
= 113 25
imp 16423 4989
= 128 8
imp 16425 3657
all 16426
spec 40 17 1382
spec 16427 5 16428
spec 16424 1 16429
= 135 1
= 15295 1
spec 14 5 2718
subst 16432 13 8 16433 1382
subst 16431 42 8 16434 15331
mp 36 16430 16435
intro 16436
gen 16437
gen 16438
gen 16439
mp 47 16422 16440
intro 16441
+ 17 193
= 16443 15235
imp 16444 37
imp 38 16445
all 16446
= 2725 2723
imp 16448 104
ind 38
subst 15992 2723 1 2729 1382
subst 1220 2725 1 16451 15254
intro 16452
mp 16449 16450 16453
= 15291 9
inj 25 8
law 16456
+ 112 6
= 16458 1
subst 16459 15235 9 16217 1382
= 1 16458
addS 17 1
law 16462
refl 16443
law 16464
subst 16461 16443 15291 16463 16465
subst 15293 16443 9 16460 16466
mp 16455 16457 16467
mp 36 1382 16468
intro 16469
intro 16470
gen 16471
mp 16447 16454 16472
gen 16473
gen 16474
mp 41 16442 16475
intro 16476
+ 112 18
= 16478 1
+ 3224 5
= 16480 1
+ 10174 1
+ 17 112
+ 16483 1
= 16484 10909
spec 10122 17 10123
spec 16485 1 16486
= 16480 13
spec 2692 5 2693
refl 19
law 16490
subst 16488 18 10174 16489 16491
subst 16481 16482 31 16487 16492
= 1 16480
+ 3224 1
= 16495 10908
spec 10933 5 10934
spec 16496 1 16497
subst 16494 19 20 16498 16491
subst 16479 19 31 16493 16499
gen 16500
gen 16501
gen 16502
mp 35 16477 16503
intro 16504
+ 17 13
+ 135 17
= 1 16507
spec 10933 1 10934
spec 10121 5 16509
refl 26
law 16511
subst 16508 26 16506 16510 16512
= 16478 113
refl 20
law 16515
subst 16514 8 13 10423 16516
subst 16479 16506 26 16513 16517
subst 16481 20 26 16518 16498
gen 16519
gen 16520
gen 16521
mp 30 16505 16522
intro 16523
+ 18 193
+ 17 15235
= 16525 16526
imp 21 16527
all 16528
+ 8 0
+ 5 2723
= 16530 16531
ind 21
+ 18 0
= 16534 1
= 18 25
= 1 2725
refl 2723
law 16538
subst 16537 2723 1 2729 16539
refl 8
law 16541
subst 16536 1 2723 16540 16542
add0 8
law 16544
subst 16535 8 16531 16543 16545
mp 16532 16533 16546
+ 3224 6
= 16548 1
s 19
s 16480
= 16551 1
s 20
s 16478
= 16554 1
+ 17 9
+ 112 16174
= 16557 113
= 1 15249
subst 16559 15235 9 16217 15265
refl 16556
law 16561
subst 16558 9 15235 16560 16562
= 1 16557
addS 17 8
law 16565
subst 16564 16556 16553 16566 16562
subst 16555 16556 16526 16563 16567
= 16551 193
refl 16550
law 16570
subst 16569 19 20 1382 16571
subst 16552 16553 16526 16568 16572
addS 18 1
law 16574
subst 16549 16550 16526 16573 16575
intro 16576
gen 16577
mp 16529 16547 16578
gen 16579
gen 16580
mp 24 16524 16581
intro 16582
= 15235 12739
imp 14 16584
all 16585
= 2723 2
ind 14
+ 0 5
= 1 16589
refl 2
law 16591
subst 16590 2 1 3594 16592
subst 15990 1 2 16593 2729
mp 16587 16588 16594
= 16174 1
s 13
= 1 12742
spec 11 1 1382
spec 10 5 16599
subst 16598 12739 16597 16600 12772
= 16174 193
refl 9
law 16603
subst 16602 8 13 1382 16604
subst 16596 16597 12739 16601 16605
subst 15250 9 12739 16606 16217
intro 16607
gen 16608
mp 16586 16595 16609
gen 16610
mp 16 16583 16611
intro 16612
+ 6 193
s 15235
= 16614 16615
imp 10 16616
all 16617
+ 193 0
= 16619 2724
ind 10
+ 6 0
= 16622 1
subst 2472 1 2723 16540 2500
add0 193
law 16625
subst 16623 193 2724 16624 16626
mp 16620 16621 16627
+ 168 6
= 16629 1
s 7
s 12745
= 16632 1
s 9
s 16174
= 16635 193
refl 16634
law 16637
subst 16636 9 15235 16560 16638
= 16632 193
refl 16631
law 16641
subst 16640 7 9 1382 16642
subst 16633 16634 16615 16639 16643
addS 6 1
law 16645
subst 16630 16631 16615 16644 16646
intro 16647
gen 16648
mp 16618 16628 16649
gen 16650
mp 12 16613 16651
intro 16652
+ 0 193
= 16654 193
imp 3 16655
all 16656
= 7531 0
ind 3
mp 16658 16659 7533
+ 0 6
= 16661 1
s 2
s 16589
= 16664 193
refl 16663
law 16666
subst 16665 2 1 1382 16667
addS 0 1
law 16669
subst 16662 16663 193 16668 16670
intro 16671
gen 16672
mp 16657 16660 16673
mp 4 16653 16674"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n2) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n2 + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((((Nat.succ n7) * n1) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((∀ n9 : Nat, (((((Nat.succ n7) * n1) + n9) = n0) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n2) + n5) = n0))))) → ((∃ n5 : Nat, ((n2 + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n9 : Nat, ((((Nat.succ n7) * n1) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∃ n9 : Nat, ((((Nat.succ n7) * n1) + n9) = n0)) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4))))))))))) :=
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
