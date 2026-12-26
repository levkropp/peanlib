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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
imp 31 7
= 2 0
= 13 0
imp 33 34
+ 1 3
= 36 2
imp 37 7
all 38
imp 39 7
s 11
+ 41 3
= 42 2
imp 43 7
all 44
imp 45 7
v n4
* 2 47
+ 48 3
v n6
= 49 50
imp 51 7
imp 46 52
imp 53 7
imp 54 7
all 55
imp 56 7
imp 40 57
imp 58 7
imp 35 59
imp 60 7
= 5 0
imp 33 62
* 2 13
+ 64 3
v n5
= 65 66
imp 67 7
imp 46 68
imp 69 7
imp 70 7
all 71
imp 72 7
imp 40 73
imp 74 7
imp 63 75
imp 76 7
* 1 11
s 78
= 36 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 0
= 5 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
s 47
+ 93 3
s 50
* 95 11
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 47
= 5 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
s 13
+ 111 3
v n9
= 112 113
imp 114 7
all 115
imp 116 7
s 5
+ 118 3
* 111 47
s 120
= 119 121
imp 122 7
all 123
imp 124 7
* 3 121
+ 126 5
= 66 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
s 111
* 135 47
s 136
= 42 137
imp 138 7
all 139
imp 140 7
* 3 137
+ 142 11
= 66 143
imp 144 7
all 145
imp 146 7
imp 147 7
imp 141 148
imp 149 7
v n11
= 151 0
= 3 0
imp 152 153
v n12
= 36 155
imp 156 7
all 157
imp 158 7
v n13
= 42 160
imp 161 7
all 162
imp 163 7
* 155 11
+ 165 3
* 93 151
= 166 167
imp 168 7
imp 164 169
imp 170 7
imp 171 7
all 172
imp 173 7
imp 159 174
imp 175 7
imp 154 176
imp 177 7
+ 5 3
= 11 179
imp 180 7
imp 178 181
imp 182 7
imp 183 7
all 184
imp 185 7
imp 150 186
imp 134 187
imp 117 188
all 189
all 190
all 191
imp 192 7
imp 110 193
imp 194 7
imp 195 7
imp 92 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 201 7
all 202
imp 203 7
s 66
* 205 11
s 206
= 112 207
imp 208 7
all 209
imp 210 7
* 3 207
+ 212 13
= 5 213
imp 214 7
all 215
imp 216 7
imp 217 7
imp 211 218
imp 219 7
v n8
= 112 221
imp 222 7
all 223
imp 224 7
v n10
= 226 0
imp 227 153
= 36 151
imp 229 7
all 230
imp 231 7
= 42 155
imp 233 7
all 234
imp 235 7
* 151 11
+ 237 3
* 93 155
= 238 239
imp 240 7
imp 236 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 232 246
imp 247 7
imp 228 248
imp 249 7
imp 250 181
imp 251 7
imp 252 7
all 253
imp 254 7
imp 150 255
imp 134 256
imp 225 257
all 258
all 259
all 260
imp 261 7
imp 220 262
imp 263 7
imp 264 7
imp 92 265
imp 266 7
imp 267 7
all 268
imp 269 7
imp 270 7
all 271
imp 272 7
+ 11 3
* 13 5
= 274 275
imp 276 7
imp 273 277
imp 278 7
imp 279 7
imp 204 280
imp 281 7
imp 282 7
imp 77 283
imp 284 7
imp 285 7
imp 61 286
imp 287 7
imp 288 7
all 289
imp 290 7
imp 291 7
all 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
imp 32 300
imp 26 301
all 302
all 303"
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
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 5 0
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
= 7 142
imp 302 89
all 303
imp 304 89
* 127 17
+ 306 1
= 307 142
imp 308 89
imp 305 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 301 314
imp 315 89
imp 297 316
imp 317 89
imp 285 318
all 319
all 320
all 321
all 322
imp 296 206
= 246 17
imp 325 89
all 326
imp 327 89
imp 328 288
imp 329 89
imp 324 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
* 51 5
s 338
= 246 339
imp 340 89
all 341
imp 342 89
* 1 339
+ 344 0
= 17 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 343 350
imp 351 89
+ 258 1
= 353 0
imp 354 89
all 355
imp 356 89
* 258 142
s 358
= 184 359
imp 360 89
all 361
imp 362 89
v n5
* 1 359
+ 365 17
= 364 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 363 371
imp 372 89
s 258
* 374 142
s 375
= 7 376
imp 377 89
all 378
imp 379 89
* 1 376
+ 381 5
= 364 382
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
v n7
= 390 0
imp 391 206
v n8
= 246 393
imp 394 89
all 395
imp 396 89
v n9
= 7 398
imp 399 89
all 400
imp 401 89
* 393 5
+ 403 1
s 142
* 405 390
= 404 406
imp 407 89
imp 402 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 397 413
imp 414 89
imp 392 415
imp 416 89
= 5 25
imp 418 89
imp 417 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 389 424
imp 373 425
imp 357 426
all 427
all 428
all 429
imp 430 89
imp 352 431
imp 432 89
imp 433 89
imp 352 434
imp 435 89
imp 436 89
all 437
imp 438 89
imp 439 89
all 440
imp 441 89
all 442
all 443
= 246 69
imp 445 89
all 446
imp 447 89
imp 250 448
imp 328 449
all 450
all 451
* 127 1
= 453 17
imp 454 89
all 455
imp 456 89
= 453 69
imp 458 89
all 459
imp 460 89
imp 457 461
all 462
all 463
all 464
imp 188 123
all 466
all 467
= 25 69
imp 469 89
all 470
imp 471 89
imp 250 472
all 473
all 474
= 8 127
imp 476 89
all 477
imp 478 89
= 59 17
imp 480 89
all 481
imp 482 89
imp 479 483
imp 250 484
all 485
imp 136 89
imp 486 487
imp 488 89
imp 489 89
imp 250 490
imp 491 89
imp 492 89
all 493
imp 494 89
all 495
all 496
* 183 127
s 498
= 7 499
imp 500 89
all 501
imp 502 89
* 499 1
+ 504 5
= 505 142
imp 506 89
all 507
imp 508 89
imp 509 89
imp 503 510
imp 511 89
* 1 499
+ 513 5
= 142 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 503 519
imp 520 89
imp 512 521
all 522
all 523
all 524
all 525
imp 521 89
all 527
imp 528 89
all 529
all 530
all 531
* 5 5
* 5 533
s 534
= 58 535
imp 536 89
all 537
imp 538 89
imp 250 539
all 540
* 306 59
* 163 70
= 542 543
all 544
all 545
all 546
all 547
= 246 142
imp 549 89
all 550
imp 551 89
= 8 142
imp 553 89
all 554
imp 555 89
= 59 364
imp 557 89
all 558
imp 559 89
imp 556 560
imp 250 561
all 562
= 25 127
imp 564 89
all 565
imp 566 89
= 7 17
imp 568 89
all 569
imp 570 89
* 183 364
s 572
* 573 5
* 258 364
s 575
* 576 1
s 577
= 574 578
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 571 585
imp 567 586
imp 563 587
imp 552 588
all 589
all 590
all 591
all 592
s 70
* 5 594
+ 595 1
* 17 596
s 597
s 69
* 599 594
= 598 600
all 601
all 602
all 603
= 59 127
imp 605 89
all 606
imp 607 89
imp 219 608
imp 250 609
all 610
* 6 142
s 612
* 613 1
* 359 17
s 615
= 614 616
imp 617 89
all 618
imp 619 89
imp 280 620
all 621
imp 622 89
all 623
imp 624 89
imp 611 625
imp 328 626
all 627
all 628
s 263
+ 306 5
* 630 631
+ 17 632
* 1 631
+ 634 17
* 635 258
+ 636 5
= 633 637
all 638
all 639
all 640
all 641
* 359 1
= 643 5
imp 644 89
all 645
imp 646 89
+ 364 5
= 648 366
imp 649 89
all 650
imp 651 89
imp 652 89
imp 363 653
imp 654 89
imp 647 655
imp 373 656
all 657
all 658
all 659
all 660
all 661
= 59 142
imp 663 89
all 664
imp 665 89
imp 479 666
imp 250 667
all 668
= 5 366
imp 670 89
all 671
imp 672 89
imp 673 89
imp 363 674
imp 675 89
= 184 364
imp 677 89
all 678
imp 679 89
v n6
* 183 681
s 682
= 7 683
imp 684 89
all 685
imp 686 89
* 1 683
+ 688 5
= 390 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 687 694
imp 695 89
= 127 689
imp 697 89
all 698
imp 699 89
imp 700 89
imp 687 701
imp 702 89
imp 696 703
imp 680 704
all 705
all 706
imp 707 89
imp 676 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 479 713
imp 669 714
imp 301 715
all 716
all 717
all 718
all 719
imp 521 556
all 721
all 722
all 723
all 724
imp 215 571
all 726
all 727
+ 405 1
s 364
= 729 730
imp 731 89
all 732
imp 733 89
* 405 5
+ 735 127
= 736 364
* 405 1
+ 738 17
= 739 364
imp 740 219
imp 737 741
imp 734 742
all 743
all 744
all 745
all 746
all 747
all 748
= 184 258
imp 750 89
all 751
imp 752 89
+ 263 17
= 754 142
imp 755 89
all 756
imp 757 89
imp 758 89
imp 753 759
imp 760 89
= 264 142
imp 762 89
all 763
imp 764 89
imp 765 89
imp 262 766
imp 767 89
imp 768 119
imp 761 769
all 770
all 771
all 772
all 773
imp 521 512
all 775
all 776
all 777
all 778
= 7 359
imp 780 89
all 781
imp 782 89
+ 365 5
= 364 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 783 789
imp 790 89
imp 791 119
imp 373 792
all 793
all 794
all 795
all 796
all 797
= 143 5
imp 799 89
all 800
imp 801 89
* 183 142
s 803
= 7 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 5
= 127 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
imp 696 817
imp 680 818
all 819
all 820
imp 821 89
all 822
imp 823 89
imp 802 824
imp 486 825
imp 250 826
all 827
all 828
all 829
all 830
s 735
= 353 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 127
= 17 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
= 184 681
imp 846 89
all 847
imp 848 89
* 183 390
s 850
= 7 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 5
= 393 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 521
imp 849 865
all 866
all 867
imp 868 89
imp 845 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
all 877
all 878
all 879
all 880
* 183 393
s 882
= 7 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 5
= 398 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
imp 896 696
imp 680 897
all 898
all 899
= 184 127
imp 901 89
all 902
imp 903 89
= 364 810
imp 905 89
all 906
imp 907 89
imp 908 89
imp 808 909
imp 910 89
imp 911 696
imp 904 912
imp 900 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
* 730 5
s 922
= 729 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 142
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
= 353 393
imp 937 89
all 938
imp 939 89
v n10
= 941 0
imp 942 206
v n11
= 246 944
imp 945 89
all 946
imp 947 89
v n12
= 7 949
imp 950 89
all 951
imp 952 89
* 944 5
+ 954 1
* 405 941
= 955 956
imp 957 89
imp 953 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 948 963
imp 964 89
imp 943 965
imp 966 89
imp 967 419
imp 968 89
imp 969 89
all 970
imp 971 89
imp 389 972
imp 373 973
imp 940 974
all 975
all 976
all 977
imp 978 89
imp 936 979
imp 980 89
imp 981 89
imp 352 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
= 364 0
imp 991 206
= 246 681
imp 993 89
all 994
imp 995 89
= 7 390
imp 997 89
all 998
imp 999 89
* 681 5
+ 1001 1
* 405 364
= 1002 1003
imp 1004 89
imp 1000 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 996 1010
imp 1011 89
imp 992 1012
imp 1013 89
imp 1014 419
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
s 730
* 1020 5
s 1021
= 353 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 127
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
s 393
= 353 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 974
all 1041
all 1042
all 1043
imp 1044 89
imp 1035 1045
imp 1046 89
imp 1047 89
imp 352 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1019 1056
imp 990 1057
all 1058
all 1059
all 1060
all 1061
all 1062
= 353 390
imp 1064 89
all 1065
imp 1066 89
= 398 0
imp 1068 206
= 246 941
imp 1070 89
all 1071
imp 1072 89
= 7 944
imp 1074 89
all 1075
imp 1076 89
* 941 5
+ 1078 1
* 405 398
= 1079 1080
imp 1081 89
imp 1077 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1073 1087
imp 1088 89
imp 1069 1089
imp 1090 89
imp 1091 419
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 389 1096
imp 373 1097
imp 1067 1098
all 1099
all 1100
all 1101
imp 1102 89
imp 845 1103
imp 1104 89
imp 1105 89
imp 352 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
all 1117
all 1118
all 1119
= 70 5
imp 1121 89
all 1122
imp 1123 89
imp 207 123
imp 1124 1125
all 1126
all 1127
imp 231 89
all 1129
imp 1130 89
imp 1131 206
all 1132
imp 483 483
imp 102 1134
all 1135
imp 1136 89
imp 92 1137
imp 1138 89
imp 1139 89
imp 102 1140
imp 1141 89
all 1142
= 1 127
imp 295 1144
+ 453 5
= 1146 142
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 280 1151
imp 1152 89
imp 301 1153
imp 1154 89
imp 1145 1155
imp 1156 89
imp 285 1157
all 1158
all 1159
all 1160
all 1161
= 1 17
imp 296 1163
+ 70 5
= 1165 127
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 571 1170
imp 1171 89
imp 328 1172
imp 1173 89
imp 1164 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
all 1179
all 1180
imp 608 483
imp 666 1182
all 1183
imp 1184 89
imp 483 1185
imp 1186 89
imp 1187 89
imp 608 1188
imp 1189 89
imp 666 483
imp 608 1191
all 1192
imp 1193 89
imp 608 1194
imp 1195 89
imp 1196 89
imp 483 1197
imp 1198 89
imp 1190 1199
all 1200
all 1201
all 1202
= 453 18
imp 1204 89
all 1205
imp 1206 89
= 453 5
imp 1208 89
all 1209
imp 1210 89
imp 1207 1211
imp 457 1212
all 1213
all 1214
all 1215
imp 1207 457
imp 1211 1217
all 1218
all 1219
all 1220
+ 17 163
+ 0 453
= 1222 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 1124
all 1231
all 1232
* 364 5
+ 142 1234
* 364 1
+ 127 1236
= 1235 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
+ 127 1234
+ 17 1236
= 1245 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
= 1235 1246
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1253 1260
imp 1244 1261
all 1262
all 1263
all 1264
all 1265
* 142 5
+ 127 1267
* 142 1
+ 17 1269
= 1268 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
+ 17 1267
+ 127 1269
= 1278 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1277 1286
all 1287
all 1288
all 1289
= 1269 127
imp 1291 89
all 1292
imp 1293 89
imp 1277 1253
imp 1294 1295
all 1296
all 1297
all 1298
all 1299
imp 1124 1230
all 1301
all 1302
imp 560 483
imp 666 1304
all 1305
imp 1306 89
imp 666 1307
imp 1308 89
imp 1309 89
imp 608 1310
imp 1311 89
imp 608 1304
all 1313
imp 1314 89
imp 666 1315
imp 1316 89
imp 1317 89
imp 483 1318
imp 1319 89
imp 1312 1320
imp 1244 1321
all 1322
all 1323
all 1324
all 1325
= 353 364
imp 1327 89
all 1328
imp 1329 89
* 142 127
+ 1331 17
= 1332 364
imp 1333 89
imp 1330 1334
imp 1335 89
= 7 364
imp 1337 89
all 1338
imp 1339 89
+ 1267 1
= 1341 364
imp 1342 89
imp 1340 1343
imp 1344 89
= 127 5
= 17 1
imp 1347 89
imp 1346 1348
imp 1349 89
imp 1345 1350
imp 1336 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
imp 1157 285
imp 318 1359
imp 301 1360
all 1361
all 1362
all 1363
all 1364
imp 1157 282
imp 318 1366
all 1367
all 1368
all 1369
all 1370
+ 142 453
= 1222 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1176 1379
all 1380
all 1381
all 1382
= 127 0
= 5 17
imp 1384 1385
= 184 142
imp 1387 89
all 1388
imp 1389 89
+ 1269 17
= 1391 127
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 552 1398
imp 1399 89
imp 1386 1400
imp 1401 89
imp 560 1191
all 1403
imp 1404 89
imp 608 1405
imp 1406 89
imp 1407 89
imp 666 1408
imp 1409 89
imp 1320 1410
imp 1402 1411
all 1412
all 1413
all 1414
all 1415
imp 1190 89
all 1417
imp 1418 89
imp 567 1419
all 1420
all 1421
all 1422
all 1419
all 1424
imp 1124 1211
imp 457 1426
all 1427
all 1428
all 1429
* 306 1
= 1431 163
imp 1432 89
all 1433
imp 1434 89
imp 1124 1435
all 1436
all 1437
all 1438
imp 295 89
imp 1435 1124
imp 1440 1441
all 1442
all 1443
all 1444
= 453 364
imp 1446 89
all 1447
imp 1448 89
= 453 142
imp 1450 89
all 1451
imp 1452 89
= 59 681
imp 1454 89
all 1455
imp 1456 89
imp 560 666
imp 1457 1458
all 1459
imp 1460 89
imp 1453 1461
imp 1462 89
imp 1463 89
imp 1449 1464
imp 1465 89
* 17 364
= 59 1467
imp 1468 89
all 1469
imp 1470 89
* 17 142
= 59 1472
imp 1473 89
all 1474
imp 1475 89
* 17 127
= 59 1477
imp 1478 89
all 1479
imp 1480 89
imp 1476 1481
imp 1471 1482
imp 1466 1483
all 1484
all 1485
all 1486
all 1487
all 1488
imp 119 1124
all 1490
all 1491
= 1 51
imp 483 1493
imp 608 1494
all 1495
= 55 17
imp 1497 89
all 1498
imp 1499 89
= 59 51
imp 1501 89
all 1502
imp 1503 89
imp 483 1504
imp 608 1505
all 1506
imp 1507 89
imp 97 1508
imp 1509 89
imp 1510 89
imp 1500 1511
imp 1512 89
imp 1496 1513
all 1514
all 1515
imp 608 1493
imp 483 1517
all 1518
= 59 306
imp 1520 89
all 1521
imp 1522 89
imp 1523 608
imp 608 1523
imp 1525 89
imp 1524 1526
imp 1527 89
imp 1519 1528
all 1529
all 1530
all 1531
imp 666 1493
imp 483 1533
all 1534
imp 1523 483
imp 483 1523
imp 1537 89
imp 1536 1538
imp 1539 89
imp 1535 1540
all 1541
all 1542
all 1543
s 51
+ 1545 1
= 1546 5
imp 1547 89
all 1548
imp 1549 89
imp 1493 89
= 1 5
imp 1551 1552
imp 483 1553
all 1554
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 250
all 1559
= 1546 142
imp 1561 89
all 1562
imp 1563 89
= 1 142
imp 1551 1565
imp 560 1566
all 1567
imp 1568 89
imp 1564 1569
imp 1570 89
imp 1294 89
* 5 17
* 1 127
= 1573 1574
imp 1575 89
imp 1129 1576
imp 1390 1577
imp 1572 1578
imp 1571 1579
all 1580
all 1581
all 1582
all 1583
imp 201 89
imp 1585 219
all 1586
all 1587
all 283
imp 1589 89
imp 332 1590
all 1591
all 1592
all 1593
= 729 127
imp 1595 89
all 1596
imp 1597 89
s 148
+ 1599 1
= 1600 150
imp 1601 89
all 1602
imp 1603 89
imp 123 1604
imp 1598 1605
all 1606
all 1607
all 1608
all 1609
* 17 6
= 353 1611
imp 1612 89
all 1613
imp 1614 89
imp 332 1615
imp 328 1616
all 1617
all 1618
all 1619
+ 163 1
= 1621 142
imp 1622 89
all 1623
imp 1624 89
imp 219 1625
imp 1625 219
imp 1627 89
imp 1626 1628
imp 1629 89
imp 318 1630
imp 301 1631
all 1632
all 1633
all 1634
all 1635
imp 295 206
imp 305 1623
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 301 1642
imp 1643 89
imp 1637 1644
imp 1645 89
all 309
imp 1647 89
* 127 183
= 729 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 119
imp 1648 1654
imp 1646 1655
imp 301 1656
all 1657
all 1658
all 1659
all 1660
= 246 398
imp 1662 89
all 1663
imp 1664 89
= 729 390
imp 1666 89
all 1667
imp 1668 89
= 353 941
imp 1670 89
all 1671
imp 1672 89
* 258 393
s 1674
= 184 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 17
= 398 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
* 374 393
s 1689
= 7 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 5
= 398 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
= 949 0
imp 1704 206
v n13
= 246 1706
imp 1707 89
all 1708
imp 1709 89
v n14
= 7 1711
imp 1712 89
all 1713
imp 1714 89
* 1706 5
+ 1716 1
* 405 949
= 1717 1718
imp 1719 89
imp 1715 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1710 1725
imp 1726 89
imp 1705 1727
imp 1728 89
imp 1729 419
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1703 1734
imp 1688 1735
imp 1673 1736
all 1737
all 1738
all 1739
s 405
* 1741 364
s 1742
= 184 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 17
= 681 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
* 127 398
s 1757
+ 1758 1
* 405 393
= 1759 1760
imp 1761 89
all 1762
imp 1763 89
s 1760
+ 1765 1
* 398 258
= 1766 1767
imp 1768 89
all 1769
imp 1770 89
* 730 681
s 1772
= 7 1773
imp 1774 89
all 1775
imp 1776 89
* 1 1773
+ 1778 5
= 390 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1777 1784
imp 1785 89
= 13 1331
imp 1786 1787
all 1788
* 258 17
= 8 1790
imp 1789 1791
imp 1771 1792
imp 1764 1793
imp 1756 1794
imp 1740 1795
imp 1669 1796
imp 1665 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
= 1546 941
imp 1808 89
all 1809
imp 1810 89
= 59 944
imp 1812 89
all 1813
imp 1814 89
= 1 941
imp 1551 1816
imp 1815 1817
all 1818
imp 1819 89
imp 1811 1820
imp 1821 89
* 941 1
= 1823 398
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
+ 1036 1
= 1829 941
imp 1830 89
all 1831
imp 1832 89
* 51 364
s 1834
= 246 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 0
= 681 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
* 51 127
s 1849
= 246 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 0
= 142 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
= 353 944
imp 1864 89
all 1865
imp 1866 89
= 1706 0
imp 1868 206
= 246 1711
imp 1870 89
all 1871
imp 1872 89
v n15
= 7 1874
imp 1875 89
all 1876
imp 1877 89
* 1711 5
+ 1879 1
* 405 1706
= 1880 1881
imp 1882 89
imp 1878 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1873 1888
imp 1889 89
imp 1869 1890
imp 1891 89
imp 1892 419
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1703 1897
imp 1688 1898
imp 1867 1899
all 1900
all 1901
all 1902
* 258 681
s 1904
= 184 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 17
= 390 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
* 374 681
s 1919
= 7 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 5
= 390 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
* 405 1711
= 1717 1934
imp 1935 89
imp 1715 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1710 1941
imp 1942 89
imp 1705 1943
imp 1944 89
imp 1945 419
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1933 1950
imp 1918 1951
imp 1673 1952
all 1953
all 1954
all 1955
* 1036 364
s 1957
= 184 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 17
= 681 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
s 390
* 1972 127
s 1973
= 7 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 5
= 142 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
* 393 398
s 1988
+ 1989 1
* 941 1972
= 1990 1991
imp 1992 89
all 1993
imp 1994 89
* 390 941
s 1996
+ 1997 1
* 398 1036
= 1998 1999
imp 2000 89
all 2001
imp 2002 89
* 390 681
= 8 2004
imp 2003 2005
imp 1995 2006
imp 1987 2007
imp 1971 2008
imp 1956 2009
imp 1903 2010
imp 1863 2011
imp 1848 2012
imp 1833 2013
imp 1828 2014
imp 1665 2015
imp 1822 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
all 2025
all 2026
s 161
+ 2028 1
= 2029 163
imp 2030 89
all 2031
imp 2032 89
imp 123 2033
imp 328 2034
imp 1598 2035
all 2036
all 2037
all 2038
all 2039
s 163
+ 2041 1
= 2042 69
imp 2043 89
all 2044
imp 2045 89
= 353 17
imp 2047 89
all 2048
imp 2049 89
imp 2046 2050
all 2051
all 2052
all 2053
= 1546 681
imp 2055 89
all 2056
imp 2057 89
= 59 390
imp 2059 89
all 2060
imp 2061 89
= 1 681
imp 1551 2063
imp 2062 2064
all 2065
imp 2066 89
imp 2058 2067
imp 2068 89
* 681 1
= 2070 364
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
= 1545 0
imp 2076 1384
= 246 1545
imp 2078 89
all 2079
imp 2080 89
= 7 1545
imp 2082 89
all 2083
imp 2084 89
* 1545 142
+ 2086 1
= 2087 681
imp 2088 89
imp 2085 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2081 2094
imp 2095 89
imp 2077 2096
imp 2097 89
imp 2076 295
* 1545 127
+ 2100 1
= 2101 364
imp 2102 89
imp 2085 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2081 2108
imp 2109 89
imp 2099 2110
imp 2111 89
s 681
* 2113 5
s 2114
= 729 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 142
= 17 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
= 353 398
imp 2129 89
all 2130
imp 2131 89
= 944 0
imp 2133 206
= 246 949
imp 2135 89
all 2136
imp 2137 89
= 7 1706
imp 2139 89
all 2140
imp 2141 89
* 949 5
+ 2143 1
* 405 944
= 2144 2145
imp 2146 89
imp 2142 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2138 2152
imp 2153 89
imp 2134 2154
imp 2155 89
imp 2156 419
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 389 2161
imp 373 2162
imp 2132 2163
all 2164
all 2165
all 2166
imp 2167 89
imp 2128 2168
imp 2169 89
imp 2170 89
imp 352 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 353 923
imp 2180 89
all 2181
imp 2182 89
+ 928 127
= 17 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
= 955 1718
imp 2192 89
imp 953 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 948 2198
imp 2199 89
imp 943 2200
imp 2201 89
imp 2202 419
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 389 2207
imp 373 2208
imp 940 2209
all 2210
all 2211
all 2212
imp 2213 89
imp 2191 2214
imp 2215 89
imp 2216 89
imp 352 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
= 8 306
imp 2225 2226
imp 2179 2227
imp 2112 2228
imp 2098 2229
imp 2075 2230
imp 2069 2231
all 2232
all 2233
all 2234
all 2235
all 2236
all 2237
imp 2076 206
* 1545 5
+ 2240 1
= 2241 127
imp 2242 89
imp 2085 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2081 2248
imp 2249 89
imp 2239 2250
imp 2251 89
imp 2252 89
all 2253
= 281 142
imp 2255 89
imp 280 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 328 2261
imp 2262 89
imp 324 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
hyp
spec 336 5 2269
spec 2268 1545 2270
= 2087 390
imp 2272 89
imp 2085 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2081 2278
imp 2279 89
imp 2077 2280
imp 2281 89
= 2101 681
imp 2283 89
imp 2085 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2081 2289
imp 2290 89
imp 2099 2291
imp 2292 89
imp 389 1734
imp 373 2294
imp 2132 2295
all 2296
all 2297
all 2298
imp 2299 89
imp 2128 2300
imp 2301 89
imp 2302 89
imp 352 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 2144 1881
imp 2312 89
imp 2142 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2138 2318
imp 2319 89
imp 2134 2320
imp 2321 89
imp 2322 419
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 389 2327
imp 373 2328
imp 940 2329
all 2330
all 2331
all 2332
imp 2333 89
imp 2191 2334
imp 2335 89
imp 2336 89
imp 352 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2226 89
imp 2345 2346
imp 2347 89
imp 2348 89
imp 2311 2349
imp 2350 89
imp 2351 89
imp 2293 2352
imp 2353 89
imp 2354 89
imp 2282 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 2087 393
imp 2370 89
imp 2085 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2081 2376
imp 2377 89
imp 2077 2378
imp 2379 89
= 2101 390
imp 2381 89
imp 2085 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2081 2387
imp 2388 89
imp 2099 2389
imp 2390 89
imp 389 1897
imp 373 2392
imp 2132 2393
all 2394
all 2395
all 2396
imp 2397 89
imp 2128 2398
imp 2399 89
imp 2400 89
imp 352 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 389 1950
imp 373 2410
imp 940 2411
all 2412
all 2413
all 2414
imp 2415 89
imp 2191 2416
imp 2417 89
imp 2418 89
imp 352 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 2346
imp 2428 89
imp 2429 89
imp 2409 2430
imp 2431 89
imp 2432 89
imp 2391 2433
imp 2434 89
imp 2435 89
imp 2380 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2191 979
imp 2451 89
imp 2452 89
imp 352 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 1067 2163
all 2464
all 2465
all 2466
imp 2467 89
imp 845 2468
imp 2469 89
imp 2470 89
imp 352 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 1717 1080
imp 2483 89
imp 1715 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 1710 2489
imp 2490 89
imp 1705 2491
imp 2492 89
imp 2493 419
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 389 2498
imp 373 2499
imp 1067 2500
all 2501
all 2502
all 2503
imp 2504 89
imp 845 2505
imp 2506 89
imp 2507 89
imp 352 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
all 2519
spec 1119 127 2269
spec 2520 17 2521
spec 2482 5 2522
= 2087 398
imp 2524 89
imp 2085 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2081 2530
imp 2531 89
imp 2077 2532
imp 2533 89
= 2101 393
imp 2535 89
imp 2085 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2081 2541
imp 2542 89
imp 2099 2543
imp 2544 89
= 1711 0
imp 2546 206
= 246 1874
imp 2548 89
all 2549
imp 2550 89
v n16
= 7 2552
imp 2553 89
all 2554
imp 2555 89
* 1874 5
+ 2557 1
= 2558 1934
imp 2559 89
imp 2556 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2551 2565
imp 2566 89
imp 2547 2567
imp 2568 89
imp 2569 419
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 389 2574
imp 373 2575
imp 2132 2576
all 2577
all 2578
all 2579
imp 2580 89
imp 2128 2581
imp 2582 89
imp 2583 89
imp 352 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
* 405 1874
= 1880 2593
imp 2594 89
imp 1878 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 1873 2600
imp 2601 89
imp 1869 2602
imp 2603 89
imp 2604 419
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 389 2609
imp 373 2610
imp 940 2611
all 2612
all 2613
all 2614
imp 2615 89
imp 2191 2616
imp 2617 89
imp 2618 89
imp 352 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 2346
imp 2628 89
imp 2629 89
imp 2592 2630
imp 2631 89
imp 2632 89
imp 2545 2633
imp 2634 89
imp 2635 89
imp 2534 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2225 89
all 2651
imp 1067 2329
all 2653
all 2654
all 2655
imp 2656 89
imp 845 2657
imp 2658 89
imp 2659 89
imp 352 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
spec 2520 142 2521
spec 2671 5 2672
= 2087 941
imp 2674 89
imp 2085 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2081 2680
imp 2681 89
imp 2077 2682
imp 2683 89
= 2101 398
imp 2685 89
imp 2085 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2081 2691
imp 2692 89
imp 2099 2693
imp 2694 89
= 1874 0
imp 2696 206
= 246 2552
imp 2698 89
all 2699
imp 2700 89
v n17
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 2552 5
+ 2707 1
= 2708 2593
imp 2709 89
imp 2706 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2701 2715
imp 2716 89
imp 2697 2717
imp 2718 89
imp 2719 419
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 389 2724
imp 373 2725
imp 2132 2726
all 2727
all 2728
all 2729
imp 2730 89
imp 2128 2731
imp 2732 89
imp 2733 89
imp 352 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
* 405 2552
= 2558 2743
imp 2744 89
imp 2556 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2551 2750
imp 2751 89
imp 2547 2752
imp 2753 89
imp 2754 419
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 389 2759
imp 373 2760
imp 940 2761
all 2762
all 2763
all 2764
imp 2765 89
imp 2191 2766
imp 2767 89
imp 2768 89
imp 352 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 2346
imp 2778 89
imp 2779 89
imp 2742 2780
imp 2781 89
imp 2782 89
imp 2695 2783
imp 2784 89
imp 2785 89
imp 2684 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
= 681 0
imp 2076 2801
* 1545 390
+ 2803 1
= 2804 398
imp 2805 89
imp 2085 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2081 2811
imp 2812 89
imp 2802 2813
imp 2814 89
s 398
* 2816 5
s 2817
= 729 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 142
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
= 353 949
imp 2832 89
all 2833
imp 2834 89
imp 2835 2576
all 2836
all 2837
all 2838
imp 2839 89
imp 2831 2840
imp 2841 89
imp 2842 89
imp 352 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
* 681 17
= 8 2852
imp 2853 89
imp 2627 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
imp 2545 2860
imp 2861 89
imp 2862 89
imp 2815 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
spec 2798 127 2269
imp 2076 991
* 1545 681
+ 2877 1
= 2878 393
imp 2879 89
imp 2085 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2081 2885
imp 2886 89
imp 2876 2887
imp 2888 89
= 142 0
imp 2076 2890
* 1545 364
+ 2892 1
= 2893 390
imp 2894 89
imp 2085 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2081 2900
imp 2901 89
imp 2891 2902
imp 2903 89
* 1036 5
s 2905
= 729 2906
imp 2907 89
all 2908
imp 2909 89
* 1 2906
+ 2911 142
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2910 2917
imp 2918 89
imp 1867 2393
all 2920
all 2921
all 2922
imp 2923 89
imp 2919 2924
imp 2925 89
imp 2926 89
imp 352 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
* 1972 5
s 2936
= 353 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 127
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
imp 1673 2411
all 2951
all 2952
all 2953
imp 2954 89
imp 2950 2955
imp 2956 89
imp 2957 89
imp 352 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
* 364 142
= 8 2967
imp 2968 89
imp 2966 2969
imp 2970 89
imp 2971 89
imp 2935 2972
imp 2973 89
imp 2974 89
imp 2904 2975
imp 2976 89
imp 2977 89
imp 2889 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
spec 2872 17 2269
+ 730 1
= 2988 2937
imp 2989 89
all 2990
imp 2991 89
+ 2942 364
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
imp 1673 2295
all 3001
all 3002
all 3003
imp 3004 89
imp 3000 3005
imp 3006 89
imp 3007 89
imp 352 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 353 2115
imp 3017 89
all 3018
imp 3019 89
+ 2120 127
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 2132 2329
all 3029
all 3030
all 3031
imp 3032 89
imp 3028 3033
imp 3034 89
imp 3035 89
imp 352 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
= 25 1331
imp 3045 89
imp 3044 3046
imp 3047 89
imp 3048 89
imp 3016 3049
imp 3050 89
imp 3051 89
imp 2098 3052
imp 3053 89
imp 3054 89
imp 2904 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
spec 2984 5 2269
imp 2225 2346
imp 3062 89
imp 3063 89
imp 2179 3064
imp 3065 89
imp 3066 89
imp 2112 3067
imp 3068 89
imp 3069 89
imp 2098 3070
imp 3071 89
spec 3058 1 2269
mp 2098 2269 2269
mp 2112 2269 2269
mp 2179 2269 2269
mp 2225 2269 2269
= 1546 390
imp 3078 89
all 3079
imp 3080 89
= 59 393
imp 3082 89
all 3083
imp 3084 89
= 1 390
imp 1551 3086
imp 3085 3087
all 3088
imp 3089 89
imp 3081 3090
imp 3091 89
* 390 1
= 3093 681
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3044 3045
imp 3016 3099
imp 2098 3100
imp 2904 3101
imp 3098 3102
imp 3092 3103
= 1546 393
imp 3105 89
all 3106
imp 3107 89
= 59 398
imp 3109 89
all 3110
imp 3111 89
= 1 393
imp 1551 3113
imp 3112 3114
all 3115
imp 3116 89
imp 3108 3117
imp 3118 89
* 393 1
= 3120 390
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 2966 2968
imp 2935 3126
imp 2904 3127
imp 2889 3128
imp 3125 3129
imp 3119 3130
all 3131
= 1546 398
imp 3133 89
all 3134
imp 3135 89
= 59 941
imp 3137 89
all 3138
imp 3139 89
= 1 398
imp 1551 3141
imp 3140 3142
all 3143
imp 3144 89
imp 3136 3145
imp 3146 89
* 398 1
= 3148 393
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 2627 2853
imp 2851 3154
imp 2545 3155
imp 2815 3156
imp 3153 3157
imp 3147 3158
all 3159
all 3160
imp 2777 2226
imp 2742 3162
imp 2695 3163
imp 2684 3164
imp 1828 3165
imp 1822 3166
all 3167
all 3168
all 3169
= 1546 944
imp 3171 89
all 3172
imp 3173 89
= 59 949
imp 3175 89
all 3176
imp 3177 89
= 1 944
imp 1551 3179
imp 3178 3180
all 3181
imp 3182 89
imp 3174 3183
imp 3184 89
* 944 1
= 3186 364
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
= 2087 944
imp 3192 89
imp 2085 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 2081 3198
imp 3199 89
imp 2077 3200
imp 3201 89
= 2552 0
imp 3203 206
= 246 2702
imp 3205 89
all 3206
imp 3207 89
v n18
= 7 3209
imp 3210 89
all 3211
imp 3212 89
* 2702 5
+ 3214 1
= 3215 2145
imp 3216 89
imp 3213 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3208 3222
imp 3223 89
imp 3204 3224
imp 3225 89
imp 3226 419
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 389 3231
imp 373 3232
imp 2132 3233
all 3234
all 3235
all 3236
imp 3237 89
imp 2128 3238
imp 3239 89
imp 3240 89
imp 352 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
* 405 2702
= 955 3250
imp 3251 89
imp 953 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 948 3257
imp 3258 89
imp 943 3259
imp 3260 89
imp 3261 419
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 389 3266
imp 373 3267
imp 940 3268
all 3269
all 3270
all 3271
imp 3272 89
imp 2191 3273
imp 3274 89
imp 3275 89
imp 352 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 2226
imp 3249 3285
imp 2112 3286
imp 3202 3287
imp 3191 3288
imp 3185 3289
all 3290
all 3291
all 3292
all 3293
spec 2237 364 2269
spec 3294 142 3295
spec 3170 127 3296
spec 3161 17 3297
spec 3132 5 3298
spec 3104 1 3299
mp 2069 3300 2269
mp 2075 3301 2269
mp 2098 3302 2269
mp 2112 3303 2269
mp 2179 3304 2269
mp 2225 3305 2269
mp 2226 3077 3306
intro 3307
mp 3063 3076 3308
intro 3309
mp 3066 3075 3310
intro 3311
mp 3069 3074 3312
intro 3313
mp 3072 3073 3314
intro 3315
mp 3060 3061 3316
intro 3317
mp 2986 2987 3318
intro 3319
mp 2874 2875 3320
intro 3321
mp 2800 2269 3322
intro 3323
gen 3324
mp 2652 2673 3325
intro 3326
dne 3327
mp 2650 2269 3328
intro 3329
gen 3330
mp 2463 2523 3331
intro 3332
dne 3333
mp 2450 2269 3334
intro 3335
gen 3336
mp 2254 2271 3337
intro 3338
dne 3339
mp 2369 2269 3340
intro 3341
gen 3342
mp 2254 2271 3343
intro 3344
dne 3345
intro 3346
intro 3347
gen 3348
gen 3349
intro 3350
= 18 1331
+ 127 17
= 3353 2967
imp 3000 2955
imp 3355 89
imp 3356 89
imp 352 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
+ 142 127
* 681 364
= 3365 3366
+ 364 142
= 3368 2004
+ 2113 1
* 1036 127
s 3371
= 3370 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 681
= 142 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 1933 1897
imp 1918 3386
imp 1867 3387
all 3388
all 3389
all 3390
= 3186 941
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
+ 2816 1
= 3397 944
imp 3398 89
all 3399
imp 3400 89
* 51 142
s 3402
= 246 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 0
= 364 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
* 51 17
s 3417
= 246 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 0
= 127 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
* 258 390
s 3432
= 184 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 17
= 393 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
* 374 390
s 3447
= 7 3448
imp 3449 89
all 3450
imp 3451 89
* 1 3448
+ 3453 5
= 393 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3452 3459
imp 3460 89
imp 3461 2574
imp 3446 3462
imp 2835 3463
all 3464
all 3465
all 3466
= 184 576
imp 3468 89
all 3469
imp 3470 89
* 1 576
+ 3472 17
= 681 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
* 374 364
s 3481
= 7 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 5
= 681 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 2609
imp 3480 3496
imp 1867 3497
all 3498
all 3499
all 3500
+ 1972 1
* 2816 142
s 3503
= 3502 3504
imp 3505 89
all 3506
imp 3507 89
* 1 3504
+ 3509 390
= 364 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3508 3515
imp 3516 89
* 1036 17
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 5
= 127 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
* 398 941
s 3533
+ 3534 1
* 944 1036
= 3535 3536
imp 3537 89
all 3538
imp 3539 89
* 393 944
s 3541
+ 3542 1
* 941 2816
= 3543 3544
imp 3545 89
all 3546
imp 3547 89
+ 681 1
* 393 390
= 3549 3550
imp 3548 3551
imp 3540 3552
imp 3532 3553
imp 3517 3554
imp 3501 3555
imp 3467 3556
imp 3431 3557
imp 3416 3558
imp 3401 3559
imp 3396 3560
imp 1073 3561
imp 3185 3562
= 1546 949
imp 3564 89
all 3565
imp 3566 89
= 59 1706
imp 3568 89
all 3569
imp 3570 89
= 1 949
imp 1551 3572
imp 3571 3573
all 3574
imp 3575 89
imp 3567 3576
imp 3577 89
* 949 1
= 3579 944
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
s 941
+ 3585 1
= 3586 949
imp 3587 89
all 3588
imp 3589 89
= 353 1706
imp 3591 89
all 3592
imp 3593 89
imp 1703 2724
imp 1688 3595
imp 3594 3596
all 3597
all 3598
all 3599
imp 1933 2759
imp 1918 3601
imp 2835 3602
all 3603
all 3604
all 3605
* 3585 364
s 3607
= 184 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 17
= 681 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
* 2816 127
s 3622
= 7 3623
imp 3624 89
all 3625
imp 3626 89
* 1 3623
+ 3628 5
= 142 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3627 3634
imp 3635 89
* 941 944
s 3637
+ 3638 1
* 949 2816
= 3639 3640
imp 3641 89
all 3642
imp 3643 89
* 398 949
s 3645
+ 3646 1
* 944 3585
= 3647 3648
imp 3649 89
all 3650
imp 3651 89
* 398 393
= 8 3653
imp 3652 3654
imp 3644 3655
imp 3636 3656
imp 3621 3657
imp 3606 3658
imp 3600 3659
imp 1863 3660
imp 1848 3661
imp 3590 3662
imp 3584 3663
imp 948 3664
imp 3578 3665
all 3666
= 1546 1706
imp 3668 89
all 3669
imp 3670 89
= 59 1711
imp 3672 89
all 3673
imp 3674 89
= 1 1706
imp 1551 3676
imp 3675 3677
all 3678
imp 3679 89
imp 3671 3680
imp 3681 89
* 1706 1
= 3683 949
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
s 944
+ 3689 1
= 3690 1706
imp 3691 89
all 3692
imp 3693 89
* 51 681
s 3695
= 246 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 0
= 390 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
= 364 1856
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 1854 3714
imp 3715 89
= 353 1711
imp 3717 89
all 3718
imp 3719 89
* 258 398
s 3721
= 184 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 17
= 941 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
* 374 398
s 3736
= 7 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 5
= 941 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
= 3215 2743
imp 3751 89
imp 3213 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3208 3757
imp 3758 89
imp 3204 3759
imp 3760 89
imp 3761 419
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3750 3766
imp 3735 3767
imp 3720 3768
all 3769
all 3770
all 3771
= 393 1911
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 1909 3777
imp 3778 89
= 393 1926
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 1924 3784
imp 3785 89
= 2708 3250
imp 3787 89
imp 2706 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 2701 3793
imp 3794 89
imp 2697 3795
imp 3796 89
imp 3797 419
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3786 3802
imp 3779 3803
imp 3594 3804
all 3805
all 3806
all 3807
* 3689 681
s 3809
= 184 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 17
= 390 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
* 3585 127
s 3824
= 7 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 5
= 364 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
* 944 949
s 3839
+ 3840 1
* 1706 3585
= 3841 3842
imp 3843 89
all 3844
imp 3845 89
* 941 1706
s 3847
+ 3848 1
* 949 3689
= 3849 3850
imp 3851 89
all 3852
imp 3853 89
* 941 398
= 8 3855
imp 3854 3856
imp 3846 3857
imp 3838 3858
imp 3823 3859
imp 3808 3860
imp 3772 3861
imp 3716 3862
imp 3709 3863
imp 3694 3864
imp 3688 3865
imp 2138 3866
imp 3682 3867
all 3868
all 3869
= 1546 1711
imp 3871 89
all 3872
imp 3873 89
= 59 1874
imp 3875 89
all 3876
imp 3877 89
= 1 1711
imp 1551 3879
imp 3878 3880
all 3881
imp 3882 89
imp 3874 3883
imp 3884 89
* 1711 1
= 3886 1706
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
s 949
+ 3892 1
= 3893 1711
imp 3894 89
all 3895
imp 3896 89
* 51 390
s 3898
= 246 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 0
= 393 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
= 353 1874
imp 3913 89
all 3914
imp 3915 89
* 258 941
s 3917
= 184 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 17
= 944 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
* 374 941
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 944 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
= 2702 0
imp 3947 206
= 246 3209
imp 3949 89
all 3950
imp 3951 89
v n19
= 7 3953
imp 3954 89
all 3955
imp 3956 89
* 3209 5
+ 3958 1
= 3959 3250
imp 3960 89
imp 3957 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3952 3966
imp 3967 89
imp 3948 3968
imp 3969 89
imp 3970 419
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3946 3975
imp 3931 3976
imp 3916 3977
all 3978
all 3979
all 3980
* 405 3209
= 3215 3982
imp 3983 89
imp 3213 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3208 3989
imp 3990 89
imp 3204 3991
imp 3992 89
imp 3993 419
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 1933 3998
imp 1918 3999
imp 3720 4000
all 4001
all 4002
all 4003
* 3892 390
s 4005
= 184 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 17
= 393 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
* 3689 127
s 4020
= 7 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 5
= 142 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
* 949 1706
s 4035
+ 4036 1
* 1711 3689
= 4037 4038
imp 4039 89
all 4040
imp 4041 89
* 944 1711
s 4043
+ 4044 1
* 1706 3892
= 4045 4046
imp 4047 89
all 4048
imp 4049 89
* 944 941
= 8 4051
imp 4050 4052
imp 4042 4053
imp 4034 4054
imp 4019 4055
imp 4004 4056
imp 3981 4057
imp 1863 4058
imp 3912 4059
imp 3897 4060
imp 3891 4061
imp 1710 4062
imp 3885 4063
all 4064
all 4065
all 4066
= 1546 1874
imp 4068 89
all 4069
imp 4070 89
= 59 2552
imp 4072 89
all 4073
imp 4074 89
= 1 1874
imp 1551 4076
imp 4075 4077
all 4078
imp 4079 89
imp 4071 4080
imp 4081 89
* 1874 1
= 4083 1711
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
s 1706
+ 4089 1
= 4090 1874
imp 4091 89
all 4092
imp 4093 89
= 398 1841
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 1839 4099
imp 4100 89
= 353 2552
imp 4102 89
all 4103
imp 4104 89
= 949 1681
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 1679 4110
imp 4111 89
= 949 1696
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 1694 4117
imp 4118 89
= 3209 0
imp 4120 206
= 246 3953
imp 4122 89
all 4123
imp 4124 89
v n20
= 7 4126
imp 4127 89
all 4128
imp 4129 89
* 3953 5
+ 4131 1
= 4132 3982
imp 4133 89
imp 4130 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4125 4139
imp 4140 89
imp 4121 4141
imp 4142 89
imp 4143 419
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4119 4148
imp 4112 4149
imp 4105 4150
all 4151
all 4152
all 4153
* 405 3953
= 3959 4155
imp 4156 89
imp 3957 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 3952 4162
imp 4163 89
imp 3948 4164
imp 4165 89
imp 4166 419
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 1933 4171
imp 1918 4172
imp 3916 4173
all 4174
all 4175
all 4176
* 4089 364
s 4178
= 184 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 17
= 398 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
* 3892 127
s 4193
= 7 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 5
= 142 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
* 1706 1711
s 4208
+ 4209 1
* 1874 3892
= 4210 4211
imp 4212 89
all 4213
imp 4214 89
* 949 1874
s 4216
+ 4217 1
* 1711 4089
= 4218 4219
imp 4220 89
all 4221
imp 4222 89
* 949 944
= 8 4224
imp 4223 4225
imp 4215 4226
imp 4207 4227
imp 4192 4228
imp 4177 4229
imp 4154 4230
imp 1863 4231
imp 4101 4232
imp 4094 4233
imp 4088 4234
imp 1873 4235
imp 4082 4236
all 4237
all 4238
all 4239
all 4240
= 1546 2552
imp 4242 89
all 4243
imp 4244 89
= 59 2702
imp 4246 89
all 4247
imp 4248 89
= 1 2552
imp 1551 4250
imp 4249 4251
all 4252
imp 4253 89
imp 4245 4254
imp 4255 89
* 2552 1
= 4257 1874
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
s 1711
+ 4263 1
= 4264 2552
imp 4265 89
all 4266
imp 4267 89
= 353 2702
imp 4269 89
all 4270
imp 4271 89
= 3953 0
imp 4273 206
= 246 4126
imp 4275 89
all 4276
imp 4277 89
v n21
= 7 4279
imp 4280 89
all 4281
imp 4282 89
* 4126 5
+ 4284 1
= 4285 4155
imp 4286 89
imp 4283 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4278 4292
imp 4293 89
imp 4274 4294
imp 4295 89
imp 4296 419
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 1703 4301
imp 1688 4302
imp 4272 4303
all 4304
all 4305
all 4306
* 405 4126
= 4132 4308
imp 4309 89
imp 4130 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4125 4315
imp 4316 89
imp 4121 4317
imp 4318 89
imp 4319 419
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 1933 4324
imp 1918 4325
imp 4105 4326
all 4327
all 4328
all 4329
* 4263 364
s 4331
= 184 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 17
= 681 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
* 4089 127
s 4346
= 7 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 5
= 142 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
* 1711 1874
s 4361
+ 4362 1
* 2552 4089
= 4363 4364
imp 4365 89
all 4366
imp 4367 89
* 1706 2552
s 4369
+ 4370 1
* 1874 4263
= 4371 4372
imp 4373 89
all 4374
imp 4375 89
* 1706 949
= 8 4377
imp 4376 4378
imp 4368 4379
imp 4360 4380
imp 4345 4381
imp 4330 4382
imp 4307 4383
imp 1863 4384
imp 1848 4385
imp 4268 4386
imp 4262 4387
imp 2551 4388
imp 4256 4389
all 4390
all 4391
all 4392
all 4393
all 4394
= 1546 2702
imp 4396 89
all 4397
imp 4398 89
= 59 3209
imp 4400 89
all 4401
imp 4402 89
= 1 2702
imp 1551 4404
imp 4403 4405
all 4406
imp 4407 89
imp 4399 4408
imp 4409 89
* 2702 1
= 4411 2552
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
s 1874
+ 4417 1
= 4418 2702
imp 4419 89
all 4420
imp 4421 89
= 353 3209
imp 4423 89
all 4424
imp 4425 89
= 4126 0
imp 4427 206
= 246 4279
imp 4429 89
all 4430
imp 4431 89
v n22
= 7 4433
imp 4434 89
all 4435
imp 4436 89
* 4279 5
+ 4438 1
= 4439 4308
imp 4440 89
imp 4437 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4432 4446
imp 4447 89
imp 4428 4448
imp 4449 89
imp 4450 419
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 1703 4455
imp 1688 4456
imp 4426 4457
all 4458
all 4459
all 4460
* 405 4279
= 4285 4462
imp 4463 89
imp 4283 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4278 4469
imp 4470 89
imp 4274 4471
imp 4472 89
imp 4473 419
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 1933 4478
imp 1918 4479
imp 1673 4480
all 4481
all 4482
all 4483
* 4417 364
s 4485
= 184 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 17
= 681 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
* 1874 2552
s 4500
+ 4501 1
* 2702 1972
= 4502 4503
imp 4504 89
all 4505
imp 4506 89
* 390 2702
s 4508
+ 4509 1
* 2552 4417
= 4510 4511
imp 4512 89
all 4513
imp 4514 89
* 1711 681
= 8 4516
imp 4515 4517
imp 4507 4518
imp 1987 4519
imp 4499 4520
imp 4484 4521
imp 4461 4522
imp 1863 4523
imp 1848 4524
imp 4422 4525
imp 4416 4526
imp 2701 4527
imp 4410 4528
all 4529
all 4530
all 4531
all 4532
all 4533
all 4534
= 1546 3209
imp 4536 89
all 4537
imp 4538 89
= 59 3953
imp 4540 89
all 4541
imp 4542 89
= 1 3209
imp 1551 4544
imp 4543 4545
all 4546
imp 4547 89
imp 4539 4548
imp 4549 89
* 3209 1
= 4551 2702
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
= 1829 3209
imp 4557 89
all 4558
imp 4559 89
= 4279 0
imp 4561 206
= 246 4433
imp 4563 89
all 4564
imp 4565 89
v n23
= 7 4567
imp 4568 89
all 4569
imp 4570 89
* 4433 5
+ 4572 1
= 4573 4462
imp 4574 89
imp 4571 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4566 4580
imp 4581 89
imp 4562 4582
imp 4583 89
imp 4584 419
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 1703 4589
imp 1688 4590
imp 1867 4591
all 4592
all 4593
all 4594
* 405 4433
= 4439 4596
imp 4597 89
imp 4437 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4432 4603
imp 4604 89
imp 4428 4605
imp 4606 89
imp 4607 419
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 1933 4612
imp 1918 4613
imp 1673 4614
all 4615
all 4616
all 4617
* 393 2702
s 4619
+ 4620 1
* 3209 1972
= 4621 4622
imp 4623 89
all 4624
imp 4625 89
* 390 3209
s 4627
+ 4628 1
* 2702 1036
= 4629 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 2005
imp 4626 4635
imp 1987 4636
imp 1971 4637
imp 4618 4638
imp 4595 4639
imp 1863 4640
imp 1848 4641
imp 4560 4642
imp 4556 4643
imp 3208 4644
imp 4550 4645
all 4646
all 4647
all 4648
all 4649
all 4650
all 4651
all 4652
= 1546 3953
imp 4654 89
all 4655
imp 4656 89
= 59 4126
imp 4658 89
all 4659
imp 4660 89
= 1 3953
imp 1551 4662
imp 4661 4663
all 4664
imp 4665 89
imp 4657 4666
imp 4667 89
* 3953 1
= 4669 398
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
= 1829 3953
imp 4675 89
all 4676
imp 4677 89
= 4433 0
imp 4679 206
= 246 4567
imp 4681 89
all 4682
imp 4683 89
v n24
= 7 4685
imp 4686 89
all 4687
imp 4688 89
* 4567 5
+ 4690 1
= 4691 1881
imp 4692 89
imp 4689 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4684 4698
imp 4699 89
imp 4680 4700
imp 4701 89
imp 4702 419
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 1703 4707
imp 1688 4708
imp 1867 4709
all 4710
all 4711
all 4712
* 405 4567
= 1717 4714
imp 4715 89
imp 1715 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 1710 4721
imp 4722 89
imp 1705 4723
imp 4724 89
imp 4725 419
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 1933 4730
imp 1918 4731
imp 1673 4732
all 4733
all 4734
all 4735
* 3953 1972
= 1990 4737
imp 4738 89
all 4739
imp 4740 89
* 390 3953
s 4742
+ 4743 1
= 4744 1999
imp 4745 89
all 4746
imp 4747 89
imp 4748 2005
imp 4741 4749
imp 1987 4750
imp 1971 4751
imp 4736 4752
imp 4713 4753
imp 1863 4754
imp 1848 4755
imp 4678 4756
imp 4674 4757
imp 1665 4758
imp 4668 4759
all 4760
all 4761
all 4762
all 4763
all 4764
all 4765
all 4766
all 4767
spec 2026 398 2269
spec 4768 393 4769
spec 4653 390 4770
spec 4535 681 4771
spec 4395 127 4772
spec 4241 17 4773
spec 4067 5 4774
spec 3870 1 4775
spec 3667 364 4776
spec 3563 142 4777
mp 1822 4778 2269
= 0 393
imp 4780 89
= 2 398
imp 4782 89
all 4783
imp 4784 89
= 0 1
imp 4786 89
imp 4787 250
imp 112 4788
spec 225 0 2269
spec 4789 393 4790
spec 112 393 2269
mp 4785 4791 4792
= 393 0
* 398 0
= 4795 393
spec 1825 0 2269
* 941 0
= 4798 1
refl 393
law 4800
subst 3141 393 0 2269 4801
mul0 398
law 4803
subst 4799 0 393 4802 4804
mp 4796 4797 4805
intro 4806
mp 1827 2269 4807
intro 4808
refl 0
law 4810
subst 206 0 393 2269 4811
mp 4794 4809 4812
intro 4813
mp 4781 4793 4814
mp 1665 4779 4815
mp 1828 4816 2269
+ 941 1
= 4818 393
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
+ 944 1
= 4824 5
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4829 1077
spec 727 398 2269
spec 4830 390 4831
= 3586 941
imp 4833 89
all 4834
imp 4835 89
spec 196 398 2269
* 1545 941
+ 4838 1
= 4839 941
imp 4840 89
all 4841
imp 4842 89
= 3586 4838
imp 4844 89
all 4845
imp 4846 89
* 1545 944
= 3690 4848
imp 4849 89
all 4850
imp 4851 89
+ 4848 1
= 4853 5
imp 4854 89
all 4855
imp 4856 89
= 3690 5
imp 4858 89
all 4859
imp 4860 89
imp 4857 4861
imp 4852 4862
= 3893 17
imp 4864 89
all 4865
imp 4866 89
= 3893 5
imp 4868 89
all 4869
imp 4870 89
imp 123 4871
imp 4867 4872
all 4873
* 1545 398
spec 140 2816 2269
spec 4874 4875 4876
spec 4863 398 4877
= 7 4848
imp 4879 89
all 4880
imp 4881 89
* 51 398
spec 56 398 2269
* 51 944
s 4885
+ 4886 1
= 4887 5
imp 4888 89
all 4889
imp 4890 89
refl 4875
law 4892
= 4818 941
imp 4894 89
all 4895
imp 4896 89
= 1546 1545
imp 4898 89
all 4899
imp 4900 89
= 4887 2240
imp 4902 89
all 4903
imp 4904 89
imp 4828 4905
imp 948 4906
imp 4901 4907
+ 3418 1
= 4909 2240
imp 4910 89
all 4911
imp 4912 89
imp 123 4913
imp 328 4914
imp 4901 4915
all 4916
= 1546 127
imp 4918 89
all 4919
imp 4920 89
= 4909 163
imp 4922 89
all 4923
imp 4924 89
imp 123 4925
imp 328 4926
imp 4921 4927
all 4928
all 4929
spec 2039 51 2269
spec 4930 1545 4931
spec 4917 398 4932
spec 4908 398 4933
+ 1545 0
= 4935 1545
spec 4899 0 2269
= 4935 1
+ 51 51
= 1 1545
= 1 4939
= 4939 1
+ 51 0
s 4943
= 4944 208
add0 51
law 4946
refl 4944
law 4948
subst 4945 4943 51 4947 4949
addS 51 0
law 4951
subst 4942 4944 1545 4950 4952
refl 4939
law 4954
subst 4941 4939 1545 4953 4955
refl 1545
law 4957
subst 4940 1545 4939 4956 4958
+ 4939 0
add0 4939
law 4961
+ 1 0
= 4935 4963
refl 4935
law 4965
subst 4964 1545 4939 4956 4966
subst 4938 4960 4939 4962 4967
subst 4938 4939 1545 4959 4968
mp 4936 4937 4969
intro 4970
mp 4901 4934 4971
spec 1559 398 2269
mp 1822 4973 2269
mp 1073 4972 4974
spec 107 398 2269
mp 4897 4975 4976
subst 4891 4875 4875 4893 4977
subst 4882 4883 398 4884 4978
mp 4847 4878 4979
* 1545 393
+ 4981 1
= 4982 941
imp 4983 89
all 4984
imp 4985 89
= 4839 4981
imp 4987 89
all 4988
imp 4989 89
= 4853 4875
imp 4991 89
all 4992
imp 4993 89
+ 4875 1
= 4995 5
imp 4996 89
all 4997
imp 4998 89
imp 4999 4857
imp 4994 5000
* 1545 949
+ 5002 1
= 5003 17
imp 5004 89
all 5005
imp 5006 89
= 5003 5
imp 5008 89
all 5009
imp 5010 89
imp 123 5011
imp 5007 5012
all 5013
spec 140 4875 2269
spec 5014 2803 5015
spec 5001 398 5016
= 4853 2240
imp 5018 89
all 5019
imp 5020 89
imp 4828 5021
imp 4901 5022
* 1545 17
+ 5024 1
= 5025 2240
imp 5026 89
all 5027
imp 5028 89
imp 123 5029
imp 4901 5030
all 5031
= 5025 163
imp 5033 89
all 5034
imp 5035 89
imp 123 5036
imp 4921 5037
all 5038
all 5039
spec 172 1545 2269
spec 5040 1545 5041
spec 5032 398 5042
spec 5023 390 5043
spec 107 1545 2269
mp 4901 5044 5045
mp 4822 5046 2269
mp 4990 5017 5047
imp 2076 391
imp 2085 4984
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 2081 5054
imp 5055 89
imp 5049 5056
imp 5057 89
= 2241 944
imp 5059 89
imp 2085 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 2081 5065
imp 5066 89
imp 2239 5067
imp 5068 89
all 5060
imp 5070 89
imp 5069 5071
= 281 949
imp 5073 89
imp 280 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 328 5079
imp 5080 89
imp 324 5081
imp 5082 89
all 5074
imp 5084 89
imp 5083 5085
all 5086
spec 1593 398 2269
spec 5087 1545 5088
spec 5072 390 5089
mp 5058 5090 2269
mp 4986 5048 5091
mp 4843 4980 5092
mp 4836 4837 5093
intro 5094
mp 4823 4832 5095
mp 1833 4817 5096
mp 1863 5097 2269
mp 352 5098 2269
mp 3391 5099 2269
mp 2954 5100 2269
mp 3385 5101 2269
mp 3000 5102 2269
* 1988 1545
s 5104
+ 5105 1
* 1991 1545
= 5106 5107
imp 5108 89
all 5109
imp 5110 89
* 3533 5
s 5112
+ 5113 1
* 3536 5
= 5114 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 3540
* 3637 5
s 5121
+ 5122 1
= 5123 69
imp 5124 89
all 5125
imp 5126 89
= 3639 17
imp 5128 89
all 5129
imp 5130 89
imp 5127 5131
all 5132
* 398 2113
* 390 393
spec 2053 5135 2269
spec 5133 5134 5136
spec 5120 1545 5137
* 3536 1545
= 7 5139
imp 5140 89
all 5141
imp 5142 89
* 2803 393
* 5135 1545
* 4981 398
= 5146 1
+ 5135 5135
= 1 5104
= 5104 1
* 5135 4939
* 1988 4939
= 5152 1
* 5135 51
+ 5154 5154
* 1988 51
+ 5156 5156
= 5157 1
+ 5135 5154
+ 1988 5156
+ 1988 1
= 5160 5161
spec 53 5135 2269
refl 5159
law 5164
subst 5162 5154 5135 5163 5165
+ 1 5156
= 5157 5167
refl 5155
law 5169
subst 5168 5154 5135 5163 5170
subst 5158 5159 5148 5166 5171
* 1988 246
* 1988 1
+ 5156 5174
= 5173 5175
* 3533 8
* 3533 1
+ 5112 5178
= 5177 5179
all 5180
spec 74 5135 2269
spec 5181 51 5182
spec 5176 51 5183
subst 5153 5155 5148 5172 5184
= 5104 5174
refl 5145
law 5187
subst 5186 1545 4939 4956 5188
subst 5150 5151 5148 5185 5189
subst 5149 5145 5148 5190 5188
+ 390 390
* 5192 393
+ 393 393
* 5194 1
+ 3120 3120
= 5195 5196
+ 398 5
* 5198 1
+ 3148 59
= 5199 5200
all 5201
spec 80 390 2269
spec 5202 390 5203
spec 5197 393 5204
* 1 398
= 5146 5206
= 4981 1
* 4939 390
* 4939 393
= 5210 1
+ 3898 3898
* 51 393
+ 5213 5213
= 5214 1
+ 390 3898
+ 393 5213
+ 393 1
= 5217 5218
spec 56 390 2269
refl 5216
law 5221
subst 5219 3898 390 5220 5222
+ 1 5213
= 5214 5224
refl 5212
law 5226
subst 5225 3898 390 5220 5227
subst 5215 5216 5192 5223 5228
* 4939 1
+ 55 55
= 5230 5231
+ 51 5
* 5233 1
+ 55 59
= 5234 5235
all 5236
spec 80 51 2269
spec 5237 51 5238
spec 5232 390 5239
subst 5211 5212 5192 5229 5240
* 1 393
= 4981 5242
refl 2803
law 5244
subst 5243 1545 4939 4956 5245
subst 5208 5209 5192 5241 5246
refl 5144
law 5248
subst 5207 2803 5192 5247 5249
subst 5147 5193 5148 5205 5250
subst 5147 5148 5145 5191 5251
* 4875 941
s 5253
+ 5254 1
= 5255 5
imp 5256 89
all 5257
imp 5258 89
* 1545 2113
* 398 5260
* 5134 1545
* 1545 1972
* 941 5263
= 5264 1
* 681 398
+ 398 398
+ 5266 5267
+ 5266 5268
= 1 5107
= 5107 1
+ 5266 398
* 5272 4939
+ 1996 941
* 5274 4939
= 5275 1
+ 5266 5266
+ 5277 5267
+ 1996 1996
+ 5279 1
+ 1996 1
+ 1996 5281
= 5280 5282
+ 3541 5
+ 5284 1
+ 3541 8
= 5285 5286
all 5287
spec 23 5266 2269
spec 5288 5266 5289
spec 5283 5267 5290
* 5266 4939
* 398 4939
+ 5292 5293
* 1996 4939
* 941 4939
+ 5295 5296
= 5297 1
+ 5277 5293
+ 5279 5296
= 5300 5280
= 5296 1
* 398 51
+ 5303 5303
* 941 51
+ 5305 5305
= 5306 1
+ 398 5303
+ 941 5305
= 5309 4818
spec 53 398 2269
refl 5308
law 5312
subst 5310 5303 398 5311 5313
+ 1 5305
= 5306 5315
refl 5304
law 5317
subst 5316 5303 398 5311 5318
subst 5307 5308 5267 5314 5319
* 941 246
+ 5305 1823
= 5321 5322
* 944 8
+ 954 3186
= 5324 5325
all 5326
spec 74 398 2269
spec 5327 51 5328
spec 5323 51 5329
subst 5302 5304 5267 5320 5330
refl 5299
law 5332
subst 5301 5293 5267 5331 5333
+ 1 5296
= 5297 5335
= 5295 1
* 5266 51
+ 5338 5338
* 1996 51
+ 5340 5340
= 5341 1
+ 5266 5338
+ 1996 5340
= 5344 5281
spec 53 5266 2269
refl 5343
law 5347
subst 5345 5338 5266 5346 5348
+ 1 5340
= 5341 5350
refl 5339
law 5352
subst 5351 5338 5266 5346 5353
subst 5342 5343 5277 5349 5354
* 1996 246
* 1996 1
+ 5340 5357
= 5356 5358
* 3541 8
* 3541 5
* 3541 1
+ 5361 5362
= 5360 5363
all 5364
spec 74 5266 2269
spec 5365 51 5366
spec 5359 51 5367
subst 5337 5339 5277 5355 5368
refl 5294
law 5370
subst 5336 5292 5277 5369 5371
subst 5298 5299 5278 5334 5372
* 5274 1
+ 5357 1823
= 5374 5375
* 5284 1
+ 5362 59
= 5377 5378
all 5379
spec 80 5266 2269
spec 5380 398 5381
spec 5376 4939 5382
subst 5276 5294 5278 5373 5383
subst 5276 5278 5269 5291 5384
* 5272 1545
* 5274 1545
= 5387 5374
refl 5386
law 5389
subst 5388 1545 4939 4956 5390
* 1 1545
= 5107 5392
= 1991 1
+ 51 681
* 398 5395
+ 51 390
* 941 5397
= 5398 1
+ 398 5266
+ 1 941
= 4818 5401
spec 15 398 2269
spec 5402 5266 5403
* 398 681
+ 5303 5405
* 941 390
+ 5305 5407
= 5408 1
+ 398 5405
+ 941 5407
= 5411 4818
* 1 941
= 1823 5413
spec 66 398 2269
spec 5414 681 5415
refl 5410
law 5417
subst 5412 5405 5266 5416 5418
+ 1 5407
= 5408 5420
refl 5406
law 5422
subst 5421 5303 398 5311 5423
subst 5409 5410 5400 5419 5424
spec 5323 681 5329
subst 5399 5406 5400 5425 5426
subst 5399 5400 5272 5404 5427
= 1991 1823
= 1972 1
+ 681 51
+ 390 1
+ 1 390
= 5432 5433
spec 15 681 2269
spec 5434 51 5435
+ 390 51
= 1 5437
= 5437 1
+ 681 0
s 5440
+ 390 0
s 5442
= 5443 208
add0 681
law 5445
refl 5441
law 5447
subst 5444 5440 681 5446 5448
addS 681 0
law 5450
subst 5439 5441 2113 5449 5451
refl 5431
law 5453
subst 5438 5431 2113 5452 5454
subst 5430 5431 5395 5436 5455
refl 5134
law 5457
subst 5429 2113 5395 5456 5458
subst 5394 5396 5272 5428 5459
refl 5262
law 5461
subst 5393 5134 5272 5460 5462
subst 5271 5386 5273 5391 5463
subst 5271 5273 5269 5385 5464
subst 5270 5262 5269 5465 5462
+ 681 681
+ 51 5467
+ 51 5468
* 398 5469
+ 51 5192
+ 51 5471
* 941 5472
= 5473 1
+ 5266 5272
+ 398 5475
+ 1996 5274
+ 941 5477
= 5478 1
+ 398 5272
+ 5266 5480
+ 941 5274
+ 1996 5482
= 5483 5281
+ 941 5281
+ 1996 4818
= 5485 5486
+ 944 8
+ 5 4824
= 5488 5489
all 5490
spec 34 398 2269
spec 5491 5266 5492
spec 5487 398 5493
refl 5481
law 5495
subst 5484 5480 5268 5494 5496
spec 5487 5272 5493
subst 5479 5481 5269 5497 5498
* 398 5468
+ 5303 5500
* 941 5471
+ 5305 5502
= 5503 1
+ 398 5500
+ 941 5502
= 5506 4818
= 5502 1
+ 398 5277
+ 941 5279
= 5510 1
+ 5266 5400
+ 941 1996
+ 1996 5513
= 5514 5281
refl 5512
law 5516
subst 5515 5400 5272 5404 5517
spec 5487 5266 5493
subst 5511 5512 5475 5518 5519
* 398 5467
+ 5303 5521
* 941 5192
+ 5305 5523
= 5524 1
+ 398 5521
+ 941 5523
= 5527 4818
= 5523 1
+ 5405 5405
+ 5407 5407
= 5531 1
+ 5266 5405
+ 1996 5407
= 5534 5281
refl 5533
law 5536
subst 5535 5405 5266 5416 5537
= 5531 5420
refl 5530
law 5540
subst 5539 5405 5266 5416 5541
subst 5532 5533 5277 5538 5542
* 941 5432
+ 5407 1823
= 5544 5545
spec 5327 681 5328
spec 5546 681 5547
subst 5529 5530 5277 5543 5548
refl 5526
law 5550
subst 5528 5521 5277 5549 5551
+ 1 5523
= 5524 5553
refl 5522
law 5555
subst 5554 5303 398 5311 5556
subst 5525 5526 5509 5552 5557
spec 5323 5467 5329
subst 5508 5522 5509 5558 5559
subst 5508 5509 5475 5520 5560
refl 5505
law 5562
subst 5507 5500 5475 5561 5563
+ 1 5502
= 5503 5565
refl 5501
law 5567
subst 5566 5303 398 5311 5568
subst 5504 5505 5476 5564 5569
spec 5323 5468 5329
subst 5474 5501 5476 5570 5571
subst 5474 5476 5269 5499 5572
= 5264 1823
= 5263 1
* 4939 5395
* 4939 5397
= 5577 1
+ 5395 5395
+ 5397 5397
= 5580 1
+ 681 5395
+ 51 5582
+ 390 5397
+ 51 5584
= 5585 246
+ 390 246
+ 51 5432
= 5587 5588
+ 393 8
+ 5 5218
= 5590 5591
all 5592
spec 34 681 2269
spec 5593 51 5594
spec 5589 681 5595
refl 5583
law 5597
subst 5586 5582 5468 5596 5598
+ 5397 1
= 5600 5588
+ 5233 1
+ 51 8
= 5602 5603
all 5604
spec 23 51 2269
spec 5605 681 5606
spec 5601 5395 5607
subst 5581 5583 5469 5599 5608
* 51 5395
+ 5610 5610
* 51 5397
+ 5612 5612
= 5613 1
+ 5395 5610
+ 5397 5612
= 5616 5600
= 5612 1
* 51 51
+ 5619 3695
+ 5619 3898
= 5621 1
+ 51 3695
+ 51 3898
= 5624 246
spec 56 681 2269
refl 5623
law 5627
subst 5625 3695 681 5626 5628
+ 1 3898
= 5621 5630
spec 56 51 2269
refl 5620
law 5633
subst 5631 5619 51 5632 5634
subst 5622 5623 5395 5629 5635
* 51 246
+ 5619 55
= 5637 5638
* 51 8
+ 338 55
= 5640 5641
all 5642
spec 74 51 2269
spec 5643 51 5644
spec 5639 681 5645
subst 5618 5620 5395 5636 5646
refl 5615
law 5648
subst 5617 5610 5395 5647 5649
+ 1 5612
= 5613 5651
refl 5611
law 5653
subst 5652 5610 5395 5647 5654
subst 5614 5615 5579 5650 5655
spec 5232 5395 5239
subst 5578 5611 5579 5656 5657
subst 5578 5579 5469 5609 5658
* 4939 2113
* 4939 1972
= 5661 5230
refl 5660
law 5663
subst 5662 2113 5395 5456 5664
* 1 1972
= 5263 5666
refl 5260
law 5668
subst 5667 1545 4939 4956 5669
subst 5575 5660 5576 5665 5670
subst 5575 5576 5469 5659 5671
refl 5261
law 5673
subst 5574 5260 5469 5672 5674
subst 5265 5470 5269 5573 5675
subst 5265 5269 5262 5466 5676
s 3855
+ 5678 1
= 5679 5264
imp 5680 89
all 5681
imp 5682 89
s 5146
+ 5684 1
= 5685 5678
imp 5686 89
all 5687
imp 5688 89
s 4051
= 5255 5690
imp 5691 89
all 5692
imp 5693 89
+ 5690 1
= 5695 5
imp 5696 89
all 5697
imp 5698 89
imp 5699 5259
imp 5694 5700
* 4838 944
s 5702
+ 5703 1
= 5704 17
imp 5705 89
all 5706
imp 5707 89
= 5704 5
imp 5709 89
all 5710
imp 5711 89
imp 123 5712
imp 5708 5713
all 5714
s 3653
s 5144
spec 140 5717 2269
spec 5715 5716 5718
spec 5701 5261 5719
+ 5146 1
= 5721 3855
imp 5722 89
all 5723
imp 5724 89
+ 5253 1
= 5726 5
imp 5727 89
all 5728
imp 5729 89
= 5255 6
imp 5731 89
all 5732
imp 5733 89
imp 5730 5734
spec 190 5144 2269
spec 5735 3653 5736
+ 398 1
= 5738 398
imp 5739 89
all 5740
imp 5741 89
= 4995 944
imp 5743 89
all 5744
imp 5745 89
= 4818 5
imp 5747 89
all 5748
imp 5749 89
= 5726 954
imp 5751 89
all 5752
imp 5753 89
imp 5750 5754
imp 5746 5755
= 4839 949
imp 5757 89
all 5758
imp 5759 89
* 4838 17
+ 5761 1
= 5762 2143
imp 5763 89
all 5764
imp 5765 89
imp 123 5766
imp 5760 5767
all 5768
= 4853 127
imp 5770 89
all 5771
imp 5772 89
* 4848 17
+ 5774 1
= 5775 163
imp 5776 89
all 5777
imp 5778 89
imp 123 5779
imp 5773 5780
all 5781
all 5782
spec 172 2803 2269
spec 5783 398 5784
spec 5769 393 5785
spec 5756 393 5786
mp 4986 5787 5091
spec 107 393 2269
mp 5742 5788 5789
mp 5725 5737 5790
mp 5689 5720 5791
* 1545 1036
* 944 5793
= 7 5794
imp 5795 89
all 5796
imp 5797 89
= 1 3855
spec 5414 393 5415
refl 3653
law 5801
subst 5799 3653 1988 5800 5802
= 3639 5
imp 5804 89
all 5805
imp 5806 89
* 5260 398
* 5263 941
= 5809 1
= 1 5264
subst 5811 5261 5269 5676 5674
* 5469 398
* 5472 941
= 5814 1
* 5468 398
+ 4883 5816
* 51 941
* 5471 941
+ 5818 5819
= 5820 1
+ 398 5816
+ 941 5819
= 5823 4818
= 5819 1
* 5467 398
+ 4883 5826
* 5192 941
+ 5818 5828
= 5829 1
+ 398 5826
+ 941 5828
= 5832 4818
* 5192 1
+ 3093 3093
= 5834 5835
+ 393 5
* 5837 1
+ 3120 59
= 5838 5839
all 5840
spec 80 681 2269
spec 5841 681 5842
spec 5836 398 5843
refl 5831
law 5845
subst 5833 5826 5277 5844 5846
+ 1 5828
= 5829 5848
refl 5827
law 5850
subst 5849 4883 398 4884 5851
subst 5830 5831 5509 5847 5852
* 5471 1
+ 55 5834
= 5854 5855
spec 5237 5467 5238
spec 5856 398 5857
subst 5825 5827 5509 5853 5858
subst 5825 5509 5475 5520 5859
refl 5822
law 5861
subst 5824 5816 5475 5860 5862
+ 1 5819
= 5820 5864
refl 5817
law 5866
subst 5865 4883 398 4884 5867
subst 5821 5822 5476 5863 5868
* 5472 1
+ 55 5854
= 5870 5871
spec 5237 5468 5238
spec 5872 398 5873
subst 5815 5817 5476 5869 5874
subst 5815 5476 5269 5499 5875
= 5809 5413
refl 5808
law 5878
subst 5877 5260 5469 5672 5879
subst 5810 5813 5269 5876 5880
subst 5810 5269 5261 5812 5881
= 3397 5263
imp 5883 89
all 5884
imp 5885 89
= 3586 5793
imp 5887 89
all 5888
imp 5889 89
* 5793 5
= 3639 5891
imp 5892 89
all 5893
imp 5894 89
imp 4828 5895
imp 948 5896
imp 5890 5897
* 1545 2816
= 3690 5899
imp 5900 89
all 5901
imp 5902 89
* 944 17
s 5904
+ 5905 1
* 5899 5
= 5906 5907
imp 5908 89
all 5909
imp 5910 89
imp 123 5911
imp 328 5912
imp 5903 5913
all 5914
= 3893 127
imp 5916 89
all 5917
imp 5918 89
* 949 17
s 5920
+ 5921 1
= 5922 163
imp 5923 89
all 5924
imp 5925 89
imp 123 5926
imp 328 5927
imp 5919 5928
all 5929
all 5930
spec 2039 393 2269
spec 5931 5260 5932
spec 5915 398 5933
spec 5898 398 5934
= 2241 941
imp 5936 89
imp 2085 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 2081 5942
imp 5943 89
imp 2239 5944
imp 5945 89
* 1545 6
= 3586 5947
imp 5948 89
all 5949
imp 5950 89
imp 5946 5951
imp 2081 5952
= 281 944
imp 5954 89
imp 280 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 328 5960
imp 5961 89
imp 324 5962
imp 5963 89
= 3690 1611
imp 5965 89
all 5966
imp 5967 89
imp 5964 5968
imp 328 5969
all 5970
spec 1619 393 2269
spec 5971 1545 5972
spec 5953 681 5973
spec 256 51 2269
mp 2081 5974 5975
mp 2815 5976 2269
mp 5886 5935 5977
mp 1073 5978 4974
mp 4897 5979 4976
subst 5807 5808 5261 5882 5980
subst 5798 1988 3653 5803 5981
mp 5683 5792 5982
subst 5259 5261 5262 5677 5983
subst 5143 5144 5145 5252 5984
mp 5111 5138 5985
mp 1995 5103 5986
* 1996 1545
s 5988
+ 5989 1
* 1999 1545
= 5990 5991
imp 5992 89
all 5993
imp 5994 89
s 5361
+ 5996 1
* 3544 5
= 5997 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 3548
* 3645 5
s 6004
+ 6005 1
= 6006 69
imp 6007 89
all 6008
imp 6009 89
= 3647 17
imp 6011 89
all 6012
imp 6013 89
imp 6010 6014
all 6015
* 393 1972
spec 2053 5266 2269
spec 6016 6017 6018
spec 6003 1545 6019
* 3544 1545
= 7 6021
imp 6022 89
all 6023
imp 6024 89
* 2877 398
* 5266 1545
* 2803 941
= 6028 1
= 1 5988
= 5988 1
= 5988 5357
refl 6027
law 6033
subst 6032 1545 4939 4956 6034
subst 6031 5292 5277 5369 6035
subst 6030 6027 5277 6036 6034
= 6028 5413
= 2803 1
* 4939 681
= 5209 1
+ 3695 3695
= 5212 1
+ 681 3695
= 5216 5432
refl 6044
law 6046
subst 6045 3695 681 5626 6047
= 5212 5630
refl 6042
law 6050
subst 6049 3695 681 5626 6051
subst 6043 6044 5467 6048 6052
spec 5232 681 5239
subst 6041 6042 5467 6053 6054
* 1 390
= 2803 6056
refl 2877
law 6058
subst 6057 1545 4939 4956 6059
subst 6039 6040 5467 6055 6060
refl 6026
law 6062
subst 6038 2877 5467 6061 6063
subst 6029 5826 5277 5844 6064
subst 6029 5277 6027 6037 6065
* 4981 944
s 6067
+ 6068 1
= 6069 5
imp 6070 89
all 6071
imp 6072 89
* 393 5263
* 6017 1545
* 398 5793
= 6076 1
+ 5135 5194
+ 5135 6078
= 1 5991
= 5991 1
+ 5135 393
* 6082 4939
+ 1988 398
* 6084 4939
= 6085 1
+ 5148 5194
+ 1988 1988
+ 6088 1
+ 1988 5161
= 6089 6090
+ 3533 5
+ 6092 1
+ 3533 8
= 6093 6094
all 6095
spec 23 5135 2269
spec 6096 5135 6097
spec 6091 5194 6098
* 393 4939
+ 5151 6100
+ 5152 5293
= 6102 1
+ 5148 6100
+ 6088 5293
= 6105 6089
= 5293 1
* 393 51
+ 6108 6108
= 5304 1
+ 393 6108
= 5308 5738
spec 53 393 2269
refl 6111
law 6114
subst 6112 6108 393 6113 6115
+ 1 5303
= 5304 6117
refl 6109
law 6119
subst 6118 6108 393 6113 6120
subst 6110 6111 5194 6116 6121
* 398 246
+ 5303 3148
= 6123 6124
* 941 8
+ 1078 1823
= 6126 6127
all 6128
spec 74 393 2269
spec 6129 51 6130
spec 6125 51 6131
subst 6107 6109 5194 6122 6132
refl 6104
law 6134
subst 6106 6100 5194 6133 6135
+ 1 5293
= 6102 6137
refl 6101
law 6139
subst 6138 5151 5148 5185 6140
subst 6103 6104 6087 6136 6141
* 6084 1
+ 5174 3148
= 6143 6144
* 6092 1
+ 5178 59
= 6146 6147
all 6148
spec 80 5135 2269
spec 6149 393 6150
spec 6145 4939 6151
subst 6086 6101 6087 6142 6152
subst 6086 6087 6079 6099 6153
* 6082 1545
* 6084 1545
= 6156 6143
refl 6155
law 6158
subst 6157 1545 4939 4956 6159
= 5991 5392
= 1999 1
* 393 5397
+ 51 393
* 398 6164
= 6165 1
+ 393 5135
+ 1 398
= 5738 6168
spec 15 393 2269
spec 6169 5135 6170
+ 6108 3550
+ 5303 3653
= 6173 1
+ 393 3550
+ 398 3653
= 6176 5738
= 3148 5206
spec 66 393 2269
spec 6178 390 6179
refl 6175
law 6181
subst 6177 3550 5135 6180 6182
+ 1 3653
= 6173 6184
refl 6172
law 6186
subst 6185 6108 393 6113 6187
subst 6174 6175 6167 6183 6188
spec 6125 390 6131
subst 6166 6172 6167 6189 6190
subst 6166 6167 6082 6171 6191
= 1999 3148
= 1036 1
+ 1 393
= 5218 6195
spec 15 390 2269
spec 6196 51 6197
+ 393 51
= 1 6199
= 6199 1
+ 393 0
s 6202
= 6203 208
add0 390
law 6205
refl 5443
law 6207
subst 6204 5442 390 6206 6208
addS 390 0
law 6210
subst 6201 5443 1972 6209 6211
refl 5437
law 6213
subst 6200 5437 1972 6212 6214
subst 6194 5437 5397 6198 6215
refl 6017
law 6217
subst 6193 1972 5397 6216 6218
subst 6162 6163 6082 6192 6219
refl 6075
law 6221
subst 6161 6017 6082 6220 6222
subst 6081 6155 6083 6160 6223
subst 6081 6083 6079 6154 6224
subst 6080 6075 6079 6225 6222
* 393 5472
+ 51 5194
+ 51 6228
* 398 6229
= 6230 1
+ 5135 6082
+ 393 6232
+ 1988 6084
+ 398 6234
= 6235 1
+ 393 6082
+ 5135 6237
+ 398 6084
+ 1988 6239
= 6240 5161
+ 398 5161
+ 1988 5738
= 6242 6243
+ 941 8
+ 5 4818
= 6245 6246
all 6247
spec 34 393 2269
spec 6248 5135 6249
spec 6244 393 6250
refl 6238
law 6252
subst 6241 6237 6078 6251 6253
spec 6244 6082 6250
subst 6236 6238 6079 6254 6255
* 393 5471
+ 6108 6257
* 398 6228
+ 5303 6259
= 6260 1
+ 393 6257
+ 398 6259
= 6263 5738
= 6259 1
+ 393 5148
+ 398 6088
= 6267 1
+ 5135 6167
+ 398 1988
+ 1988 6270
= 6271 5161
refl 6269
law 6273
subst 6272 6167 6082 6171 6274
spec 6244 5135 6250
subst 6268 6269 6232 6275 6276
* 393 5192
+ 6108 6278
* 398 5194
+ 5303 6280
= 6281 1
+ 393 6278
+ 398 6280
= 6284 5738
= 6280 1
+ 3550 3550
+ 3653 3653
= 6288 1
+ 5135 3550
+ 1988 3653
= 6291 5161
refl 6290
law 6293
subst 6292 3550 5135 6180 6294
= 6288 6184
refl 6287
law 6297
subst 6296 3550 5135 6180 6298
subst 6289 6290 5148 6295 6299
* 398 5218
+ 3653 3148
= 6301 6302
spec 6129 390 6130
spec 6303 390 6304
subst 6286 6287 5148 6300 6305
refl 6283
law 6307
subst 6285 6278 5148 6306 6308
+ 1 6280
= 6281 6310
refl 6279
law 6312
subst 6311 6108 393 6113 6313
subst 6282 6283 6266 6309 6314
spec 6125 5192 6131
subst 6265 6279 6266 6315 6316
subst 6265 6266 6232 6277 6317
refl 6262
law 6319
subst 6264 6257 6232 6318 6320
+ 1 6259
= 6260 6322
refl 6258
law 6324
subst 6323 6108 393 6113 6325
subst 6261 6262 6233 6321 6326
spec 6125 5471 6131
subst 6231 6258 6233 6327 6328
subst 6231 6233 6079 6256 6329
= 6076 3148
= 5793 1
* 4939 6164
= 6333 1
+ 6164 6164
= 6335 1
+ 393 6164
+ 51 6337
= 6338 246
+ 393 246
+ 51 5218
= 6340 6341
+ 398 8
+ 5 5738
= 6343 6344
all 6345
spec 34 390 2269
spec 6346 51 6347
spec 6342 390 6348
refl 5585
law 6350
subst 6339 5584 5471 6349 6351
+ 6164 1
= 6353 6341
spec 5605 390 5606
spec 6354 5397 6355
subst 6336 5585 5472 6352 6356
* 51 6164
+ 6358 6358
= 6359 1
+ 6164 6358
= 6361 6353
= 6358 1
+ 5619 5213
= 6364 1
+ 51 5213
= 6366 246
refl 5624
law 6368
subst 6367 3898 390 5220 6369
= 6364 5224
refl 5621
law 6372
subst 6371 5619 51 5632 6373
subst 6365 5624 5397 6370 6374
spec 5639 390 5645
subst 6363 5621 5397 6375 6376
refl 5616
law 6378
subst 6362 5612 5397 6377 6379
+ 1 6358
= 6359 6381
refl 5613
law 6383
subst 6382 5612 5397 6377 6384
subst 6360 5616 5580 6380 6385
spec 5232 5397 5239
subst 6334 5613 5580 6386 6387
subst 6334 5580 5472 6357 6388
* 4939 1036
= 6390 5230
refl 5661
law 6392
subst 6391 1972 5397 6216 6393
* 1 1036
= 5793 6395
refl 5263
law 6397
subst 6396 1545 4939 4956 6398
subst 6332 5661 5577 6394 6399
subst 6332 5577 5472 6389 6400
refl 6074
law 6402
subst 6331 5263 5472 6401 6403
subst 6077 6227 6079 6330 6404
subst 6077 6079 6075 6226 6405
= 3535 6076
imp 6407 89
all 6408
imp 6409 89
s 6028
+ 6411 1
= 6412 3534
imp 6413 89
all 6414
imp 6415 89
= 6069 3638
imp 6417 89
all 6418
imp 6419 89
imp 5807 6073
imp 6420 6421
* 4875 949
s 6423
+ 6424 1
= 6425 17
imp 6426 89
all 6427
imp 6428 89
= 6425 5
imp 6430 89
all 6431
imp 6432 89
imp 123 6433
imp 6429 6434
all 6435
s 6026
spec 140 6437 2269
spec 6436 1989 6438
spec 6422 6074 6439
+ 6028 1
= 6441 3533
imp 6442 89
all 6443
imp 6444 89
+ 6067 1
= 6446 5
imp 6447 89
all 6448
imp 6449 89
= 6069 6
imp 6451 89
all 6452
imp 6453 89
imp 6450 6454
spec 190 6026 2269
spec 6455 1988 6456
all 2806
imp 6458 89
= 6446 1078
imp 6460 89
all 6461
imp 6462 89
imp 4828 6463
imp 4986 6464
* 4875 17
+ 6466 1
= 6467 954
imp 6468 89
all 6469
imp 6470 89
imp 123 6471
imp 5746 6472
all 6473
= 4839 127
imp 6475 89
all 6476
imp 6477 89
= 5762 163
imp 6479 89
all 6480
imp 6481 89
imp 123 6482
imp 6478 6483
all 6484
all 6485
spec 172 2877 2269
spec 6486 393 6487
spec 6474 398 6488
spec 6465 398 6489
all 5937
imp 6491 89
imp 5946 6492
all 5955
imp 6494 89
imp 5964 6495
all 6496
spec 1593 393 2269
spec 6497 1545 6498
spec 6493 681 6499
mp 2815 6500 2269
mp 6459 6490 6501
mp 4897 6502 4976
mp 6445 6457 6503
mp 6416 6440 6504
* 941 5899
= 7 6506
imp 6507 89
all 6508
imp 6509 89
* 5263 393
* 5793 398
= 6512 1
= 1 6076
subst 6514 6074 6079 6405 6403
* 5472 393
* 6229 398
= 6517 1
* 5471 393
+ 5213 6519
* 6228 398
+ 4883 6521
= 6522 1
+ 393 6519
+ 398 6521
= 6525 5738
= 6521 1
+ 5213 5193
* 5194 398
+ 4883 6529
= 6530 1
+ 393 5193
+ 398 6529
= 6533 5738
refl 6532
law 6535
subst 6534 5193 5148 5205 6536
+ 1 6529
= 6530 6538
spec 56 393 2269
refl 6528
law 6541
subst 6539 5213 393 6540 6542
subst 6531 6532 6266 6537 6543
* 6228 1
+ 55 5195
= 6545 6546
spec 5237 5192 5238
spec 6547 393 6548
subst 6527 6528 6266 6544 6549
subst 6527 6266 6232 6277 6550
refl 6524
law 6552
subst 6526 6519 6232 6551 6553
+ 1 6521
= 6522 6555
refl 6520
law 6557
subst 6556 5213 393 6540 6558
subst 6523 6524 6233 6554 6559
* 6229 1
+ 55 6545
= 6561 6562
spec 5237 5471 5238
spec 6563 393 6564
subst 6518 6520 6233 6560 6565
subst 6518 6233 6079 6256 6566
= 6512 5206
refl 6511
law 6569
subst 6568 5263 5472 6401 6570
subst 6513 6516 6079 6567 6571
subst 6513 6079 6074 6515 6572
= 5695 5907
imp 6574 89
all 6575
imp 6576 89
imp 5750 6577
imp 1073 6578
imp 5903 6579
* 1545 3585
= 3893 6581
imp 6582 89
all 6583
imp 6584 89
* 6581 5
= 5922 6586
imp 6587 89
all 6588
imp 6589 89
imp 123 6590
imp 328 6591
imp 6585 6592
all 6593
= 4090 127
imp 6595 89
all 6596
imp 6597 89
* 1706 17
s 6599
+ 6600 1
= 6601 163
imp 6602 89
all 6603
imp 6604 89
imp 123 6605
imp 328 6606
imp 6598 6607
all 6608
all 6609
spec 2039 398 2269
spec 6610 5263 6611
spec 6594 393 6612
spec 6580 393 6613
= 3690 5947
imp 6615 89
all 6616
imp 6617 89
imp 5069 6618
imp 2081 6619
= 3893 1611
imp 6621 89
all 6622
imp 6623 89
imp 5083 6624
imp 328 6625
all 6626
spec 1619 398 2269
spec 6627 1545 6628
spec 6620 390 6629
mp 2081 6630 5975
mp 5058 6631 2269
mp 5890 6614 6632
mp 1665 6633 4815
mp 5742 6634 5789
subst 5699 6511 6074 6573 6635
subst 6510 3653 1988 5800 6636
mp 6410 6505 6637
subst 6073 6074 6075 6406 6638
subst 6025 6026 6027 6066 6639
mp 5995 6020 6640
mp 2003 5987 6641
intro 6642
mp 2954 2269 2269
intro 6644
intro 6645
mp 3355 2269 6646
intro 6647
dne 6648
mp 2954 6643 6649
intro 6650
mp 3000 2269 2269
intro 6652
intro 6653
mp 3355 2269 6654
intro 6655
dne 6656
mp 3000 6651 6657
intro 6658
mp 3356 2269 2269
intro 6660
intro 6661
mp 3358 2269 6662
intro 6663
dne 6664
mp 3356 6659 6665
intro 6666
mp 352 2269 2269
intro 6668
intro 6669
mp 3358 2269 6670
intro 6671
dne 6672
mp 352 6667 6673
intro 6674
mp 3359 6675 2269
mp 3369 2269 6676
intro 6677
gen 6678
mp 3361 2269 6679
intro 6680
dne 6681
mp 3367 2269 6682
intro 6683
gen 6684
mp 3364 2269 6685
intro 6686
dne 6687
intro 6688
mp 2167 2269 2269
intro 6690
intro 6691
mp 2169 2269 6692
intro 6693
dne 6694
mp 2167 6689 6695
intro 6696
mp 2128 2269 2269
intro 6698
intro 6699
mp 2169 2269 6700
intro 6701
dne 6702
mp 2128 6697 6703
intro 6704
mp 2170 2269 2269
intro 6706
intro 6707
mp 2172 2269 6708
intro 6709
dne 6710
mp 2170 6705 6711
intro 6712
mp 2172 2269 6670
intro 6714
dne 6715
mp 352 6713 6716
intro 6717
mp 2173 6718 2269
mp 3354 2269 6719
intro 6720
gen 6721
mp 2175 2269 6722
intro 6723
dne 6724
mp 3352 2269 6725
intro 6726
gen 6727
mp 2178 2269 6728
intro 6729
dne 6730
intro 6731
intro 6732
intro 6733
intro 6734
intro 6735
intro 6736
gen 6737
gen 6738
gen 6739
gen 6740
gen 6741
gen 6742
mp 2238 3351 6743
intro 6744
imp 567 89
imp 487 280
spec 727 5 2269
spec 6747 17 6748
= 2042 163
imp 6750 89
all 6751
imp 6752 89
spec 196 70 2269
= 281 163
imp 6755 89
all 6756
imp 6757 89
= 2029 306
imp 6759 89
all 6760
imp 6761 89
= 307 5
imp 6763 89
all 6764
imp 6765 89
= 2029 5
imp 6767 89
all 6768
imp 6769 89
imp 6766 6770
imp 6762 6771
* 364 127
s 6773
+ 6774 1
= 6775 17
imp 6776 89
all 6777
imp 6778 89
= 6775 5
imp 6780 89
all 6781
imp 6782 89
imp 123 6783
imp 6779 6784
all 6785
spec 140 594 2269
spec 6786 59 6787
spec 6772 70 6788
mp 2046 6789 2269
= 128 142
imp 6791 89
all 6792
imp 6793 89
= 307 1267
imp 6795 89
all 6796
imp 6797 89
imp 123 6798
imp 6794 6799
= 143 364
imp 6801 89
all 6802
imp 6803 89
= 162 1234
imp 6805 89
all 6806
imp 6807 89
imp 123 6808
imp 6804 6809
all 6810
+ 364 1
= 6812 127
imp 6813 89
all 6814
imp 6815 89
* 364 17
+ 6817 1
= 6818 163
imp 6819 89
all 6820
imp 6821 89
imp 123 6822
imp 6816 6823
all 6824
all 6825
spec 172 5 2269
spec 6826 17 6827
spec 6811 1 6828
spec 6800 1 6829
mp 567 6830 2269
spec 107 1 2269
mp 107 6831 6832
mp 6758 6790 6833
mp 6753 6754 6834
intro 6835
mp 6746 6749 6836
intro 6837
gen 6838
gen 6839
gen 6840
mp 2054 6745 6841
intro 6842
* 405 17
+ 6844 1
= 6845 163
imp 6846 89
all 6847
imp 6848 89
= 2029 6844
imp 6850 89
all 6851
imp 6852 89
* 730 127
= 6775 6854
imp 6855 89
all 6856
imp 6857 89
+ 6854 1
= 6859 5
imp 6860 89
all 6861
imp 6862 89
imp 6863 6783
imp 6858 6864
* 681 142
s 6866
+ 6867 1
= 6868 17
imp 6869 89
all 6870
imp 6871 89
= 6868 5
imp 6873 89
all 6874
imp 6875 89
imp 123 6876
imp 6872 6877
all 6878
* 258 5
spec 140 2041 2269
spec 6879 6880 6881
spec 6865 70 6882
+ 161 51
+ 6884 1
= 6885 6844
imp 6886 89
all 6887
imp 6888 89
= 2029 6884
imp 6890 89
all 6891
imp 6892 89
+ 6773 51
= 6775 6894
imp 6895 89
all 6896
imp 6897 89
+ 6894 1
= 6899 5
imp 6900 89
all 6901
imp 6902 89
imp 6903 6783
imp 6898 6904
+ 163 51
spec 6879 6906 6881
spec 6905 6880 6907
= 2041 6906
= 2028 1
imp 6910 6783
spec 125 2041 2269
spec 6911 6906 6912
* 5 127
+ 51 6914
= 1 6884
= 6884 1
+ 6914 51
+ 1472 1
+ 1 1472
= 6919 6920
spec 15 6914 2269
spec 6921 51 6922
+ 1 51
= 6884 6924
* 1 142
= 1269 6926
spec 66 127 2269
spec 6927 5 6928
refl 6906
law 6930
subst 6925 163 6914 6929 6931
subst 6917 6918 6915 6923 6932
subst 6916 6906 6915 6933 6931
s 6914
+ 1472 51
= 1 6936
= 6936 1
+ 6914 0
s 6939
+ 1472 0
s 6941
= 6942 208
add0 6914
law 6944
refl 6940
law 6946
subst 6943 6939 6914 6945 6947
addS 6914 0
law 6949
subst 6938 6940 6935 6948 6950
refl 6918
law 6952
subst 6937 6918 6935 6951 6953
= 2028 208
refl 2041
law 6956
subst 6955 163 6914 6929 6957
subst 6910 6935 6918 6954 6958
subst 6910 6918 6915 6923 6959
subst 6910 6915 6906 6934 6960
mp 6909 6913 6961
mp 6893 6908 6962
+ 161 17
+ 6964 1
= 6965 6844
imp 6966 89
all 6967
imp 6968 89
= 6885 6964
imp 6970 89
all 6971
imp 6972 89
+ 6773 127
= 6899 6974
imp 6975 89
all 6976
imp 6977 89
+ 6974 1
= 6979 5
imp 6980 89
all 6981
imp 6982 89
imp 6983 6903
imp 6978 6984
+ 6866 51
+ 6986 1
= 6987 17
imp 6988 89
all 6989
imp 6990 89
= 6987 5
imp 6992 89
all 6993
imp 6994 89
imp 123 6995
imp 6991 6996
all 6997
+ 163 5
spec 140 6906 2269
spec 6998 6999 7000
spec 6985 6880 7001
= 162 161
imp 7003 89
all 7004
imp 7005 89
+ 6773 1
= 7007 6773
imp 7008 89
all 7009
imp 7010 89
+ 6773 5
= 6899 7012
imp 7013 89
all 7014
imp 7015 89
imp 250 7016
imp 7011 7017
+ 6866 1
= 7019 6866
imp 7020 89
all 7021
imp 7022 89
+ 6866 17
+ 7024 1
+ 6866 5
= 7025 7026
imp 7027 89
all 7028
imp 7029 89
imp 123 7030
imp 7023 7031
all 7032
* 390 364
+ 7034 1
= 7035 127
imp 7036 89
all 7037
imp 7038 89
+ 7034 17
+ 7040 1
= 7041 150
imp 7042 89
all 7043
imp 7044 89
imp 123 7045
imp 7039 7046
all 7047
all 7048
spec 159 163 2269
spec 7049 163 7050
spec 7033 51 7051
spec 7018 5 7052
spec 107 163 2269
mp 7006 7053 7054
mp 328 7055 2269
mp 6973 7002 7056
= 6999 6880
= 6964 1
imp 7059 6983
spec 125 6999 2269
spec 7060 6880 7061
+ 5 6914
= 1 6844
= 6844 1
+ 51 127
* 7066 5
+ 51 142
* 7068 17
= 7069 1
+ 338 163
+ 3417 161
= 7072 1
+ 5 163
+ 17 161
= 7075 25
refl 7074
law 7077
subst 7076 163 6914 6929 7078
+ 1 161
= 7072 7080
spec 56 5 2269
refl 7071
law 7083
subst 7081 338 5 7082 7084
subst 7073 7074 7063 7079 7085
* 7068 1
+ 55 1269
= 7087 7088
spec 5237 127 5238
spec 7089 5 7090
subst 7070 7071 7063 7086 7091
* 1 17
= 6844 7093
= 405 1
+ 127 51
+ 1 142
= 143 7097
spec 15 127 2269
spec 7098 51 7099
+ 142 51
= 1 7101
= 7101 1
+ 127 0
s 7104
+ 142 0
s 7106
= 7107 208
add0 127
law 7109
refl 7105
law 7111
subst 7108 7104 127 7110 7112
addS 127 0
law 7114
subst 7103 7105 258 7113 7115
refl 7096
law 7117
subst 7102 7096 258 7116 7118
subst 7095 7096 7066 7100 7119
refl 6880
law 7121
subst 7094 258 7066 7120 7122
subst 7065 7067 7063 7092 7123
subst 7064 6880 7063 7124 7122
+ 6914 5
spec 6921 5 6922
= 6964 42
refl 6999
law 7129
subst 7128 163 6914 6929 7130
subst 7059 7126 7063 7127 7131
subst 7059 7063 6880 7125 7132
mp 7058 7062 7133
mp 6969 7057 7134
mp 6889 6963 7135
mp 6853 6883 7136
= 2988 142
imp 7138 89
all 7139
imp 7140 89
= 6859 1267
imp 7142 89
all 7143
imp 7144 89
imp 136 7145
imp 7141 7146
= 3370 364
imp 7148 89
all 7149
imp 7150 89
* 2113 17
+ 7152 1
= 7153 1234
imp 7154 89
all 7155
imp 7156 89
imp 123 7157
imp 7151 7158
all 7159
= 3502 127
imp 7161 89
all 7162
imp 7163 89
* 1972 17
+ 7165 1
= 7166 163
imp 7167 89
all 7168
imp 7169 89
imp 123 7170
imp 7164 7171
all 7172
all 7173
spec 172 258 2269
spec 7174 17 7175
spec 7160 5 7176
spec 7147 1 7177
mp 1598 7178 2269
mp 123 7179 2269
mp 6849 7137 7180
intro 7181
intro 7182
intro 7183
gen 7184
gen 7185
gen 7186
gen 7187
mp 2040 6843 7188
intro 7189
= 5432 390
imp 7191 89
all 7192
imp 7193 89
= 5218 393
imp 7195 89
all 7196
imp 7197 89
+ 390 681
= 7199 7199
+ 393 390
= 7201 7201
* 2816 681
s 7203
= 353 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 127
= 390 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
* 1036 142
s 7218
= 7 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 5
= 364 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
= 25 3550
imp 3548 7233
imp 3540 7234
imp 7232 7235
imp 7217 7236
imp 7198 7237
imp 5742 7238
imp 7202 7239
+ 398 393
= 7241 7241
* 3585 390
s 7243
= 184 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 17
= 393 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
* 2816 364
s 7258
= 7 7259
imp 7260 89
all 7261
imp 7262 89
* 1 7259
+ 7264 5
= 681 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7263 7270
imp 7271 89
imp 7272 3656
imp 7257 7273
imp 5742 7274
imp 4897 7275
imp 7242 7276
all 7277
+ 941 17
+ 941 398
= 7279 7280
= 4824 944
imp 7282 89
all 7283
imp 7284 89
= 128 941
imp 7286 89
all 7287
imp 7288 89
* 3689 393
s 7290
= 184 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 17
= 398 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
= 7 1905
imp 7305 89
all 7306
imp 7307 89
+ 1910 5
= 390 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
* 1706 258
= 3841 7317
imp 7318 89
all 7319
imp 7320 89
* 127 1706
s 7322
+ 7323 1
= 7324 3850
imp 7325 89
all 7326
imp 7327 89
* 941 17
= 8 7329
imp 7328 7330
imp 7321 7331
imp 7316 7332
imp 7304 7333
imp 7289 7334
imp 7285 7335
imp 7281 7336
all 7337
all 7338
+ 944 941
= 3353 7340
= 143 949
imp 7342 89
all 7343
imp 7344 89
= 128 944
imp 7346 89
all 7347
imp 7348 89
s 1080
= 184 7350
imp 7351 89
all 7352
imp 7353 89
* 1 7350
+ 7355 17
= 941 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7354 7361
imp 7362 89
= 7 3433
imp 7364 89
all 7365
imp 7366 89
+ 3438 5
= 393 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7367 7373
imp 7374 89
* 142 1706
s 7376
+ 7377 1
* 1711 258
= 7378 7379
imp 7380 89
all 7381
imp 7382 89
* 127 1711
s 7384
+ 7385 1
* 1706 405
= 7386 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 2226
imp 7383 7392
imp 7375 7393
imp 7363 7394
imp 7349 7395
imp 7345 7396
imp 7341 7397
all 7398
all 7399
all 7400
= 3353 142
= 143 1706
imp 7403 89
all 7404
imp 7405 89
= 128 949
imp 7407 89
all 7408
imp 7409 89
s 956
= 184 7411
imp 7412 89
all 7413
imp 7414 89
* 1 7411
+ 7416 17
= 944 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7415 7422
imp 7423 89
= 7 1675
imp 7425 89
all 7426
imp 7427 89
+ 1680 5
= 398 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7428 7434
imp 7435 89
* 142 1711
s 7437
+ 7438 1
* 1874 258
= 7439 7440
imp 7441 89
all 7442
imp 7443 89
* 127 1874
s 7445
+ 7446 1
* 1711 405
= 7447 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 2226
imp 7444 7453
imp 7436 7454
imp 7424 7455
imp 7410 7456
imp 7406 7457
imp 7402 7458
all 7459
all 7460
all 7461
all 7462
= 3353 405
imp 7464 7458
all 7465
all 7466
all 7467
all 7468
imp 7463 7469
all 7470
= 3353 0
imp 7472 7397
all 7473
all 7474
all 7475
all 7476
ind 7463
= 18 1574
refl 127
law 7480
subst 1565 127 0 2269 7481
= 18 48
refl 17
law 7484
subst 1144 17 0 2269 7485
* 0 0
= 13 7487
refl 5
law 7489
subst 1163 5 0 2269 7490
= 2 7487
refl 1
law 7493
subst 1552 1 0 2269 7494
+ 0 0
= 7496 1
= 1 7487
mul0 0
law 7499
refl 7487
law 7501
subst 7498 7487 0 7500 7502
add0 0
law 7504
subst 7497 0 7487 7503 7505
subst 7492 0 1 7495 7506
subst 7488 0 5 7491 7507
subst 7483 0 17 7486 7508
subst 7479 0 127 7482 7509
intro 7510
= 7 3899
imp 7512 89
all 7513
imp 7514 89
+ 3904 5
= 393 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7515 7521
imp 7522 89
s 5213
= 184 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 17
= 398 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 7524
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 398 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 119
imp 7537 7550
s 4883
= 184 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 17
= 941 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
= 7 7552
imp 7566 89
all 7567
imp 7568 89
+ 7557 5
= 941 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7569 7575
imp 7576 89
imp 7577 119
imp 7565 7578
all 7579
= 7 3918
imp 7581 89
all 7582
imp 7583 89
+ 3923 5
= 944 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
imp 7592 119
imp 3931 7593
all 7594
all 7595
= 949 366
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 363 7601
imp 7602 89
= 949 784
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 783 7608
imp 7609 89
imp 7610 119
imp 7603 7611
all 7612
all 7613
all 7614
spec 797 390 2269
spec 7615 681 7616
spec 7596 0 7617
spec 7580 1 7618
spec 7551 0 7619
* 6 393
s 7621
= 184 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 17
= 398 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
subst 7635 17 0 2269 2269
mp 7523 7620 7636
mp 3912 7637 2269
mp 206 7511 7638
intro 7639
= 246 7552
imp 7641 89
all 7642
imp 7643 89
+ 7557 0
= 941 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7644 7650
imp 7651 89
s 5818
= 353 7653
imp 7654 89
all 7655
imp 7656 89
* 1 7653
+ 7658 127
= 944 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7657 7664
imp 7665 89
= 7 7653
imp 7667 89
all 7668
imp 7669 89
+ 7658 5
= 944 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7670 7676
imp 7677 89
imp 7678 1347
imp 7666 7679
= 184 4886
imp 7681 89
all 7682
imp 7683 89
* 1 4886
+ 7685 17
= 949 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7684 7691
imp 7692 89
= 7 4886
imp 7694 89
all 7695
imp 7696 89
+ 7685 5
= 949 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7697 7703
imp 7704 89
imp 7705 119
imp 7693 7706
all 7707
* 258 949
s 7709
= 184 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 17
= 1706 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
= 7 7710
imp 7724 89
all 7725
imp 7726 89
+ 7715 5
= 1706 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
imp 7735 119
imp 7723 7736
all 7737
all 7738
= 1711 366
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 363 7744
imp 7745 89
= 1711 784
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 783 7751
imp 7752 89
imp 7753 119
imp 7746 7754
all 7755
all 7756
all 7757
spec 797 398 2269
spec 7758 393 7759
spec 7739 0 7760
spec 7708 5 7761
spec 7680 0 7762
* 6 941
s 7764
= 353 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 127
= 944 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
subst 7778 127 0 2269 2269
mp 7565 7763 7779
mp 7652 7780 2269
mp 296 7640 7781
intro 7782
= 2 127
imp 7784 89
all 7785
imp 7786 89
= 128 0
imp 7788 89
all 7789
imp 7790 89
= 127 1
imp 556 7792
imp 802 7793
spec 229 17 2269
spec 7794 0 7795
+ 17 127
= 7797 3353
= 128 3365
imp 7799 89
spec 7800 127 2269
= 1 3365
spec 7098 17 7099
refl 3353
law 7804
subst 7802 3353 7797 7803 7805
mp 7798 7801 7806
intro 7807
subst 802 3353 0 2269 7808
mp 7791 7796 7809
spec 112 17 2269
mp 7787 7810 7811
mp 295 7783 7812
intro 7813
= 2 142
imp 7815 89
all 7816
imp 7817 89
= 143 0
imp 7819 89
all 7820
imp 7821 89
= 6812 5
imp 7823 89
all 7824
imp 7825 89
= 8 364
imp 7827 89
all 7828
imp 7829 89
= 142 1
imp 7830 7831
imp 7826 7832
spec 229 127 2269
spec 7833 0 7834
= 3353 3353
= 143 3365
imp 7837 89
spec 7838 17 2269
mp 7836 7839 7805
intro 7840
subst 7826 3353 0 2269 7841
mp 7822 7835 7842
spec 112 127 2269
mp 7818 7843 7844
mp 1384 7814 7845
intro 7846
intro 7847
intro 7848
intro 7849
intro 7850
intro 7851
intro 7852
gen 7853
gen 7854
gen 7855
gen 7856
mp 7477 7478 7857
* 17 1711
= 7322 7859
imp 7860 89
= 7447 7437
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
= 7439 7445
imp 7867 89
all 7868
imp 7869 89
= 127 208
imp 7871 89
all 7872
spec 251 17 2269
= 0 17
imp 7875 89
spec 4789 17 4790
mp 7787 7877 7811
= 7439 7437
imp 7879 89
all 7880
imp 7881 89
spec 196 7322 2269
= 2 7437
imp 7884 89
all 7885
imp 7886 89
= 7439 0
imp 7888 89
all 7889
imp 7890 89
* 364 1874
s 7892
+ 7893 1
= 7894 0
imp 7895 89
all 7896
imp 7897 89
= 7894 5
imp 7899 89
all 7900
imp 7901 89
imp 112 7902
imp 7898 7903
* 681 2552
s 7905
+ 7906 1
= 7907 17
imp 7908 89
all 7909
imp 7910 89
= 7907 5
imp 7912 89
all 7913
imp 7914 89
imp 123 7915
imp 7911 7916
all 7917
spec 140 7323 2269
spec 7918 0 7919
spec 7904 7322 7920
* 1 1874
= 7922 0
subst 206 0 17 2269 4811
subst 1144 17 0 7924 7485
spec 49 1711 2269
subst 7923 0 17 7925 7926
subst 7902 7859 0 7927 2269
mp 7891 7921 7928
spec 112 7322 2269
mp 7887 7929 7930
mp 7882 7883 7931
intro 7932
mp 7876 7878 7933
mp 301 7874 7934
= 3353 1
+ 5 17
= 7797 1
* 208 142
* 6 364
= 7940 1236
subst 1565 127 208 2269 7481
= 7940 1
+ 6926 142
* 142 208
* 364 6
= 1 7946
= 7946 1
* 142 246
* 364 5233
= 7950 1
+ 142 6926
+ 1 364
= 6812 7953
spec 15 142 2269
spec 7954 6926 7955
* 142 51
+ 7957 1269
* 364 51
+ 7959 1234
= 7960 1
+ 142 1269
+ 364 1234
= 7963 6812
* 1 364
= 1236 7965
spec 66 142 2269
spec 7966 1 7967
refl 7962
law 7969
subst 7964 1269 6926 7968 7970
+ 1 1234
= 7960 7972
spec 53 142 2269
refl 7958
law 7975
subst 7973 7957 142 7974 7976
subst 7961 7962 7952 7971 7977
* 364 246
+ 7959 1236
= 7979 7980
* 681 8
+ 1001 2070
= 7982 7983
all 7984
spec 74 142 2269
spec 7985 51 7986
spec 7981 1 7987
subst 7951 7958 7952 7978 7988
subst 7951 7952 7944 7956 7989
= 7946 1236
= 6 1
spec 15 1 2269
spec 14 51 7993
+ 5 51
= 1 7995
= 7995 1
s 4963
+ 5 0
s 7999
= 8000 208
add0 1
law 8002
refl 7998
law 8004
subst 8001 4963 1 8003 8005
addS 1 0
law 8007
subst 7997 7998 208 8006 8008
refl 6924
law 8010
subst 7996 6924 208 8009 8011
subst 7992 6924 246 7994 8012
refl 7945
law 8014
subst 7991 208 246 8013 8015
subst 7948 7949 7944 7990 8016
subst 7947 7945 7944 8017 8015
* 246 142
* 5233 364
= 8020 1
+ 3402 6926
* 5 364
+ 1834 8023
+ 1 8023
= 8024 8025
spec 56 142 2269
refl 8022
law 8028
subst 8026 3402 142 8027 8029
spec 5237 1 5238
spec 5236 142 8031
subst 8021 8022 7952 8030 8032
subst 8021 7952 7944 7956 8033
= 7940 7965
refl 7939
law 8036
subst 8035 208 246 8013 8037
subst 7943 8019 7944 8034 8038
subst 7943 7944 7945 8018 8039
subst 7941 208 127 7942 8040
* 183 941
s 8042
= 7 8043
imp 8044 89
all 8045
imp 8046 89
* 1 8043
+ 8048 5
= 944 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8047 8054
imp 8055 89
+ 1 127
= 8057 8023
imp 8056 8058
all 8059
* 6 2552
s 8061
+ 8062 1
* 1874 730
= 8063 8064
imp 8065 89
all 8066
imp 8067 89
= 7894 8061
imp 8069 89
all 8070
imp 8071 89
s 6
* 8073 398
s 8074
= 184 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 17
= 941 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
* 374 949
s 8089
= 7 8090
imp 8091 89
all 8092
imp 8093 89
* 1 8090
+ 8095 5
= 1706 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8094 8101
imp 8102 89
imp 8103 4324
imp 7723 8104
imp 4105 8105
all 8106
all 8107
all 8108
= 184 1711
imp 8110 89
all 8111
imp 8112 89
* 258 1706
s 8114
= 184 8115
imp 8116 89
all 8117
imp 8118 89
* 1 8115
+ 8120 17
= 1711 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8119 8126
imp 8127 89
* 374 1706
s 8129
= 7 8130
imp 8131 89
all 8132
imp 8133 89
* 1 8130
+ 8135 5
= 1711 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8134 8141
imp 8142 89
imp 8143 4478
imp 8128 8144
imp 4272 8145
all 8146
all 8147
all 8148
s 183
* 8150 941
s 8151
= 353 8152
imp 8153 89
all 8154
imp 8155 89
* 1 8152
+ 8157 127
= 944 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8156 8163
imp 8164 89
* 183 2702
= 7907 8166
imp 8167 89
all 8168
imp 8169 89
s 8166
+ 8171 1
* 2552 2113
= 8172 8173
imp 8174 89
all 8175
imp 8176 89
* 258 944
s 8178
= 7 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 5
= 949 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
* 17 681
= 13 8193
imp 8192 8194
all 8195
= 25 7940
imp 8196 8197
imp 8177 8198
imp 8170 8199
imp 8165 8200
imp 8149 8201
imp 8113 8202
imp 2701 8203
* 258 1711
s 8205
= 184 8206
imp 8207 89
all 8208
imp 8209 89
* 1 8206
+ 8211 17
= 1874 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8210 8217
imp 8218 89
* 374 1711
s 8220
= 7 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 5
= 1874 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
imp 8234 4612
imp 8219 8235
imp 4426 8236
all 8237
all 8238
all 8239
* 374 944
s 8241
= 184 8242
imp 8243 89
all 8244
imp 8245 89
* 1 8242
+ 8247 17
= 949 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8246 8253
imp 8254 89
* 258 3209
= 4510 8256
imp 8257 89
all 8258
imp 8259 89
s 8256
+ 8261 1
= 8262 4503
imp 8263 89
all 8264
imp 8265 89
s 1718
= 7 8267
imp 8268 89
all 8269
imp 8270 89
* 1 8267
+ 8272 5
= 1706 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8271 8278
imp 8279 89
* 127 390
= 13 8281
imp 8280 8282
all 8283
= 8 682
imp 8284 8285
imp 8266 8286
imp 8260 8287
imp 8255 8288
imp 8240 8289
imp 3916 8290
imp 3208 8291
all 8292
= 729 2552
imp 8294 89
all 8295
imp 8296 89
= 353 3953
imp 8298 89
all 8299
imp 8300 89
* 258 1874
s 8302
= 184 8303
imp 8304 89
all 8305
imp 8306 89
* 1 8303
+ 8308 17
= 2552 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8307 8314
imp 8315 89
* 374 1874
s 8317
= 7 8318
imp 8319 89
all 8320
imp 8321 89
* 1 8318
+ 8323 5
= 2552 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8322 8329
imp 8330 89
= 4573 4714
imp 8332 89
imp 4571 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 4566 8338
imp 8339 89
imp 4562 8340
imp 8341 89
imp 8342 419
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8331 8347
imp 8316 8348
imp 8301 8349
all 8350
all 8351
all 8352
* 1741 949
s 8354
= 184 8355
imp 8356 89
all 8357
imp 8358 89
* 1 8355
+ 8360 17
= 1706 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8359 8366
imp 8367 89
* 127 3209
s 8369
+ 8370 1
= 8371 4155
imp 8372 89
all 8373
imp 8374 89
s 4155
+ 8376 1
* 3209 258
= 8377 8378
imp 8379 89
all 8380
imp 8381 89
* 730 1706
s 8383
= 7 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 5
= 1711 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8388 8395
imp 8396 89
imp 8397 1787
all 8398
imp 8399 1791
imp 8382 8400
imp 8375 8401
imp 8368 8402
imp 8353 8403
imp 8297 8404
imp 3952 8405
all 8406
all 8407
= 729 2702
imp 8409 89
all 8410
imp 8411 89
= 353 4126
imp 8413 89
all 8414
imp 8415 89
* 258 2552
s 8417
= 184 8418
imp 8419 89
all 8420
imp 8421 89
* 1 8418
+ 8423 17
= 2702 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8422 8429
imp 8430 89
* 374 2552
s 8432
= 7 8433
imp 8434 89
all 8435
imp 8436 89
* 1 8433
+ 8438 5
= 2702 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8437 8444
imp 8445 89
* 405 4685
= 4691 8447
imp 8448 89
imp 4689 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 4684 8454
imp 8455 89
imp 4680 8456
imp 8457 89
imp 8458 419
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8446 8463
imp 8431 8464
imp 8416 8465
all 8466
all 8467
all 8468
* 1741 1706
s 8470
= 184 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 17
= 1711 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
* 127 3953
s 8485
+ 8486 1
= 8487 4308
imp 8488 89
all 8489
imp 8490 89
s 4308
+ 8492 1
* 3953 258
= 8493 8494
imp 8495 89
all 8496
imp 8497 89
* 730 1711
s 8499
= 7 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 5
= 1874 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
imp 8513 1787
all 8514
imp 8515 1791
imp 8498 8516
imp 8491 8517
imp 8484 8518
imp 8469 8519
imp 8412 8520
imp 4125 8521
all 8522
all 8523
all 8524
= 729 3209
imp 8526 89
all 8527
imp 8528 89
= 353 4279
imp 8530 89
all 8531
imp 8532 89
= 3209 1681
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 1679 8538
imp 8539 89
= 3209 1696
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 1694 8545
imp 8546 89
= 4567 0
imp 8548 206
= 246 4685
imp 8550 89
all 8551
imp 8552 89
v n25
= 7 8554
imp 8555 89
all 8556
imp 8557 89
* 4685 5
+ 8559 1
* 405 8554
= 8560 8561
imp 8562 89
imp 8558 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8553 8568
imp 8569 89
imp 8549 8570
imp 8571 89
imp 8572 419
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8547 8577
imp 8540 8578
imp 8533 8579
all 8580
all 8581
all 8582
= 1874 1749
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 1747 8588
imp 8589 89
* 127 4126
s 8591
+ 8592 1
= 8593 4462
imp 8594 89
all 8595
imp 8596 89
s 4462
+ 8598 1
* 4126 258
= 8599 8600
imp 8601 89
all 8602
imp 8603 89
= 2552 1779
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 1777 8609
imp 8610 89
imp 8611 1787
all 8612
imp 8613 1791
imp 8604 8614
imp 8597 8615
imp 8590 8616
imp 8583 8617
imp 8529 8618
imp 4278 8619
all 8620
all 8621
all 8622
all 8623
= 729 3953
imp 8625 89
all 8626
imp 8627 89
= 353 4433
imp 8629 89
all 8630
imp 8631 89
= 4685 0
imp 8633 206
= 246 8554
imp 8635 89
all 8636
imp 8637 89
v n26
= 7 8639
imp 8640 89
all 8641
imp 8642 89
* 8554 5
+ 8644 1
* 405 8639
= 8645 8646
imp 8647 89
imp 8643 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8638 8653
imp 8654 89
imp 8634 8655
imp 8656 89
imp 8657 419
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 1703 8662
imp 1688 8663
imp 8632 8664
all 8665
all 8666
all 8667
* 127 4279
s 8669
+ 8670 1
= 8671 4596
imp 8672 89
all 8673
imp 8674 89
s 4596
+ 8676 1
* 4279 258
= 8677 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 1792
imp 8675 8683
imp 1756 8684
imp 8668 8685
imp 8628 8686
imp 4432 8687
all 8688
all 8689
all 8690
all 8691
all 8692
= 8554 0
imp 8694 206
= 246 8639
imp 8696 89
all 8697
imp 8698 89
v n27
= 7 8700
imp 8701 89
all 8702
imp 8703 89
* 8639 5
+ 8705 1
* 405 8700
= 8706 8707
imp 8708 89
imp 8704 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8699 8714
imp 8715 89
imp 8695 8716
imp 8717 89
imp 8718 419
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 1703 8723
imp 1688 8724
imp 1673 8725
all 8726
all 8727
all 8728
* 127 4433
s 8730
+ 8731 1
= 8732 4714
imp 8733 89
all 8734
imp 8735 89
s 4714
+ 8737 1
* 4433 258
= 8738 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 1792
imp 8736 8744
imp 1756 8745
imp 8729 8746
imp 1669 8747
imp 4566 8748
all 8749
all 8750
all 8751
all 8752
all 8753
all 8754
= 8639 0
imp 8756 206
= 246 8700
imp 8758 89
all 8759
imp 8760 89
v n28
= 7 8762
imp 8763 89
all 8764
imp 8765 89
* 8700 5
+ 8767 1
= 8768 1718
imp 8769 89
imp 8766 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8761 8775
imp 8776 89
imp 8757 8777
imp 8778 89
imp 8779 419
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 1703 8784
imp 1688 8785
imp 1673 8786
all 8787
all 8788
all 8789
* 127 4567
s 8791
+ 8792 1
= 8793 1760
imp 8794 89
all 8795
imp 8796 89
* 4567 258
= 1766 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 1792
imp 8797 8803
imp 1756 8804
imp 8790 8805
imp 1669 8806
imp 4684 8807
all 8808
all 8809
all 8810
all 8811
all 8812
all 8813
all 8814
spec 1806 1711 2269
spec 8815 1874 8816
spec 8755 949 8817
spec 8693 398 8818
spec 8624 393 8819
spec 8525 1 8820
spec 8408 142 8821
spec 8293 5 8822
spec 8204 17 8823
mp 2551 8824 2269
= 8 1711
imp 8826 89
all 8827
imp 8828 89
subst 8829 127 208 2269 2269
mp 2142 8825 8830
mp 8109 8831 2269
subst 7778 127 208 2269 2269
mp 8088 8832 8833
* 5 2702
= 7907 8835
imp 8836 89
all 8837
imp 8838 89
subst 8839 127 208 2269 2269
mp 8072 8834 8840
s 8835
+ 8842 1
= 8843 8173
imp 8844 89
all 8845
imp 8846 89
subst 8847 127 208 2269 2269
mp 8068 8841 8848
+ 5 142
= 8850 1
+ 142 5
= 8852 1
* 1 681
= 2070 8854
spec 66 364 2269
spec 8855 5 8856
* 17 2702
s 8858
+ 8859 1
= 8860 8173
imp 8861 89
all 8862
imp 8863 89
* 2702 183
= 7907 8865
imp 8866 89
all 8867
imp 8868 89
* 2113 949
s 8870
= 729 8871
imp 8872 89
all 8873
imp 8874 89
* 1 8871
+ 8876 142
= 1706 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8875 8882
imp 8883 89
= 25 1711
imp 8885 89
all 8886
imp 8887 89
= 3549 1874
imp 8889 89
all 8890
imp 8891 89
= 648 681
+ 681 17
= 8894 390
= 5432 2552
imp 8896 89
all 8897
imp 8898 89
= 128 1874
imp 8900 89
all 8901
imp 8902 89
* 1972 1706
s 8904
= 2988 8905
imp 8906 89
all 8907
imp 8908 89
* 1 8905
+ 8910 364
= 1711 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8909 8916
imp 8917 89
= 4510 8378
imp 8919 89
all 8920
imp 8921 89
= 8371 4503
imp 8923 89
all 8924
imp 8925 89
= 143 2852
imp 8926 8927
imp 8922 8928
imp 8192 8929
imp 8918 8930
imp 8903 8931
imp 8899 8932
imp 8895 8933
+ 390 127
= 8935 393
= 5218 2702
imp 8937 89
all 8938
imp 8939 89
= 143 2552
imp 8941 89
all 8942
imp 8943 89
* 1036 1711
s 8945
= 184 8946
imp 8947 89
all 8948
imp 8949 89
* 1 8946
+ 8951 17
= 1874 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8950 8957
imp 8958 89
* 393 3209
s 8960
+ 8961 1
* 3953 405
= 8962 8963
imp 8964 89
all 8965
imp 8966 89
* 142 3953
s 8968
+ 8969 1
* 3209 1036
= 8970 8971
imp 8972 89
all 8973
imp 8974 89
* 390 127
= 8 8976
imp 8975 8977
imp 8967 8978
imp 8280 8979
imp 8959 8980
imp 8944 8981
imp 8940 8982
imp 8936 8983
all 8984
+ 393 17
= 8986 398
= 5738 3209
imp 8988 89
all 8989
imp 8990 89
= 128 2702
imp 8992 89
all 8993
imp 8994 89
* 2816 1874
s 8996
= 184 8997
imp 8998 89
all 8999
imp 9000 89
* 1 8997
+ 9002 17
= 2552 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 9001 9008
imp 9009 89
= 7 8115
imp 9011 89
all 9012
imp 9013 89
+ 8120 5
= 1711 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9014 9020
imp 9021 89
* 398 3953
s 9023
+ 9024 1
= 9025 8600
imp 9026 89
all 9027
imp 9028 89
* 3953 2816
= 8593 9030
imp 9031 89
all 9032
imp 9033 89
* 393 17
= 8 9035
imp 9034 9036
imp 9029 9037
imp 9022 9038
imp 9010 9039
imp 8995 9040
imp 8991 9041
imp 8987 9042
all 9043
all 9044
= 3353 941
= 143 3953
imp 9047 89
all 9048
imp 9049 89
= 128 3209
imp 9051 89
all 9052
imp 9053 89
s 2743
= 184 9055
imp 9056 89
all 9057
imp 9058 89
* 1 9055
+ 9060 17
= 2702 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9059 9066
imp 9067 89
= 7 8206
imp 9069 89
all 9070
imp 9071 89
+ 8211 5
= 1874 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9072 9078
imp 9079 89
* 142 4126
s 9081
+ 9082 1
= 9083 8678
imp 9084 89
all 9085
imp 9086 89
* 4126 405
= 8671 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 2226
imp 9087 9093
imp 9080 9094
imp 9068 9095
imp 9054 9096
imp 9050 9097
imp 9046 9098
all 9099
all 9100
all 9101
spec 9102 364 2269
spec 9045 5 9103
spec 8985 127 9104
spec 8934 1 9105
+ 648 51
= 9107 5431
+ 8894 1
= 9109 5432
imp 9110 8895
+ 8935 1
= 9112 8
= 8935 5
imp 9113 9114
all 9115
spec 40 648 2269
spec 9116 681 9117
spec 9111 51 9118
+ 8894 51
= 9120 1
+ 681 364
= 9122 1
subst 5438 5431 5395 5436 5454
subst 5430 5395 5431 9124 5456
subst 9123 2113 5431 9125 2269
= 9120 3549
= 1 364
refl 142
law 9129
subst 9128 142 6 2269 9130
+ 5 364
+ 51 9132
+ 364 6
+ 681 183
= 1 9135
= 9135 1
+ 364 5233
+ 51 17
+ 681 9139
= 9140 1
+ 51 648
+ 51 8894
= 9143 246
+ 1 681
= 3549 9145
spec 15 364 2269
spec 9146 5 9147
refl 9142
law 9149
subst 9144 648 9132 9148 9150
+ 681 246
+ 51 3549
= 9152 9153
+ 390 8
+ 5 5432
= 9155 9156
all 9157
spec 34 364 2269
spec 9158 51 9159
spec 9154 5 9160
subst 9141 9142 9133 9151 9161
= 9135 3549
= 183 1
= 25 42
spec 15 5 2269
spec 9165 51 9166
+ 17 51
= 1 9168
= 9168 1
+ 17 0
s 9171
= 9172 208
add0 5
law 9174
refl 8000
law 9176
subst 9173 7999 5 9175 9177
addS 5 0
law 9179
subst 9170 8000 6 9178 9180
refl 7995
law 9182
subst 9169 7995 6 9181 9183
subst 9164 7995 5233 9167 9184
refl 9134
law 9186
subst 9163 6 5233 9185 9187
subst 9137 9138 9133 9162 9188
subst 9136 9134 9133 9189 9187
+ 9132 51
+ 17 681
+ 9192 51
= 9193 1
+ 51 364
+ 5 9195
+ 17 246
+ 51 25
= 9197 9198
+ 127 8
+ 5 128
= 9200 9201
all 9202
spec 34 5 2269
spec 9203 51 9204
spec 9199 364 9205
+ 364 51
+ 5 9207
+ 17 5431
= 9209 25
spec 9146 51 9147
refl 9208
law 9212
subst 9210 9207 9195 9211 9213
+ 9192 1
+ 17 3549
= 9215 9216
= 174 9200
all 9218
spec 23 5 2269
spec 9219 364 9220
spec 9217 51 9221
subst 9194 9208 9196 9214 9222
subst 9194 9196 9133 9206 9223
= 9120 6924
refl 9107
law 9226
subst 9225 648 9132 9148 9227
subst 9121 9191 9133 9224 9228
subst 9121 9133 9134 9190 9229
subst 9127 6 142 9131 9230
subst 9121 3368 5431 9126 9231
mp 9108 9119 9232
mp 8893 9106 9233
mp 8892 9234 2269
= 25 183
imp 9236 89
all 9237
imp 9238 89
= 128 258
imp 9240 89
all 9241
imp 9242 89
= 353 5
imp 9244 89
all 9245
imp 9246 89
imp 9247 136
imp 9243 9248
= 143 17
imp 9250 89
all 9251
imp 9252 89
imp 123 802
imp 9253 9254
all 9255
spec 140 5 2269
spec 9256 6 9257
spec 9249 1706 9258
spec 117 5 2269
mp 9239 9259 9260
= 8 1874
imp 9262 89
all 9263
imp 9264 89
subst 9265 142 6 2269 2269
mp 8113 9261 9266
mp 8888 9235 9267
mp 8884 9268 2269
mp 8056 9269 2269
= 4510 3958
imp 9271 89
all 9272
imp 9273 89
= 4510 5
imp 9275 89
all 9276
imp 9277 89
* 142 2552
* 2552 142
* 2702 364
= 1 9281
* 1 2702
= 4411 9283
spec 66 2552 2269
spec 9284 142 9285
refl 9280
law 9287
subst 9282 9280 9279 9286 9288
subst 9278 9279 9280 9289 2269
subst 9274 142 6 2269 9290
mp 8869 9270 9291
* 364 2702
s 9293
+ 9294 1
= 9295 8173
imp 9296 89
all 9297
imp 9298 89
= 8860 9294
imp 9300 89
all 9301
imp 9302 89
* 681 3209
s 9304
= 8371 9305
imp 9306 89
all 9307
imp 9308 89
+ 9305 1
= 9310 5
imp 9311 89
all 9312
imp 9313 89
= 8371 5
imp 9315 89
all 9316
imp 9317 89
imp 9314 9318
imp 9309 9319
= 8970 17
imp 9321 89
all 9322
imp 9323 89
= 8970 5
imp 9325 89
all 9326
imp 9327 89
imp 123 9328
imp 9324 9329
all 9330
s 9279
* 5 2552
s 9333
spec 140 9334 2269
spec 9331 9332 9335
spec 9320 8064 9336
+ 8858 1
= 9338 9293
imp 9339 89
all 9340
imp 9341 89
+ 8369 1
= 9343 5
imp 9344 89
all 9345
imp 9346 89
= 8371 6
imp 9348 89
all 9349
imp 9350 89
imp 9347 9351
spec 190 9333 2269
spec 9352 9279 9353
+ 2702 1
= 9355 2702
imp 9356 89
all 9357
imp 9358 89
= 25 364
imp 9360 89
all 9361
imp 9362 89
= 128 681
imp 9364 89
all 9365
imp 9366 89
+ 3209 1
= 9368 5
imp 9369 89
all 9370
imp 9371 89
= 9343 1001
imp 9373 89
all 9374
imp 9375 89
imp 9372 9376
imp 9367 9377
= 143 390
imp 9379 89
all 9380
imp 9381 89
* 390 5
= 162 9383
imp 9384 89
all 9385
imp 9386 89
imp 123 9387
imp 9382 9388
all 9389
spec 6826 142 6827
spec 9390 2552 9391
spec 9378 2552 9392
subst 136 6 142 9131 9260
mp 9363 9393 9394
spec 107 2552 2269
mp 9359 9395 9396
mp 9342 9354 9397
mp 9303 9337 9398
mp 9299 9399 2269
mp 8864 9292 9400
subst 8853 1234 8023 8857 9401
= 1 8852
spec 7098 1 7099
refl 128
law 9405
subst 9403 128 8057 9404 9406
subst 8851 128 8023 9402 9407
intro 9408
gen 9409
mp 8060 8849 9410
subst 7938 7939 1331 8041 9411
= 128 8057
spec 15 17 2269
spec 9413 5 9414
subst 7936 7937 1331 9412 9415
mp 3352 2269 9416
intro 9417
gen 9418
mp 7873 7935 9419
intro 9420
dne 9421
intro 9422
+ 7437 1
= 9424 7445
imp 9425 89
all 9426
imp 9427 89
+ 7892 1
= 9429 5
imp 9430 89
all 9431
imp 9432 89
= 7437 1
imp 9434 89
imp 9435 7902
imp 9433 9436
spec 225 7322 2269
spec 9437 7859 9438
+ 9332 1
= 9440 5
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
= 8 9279
imp 9446 89
all 9447
imp 9448 89
imp 9445 9449
spec 1587 7859 2269
spec 9450 7322 9451
mp 7866 9452 2269
mp 9428 9439 9453
mp 7861 9454 2269
mp 7870 9423 9455
mp 2226 2269 9456
intro 9457
= 142 208
imp 9459 89
all 9460
spec 251 127 2269
= 0 127
imp 9463 89
spec 4789 127 4790
mp 7818 9465 7844
= 7447 7445
imp 9467 89
all 9468
imp 9469 89
spec 196 7859 2269
= 2 7445
imp 9472 89
all 9473
imp 9474 89
= 7447 0
imp 9476 89
all 9477
imp 9478 89
= 9440 0
imp 9480 89
all 9481
imp 9482 89
imp 112 9444
imp 9483 9484
= 9295 17
imp 9486 89
all 9487
imp 9488 89
= 9295 5
imp 9490 89
all 9491
imp 9492 89
imp 123 9493
imp 9489 9494
all 9495
s 7859
spec 140 9497 2269
spec 9496 0 9498
spec 9485 7859 9499
* 1 1711
= 9501 0
subst 206 0 127 2269 4811
subst 1565 127 0 9503 7481
spec 49 1706 2269
subst 9502 0 127 9504 9505
subst 9444 7322 0 9506 2269
mp 9479 9500 9507
spec 112 7859 2269
mp 9475 9508 9509
mp 9470 9471 9510
intro 9511
mp 9464 9466 9512
mp 552 9462 9513
= 3353 6926
subst 9128 142 208 2269 9130
* 183 949
s 9517
= 7 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 5
= 1706 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
* 5 142
= 42 9532
imp 9531 9533
all 9534
* 6 1874
s 9536
+ 9537 1
* 2552 405
= 9538 9539
imp 9540 89
all 9541
imp 9542 89
= 9440 9536
imp 9544 89
all 9545
imp 9546 89
* 8073 944
s 9548
= 353 9549
imp 9550 89
all 9551
imp 9552 89
* 1 9549
+ 9554 127
= 949 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9553 9560
imp 9561 89
imp 8234 4301
imp 8219 9563
imp 4272 9564
all 9565
all 9566
all 9567
= 184 1874
imp 9569 89
all 9570
imp 9571 89
imp 8331 4455
imp 8316 9573
imp 4426 9574
all 9575
all 9576
all 9577
* 8150 949
s 9579
= 729 9580
imp 9581 89
all 9582
imp 9583 89
* 1 9580
+ 9585 142
= 1706 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 9584 9591
imp 9592 89
* 183 2552
= 9295 9594
imp 9595 89
all 9596
imp 9597 89
s 9594
+ 9599 1
* 2702 730
= 9600 9601
imp 9602 89
all 9603
imp 9604 89
= 13 1467
imp 9022 9606
all 9607
= 128 612
imp 9608 9609
imp 9605 9610
imp 9598 9611
imp 9593 9612
imp 9578 9613
imp 9572 9614
imp 3208 9615
imp 8446 4589
imp 8431 9617
imp 8301 9618
all 9619
all 9620
all 9621
= 184 8130
imp 9623 89
all 9624
imp 9625 89
+ 8135 17
= 1711 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9626 9632
imp 9633 89
* 258 2702
= 9310 9635
imp 9636 89
all 9637
imp 9638 89
s 9635
+ 9640 1
* 3209 2113
= 9641 9642
imp 9643 89
all 9644
imp 9645 89
s 1934
= 7 9647
imp 9648 89
all 9649
imp 9650 89
* 1 9647
+ 9652 5
= 1874 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 9651 9658
imp 9659 89
* 127 681
= 13 9661
imp 9660 9662
all 9663
= 8 572
imp 9664 9665
imp 9646 9666
imp 9639 9667
imp 9634 9668
imp 9622 9669
imp 4105 9670
imp 3952 9671
all 9672
= 184 9640
imp 9674 89
all 9675
imp 9676 89
* 1 9640
+ 9678 17
= 3209 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
* 374 2702
s 9687
= 7 9688
imp 9689 89
all 9690
imp 9691 89
* 1 9688
+ 9693 5
= 3209 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9692 9699
imp 9700 89
= 4691 4596
imp 9702 89
imp 4689 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 4684 9708
imp 9709 89
imp 4680 9710
imp 9711 89
imp 9712 419
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9701 9717
imp 9686 9718
imp 8416 9719
all 9720
all 9721
all 9722
* 1741 1711
s 9724
= 184 9725
imp 9726 89
all 9727
imp 9728 89
* 1 9725
+ 9730 17
= 1874 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9729 9736
imp 9737 89
= 8487 3982
imp 9739 89
all 9740
imp 9741 89
s 3982
+ 9743 1
= 9744 8494
imp 9745 89
all 9746
imp 9747 89
* 730 1874
s 9749
= 7 9750
imp 9751 89
all 9752
imp 9753 89
* 1 9750
+ 9755 5
= 2552 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9754 9761
imp 9762 89
imp 9763 1787
all 9764
imp 9765 1791
imp 9748 9766
imp 9742 9767
imp 9738 9768
imp 9723 9769
imp 8412 9770
imp 4125 9771
all 9772
all 9773
= 184 8261
imp 9775 89
all 9776
imp 9777 89
* 1 8261
+ 9779 17
= 3953 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9778 9785
imp 9786 89
* 374 3209
s 9788
= 7 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 5
= 3953 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
= 8560 4714
imp 9803 89
imp 8558 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 8553 9809
imp 9810 89
imp 8549 9811
imp 9812 89
imp 9813 419
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9802 9818
imp 9787 9819
imp 8533 9820
all 9821
all 9822
all 9823
* 1741 1874
s 9825
= 184 9826
imp 9827 89
all 9828
imp 9829 89
* 1 9826
+ 9831 17
= 2552 9832
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9830 9837
imp 9838 89
= 8593 4155
imp 9840 89
all 9841
imp 9842 89
= 8377 8600
imp 9844 89
all 9845
imp 9846 89
* 730 2552
s 9848
= 7 9849
imp 9850 89
all 9851
imp 9852 89
* 1 9849
+ 9854 5
= 2702 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 9853 9860
imp 9861 89
imp 9862 1787
all 9863
imp 9864 1791
imp 9847 9865
imp 9843 9866
imp 9839 9867
imp 9824 9868
imp 8529 9869
imp 4278 9870
all 9871
all 9872
all 9873
= 4126 1681
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 1679 9879
imp 9880 89
= 4126 1696
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
imp 1694 9886
imp 9887 89
= 8645 8447
imp 9889 89
imp 8643 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 8638 9895
imp 9896 89
imp 8634 9897
imp 9898 89
imp 9899 419
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9888 9904
imp 9881 9905
imp 8632 9906
all 9907
all 9908
all 9909
= 2702 1749
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 1747 9915
imp 9916 89
= 8671 4308
imp 9918 89
all 9919
imp 9920 89
= 8493 8678
imp 9922 89
all 9923
imp 9924 89
= 3209 1779
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 1777 9930
imp 9931 89
imp 9932 1787
all 9933
imp 9934 1791
imp 9925 9935
imp 9921 9936
imp 9917 9937
imp 9910 9938
imp 8628 9939
imp 4432 9940
all 9941
all 9942
all 9943
all 9944
= 729 4126
imp 9946 89
all 9947
imp 9948 89
= 353 4567
imp 9950 89
all 9951
imp 9952 89
= 8706 8561
imp 9954 89
imp 8704 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 8699 9960
imp 9961 89
imp 8695 9962
imp 9963 89
imp 9964 419
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 1703 9969
imp 1688 9970
imp 9953 9971
all 9972
all 9973
all 9974
= 8732 4462
imp 9976 89
all 9977
imp 9978 89
= 8599 8739
imp 9980 89
all 9981
imp 9982 89
imp 9983 1792
imp 9979 9984
imp 1756 9985
imp 9975 9986
imp 9949 9987
imp 4566 9988
all 9989
all 9990
all 9991
all 9992
all 9993
= 8768 8646
imp 9995 89
imp 8766 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 8761 10001
imp 10002 89
imp 8757 10003
imp 10004 89
imp 10005 419
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 1703 10010
imp 1688 10011
imp 1673 10012
all 10013
all 10014
all 10015
= 8793 4596
imp 10017 89
all 10018
imp 10019 89
= 8677 8798
imp 10021 89
all 10022
imp 10023 89
imp 10024 1792
imp 10020 10025
imp 1756 10026
imp 10016 10027
imp 1669 10028
imp 4684 10029
all 10030
all 10031
all 10032
all 10033
all 10034
all 10035
= 8700 0
imp 10037 206
= 246 8762
imp 10039 89
all 10040
imp 10041 89
v n29
= 7 10043
imp 10044 89
all 10045
imp 10046 89
* 8762 5
+ 10048 1
= 10049 1718
imp 10050 89
imp 10047 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10042 10056
imp 10057 89
imp 10038 10058
imp 10059 89
imp 10060 419
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 1703 10065
imp 1688 10066
imp 1673 10067
all 10068
all 10069
all 10070
* 127 4685
s 10072
+ 10073 1
= 10074 1760
imp 10075 89
all 10076
imp 10077 89
* 4685 258
= 1766 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 1792
imp 10078 10084
imp 1756 10085
imp 10071 10086
imp 1669 10087
imp 8553 10088
all 10089
all 10090
all 10091
all 10092
all 10093
all 10094
all 10095
spec 1806 1874 2269
spec 10096 1711 10097
spec 10036 1706 10098
spec 9994 944 10099
spec 9945 941 10100
spec 9874 1 10101
spec 9774 127 10102
spec 9673 17 10103
spec 9616 5 10104
spec 1559 1874 2269
mp 4256 10106 2269
mp 2701 10105 10107
subst 9265 142 208 2269 2269
mp 1715 10108 10109
mp 9568 10110 2269
* 6 949
s 10112
= 729 10113
imp 10114 89
all 10115
imp 10116 89
* 1 10113
+ 10118 142
= 1706 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10117 10124
imp 10125 89
subst 10126 142 208 2269 2269
mp 9562 10111 10127
= 9295 9333
imp 10129 89
all 10130
imp 10131 89
subst 10132 142 208 2269 2269
mp 9547 10128 10133
+ 9334 1
= 10135 9601
imp 10136 89
all 10137
imp 10138 89
subst 10139 142 208 2269 2269
mp 9543 10134 10140
* 2552 183
= 9295 10142
imp 10143 89
all 10144
imp 10145 89
* 17 2552
s 10147
+ 10148 1
= 10149 9601
imp 10150 89
all 10151
imp 10152 89
* 730 941
s 10154
= 353 10155
imp 10156 89
all 10157
imp 10158 89
* 1 10155
+ 10160 127
= 944 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10159 10166
imp 10167 89
= 6812 1711
imp 10169 89
all 10170
imp 10171 89
= 25 1874
imp 10173 89
all 10174
imp 10175 89
= 8850 681
+ 17 364
= 10178 390
= 128 2552
imp 10180 89
all 10181
imp 10182 89
* 2113 944
s 10184
= 7 10185
imp 10186 89
all 10187
imp 10188 89
* 1 10185
+ 10190 5
= 949 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10189 10196
imp 10197 89
* 127 2702
s 10199
+ 10200 1
= 10201 9642
imp 10202 89
all 10203
imp 10204 89
* 2702 258
= 9310 10206
imp 10207 89
all 10208
imp 10209 89
= 8 1467
imp 10210 10211
imp 10205 10212
imp 10198 10213
imp 8128 10214
imp 8892 10215
imp 10183 10216
imp 10179 10217
+ 127 681
= 10219 393
= 143 2702
imp 10221 89
all 10222
imp 10223 89
= 184 9647
imp 10225 89
all 10226
imp 10227 89
+ 9652 17
= 1874 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
* 1972 949
s 10237
= 7 10238
imp 10239 89
all 10240
imp 10241 89
* 1 10238
+ 10243 5
= 1706 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10242 10249
imp 10250 89
* 142 3209
s 10252
+ 10253 1
= 10254 4737
imp 10255 89
all 10256
imp 10257 89
* 3209 405
= 4744 10259
imp 10260 89
all 10261
imp 10262 89
= 8 9661
imp 10263 10264
imp 10258 10265
imp 10251 10266
imp 10236 10267
imp 8899 10268
imp 10224 10269
imp 10220 10270
all 10271
= 148 398
= 6812 3209
imp 10274 89
all 10275
imp 10276 89
= 184 9750
imp 10278 89
all 10279
imp 10280 89
+ 9755 17
= 2552 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
* 364 3953
s 10290
+ 10291 1
= 10292 8600
imp 10293 89
all 10294
imp 10295 89
* 3953 730
= 8593 10297
imp 10298 89
all 10299
imp 10300 89
= 8 161
imp 10301 10302
imp 10296 10303
imp 9022 10304
imp 10289 10305
imp 8995 10306
imp 10277 10307
imp 10273 10308
all 10309
all 10310
spec 9102 5 2269
spec 10311 142 10312
spec 10272 1 10313
spec 10218 17 10314
+ 8850 51
= 10316 5431
+ 10178 1
= 10318 5432
imp 10319 10179
+ 10219 1
= 10321 8
= 10219 5
imp 10322 10323
all 10324
spec 40 8850 2269
spec 10325 681 10326
spec 10320 51 10327
+ 10178 51
= 10329 1
= 10329 7953
refl 364
law 10332
subst 2063 364 6 2269 10333
+ 51 8850
+ 6 142
+ 183 364
= 1 10337
= 10337 1
+ 5233 142
+ 9139 1
= 10341 9198
spec 5605 5 5606
spec 10342 142 10343
= 10337 7953
refl 10336
law 10346
subst 10345 6 5233 9185 10347
subst 10339 10340 10335 10344 10348
subst 10338 10336 10335 10349 10347
+ 5 7068
spec 9199 142 9205
+ 5 7101
+ 17 9207
= 10354 25
spec 7954 51 7955
refl 10353
law 10357
subst 10355 7101 7068 10356 10358
+ 17 6812
= 10318 10360
spec 9219 142 9220
spec 10361 51 10362
subst 10330 10353 10351 10359 10363
subst 10330 10351 10335 10352 10364
subst 10330 10335 10336 10350 10365
subst 10331 6 364 10334 10366
subst 10330 3368 5431 9126 10367
mp 10317 10328 10368
mp 10177 10315 10369
spec 9249 1711 9258
mp 9239 10371 9260
= 8 2552
imp 10373 89
all 10374
imp 10375 89
subst 10376 364 6 2269 2269
mp 9572 10372 10377
mp 10176 10370 10378
mp 10172 10379 2269
mp 9531 10380 2269
mp 10168 10381 2269
= 7907 9601
imp 10383 89
all 10384
imp 10385 89
= 10149 7906
imp 10387 89
all 10388
imp 10389 89
= 10201 4509
imp 10391 89
all 10392
imp 10393 89
= 10201 5
imp 10395 89
all 10396
imp 10397 89
imp 9278 10398
imp 10394 10399
= 10254 17
imp 10401 89
all 10402
imp 10403 89
= 10254 5
imp 10405 89
all 10406
imp 10407 89
imp 123 10408
imp 10404 10409
all 10410
* 5 1874
s 10412
spec 140 10413 2269
spec 10411 7893 10414
spec 10400 9539 10415
+ 10147 1
= 10417 7905
imp 10418 89
all 10419
imp 10420 89
+ 10199 1
= 10422 5
imp 10423 89
all 10424
imp 10425 89
= 10201 6
imp 10427 89
all 10428
imp 10429 89
imp 10426 10430
spec 190 10412 2269
spec 10431 7892 10432
+ 2552 1
= 10434 2552
imp 10435 89
all 10436
imp 10437 89
= 25 681
imp 10439 89
all 10440
imp 10441 89
= 128 390
imp 10443 89
all 10444
imp 10445 89
= 9355 5
imp 10447 89
all 10448
imp 10449 89
= 10422 9383
imp 10451 89
all 10452
imp 10453 89
imp 10450 10454
imp 10446 10455
= 143 393
imp 10457 89
all 10458
imp 10459 89
= 162 403
imp 10461 89
all 10462
imp 10463 89
imp 123 10464
imp 10460 10465
all 10466
spec 6826 364 6827
spec 10467 1874 10468
spec 10456 1874 10469
subst 136 6 364 10334 9260
mp 10442 10470 10471
spec 107 1874 2269
mp 10438 10472 10473
mp 10421 10433 10474
mp 10390 10416 10475
mp 10386 10476 2269
mp 10153 10382 10477
= 9310 3214
imp 10479 89
all 10480
imp 10481 89
* 1874 364
* 2552 681
= 1 10484
* 1 2552
= 4257 10486
spec 66 1874 2269
spec 10487 364 10488
refl 10483
law 10490
subst 10485 10483 7892 10489 10491
subst 9314 7892 10483 10492 2269
subst 10482 364 6 2269 10493
mp 10146 10478 10494
intro 10495
gen 10496
mp 9535 10141 10497
subst 9515 208 142 9516 10498
mp 3352 2269 10499
intro 10500
gen 10501
mp 9461 9514 10502
intro 10503
dne 10504
mp 2226 2269 10505
intro 10506
mp 7866 9458 10507
intro 10508
dne 10509
intro 10510
imp 7472 89
= 729 1874
imp 10513 89
all 10514
imp 10515 89
= 2988 2552
imp 10517 89
all 10518
imp 10519 89
= 7437 7922
imp 10521 89
imp 7820 10522
imp 10520 10523
imp 4262 10524
imp 4256 10525
= 184 2702
imp 10527 89
all 10528
imp 10529 89
= 10412 10486
imp 10531 89
imp 1129 10532
imp 10530 10533
imp 4416 10534
imp 4410 10535
all 10536
= 4551 127
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
= 184 3209
imp 10543 89
all 10544
imp 10545 89
= 1573 9283
imp 10547 89
imp 1129 10548
imp 10546 10549
imp 10542 10550
imp 4550 10551
all 10552
all 10553
spec 1583 1711 2269
spec 10554 1706 10555
spec 10537 127 10556
spec 10526 17 10557
mp 4082 10558 2269
mp 4088 10559 2269
= 729 4089
imp 10561 89
all 10562
imp 10563 89
= 2988 4263
imp 10565 89
all 10566
imp 10567 89
= 4264 5
imp 10569 89
all 10570
imp 10571 89
= 2988 5
imp 10573 89
all 10574
imp 10575 89
imp 10572 10576
imp 10568 10577
= 3370 17
imp 10579 89
all 10580
imp 10581 89
= 3370 5
imp 10583 89
all 10584
imp 10585 89
imp 123 10586
imp 10582 10587
all 10588
spec 140 258 2269
spec 10589 3892 10590
spec 10578 1711 10591
= 2988 6
imp 10593 89
all 10594
imp 10595 89
imp 7826 10596
spec 190 127 2269
spec 10597 949 10598
mp 7406 10599 2269
mp 10564 10592 10600
mp 4094 10601 2269
mp 10516 10560 10602
= 0 405
= 246 730
imp 10605 89
all 10606
imp 10607 89
imp 250 4787
spec 204 0 2269
spec 10609 405 10610
spec 256 142 2269
mp 10608 10611 10612
subst 7802 3353 0 2269 7805
subst 4786 3353 405 2269 10614
mp 10604 10613 10615
intro 10616
mp 10512 10603 10617
mp 7861 10511 10618
intro 10619
intro 10620
intro 10621
intro 10622
intro 10623
intro 10624
intro 10625
gen 10626
gen 10627
gen 10628
gen 10629
intro 10630
gen 10631
mp 7471 7858 10632
spec 7463 7199 10633
spec 7401 390 10634
spec 7339 681 10635
spec 7278 5 10636
spec 7240 1 10637
refl 7199
law 10639
mp 7200 10638 10640
spec 107 390 2269
mp 7198 10641 10642
spec 107 681 2269
mp 7194 10643 10644
mp 1971 10645 2269
mp 1987 10646 2269
mp 1995 10647 2269
mp 2003 10648 2269
intro 10649
intro 10650
intro 10651
intro 10652
intro 10653
intro 10654
intro 10655
intro 10656
intro 10657
intro 10658
intro 10659
intro 10660
gen 10661
gen 10662
gen 10663
gen 10664
gen 10665
gen 10666
gen 10667
gen 10668
gen 10669
gen 10670
mp 2027 7190 10671
intro 10672
* 398 127
+ 10674 1
= 10675 1760
imp 10676 89
all 10677
imp 10678 89
imp 1786 89
all 10680
imp 864 89
all 10682
imp 10683 89
= 398 514
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 503 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
all 10694
spec 531 364 2269
spec 10695 142 10696
spec 10684 127 10697
* 405 127
= 18 10699
* 2113 941
= 955 10701
imp 10702 89
imp 953 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 948 10708
imp 10709 89
imp 943 10710
imp 10711 89
= 127 8
imp 10713 89
imp 10712 10714
imp 10715 89
imp 10716 89
all 10717
* 1020 681
s 10719
= 353 10720
imp 10721 89
all 10722
imp 10723 89
* 1 10720
+ 10725 127
= 390 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10724 10731
imp 10732 89
= 2988 393
imp 10734 89
all 10735
imp 10736 89
= 3370 398
imp 10738 89
all 10739
imp 10740 89
* 2113 390
s 10742
= 184 10743
imp 10744 89
all 10745
imp 10746 89
* 1 10743
+ 10748 17
= 393 10749
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10747 10754
imp 10755 89
s 2113
* 10757 390
s 10758
= 7 10759
imp 10760 89
all 10761
imp 10762 89
* 1 10759
+ 10764 5
= 393 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10763 10770
imp 10771 89
* 1972 944
= 2144 10773
imp 10774 89
imp 2142 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 2138 10780
imp 10781 89
imp 2134 10782
imp 10783 89
imp 10784 419
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10772 10789
imp 10756 10790
imp 10741 10791
= 3502 941
imp 10793 89
all 10794
imp 10795 89
* 1972 393
s 10797
= 184 10798
imp 10799 89
all 10800
imp 10801 89
* 1 10798
+ 10803 17
= 398 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
s 1972
* 10812 393
s 10813
= 7 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 5
= 398 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
* 1036 949
= 1717 10828
imp 10829 89
imp 1715 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 1710 10835
imp 10836 89
imp 1705 10837
imp 10838 89
imp 10839 419
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10827 10844
imp 10811 10845
imp 10796 10846
all 10847
imp 3750 1897
imp 3735 10849
imp 1867 10850
all 10851
all 10852
spec 10853 142 2269
spec 10848 1 10854
spec 10792 17 10855
mp 10737 10856 2269
mp 1786 10857 2269
mp 10733 10858 2269
* 730 142
= 3353 10860
s 10701
+ 10862 1
* 944 730
= 10863 10864
imp 10865 89
all 10866
imp 10867 89
= 3365 1
+ 8 17
+ 18 127
= 10871 1
+ 8850 17
+ 10178 127
= 10874 1
+ 7937 142
+ 7797 364
= 10877 1
+ 2967 142
+ 3366 364
= 10880 1
* 142 364
+ 142 10882
* 2113 364
= 1 10884
= 10884 1
* 9195 142
* 5395 364
= 10888 1
+ 3402 2967
+ 1834 3366
= 10891 1
+ 142 2967
+ 364 3366
= 10894 6812
spec 8855 142 8856
refl 10893
law 10897
subst 10895 2967 10882 10896 10898
+ 1 3366
= 10891 10900
refl 10890
law 10902
subst 10901 3402 142 8027 10903
subst 10892 10893 10883 10899 10904
* 5395 1
+ 55 2070
= 10906 10907
spec 5237 364 5238
spec 10908 142 10909
subst 10889 10890 10883 10905 10910
= 10884 7965
= 2113 1
= 1 5431
= 5431 1
+ 364 0
s 10916
= 5441 208
add0 364
law 10919
refl 10917
law 10921
subst 10918 10916 364 10920 10922
addS 364 0
law 10924
subst 10915 10917 730 10923 10925
refl 9207
law 10927
subst 10914 9207 730 10926 10928
subst 10913 9207 9195 9211 10929
refl 10860
law 10931
subst 10912 730 9195 10930 10932
subst 10886 10887 10883 10911 10933
subst 10885 10860 10883 10934 10932
+ 10882 142
* 364 681
+ 10937 1
+ 1 10937
= 10938 10939
spec 15 10882 2269
spec 10940 142 10941
= 10880 7953
refl 10879
law 10944
subst 10943 2967 10882 10896 10945
subst 10881 10936 10883 10942 10946
subst 10881 10883 10860 10935 10947
= 10877 7953
= 7 10798
imp 10950 89
all 10951
imp 10952 89
+ 10803 5
= 398 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10953 10959
imp 10960 89
= 8057 3366
imp 10961 10962
spec 10963 5 2269
mp 10756 10964 2269
refl 10876
law 10966
subst 10949 7937 2967 10965 10967
subst 10878 10879 10860 10948 10968
+ 17 142
+ 5 10970
= 1 10877
+ 7797 1
+ 17 128
= 10973 10974
spec 9219 17 9220
spec 10975 142 10976
subst 10972 10876 10971 10977 10967
+ 5 148
+ 364 127
+ 17 10980
= 10981 25
spec 7954 17 7955
refl 10979
law 10984
subst 10982 148 10970 10983 10985
spec 10361 17 10362
subst 10875 10979 10971 10986 10987
subst 10875 10971 10876 10978 10988
subst 10875 10876 10860 10969 10989
+ 25 127
= 10871 10991
* 944 364
+ 10993 1
= 10994 10701
imp 10995 89
all 10996
imp 10997 89
* 949 681
+ 10999 1
= 11000 10773
imp 11001 89
all 11002
imp 11003 89
s 10773
+ 11005 1
* 949 2113
= 11006 11007
imp 11008 89
all 11009
imp 11010 89
= 364 1
imp 11011 11012
imp 11004 11013
imp 10784 11014
imp 2138 11015
+ 6599 1
= 11017 10828
imp 11018 89
all 11019
imp 11020 89
s 10828
+ 11022 1
* 1706 183
= 11023 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 119
imp 11021 11029
imp 10839 11030
imp 1710 11031
all 11032
* 2816 1706
= 1621 11034
imp 11035 89
imp 305 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 301 11041
imp 11042 89
imp 1637 11043
imp 11044 89
= 307 11034
imp 11046 89
all 11047
imp 11048 89
s 11034
+ 11050 1
= 11051 1649
imp 11052 89
all 11053
imp 11054 89
imp 11055 119
imp 11049 11056
imp 11045 11057
imp 301 11058
all 11059
all 11060
* 730 398
spec 1660 11062 2269
spec 11061 941 11063
spec 11033 142 11064
spec 11016 1 11065
mp 948 11066 2269
mp 10712 11067 2269
mp 10998 11068 2269
mp 10868 11069 2269
subst 9128 142 1 11070 9130
refl 10870
law 11072
subst 10992 1 142 11071 11073
subst 10872 10873 10860 10990 11074
= 3365 8057
subst 11076 127 8 2269 7805
subst 10869 10870 10860 11075 11077
intro 11078
mp 10868 11079 2269
intro 11080
mp 10713 2269 2269
intro 11082
intro 11083
mp 10715 2269 11084
intro 11085
dne 11086
mp 10713 11081 11087
intro 11088
mp 10712 2269 2269
intro 11090
intro 11091
mp 10715 2269 11092
intro 11093
dne 11094
mp 10712 11089 11095
intro 11096
mp 10716 11097 2269
mp 10861 2269 11098
intro 11099
gen 11100
mp 10718 10859 11101
intro 11102
dne 11103
mp 10700 2269 11104
intro 11105
gen 11106
mp 10681 10698 11107
intro 11108
dne 11109
intro 11110
s 10674
+ 11112 1
= 11113 1760
imp 11114 89
all 11115
imp 11116 89
= 10675 11112
imp 11118 89
all 11119
imp 11120 89
* 941 142
+ 11122 1
s 11122
= 11123 11124
imp 11125 89
all 11126
imp 11127 89
+ 11124 1
= 11129 5
imp 11130 89
all 11131
imp 11132 89
= 11123 5
imp 11134 89
all 11135
imp 11136 89
imp 11133 11137
imp 11128 11138
= 10994 17
imp 11140 89
all 11141
imp 11142 89
= 10994 5
imp 11144 89
all 11145
imp 11146 89
imp 123 11147
imp 11143 11148
all 11149
s 9035
spec 140 9035 2269
spec 11150 11151 11152
spec 11139 3432 11153
spec 117 9035 2269
mp 11121 11154 11155
= 7 11062
imp 11157 89
all 11158
imp 11159 89
* 17 393
= 1 10674
spec 6178 17 6179
refl 9035
law 11164
subst 11162 9035 11161 11163 11165
subst 11160 11161 9035 11166 2269
mp 11117 11156 11167
mp 10679 11111 11168
intro 11169
intro 11170
intro 11171
intro 11172
intro 11173
intro 11174
intro 11175
gen 11176
gen 11177
gen 11178
gen 11179
gen 11180
gen 11181
gen 11182
gen 11183
gen 11184
mp 1807 10673 11185
intro 11186
imp 479 1347
imp 136 11188
spec 229 5 2269
spec 11189 1 11190
imp 123 1648
imp 1648 123
imp 11193 89
imp 11192 11194
imp 1384 296
= 162 364
imp 11197 89
imp 1340 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 552 11203
imp 11204 89
imp 11196 11205
imp 11206 89
all 1343
imp 11208 89
imp 219 11209
imp 11209 219
imp 11211 89
imp 11210 11212
imp 11213 89
imp 11207 11214
imp 552 11215
= 246 364
imp 11217 89
all 11218
imp 11219 89
imp 2890 296
= 7 681
imp 11222 89
all 11223
imp 11224 89
= 6818 681
imp 11226 89
imp 11225 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11220 11232
imp 11233 89
imp 11221 11234
imp 11235 89
+ 1234 1
= 11237 681
imp 11238 89
all 11239
imp 11240 89
imp 219 11241
imp 11241 219
imp 11243 89
imp 11242 11244
imp 11245 89
imp 11236 11246
imp 11220 11247
all 11248
= 307 390
imp 11250 89
imp 305 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 301 11256
imp 11257 89
imp 297 11258
imp 11259 89
= 1621 390
imp 11261 89
all 11262
imp 11263 89
imp 219 11264
imp 11264 219
imp 11266 89
imp 11265 11267
imp 11268 89
imp 11260 11269
imp 301 11270
all 11271
all 11272
spec 1635 127 2269
spec 11273 17 11274
spec 11249 1 11275
spec 11216 5 11276
mp 301 11277 2269
mp 1646 11278 2269
mp 11193 2269 2269
intro 11280
intro 11281
mp 11195 11279 11282
intro 11283
dne 11284
mp 1648 11285 2269
mp 123 11191 11286
imp 9247 89
imp 11288 479
spec 1587 5 2269
spec 11289 1 11290
= 729 142
imp 11292 89
all 11293
imp 11294 89
spec 196 127 2269
+ 1649 1
= 11297 142
imp 11298 89
all 11299
imp 11300 89
* 142 258
= 2988 11302
imp 11303 89
all 11304
imp 11305 89
+ 11302 1
= 11307 5
imp 11308 89
all 11309
imp 11310 89
imp 11311 10576
imp 11306 11312
spec 10589 1611 10590
spec 11313 127 11314
mp 1653 11315 2269
= 11297 163
imp 11317 89
all 11318
imp 11319 89
= 11307 161
imp 11321 89
all 11322
imp 11323 89
= 162 5
imp 11325 89
all 11326
imp 11327 89
imp 11328 11311
imp 11324 11329
* 364 405
+ 11331 1
= 11332 17
imp 11333 89
all 11334
imp 11335 89
= 11332 5
imp 11337 89
all 11338
imp 11339 89
imp 123 11340
imp 11336 11341
all 11342
spec 140 1611 2269
spec 11343 70 11344
spec 11330 127 11345
= 128 127
imp 11347 89
all 11348
imp 11349 89
= 143 142
imp 11351 89
all 11352
imp 11353 89
= 11307 1267
imp 11355 89
all 11356
imp 11357 89
imp 9247 11358
imp 11354 11359
= 6812 364
imp 11361 89
all 11362
imp 11363 89
= 6818 1234
imp 11365 89
all 11366
imp 11367 89
imp 123 11368
imp 11364 11369
all 11370
= 3549 127
imp 11372 89
all 11373
imp 11374 89
+ 2852 1
= 11376 163
imp 11377 89
all 11378
imp 11379 89
imp 123 11380
imp 11375 11381
all 11382
all 11383
spec 172 17 2269
spec 11384 17 11385
spec 11371 6 11386
spec 11360 1 11387
spec 107 17 2269
mp 11350 11388 11389
mp 201 11390 2269
mp 11320 11346 11391
imp 1384 206
imp 1345 89
all 11394
imp 11395 89
imp 552 11396
imp 11397 89
imp 11393 11398
imp 11399 89
imp 11400 11209
= 281 681
imp 11402 89
imp 280 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 328 11408
imp 11409 89
imp 324 11410
imp 11411 89
all 11403
imp 11413 89
imp 11412 11414
all 11415
spec 1593 127 2269
spec 11416 17 11417
spec 11401 1 11418
mp 1646 11419 2269
mp 1625 11392 11420
mp 11301 11316 11421
mp 11295 11296 11422
intro 11423
mp 1585 11291 11424
mp 219 11287 11425
intro 11426
intro 11427
intro 11428
intro 11429
gen 11430
gen 11431
gen 11432
gen 11433
mp 1661 11187 11434
intro 11435
= 1621 306
imp 11437 89
all 11438
imp 11439 89
= 162 1331
imp 11441 89
all 11442
imp 11443 89
+ 1331 1
= 11445 5
imp 11446 89
all 11447
imp 11448 89
imp 11449 11328
imp 11444 11450
= 7007 17
imp 11452 89
all 11453
imp 11454 89
= 7007 5
imp 11456 89
all 11457
imp 11458 89
imp 123 11459
imp 11455 11460
all 11461
spec 140 70 2269
spec 11462 69 11463
spec 11451 127 11464
= 162 1267
imp 11466 89
all 11467
imp 11468 89
imp 123 11469
imp 11354 11470
spec 11371 1 11386
spec 11471 5 11472
mp 11350 11473 11389
mp 219 11474 2269
mp 11440 11465 11475
spec 11401 5 11418
mp 318 11477 2269
mp 1648 11476 11478
intro 11479
mp 1626 2269 11480
= 729 163
imp 11482 89
all 11483
imp 11484 89
= 2988 161
imp 11486 89
all 11487
imp 11488 89
imp 11328 10576
imp 11489 11490
spec 10589 70 10590
spec 11491 127 11492
spec 11313 70 11314
* 142 6
= 2988 11495
imp 11496 89
all 11497
imp 11498 89
imp 11400 11499
imp 552 11500
= 3370 1611
imp 11502 89
all 11503
imp 11504 89
imp 11412 11505
imp 328 11506
all 11507
spec 1619 127 2269
spec 11508 17 11509
spec 11501 5 11510
mp 301 11511 2269
mp 318 11512 2269
mp 1653 11494 11513
imp 219 89
spec 727 1 2269
spec 726 5 11516
mp 11515 11517 2269
mp 201 11390 11518
mp 11320 11514 11519
mp 11485 11493 11520
mp 1625 11521 2269
mp 11295 11296 11522
intro 11523
dne 11524
intro 11525
mp 1627 11481 11526
intro 11527
intro 11528
intro 11529
gen 11530
gen 11531
gen 11532
gen 11533
mp 1636 11436 11534
intro 11535
mp 329 2269 2269
intro 11537
intro 11538
mp 331 2269 11539
intro 11540
dne 11541
mp 328 11542 2269
+ 5 306
s 11544
+ 11545 1
= 11546 1649
imp 11547 89
all 11548
imp 11549 89
= 729 11545
imp 11551 89
all 11552
imp 11553 89
+ 17 1331
s 11555
= 2988 11556
imp 11557 89
all 11558
imp 11559 89
+ 11556 1
= 11561 5
imp 11562 89
all 11563
imp 11564 89
imp 11565 10576
imp 11560 11566
+ 1 69
s 11568
spec 10589 11569 10590
spec 11567 1611 11570
= 258 11569
imp 7095 10576
spec 125 258 2269
spec 11573 11569 11574
= 405 208
= 631 1
+ 1 1573
= 1 11544
= 11544 8
= 453 1574
spec 66 17 2269
spec 11581 5 11582
refl 11568
law 11584
subst 11580 69 1573 11583 11585
subst 11579 11568 11578 11586 11585
+ 1573 1
+ 1477 1
+ 1 1477
= 11589 11590
spec 15 1573 2269
spec 11591 1 11592
= 631 13
refl 281
law 11595
subst 11594 69 1573 11583 11596
subst 11577 11588 11578 11593 11597
subst 11577 11578 11568 11587 11598
= 1 631
subst 11600 281 127 2269 11596
subst 7831 281 11568 11599 11601
refl 258
law 11603
subst 11576 127 11568 11602 11604
mp 11572 11575 11605
mp 11554 11571 11606
+ 127 306
+ 11608 1
= 11609 1649
imp 11610 89
all 11611
imp 11612 89
= 11546 11608
imp 11614 89
all 11615
imp 11616 89
+ 142 1331
= 11561 11618
imp 11619 89
all 11620
imp 11621 89
+ 11618 1
= 11623 5
imp 11624 89
all 11625
imp 11626 89
imp 11627 11565
imp 11622 11628
+ 127 2967
s 11630
+ 11631 1
= 11632 17
imp 11633 89
all 11634
imp 11635 89
= 11632 5
imp 11637 89
all 11638
imp 11639 89
imp 123 11640
imp 11636 11641
all 11642
+ 17 69
spec 140 11569 2269
spec 11643 11644 11645
spec 11629 1611 11646
= 307 306
imp 11648 89
all 11649
imp 11650 89
= 11561 8852
imp 11652 89
all 11653
imp 11654 89
imp 11449 11655
imp 1390 11656
s 3353
+ 11658 1
= 11659 648
imp 11660 89
all 11661
imp 11662 89
imp 123 11663
imp 1330 11664
all 11665
spec 1609 1 2269
spec 1608 17 11667
spec 11666 69 11668
spec 11657 69 11669
mp 280 11670 2269
spec 107 69 2269
mp 11651 11671 11672
mp 11617 11647 11673
= 11644 1611
= 11608 1
imp 11676 11627
spec 125 11644 2269
spec 11677 1611 11678
+ 1573 17
= 1 1649
= 1649 1
* 17 5233
* 127 9139
= 11684 1
+ 17 1573
spec 9413 1573 9414
* 17 51
+ 11688 69
* 127 51
+ 11690 306
= 11691 1
= 11608 128
refl 11644
law 11694
subst 11693 69 1573 11583 11695
+ 1 306
= 11691 11697
spec 53 17 2269
refl 11689
law 11700
subst 11698 11688 17 11699 11701
subst 11692 11644 11686 11696 11702
* 127 246
+ 11690 453
= 11704 11705
* 142 8
+ 1267 1269
= 11707 11708
all 11709
spec 74 17 2269
spec 11710 51 11711
spec 11706 5 11712
subst 11685 11689 11686 11703 11713
subst 11685 11686 11680 11687 11714
= 1649 453
refl 1611
law 11717
subst 11716 6 5233 9185 11718
subst 11682 11683 11680 11715 11719
subst 11681 1611 11680 11720 11718
subst 11676 11686 11680 11687 11696
subst 11676 11680 1611 11721 11722
mp 11675 11679 11723
mp 11613 11674 11724
mp 11550 11607 11725
intro 11726
mp 282 2269 2269
intro 11728
intro 11729
mp 284 2269 11730
intro 11731
dne 11732
mp 282 11727 11733
intro 11734
mp 280 2269 2269
intro 11736
intro 11737
mp 284 2269 11738
intro 11739
dne 11740
mp 280 11735 11741
intro 11742
mp 285 11743 2269
mp 1653 2269 11744
intro 11745
gen 11746
mp 287 11543 11747
intro 11748
dne 11749
intro 11750
intro 11751
gen 11752
gen 11753
gen 11754
mp 1620 11536 11755
intro 11756
+ 405 17
+ 11758 1
= 11759 150
imp 11760 89
all 11761
imp 11762 89
= 1600 11758
imp 11764 89
all 11765
imp 11766 89
s 10980
+ 11768 1
+ 730 127
= 11769 11770
imp 11771 89
all 11772
imp 11773 89
+ 11770 1
= 11775 5
imp 11776 89
all 11777
imp 11778 89
= 11769 5
imp 11780 89
all 11781
imp 11782 89
imp 11779 11783
imp 11774 11784
+ 681 142
s 11786
+ 11787 1
= 11788 17
imp 11789 89
all 11790
imp 11791 89
= 11788 5
imp 11793 89
all 11794
imp 11795 89
imp 123 11796
imp 11792 11797
all 11798
+ 258 5
s 150
spec 140 11801 2269
spec 11799 11800 11802
spec 11785 25 11803
= 11801 11800
= 1599 1
imp 11806 11783
spec 125 11801 2269
spec 11807 11800 11808
= 1 11758
s 143
= 729 11811
spec 11 127 2269
spec 11812 5 11813
refl 11800
law 11815
subst 11810 11800 11801 11814 11816
mp 11805 11809 11817
mp 11767 11804 11818
= 11775 8852
imp 11820 89
all 11821
imp 11822 89
imp 136 11823
imp 7141 11824
+ 2113 17
+ 11826 1
= 11827 648
imp 11828 89
all 11829
imp 11830 89
imp 123 11831
imp 7151 11832
all 11833
+ 1972 17
+ 11835 1
= 11836 150
imp 11837 89
all 11838
imp 11839 89
imp 123 11840
imp 7164 11841
all 11842
all 11843
spec 159 258 2269
spec 11844 17 11845
spec 11834 5 11846
spec 11825 1 11847
mp 1598 11848 2269
mp 123 11849 2269
mp 11763 11819 11850
intro 11851
intro 11852
gen 11853
gen 11854
gen 11855
gen 11856
mp 1610 11757 11857
intro 11858
imp 1157 89
all 11860
imp 296 1565
= 1165 364
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 571 11867
imp 11868 89
imp 328 11869
imp 11870 89
imp 11862 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
spec 1180 17 2269
spec 11876 5 11877
spec 309 1 2269
imp 1384 295
= 11445 364
imp 11881 89
imp 1340 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 552 11887
imp 11888 89
imp 11880 11889
imp 11890 89
imp 1384 1565
+ 1269 5
= 11893 364
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 305 11898
imp 11899 89
imp 552 11900
imp 11901 89
imp 11892 11902
imp 11903 89
imp 11904 308
imp 11891 11905
imp 2890 9128
+ 1236 5
= 11908 681
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 1340 11913
imp 11914 89
imp 11220 11915
imp 11916 89
imp 11907 11917
imp 11918 89
imp 11919 1342
imp 11236 11920
all 11921
imp 295 2063
= 1146 390
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 280 11928
imp 11929 89
imp 301 11930
imp 11931 89
imp 11923 11932
imp 11933 89
imp 11934 11402
imp 11260 11935
all 11936
all 11937
spec 1370 127 2269
spec 11938 17 11939
spec 11922 5 11940
spec 11906 1 11941
mp 318 11942 2269
mp 1157 11943 2269
mp 282 11879 11944
intro 11945
mp 1648 2269 11946
intro 11947
gen 11948
mp 11861 11878 11949
intro 11950
dne 11951
intro 11952
gen 11953
gen 11954
gen 11955
mp 1594 11859 11956
intro 11957
mp 201 2269 11518
intro 11959
dne 11960
intro 11961
gen 11962
gen 11963
mp 1588 11958 11964
intro 11965
= 13 0
= 2 0
subst 11968 0 1 7495 7505
subst 11967 0 5 7491 11969
mp 231 2269 11970
intro 11971
= 246 0
imp 11973 89
all 11974
imp 11975 89
spec 196 0 2269
+ 9532 1
= 11978 0
imp 11979 89
all 11980
imp 11981 89
= 246 9532
imp 11983 89
all 11984
imp 11985 89
= 246 1467
imp 11987 89
all 11988
imp 11989 89
+ 1467 1
= 11991 5
imp 11992 89
all 11993
imp 11994 89
imp 11995 250
imp 11990 11996
imp 123 250
imp 328 11998
all 11999
spec 140 51 2269
spec 12000 1574 12001
spec 11997 0 12002
spec 451 1 2269
spec 450 127 12004
spec 4789 1 4790
spec 112 1 2269
mp 112 12006 12007
subst 206 0 1 2269 4811
mp 206 2269 12009
intro 12010
mp 4787 12008 12011
mp 250 12005 12012
spec 1559 127 2269
mp 1571 12014 2269
mp 552 12013 12015
mp 11986 12003 12016
= 1574 0
= 9532 1
imp 12019 11995
spec 125 1574 2269
spec 12020 0 12021
spec 49 17 2269
subst 12018 0 5 7491 12023
= 1 1477
refl 1573
law 12026
subst 12025 1573 1574 2269 12027
subst 12019 1573 0 12024 12028
mp 12018 12022 12029
mp 11982 12017 12030
mp 11976 11977 12031
intro 12032
dne 12033
mp 206 2269 12034
intro 12035
mp 206 2269 2269
intro 12037
mp 207 12036 12038
intro 12039
dne 12040
mp 206 11972 12041
intro 12042
imp 296 89
= 184 17
imp 12045 89
all 12046
imp 12047 89
spec 196 5 2269
imp 7826 9247
imp 1330 12050
= 729 17
imp 12052 89
all 12053
imp 12054 89
= 729 5
imp 12056 89
all 12057
imp 12058 89
imp 123 12059
imp 12055 12060
all 12061
spec 140 6 2269
spec 12062 127 12063
spec 12051 5 12064
mp 1390 12065 2269
= 1269 17
imp 12067 89
all 12068
imp 12069 89
= 1236 5
imp 12071 89
all 12072
imp 12073 89
imp 207 7826
imp 12074 12075
spec 1127 127 2269
spec 12076 5 12077
= 1269 306
imp 12079 89
all 12080
imp 12081 89
imp 12082 12070
imp 12070 12082
imp 12084 89
imp 12083 12085
imp 560 1533
all 12087
imp 560 1493
imp 483 12089
all 12090
= 59 1331
imp 12092 89
all 12093
imp 12094 89
imp 12095 608
imp 608 12095
imp 12097 89
imp 12096 12098
imp 12099 89
imp 12091 12100
imp 1457 1493
imp 483 12102
all 12103
= 59 6817
imp 12105 89
all 12106
imp 12107 89
imp 12108 483
imp 483 12108
imp 12110 89
imp 12109 12111
imp 12112 89
imp 12104 12113
all 12114
spec 1543 17 2269
spec 12115 5 12116
spec 12101 127 12117
= 1236 142
imp 12119 89
all 12120
imp 12121 89
imp 1551 9128
imp 1457 12123
= 1546 364
imp 12125 89
all 12126
imp 12127 89
all 12124
imp 12129 89
imp 12128 12130
mp 12129 2269 2269
intro 12132
intro 12133
mp 12131 2269 12134
intro 12135
dne 12136
spec 12124 1 12137
mp 560 12138 2269
mp 1551 12139 2269
subst 560 1 142 12140 2269
mp 12122 2269 12141
intro 12142
dne 12143
intro 12144
intro 12145
gen 12146
mp 12088 12118 12147
mp 12083 2269 2269
intro 12149
intro 12150
mp 12086 12148 12151
intro 12152
dne 12153
= 1 306
refl 69
law 12156
subst 12155 69 1573 11583 12157
= 453 1573
= 1269 1477
imp 12160 89
spec 12161 1 2269
= 1267 1
spec 6927 1 6928
subst 12163 1574 1573 12028 12164
mp 12159 12162 12165
intro 12166
subst 12074 1573 69 12158 12167
mp 12082 12154 12168
mp 12070 12078 12169
mp 12044 12170 2269
mp 9253 12066 12171
mp 12048 12049 12172
intro 12173
dne 12174
mp 296 2269 12175
intro 12176
mp 296 2269 2269
intro 12178
mp 12044 12177 12179
intro 12180
dne 12181
mp 296 12043 12182
intro 12183
intro 12184
intro 12185
intro 12186
intro 12187
gen 12188
gen 12189
gen 12190
gen 12191
mp 1584 11966 12192
intro 12193
imp 1550 250
imp 2081 12195
spec 12000 1545 12001
spec 12196 1 12197
spec 117 51 2269
mp 2081 12198 12199
mp 1550 2269 2269
intro 12201
intro 12202
mp 1557 2269 12203
intro 12204
dne 12205
mp 1550 12200 12206
intro 12207
gen 12208
mp 1560 12194 12209
intro 12210
imp 1481 483
imp 483 1481
imp 12213 89
imp 12212 12214
* 127 142
= 59 12216
imp 12217 89
all 12218
imp 12219 89
imp 12220 608
imp 608 12220
imp 12222 89
imp 12221 12223
imp 12224 89
imp 12091 12225
= 59 161
imp 12227 89
all 12228
imp 12229 89
imp 12230 666
imp 666 12230
imp 12232 89
imp 12231 12233
imp 12234 89
imp 1519 12235
all 12236
spec 1531 5 2269
spec 12237 17 12238
spec 12226 1 12239
mp 1535 12240 2269
mp 12212 2269 2269
intro 12242
intro 12243
mp 12215 12241 12244
intro 12245
dne 12246
subst 1124 69 1573 11583 2269
mp 1481 12247 12248
intro 12249
mp 1536 2269 12250
= 70 127
imp 12252 89
all 12253
imp 12254 89
= 70 163
imp 12256 89
all 12257
imp 12258 89
imp 12255 12259
spec 464 1 2269
spec 463 5 12261
spec 12260 17 12262
mp 483 12263 2269
subst 1124 1573 69 12158 12264
intro 12265
mp 1537 12251 12266
intro 12267
intro 12268
gen 12269
gen 12270
gen 12271
mp 1544 12211 12272
intro 12273
= 59 163
imp 12275 89
all 12276
imp 12277 89
imp 608 1504
imp 483 12279
all 12280
imp 12281 89
imp 1500 12282
imp 12283 89
imp 12284 89
imp 97 12285
imp 12286 89
= 55 127
imp 12288 89
all 12289
imp 12290 89
imp 666 1504
imp 608 12292
all 12293
imp 12294 89
imp 12291 12295
imp 12296 89
imp 12297 89
imp 1500 12298
imp 12299 89
= 59 7957
imp 12301 89
all 12302
imp 12303 89
imp 12095 12304
imp 12230 12305
imp 12300 12306
= 55 142
imp 12308 89
all 12309
imp 12310 89
imp 560 1504
imp 666 12312
all 12313
imp 12314 89
imp 12311 12315
imp 12316 89
imp 12317 89
imp 12291 12318
imp 12319 89
= 59 11688
imp 12321 89
all 12322
imp 12323 89
imp 1476 12324
imp 1481 12325
imp 12320 12326
all 12327
imp 1457 666
imp 560 12329
all 12330
imp 12331 89
imp 1449 12332
imp 12333 89
imp 12334 89
imp 1453 12335
imp 12336 89
imp 1471 1481
imp 1476 12338
imp 12337 12339
all 12340
all 12341
spec 1488 1 2269
spec 1487 5 12343
spec 12342 51 12344
spec 12328 17 12345
spec 12307 1 12346
spec 1515 1 2269
spec 1514 5 12348
mp 1519 12349 2269
mp 12287 12347 12350
= 7093 70
spec 12276 17 2269
= 1 163
spec 11581 1 11582
refl 70
law 12356
subst 12354 70 7093 12355 12357
mp 12352 12353 12358
intro 12359
mp 12278 12351 12360
mp 1523 12361 2269
subst 1124 11688 17 11699 12362
intro 12363
mp 1524 2269 12364
= 70 142
imp 12366 89
all 12367
imp 12368 89
= 70 1267
imp 12370 89
all 12371
imp 12372 89
imp 12369 12373
spec 463 17 12261
spec 12374 5 12375
mp 608 12376 2269
intro 12377
mp 1525 12365 12378
intro 12379
intro 12380
gen 12381
gen 12382
gen 12383
mp 1532 12274 12384
intro 12385
spec 97 5 2269
mp 1500 2269 12387
spec 97 1 2269
mp 97 2269 12389
spec 1491 1 2269
spec 1490 51 12391
imp 666 1517
spec 12393 1 2269
mp 608 12394 2269
mp 483 12395 2269
mp 1493 12392 12396
intro 12397
intro 12398
gen 12399
mp 1507 12390 12400
intro 12401
mp 1510 12388 12402
intro 12403
intro 12404
gen 12405
gen 12406
mp 1516 12386 12407
intro 12408
spec 92 5 2269
subst 1211 5 1 2269 12410
intro 12411
gen 12412
gen 12413
mp 1492 12409 12414
intro 12415
= 59 9661
imp 12417 89
all 12418
imp 12419 89
* 127 364
= 59 12421
imp 12422 89
all 12423
imp 12424 89
* 142 390
= 59 12426
imp 12427 89
all 12428
imp 12429 89
* 142 681
= 59 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 483
imp 12430 12436
all 12437
imp 12438 89
imp 12425 12439
imp 12440 89
imp 12441 89
imp 12420 12442
imp 12443 89
imp 12444 89
all 12445
* 364 393
= 59 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 1182
all 12452
imp 12453 89
imp 483 12454
imp 12455 89
imp 12456 89
imp 12430 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
spec 1424 9532 2269
spec 12462 6914 12463
= 70 12216
imp 12465 89
all 12466
imp 12467 89
= 453 12421
imp 12469 89
all 12470
imp 12471 89
= 453 9661
imp 12473 89
all 12474
imp 12475 89
mp 12441 2269 2269
intro 12477
intro 12478
mp 12443 2269 12479
intro 12480
dne 12481
mp 12438 2269 2269
intro 12483
intro 12484
mp 12440 12482 12485
intro 12486
dne 12487
spec 12437 17 12488
= 1467 1467
spec 12474 364 2269
refl 1467
law 12492
mp 12490 12491 12493
intro 12494
mp 12476 12489 12495
= 1472 1472
spec 12470 142 2269
refl 1472
law 12499
mp 12497 12498 12500
intro 12501
mp 12472 12496 12502
= 453 10882
imp 12504 89
all 12505
imp 12506 89
= 70 10882
imp 12508 89
all 12509
imp 12510 89
= 1269 5
imp 12512 89
all 12513
imp 12514 89
imp 1211 12515
imp 1294 12516
= 1236 17
imp 12518 89
all 12519
imp 12520 89
imp 1124 12074
imp 12521 12522
all 12523
spec 1429 17 2269
spec 12524 5 12525
spec 12517 12216 12526
= 453 12431
imp 12528 89
all 12529
imp 12530 89
= 453 12426
imp 12532 89
all 12533
imp 12534 89
* 364 390
= 59 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 608
imp 12451 12541
= 70 12431
imp 12543 89
all 12544
imp 12545 89
all 12542
imp 12547 89
imp 12546 12548
= 70 12426
imp 12550 89
all 12551
imp 12552 89
imp 12549 89
imp 12554 89
imp 12553 12555
mp 12554 2269 2269
intro 12557
intro 12558
mp 12556 2269 12559
intro 12560
dne 12561
mp 12547 2269 2269
intro 12563
intro 12564
mp 12549 12562 12565
intro 12566
dne 12567
spec 12542 17 12568
mp 12535 12569 2269
mp 12531 12570 2269
mp 457 12527 12571
= 59 10937
imp 12573 89
all 12574
imp 12575 89
* 6817 1
= 12577 1234
imp 12578 89
all 12579
imp 12580 89
imp 1124 12581
* 2852 1
= 12583 1001
imp 12584 89
all 12585
imp 12586 89
imp 1124 12587
all 12588
spec 1438 127 2269
spec 12589 1 12590
spec 12582 142 12591
imp 2062 1457
imp 3085 12593
= 1236 681
imp 12595 89
all 12596
imp 12597 89
all 12594
imp 12599 89
imp 12598 12600
= 1236 390
imp 12602 89
all 12603
imp 12604 89
imp 12601 89
imp 12606 89
imp 12605 12607
mp 12606 2269 2269
intro 12609
intro 12610
mp 12608 2269 12611
intro 12612
dne 12613
mp 12599 2269 2269
intro 12615
intro 12616
mp 12601 12614 12617
intro 12618
dne 12619
spec 12594 1 12620
* 1267 1
= 12622 12426
imp 12623 89
all 12624
imp 12625 89
imp 1384 89
imp 2890 89
imp 12581 1124
imp 12628 12629
imp 991 89
imp 12587 1124
imp 12631 12632
all 12633
spec 1444 127 2269
spec 12634 1 12635
spec 12630 681 12636
mp 12627 12637 2269
= 1 1267
refl 453
law 12640
subst 12639 453 5 2269 12641
mp 12553 2269 2269
intro 12643
intro 12644
mp 12556 2269 12645
intro 12646
dne 12647
subst 12451 5 453 12642 12648
mp 12626 12638 12649
mp 2062 12621 12650
= 12622 12431
imp 12652 89
all 12653
imp 12654 89
spec 12630 364 12636
mp 12627 12656 2269
mp 12546 2269 2269
intro 12658
intro 12659
mp 12549 12562 12660
intro 12661
dne 12662
subst 12540 5 453 12642 12663
mp 12655 12657 12664
mp 1457 12651 12665
mp 560 12592 12666
subst 12576 453 5 2269 12667
mp 12511 12572 12668
mp 12507 2269 12669
intro 12670
gen 12671
mp 1210 12503 12672
intro 12673
dne 12674
mp 12468 2269 12675
intro 12676
gen 12677
mp 12446 12464 12678
intro 12679
dne 12680
mp 1481 2269 12681
intro 12682
subst 12025 1573 0 12024 12027
spec 102 1 2269
subst 1124 0 1573 12684 12685
mp 1481 2269 12686
intro 12687
mp 12044 12683 12688
intro 12689
dne 12690
intro 12691
intro 12692
intro 12693
gen 12694
gen 12695
gen 12696
gen 12697
gen 12698
mp 1489 12416 12699
intro 12700
spec 455 1 2269
spec 213 127 2269
mp 12627 12703 2269
= 163 17
* 163 208
= 12706 235
* 161 208
* 127 208
= 12708 12709
= 161 127
imp 12710 12711
* 6773 208
= 12713 236
= 6773 5
imp 12714 12715
all 12716
spec 244 163 2269
spec 12717 17 12718
spec 12712 1 12719
* 161 1
= 12721 453
* 161 364
= 12723 1
* 1331 5
* 2967 17
= 12726 1
spec 7966 17 7967
subst 12727 161 1472 12728 2269
* 5 12216
= 1 12726
* 12216 5
* 10882 17
= 12733 1
* 127 9532
* 142 1467
= 12736 1
* 6914 142
* 1472 1
* 17 1269
= 12739 12740
* 163 1
* 127 59
= 12742 12743
all 12744
spec 86 5 2269
spec 12745 127 12746
spec 12741 142 12747
* 163 142
= 12723 7965
refl 12749
law 12751
subst 12750 163 6914 6929 12752
= 1 12723
* 142 70
= 12721 12755
* 1234 1
* 364 59
= 12757 12758
all 12759
spec 86 127 2269
spec 12760 5 12761
spec 12756 142 12762
subst 12754 12749 12735 12763 12752
subst 12737 12749 12738 12753 12764
subst 12737 12738 12730 12748 12765
* 127 1267
* 142 6817
= 12768 1269
spec 7966 5 7967
refl 12767
law 12771
subst 12769 1267 9532 12770 12772
* 10882 1
* 142 1236
= 12774 12775
spec 12760 142 12761
spec 12776 5 12777
subst 12734 12767 12735 12773 12778
subst 12734 12735 12730 12766 12779
= 12726 7093
spec 7966 127 7967
refl 12725
law 12783
subst 12781 1331 12216 12782 12784
subst 12727 12732 12730 12780 12785
subst 12731 12725 12730 12786 12784
subst 12724 12738 12730 12748 12753
subst 12724 12730 12725 12787 12788
subst 12724 12725 1472 12729 12789
subst 12722 142 208 2269 12790
mp 12707 12720 12791
mp 12705 2269 12792
intro 12793
gen 12794
mp 9461 12704 12795
intro 12796
dne 12797
mp 1121 12702 12798
intro 12799
mp 457 2269 12800
intro 12801
gen 12802
mp 1434 2269 12803
intro 12804
dne 12805
intro 12806
intro 12807
gen 12808
gen 12809
gen 12810
mp 1445 12701 12811
intro 12812
* 1331 1
= 12814 161
imp 12815 89
all 12816
imp 12817 89
spec 12816 1 2269
= 12725 1
* 127 70
* 142 163
= 12822 1269
refl 12821
law 12824
subst 12823 70 5 2269 12825
* 1 1477
= 1 12822
= 12822 1
* 127 7093
* 142 6914
= 12831 1
* 1 306
* 5 1331
= 12834 59
spec 6927 17 6928
refl 12833
law 12837
subst 12835 306 1477 12836 12838
* 1574 17
* 9532 1
* 5 1269
= 12841 12842
spec 86 1 2269
spec 85 127 12844
spec 12843 17 12845
* 453 17
* 1267 127
= 12848 1574
refl 12847
law 12850
subst 12849 453 1574 12164 12851
= 1 12848
* 142 59
= 12622 12854
spec 12760 1 12761
spec 12855 17 12856
subst 12853 12847 12830 12857 12851
subst 12832 12847 12840 12852 12858
subst 12832 12840 12833 12846 12859
subst 12832 12833 12827 12839 12860
subst 12823 70 7093 12355 12825
subst 12829 12830 12827 12861 12862
subst 12828 12821 12827 12863 12825
* 1477 1
= 12732 1
* 17 1574
= 12735 1
* 7093 127
* 6914 1
* 5 453
= 12870 12871
spec 85 17 12844
spec 12872 127 12873
* 70 127
= 12749 6926
refl 12875
law 12877
subst 12876 70 7093 12355 12878
= 1 12749
all 12855
spec 86 17 2269
spec 12881 1 12882
spec 12744 127 12883
subst 12880 12875 12867 12884 12878
subst 12868 12875 12869 12879 12885
subst 12868 12869 12827 12874 12886
* 17 453
= 12767 453
refl 12888
law 12890
subst 12889 453 1574 12164 12891
* 12216 1
* 127 1269
= 12893 12894
spec 12881 127 12882
spec 12895 1 12896
subst 12866 12888 12867 12892 12897
subst 12866 12867 12827 12887 12898
= 12725 64
refl 1431
law 12901
subst 12900 306 1477 12836 12902
subst 12820 12865 12827 12899 12903
subst 12820 12827 12821 12864 12904
subst 12820 12821 163 12826 12905
mp 1432 12819 12906
intro 12907
mp 12818 2269 12908
intro 12909
gen 12910
mp 1123 2269 12911
intro 12912
dne 12913
intro 12914
gen 12915
gen 12916
gen 12917
mp 1439 12813 12918
intro 12919
= 1236 127
imp 12921 89
all 12922
imp 12923 89
= 12854 17
spec 12922 59 2269
* 364 69
= 12927 1
* 6817 5
= 12929 1
= 12929 64
refl 12622
law 12932
subst 12931 1267 127 2269 12933
subst 12930 453 17 2269 12934
= 1 12929
* 364 70
= 12577 12937
* 1001 1
* 681 59
= 12939 12940
all 12941
spec 86 142 2269
spec 12942 5 12943
spec 12938 1 12944
subst 12936 12622 12854 12945 12933
subst 12928 12622 17 12935 12946
mp 12925 12926 12947
intro 12948
mp 12924 2269 12949
intro 12950
gen 12951
mp 456 2269 12952
intro 12953
dne 12954
mp 12070 2269 12955
intro 12956
gen 12957
mp 456 2269 12958
intro 12959
dne 12960
intro 12961
intro 12962
gen 12963
gen 12964
gen 12965
mp 1430 12920 12966
intro 12967
= 25 17
imp 12969 89
all 12970
imp 12971 89
imp 560 1182
all 12973
imp 12974 89
imp 483 12975
imp 12976 89
imp 12977 89
imp 666 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 11350 12983
= 25 142
imp 12985 89
all 12986
imp 12987 89
imp 12988 1419
all 12989
spec 1422 5 2269
spec 12990 5 12991
spec 12984 1 12992
spec 107 5 2269
mp 12972 12993 12994
gen 12995
gen 12996
mp 1425 12968 12997
intro 12998
= 25 258
imp 13000 89
all 13001
imp 13002 89
imp 13003 1419
all 13004
all 13005
imp 1422 13006
all 13007
= 25 0
imp 13009 89
all 13010
imp 13011 89
imp 13012 1419
all 13013
all 13014
ind 1422
imp 608 1134
all 13017
imp 13018 89
imp 92 13019
imp 13020 89
imp 13021 89
imp 483 13022
imp 13023 89
spec 1417 1 2269
= 70 17
imp 13026 89
all 13027
imp 13028 89
imp 608 608
imp 483 13030
all 13031
imp 13032 89
imp 13029 13033
imp 13034 89
imp 13035 89
imp 1124 13036
imp 13037 89
spec 1132 5 2269
mp 13012 13039 2269
subst 1163 5 0 13040 7490
spec 1142 1 2269
subst 13038 0 5 13041 13042
mp 13024 13025 13043
intro 13044
intro 13045
gen 13046
gen 13047
mp 13015 13016 13048
imp 295 1552
= 1146 17
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 280 13055
imp 13056 89
imp 301 13057
imp 13058 89
imp 13050 13059
imp 13060 89
imp 13061 89
all 13062
spec 1180 1 2269
spec 1179 5 13064
imp 1410 89
all 13066
imp 13067 89
imp 1320 89
all 13069
imp 9363 1419
imp 10442 1419
all 13072
spec 13073 1 2269
spec 13071 17 13074
= 7 405
imp 13076 89
all 13077
imp 13078 89
spec 467 1 2269
spec 466 127 13080
= 128 405
imp 13082 89
all 13083
imp 13084 89
imp 802 201
imp 1390 13086
imp 123 9247
imp 2050 13088
all 13089
spec 140 208 2269
spec 13090 17 13091
spec 13087 258 13092
mp 13058 2269 2269
intro 13094
intro 13095
mp 13060 2269 13096
intro 13097
dne 13098
mp 295 2269 7924
intro 13100
mp 7876 7878 13101
mp 301 13099 13102
mp 13056 13103 11738
intro 13104
dne 13105
mp 280 13093 13106
mp 13085 13107 2269
mp 13079 13081 13108
mp 556 13075 13109
imp 1457 1304
all 13111
imp 13112 89
imp 666 13113
imp 13114 89
imp 13115 89
imp 560 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
spec 13119 1 2269
= 17 127
imp 2890 13123
+ 1236 127
= 13125 142
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 1330 13130
imp 13131 89
imp 11220 13132
imp 13133 89
imp 13124 13134
imp 13135 89
imp 1457 483
imp 666 13137
all 13138
imp 13139 89
imp 560 13140
imp 13141 89
imp 13142 89
imp 608 13143
imp 13144 89
imp 13145 13118
imp 13136 13146
= 5 142
imp 991 13148
+ 2070 17
= 13150 364
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 849 13155
imp 13156 89
imp 996 13157
imp 13158 89
imp 13149 13159
imp 13160 89
imp 2062 483
imp 608 13162
all 13163
imp 13164 89
imp 1457 13165
imp 13166 89
imp 13167 89
imp 483 13168
imp 13169 89
imp 2062 13137
all 13171
imp 13172 89
imp 560 13173
imp 13174 89
imp 13175 89
imp 1457 13176
imp 13177 89
imp 13170 13178
imp 13161 13179
all 13180
imp 2801 1385
= 246 390
imp 13183 89
all 13184
imp 13185 89
= 184 390
imp 13187 89
all 13188
imp 13189 89
+ 3093 17
= 13191 127
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13190 13196
imp 13197 89
imp 13186 13198
imp 13199 89
imp 13182 13200
imp 13201 89
imp 3085 483
imp 608 13203
all 13204
imp 13205 89
imp 2062 13206
imp 13207 89
imp 13208 89
imp 483 13209
imp 13210 89
imp 3085 1191
all 13212
imp 13213 89
imp 608 13214
imp 13215 89
imp 13216 89
imp 2062 13217
imp 13218 89
imp 13211 13219
imp 13202 13220
all 13221
all 13222
spec 1415 127 2269
spec 13223 17 13224
spec 13181 5 13225
spec 13147 1 13226
mp 1402 13227 2269
mp 1320 13228 2269
mp 1410 13122 13229
intro 13230
mp 13121 2269 13231
intro 13232
gen 13233
mp 13070 13110 13234
intro 13235
dne 13236
mp 13068 2269 13237
intro 13238
gen 13239
mp 13063 13065 13240
intro 13241
dne 13242
mp 1419 2269 13243
intro 13244
subst 13038 0 5 7491 13042
mp 13024 13025 13246
intro 13247
mp 1419 2269 13248
intro 13249
mp 12044 13245 13250
intro 13251
dne 13252
intro 13253
gen 13254
gen 13255
intro 13256
gen 13257
mp 13008 13049 13258
mp 1423 12999 13259
intro 13260
imp 560 13137
all 13262
imp 13263 89
imp 560 13264
imp 13265 89
imp 13266 89
imp 666 13267
imp 13268 89
imp 13269 13118
imp 1457 1182
all 13271
imp 13272 89
imp 483 13273
imp 13274 89
imp 13275 89
imp 560 13276
imp 13277 89
imp 608 13137
all 13279
imp 13280 89
imp 560 13281
imp 13282 89
imp 13283 89
imp 483 13284
imp 13285 89
imp 13278 13286
all 13287
spec 1202 17 2269
spec 13288 127 13289
spec 13270 1 13290
+ 142 1236
= 1245 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
+ 142 1001
+ 364 2070
= 13300 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13145 13269
imp 13308 13309
+ 364 9383
+ 127 3093
= 13311 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 560 13162
all 13320
imp 13321 89
imp 1457 13322
imp 13323 89
imp 13324 89
imp 666 13325
imp 13326 89
imp 13327 13170
imp 13319 13328
all 13329
+ 142 403
+ 127 3120
= 13331 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 666 13203
all 13340
imp 13341 89
imp 2062 13342
imp 13343 89
imp 13344 89
imp 608 13345
imp 13346 89
imp 13347 13211
imp 13339 13348
all 13349
all 13350
spec 1325 127 2269
spec 13351 5 13352
spec 13330 17 13353
spec 13310 1 13354
imp 2890 1144
= 11908 142
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 1340 13361
imp 13362 89
imp 11220 13363
imp 13364 89
imp 13356 13365
imp 13366 89
+ 17 1001
= 13368 13301
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13367 13375
+ 681 453
= 1222 13377
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 11873 13384
all 13385
spec 1382 17 2269
spec 13386 127 13387
spec 13376 5 13388
mp 1402 13389 2269
mp 13299 13355 13390
mp 1320 13391 2269
mp 1312 13291 13392
intro 13393
intro 13394
gen 13395
gen 13396
gen 13397
gen 13398
mp 1416 13261 13399
intro 13400
imp 1646 89
all 13402
= 281 364
imp 13404 89
imp 280 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 328 13410
imp 13411 89
imp 324 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
spec 336 17 2269
spec 13417 5 13418
+ 364 1269
= 1268 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
spec 13425 1 2269
+ 5 70
* 17 0
+ 127 13430
= 13429 13431
spec 1374 0 2269
= 1222 1
+ 163 17
= 13435 1
* 127 0
+ 142 13437
= 1 13438
= 13438 1
= 13438 143
mul0 17
law 13442
refl 13431
law 13444
subst 13441 13430 0 13443 13445
subst 13440 7104 127 7110 13446
subst 13439 13431 127 13447 13445
= 5 127
imp 295 13449
+ 453 17
= 13451 142
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 904 13456
imp 13457 89
imp 301 13458
imp 13459 89
imp 13450 13460
imp 13461 89
imp 11904 1622
imp 11207 13463
spec 11922 1 11940
spec 13464 5 13465
mp 1646 13466 2269
mp 13462 13467 2269
subst 13436 127 13431 13448 13468
+ 7093 5
= 1 13435
= 13435 42
refl 1165
law 13473
subst 13472 70 7093 12355 13474
subst 13471 1165 13470 13475 13474
+ 5 7093
spec 9165 7093 9166
= 1222 25
refl 13429
law 13480
subst 13479 70 7093 12355 13481
subst 13434 13477 13470 13478 13482
subst 13434 13470 1165 13476 13483
subst 13434 1165 13431 13469 13484
mp 13432 13433 13485
intro 13486
mp 1376 13428 13487
intro 13488
mp 13427 2269 13489
intro 13490
gen 13491
mp 13403 13419 13492
intro 13493
dne 13494
intro 13495
gen 13496
gen 13497
gen 13498
mp 1383 13401 13499
intro 13500
imp 11904 311
imp 11891 13502
imp 552 13503
imp 11919 1345
imp 11236 13505
imp 11220 13506
all 13507
imp 11934 11405
imp 11260 13509
imp 301 13510
all 13511
all 13512
spec 1364 127 2269
spec 13513 17 13514
spec 13508 5 13515
spec 13504 1 13516
mp 301 13517 13102
mp 318 13518 2269
mp 1157 13519 2269
mp 284 13520 11730
intro 13521
dne 13522
mp 282 2269 13523
intro 13524
mp 1145 2269 2269
intro 13526
intro 13527
mp 1156 2269 13528
intro 13529
dne 13530
mp 295 13531 2269
spec 3 1 2269
= 306 1
* 0 5
spec 49 5 2269
= 306 7093
subst 13537 17 0 2269 12157
subst 13534 13535 0 13536 13538
subst 11594 69 0 13539 11596
subst 11577 2 1 13533 13540
subst 11577 1 127 13532 13541
mp 282 2269 13542
intro 13543
mp 1440 13525 13544
intro 13545
dne 13546
intro 13547
intro 13548
gen 13549
gen 13550
gen 13551
gen 13552
mp 1371 13501 13553
intro 13554
mp 315 2269 2269
intro 13556
intro 13557
mp 317 2269 13558
intro 13559
dne 13560
mp 301 13561 2269
= 631 142
imp 13563 89
imp 1390 13564
imp 13565 89
= 1391 364
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 1390 13571
imp 13572 89
imp 1330 13568
imp 13574 89
+ 2967 1
= 13576 681
imp 13577 89
imp 11225 13578
imp 13579 89
imp 1385 89
imp 7792 13581
+ 1331 5
= 13583 364
imp 13584 89
imp 680 13585
imp 13586 89
= 353 681
imp 13588 89
all 13589
imp 13590 89
+ 2967 17
= 13592 681
imp 13593 89
imp 13591 13594
imp 13595 89
imp 11225 11239
imp 13597 89
= 142 5
imp 13599 1348
imp 13600 89
imp 13598 13601
imp 13596 13602
+ 3366 127
= 13604 390
imp 13605 89
imp 1669 13606
imp 13607 89
= 1002 390
imp 13609 89
imp 1000 13610
imp 13611 89
= 364 5
imp 7792 89
imp 13613 13614
imp 13615 89
imp 13612 13616
imp 13608 13617
all 13618
+ 2004 17
= 13620 393
imp 13621 89
imp 940 13622
imp 13623 89
= 7 393
imp 13625 89
all 13626
imp 13627 89
+ 9383 1
= 13629 393
imp 13630 89
imp 13628 13631
imp 13632 89
= 681 5
imp 13634 1348
imp 13635 89
imp 13633 13636
imp 13624 13637
all 13638
all 13639
* 393 127
+ 13641 17
= 13642 398
imp 13643 89
imp 2132 13644
imp 13645 89
= 404 398
imp 13647 89
imp 402 13648
imp 13649 89
imp 13650 1350
imp 13646 13651
all 13652
all 13653
all 13654
= 1332 941
imp 13656 89
imp 1330 13657
imp 13658 89
= 1341 941
imp 13660 89
imp 1340 13661
imp 13662 89
imp 13663 1350
imp 13659 13664
all 13665
all 13666
all 13667
all 13668
spec 1357 364 2269
spec 13669 142 13670
spec 13655 127 13671
spec 13640 5 13672
spec 13619 1 13673
spec 13603 17 13674
mp 13587 13675 2269
mp 13575 13676 2269
mp 1385 2269 2269
intro 13678
intro 13679
mp 13582 13677 13680
intro 13681
dne 13682
subst 13580 5 17 13683 2269
intro 13684
mp 1330 2269 2269
mp 13567 13686 2269
intro 13687
mp 13575 13685 13688
mp 1336 2269 13689
intro 13690
gen 13691
mp 13569 2269 13692
intro 13693
dne 13694
intro 13695
mp 13570 2269 2269
intro 13697
intro 13698
mp 13572 2269 13699
intro 13700
dne 13701
mp 13570 13696 13702
intro 13703
mp 1390 2269 2269
intro 13705
intro 13706
mp 13572 2269 13707
intro 13708
dne 13709
mp 1390 13704 13710
intro 13711
imp 1384 13148
imp 552 13573
imp 13714 89
imp 13713 13715
mp 13714 2269 2269
intro 13717
intro 13718
mp 13716 2269 13719
intro 13720
dne 13721
mp 552 13722 2269
mp 13573 13712 13723
intro 13724
mp 308 2269 2269
intro 13726
intro 13727
mp 310 2269 13728
intro 13729
dne 13730
mp 308 13725 13731
intro 13732
mp 305 2269 2269
intro 13734
intro 13735
mp 310 2269 13736
intro 13737
dne 13738
mp 305 13733 13739
intro 13740
mp 311 13741 2269
mp 13566 2269 13742
intro 13743
gen 13744
mp 313 13562 13745
intro 13746
dne 13747
intro 13748
intro 13749
intro 13750
gen 13751
gen 13752
gen 13753
gen 13754
mp 1365 13555 13755
intro 13756
= 364 208
imp 13758 89
all 13759
spec 251 142 2269
= 246 258
imp 13762 89
all 13763
imp 13764 89
= 246 405
imp 13766 89
all 13767
imp 13768 89
imp 12059 250
imp 13769 13770
spec 12000 183 12001
spec 13771 142 13772
imp 112 256
spec 190 0 2269
spec 13774 17 13775
mp 7787 13776 7811
mp 13765 13773 13777
intro 13686
intro 13779
mp 1335 2269 13780
intro 13781
dne 13782
mp 1330 13778 13783
mp 11220 13761 13784
= 142 17
imp 1346 89
imp 13786 13787
imp 13788 89
= 729 6
imp 13790 89
all 13791
imp 13792 89
+ 7939 127
= 13794 681
imp 13795 89
imp 13793 13796
imp 13797 89
* 208 17
+ 13799 5
= 13800 681
imp 13801 89
imp 188 13802
imp 13803 89
= 128 364
imp 13805 89
all 13806
imp 13807 89
= 3549 5
imp 13809 89
all 13810
imp 13811 89
= 8 681
imp 13813 89
all 13814
imp 13815 89
imp 13816 11012
imp 13812 13817
spec 229 142 2269
spec 13818 17 13819
= 353 183
imp 13821 89
all 13822
imp 13823 89
* 6 127
+ 13825 17
= 13826 390
+ 58 142
= 13828 390
imp 13829 556
imp 13827 13830
imp 13824 13831
= 729 258
imp 13833 89
all 13834
imp 13835 89
* 183 5
+ 13837 127
= 13838 393
* 183 1
+ 13840 364
= 13841 393
imp 13842 219
imp 13839 13843
imp 13836 13844
all 13845
= 2988 405
imp 13847 89
all 13848
imp 13849 89
+ 6880 142
= 13851 398
= 754 398
imp 13853 219
imp 13852 13854
imp 13850 13855
all 13856
all 13857
= 736 941
= 739 941
imp 13860 219
imp 13859 13861
imp 734 13862
all 13863
all 13864
all 13865
= 736 944
= 739 944
imp 13868 219
imp 13867 13869
imp 734 13870
all 13871
all 13872
all 13873
all 13874
spec 748 681 2269
spec 13875 1 13876
spec 13866 5 13877
spec 13858 127 13878
spec 13846 17 13879
spec 13832 142 13880
mp 188 13881 2269
mp 13801 13882 2269
mp 13795 13883 2269
mp 6816 13820 13884
= 2988 183
imp 13886 89
all 13887
imp 13888 89
+ 7940 142
= 13890 390
+ 58 17
= 13892 390
imp 13893 13816
imp 13891 13894
imp 13889 13895
= 3370 258
imp 13897 89
all 13898
imp 13899 89
+ 13837 364
= 13901 393
+ 13840 127
= 13903 393
imp 13904 219
imp 13902 13905
imp 13900 13906
all 13907
= 3502 405
imp 13909 89
all 13910
imp 13911 89
+ 6880 681
= 13913 398
imp 13914 13854
imp 13912 13915
all 13916
all 13917
spec 13866 127 13877
spec 13918 5 13919
spec 13908 142 13920
spec 13896 17 13921
mp 13793 13922 2269
mp 13795 13923 2269
mp 13801 13924 2269
mp 13808 13885 13925
mp 13786 2269 13926
+ 7939 5
= 13794 13928
= 7097 42
imp 13930 13786
= 7953 13
imp 13932 13613
all 13933
spec 46 127 2269
spec 13934 5 13935
spec 13931 7939 13936
= 13890 1
= 390 1
= 13826 13892
subst 9128 142 17 13926 9130
refl 13800
law 13942
subst 13940 17 142 13941 13943
= 1 13826
subst 13945 13800 681 2269 13943
subst 13939 13800 13928 13944 13946
subst 13938 681 13928 13947 2269
mp 13929 13937 13948
mp 1346 13927 13949
intro 13950
intro 13951
mp 13801 2269 2269
intro 13953
intro 13954
mp 13803 2269 13955
intro 13956
dne 13957
mp 13801 13952 13958
intro 13959
mp 188 2269 2269
intro 13961
intro 13962
mp 13803 2269 13963
intro 13964
dne 13965
mp 188 13960 13966
intro 13967
+ 1574 17
= 13969 390
imp 13970 89
imp 9247 13971
imp 13972 89
subst 13973 364 208 2269 2269
mp 13804 13968 13974
intro 13975
mp 13795 2269 2269
intro 13977
intro 13978
mp 13797 2269 13979
intro 13980
dne 13981
mp 13795 13976 13982
intro 13983
mp 13793 2269 2269
intro 13985
intro 13986
mp 13797 2269 13987
intro 13988
dne 13989
mp 13793 13984 13990
intro 13991
+ 7965 142
= 13993 390
imp 13994 89
imp 10576 13995
imp 13996 89
subst 13997 364 208 2269 2269
mp 13798 13992 13998
mp 13789 2269 13999
intro 14000
gen 14001
mp 13760 13785 14002
intro 14003
dne 14004
intro 14005
intro 14006
gen 14007
gen 14008
gen 14009
gen 14010
gen 14011
gen 14012
mp 1358 13757 14013
intro 14014
+ 127 69
+ 0 70
= 14016 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
spec 1232 1 2269
spec 1231 5 14025
+ 142 69
= 14027 14017
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
+ 142 70
= 14016 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
+ 142 163
+ 364 453
= 14043 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
+ 364 163
+ 17 453
= 14052 14053
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
= 14043 14053
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14060 14067
imp 14051 14068
+ 364 1267
= 14070 1279
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
= 14070 1270
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 1277 14084
imp 14077 14085
all 14086
spec 1265 1 2269
spec 1264 5 14088
spec 14087 17 14089
spec 14069 0 14090
+ 127 70
= 14027 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
= 1222 14044
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14060 14106
spec 1289 1 2269
spec 1288 17 14108
spec 14107 5 14109
= 70 364
imp 14111 89
all 14112
imp 14113 89
+ 364 1001
+ 17 2070
= 14115 14116
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 14060
imp 14114 14124
= 453 681
imp 14126 89
all 14127
imp 14128 89
+ 127 9383
+ 17 3093
= 14130 14131
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 1277
imp 14129 14139
all 14140
spec 1299 1 2269
spec 1298 127 14142
spec 14141 17 14143
spec 14125 5 14144
mp 1309 2269 2269
intro 14146
intro 14147
mp 1311 2269 14148
intro 14149
dne 14150
mp 666 2269 2269
intro 14152
intro 14153
mp 1308 14151 14154
intro 14155
dne 14156
mp 666 14145 14157
mp 1244 14158 2269
mp 14099 14110 14159
mp 14042 14091 14160
spec 1302 1 2269
spec 1301 17 14162
mp 608 2269 2269
intro 14164
intro 14165
mp 1311 2269 14166
intro 14167
dne 14168
mp 608 14163 14169
mp 14034 14161 14170
mp 14024 14026 14171
mp 483 2269 14172
mp 666 2269 14157
imp 1457 608
imp 560 14175
all 14176
imp 14177 89
imp 14114 14178
imp 14179 89
imp 14180 89
imp 12369 14181
mp 14180 2269 2269
intro 14183
intro 14184
mp 14182 2269 14185
intro 14186
dne 14187
mp 14177 2269 2269
intro 14189
intro 14190
mp 14179 14188 14191
intro 14192
dne 14193
spec 14176 1 14194
+ 364 69
= 14196 14017
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
spec 1231 127 14025
= 14196 14035
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
+ 681 163
= 14212 14044
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
= 14212 14053
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14060 14226
imp 14219 14227
+ 390 1267
= 14229 1279
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
= 14229 1270
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 1277 14243
imp 14236 14244
all 14245
spec 1264 127 14088
spec 14246 17 14247
spec 14228 0 14248
+ 364 70
= 14027 14250
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
spec 14107 127 14109
= 70 681
imp 14259 89
all 14260
imp 14261 89
= 13311 14131
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 14060
imp 14262 14270
= 453 390
imp 14272 89
all 14273
imp 14274 89
+ 127 403
+ 17 3120
= 14276 14277
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 1277
imp 14275 14285
all 14286
spec 1298 142 14142
spec 14287 17 14288
spec 14271 127 14289
mp 560 14290 2269
+ 142 2070
= 14115 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
+ 681 9383
= 14300 14131
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
+ 17 9383
+ 681 3093
= 14308 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14307 14316
+ 17 403
= 14318 13332
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14284 14325
all 14326
spec 1289 142 2269
spec 14327 127 14328
spec 14317 17 14329
mp 14299 14330 2269
mp 13308 14291 14331
mp 14257 14258 14332
mp 14211 14249 14333
mp 608 14163 2269
mp 14034 14334 14335
mp 14203 14204 14336
mp 666 14195 14337
mp 560 14338 2269
intro 14339
intro 14340
gen 14341
mp 1314 14174 14342
intro 14343
mp 1317 14173 14344
intro 14345
intro 14346
intro 14347
gen 14348
gen 14349
gen 14350
gen 14351
mp 1326 14015 14352
intro 14353
+ 0 1269
= 1268 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
+ 17 13437
= 14363 1223
imp 14364 89
all 14365
imp 14366 89
spec 14360 0 2269
+ 5 13430
= 14369 14017
spec 14365 1 2269
= 14363 1
= 163 1
+ 0 163
= 1 14374
= 14374 1
+ 0 7093
spec 3 7093 2269
= 14374 2
refl 14017
law 14380
subst 14379 70 7093 12355 14381
subst 14376 14377 7093 14378 14382
subst 14375 14017 7093 14383 14381
subst 14373 7093 14017 14384 12355
subst 12354 70 5 2269 12357
subst 1347 70 14017 14385 14386
= 14363 25
refl 14369
law 14389
subst 14388 13430 0 13443 14390
subst 14372 7999 5 9175 14391
subst 14372 5 14017 14387 14392
mp 14370 14371 14393
intro 14394
mp 14367 14368 14395
intro 14396
mp 14362 2269 14397
intro 14398
gen 14399
mp 1123 2269 14400
intro 14401
dne 14402
intro 14403
gen 14404
gen 14405
mp 1303 14354 14406
intro 14407
+ 127 2070
= 13300 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
+ 142 3093
= 13311 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
+ 681 403
+ 364 3120
= 14425 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
* 390 306
+ 364 14434
= 14435 14417
imp 14436 89
all 14437
imp 14438 89
spec 14431 69 2269
* 681 69
+ 142 14441
* 681 70
+ 127 14443
= 14442 14444
spec 14437 70 2269
= 14435 1
* 2852 5
+ 142 14448
* 8976 17
+ 364 14450
= 14451 1
+ 364 2852
= 14453 1
= 13300 1
+ 127 12583
* 8976 5
+ 142 14457
= 14458 1
* 1 8193
+ 14460 127
* 390 163
+ 142 14462
= 1 14463
= 14463 1
+ 127 14460
spec 7098 14460 7099
= 14463 143
= 14462 1
* 681 7093
* 390 6914
= 14471 1
* 1 2852
* 5 8976
= 14474 59
= 3093 6056
spec 66 681 2269
spec 14476 17 14477
refl 14473
law 14479
subst 14475 2852 8193 14478 14480
* 8854 17
* 5 390
* 14483 1
* 5 3093
= 14484 14485
spec 85 681 12844
spec 14486 17 14487
* 2070 17
* 9383 127
= 14490 1574
spec 14476 1 14477
refl 14489
law 14493
subst 14491 2070 8854 14492 14494
= 1 14490
* 9383 1
* 390 59
= 14497 14498
* 403 1
* 393 59
= 14500 14501
all 14502
spec 86 681 2269
spec 14503 1 14504
spec 14499 17 14505
subst 14496 14489 14470 14506 14494
subst 14472 14489 14482 14495 14507
subst 14472 14482 14473 14488 14508
subst 14472 14473 14460 14481 14509
= 14462 3093
refl 14443
law 14512
subst 14511 70 7093 12355 14513
subst 14469 14470 14460 14510 14514
refl 14444
law 14516
subst 14468 14443 14460 14515 14517
subst 14465 14466 14461 14467 14518
subst 14464 14444 14461 14519 14517
= 14458 143
= 14457 1
* 8193 1
* 8281 5
= 14524 1
* 17 8854
* 127 14483
= 14527 1
* 7093 681
spec 12872 681 12873
* 70 681
* 163 390
= 14532 6056
refl 14531
law 14534
subst 14533 70 7093 12355 14535
= 1 14532
spec 12744 681 12883
subst 14537 14531 14526 14538 14535
subst 14528 14531 14529 14536 14539
subst 14528 14529 14460 14530 14540
* 17 2070
* 127 9383
= 14543 453
refl 14542
law 14545
subst 14544 2070 8854 14492 14546
* 8281 1
* 127 3093
= 14548 14549
spec 12881 681 12882
spec 14550 1 14551
subst 14525 14542 14526 14547 14552
subst 14525 14526 14460 14541 14553
= 14457 64
refl 12583
law 14556
subst 14555 2852 8193 14478 14557
subst 14522 14523 14460 14554 14558
refl 14456
law 14560
subst 14521 12583 14460 14559 14561
subst 14459 14466 14461 14467 14562
subst 14459 14461 14444 14520 14563
+ 142 64
= 13300 14565
= 1 8976
refl 2852
law 14568
subst 14567 2852 364 2269 14569
refl 1237
law 14571
subst 14566 364 2852 14570 14572
subst 14455 14456 14444 14564 14573
subst 14454 1237 14444 14574 2269
+ 364 7093
= 14451 14576
refl 14449
law 14578
subst 14577 2852 364 2269 14579
subst 14452 1235 14444 14575 14580
* 5 8193
+ 14582 142
= 1 14451
+ 142 14582
spec 7954 14582 7955
= 14451 6812
= 14450 1
* 8193 5
* 8281 17
= 14590 1
* 5 681
* 17 14592
* 17 390
* 127 14594
= 14595 1
* 1573 681
= 12865 12888
spec 12745 17 12746
spec 14598 681 14599
* 69 681
* 306 390
= 14602 6056
refl 14601
law 14604
subst 14603 69 1573 11583 14605
= 1 14602
= 1431 12821
spec 12881 5 12882
spec 14608 681 14609
subst 14607 14601 14593 14610 14605
subst 14596 14601 14597 14606 14611
subst 14596 14597 14582 14600 14612
* 17 1001
* 390 17
* 127 14615
= 14616 453
spec 14476 5 14477
refl 14614
law 14619
subst 14617 1001 14592 14618 14620
spec 14550 5 14551
subst 14591 14614 14593 14621 14622
subst 14591 14593 14582 14613 14623
= 14450 7093
refl 14448
law 14626
subst 14625 2852 8193 14478 14627
subst 14588 14589 14582 14624 14628
subst 14587 14448 14582 14629 14579
subst 14452 14585 14583 14586 14630
subst 14584 14449 14583 14631 14579
= 14435 6812
= 14434 1
* 681 1573
* 390 1477
= 14636 1
* 5 2852
* 17 8976
= 14639 70
refl 14638
law 14641
subst 14640 2852 8193 14478 14642
* 14592 17
* 14594 1
* 17 3093
= 14645 14646
spec 12745 681 12746
spec 14647 17 14648
* 1001 17
* 14615 127
= 14651 1574
refl 14650
law 14653
subst 14652 1001 14592 14618 14654
= 1 14651
* 14615 1
* 390 70
= 14657 14658
spec 14503 5 14504
spec 14659 17 14660
subst 14656 14650 14635 14661 14654
subst 14637 14650 14644 14655 14662
subst 14637 14644 14638 14649 14663
subst 14637 14638 14582 14643 14664
= 14434 3093
refl 14441
law 14667
subst 14666 69 1573 11583 14668
subst 14634 14635 14582 14665 14669
refl 14442
law 14671
subst 14633 14441 14582 14670 14672
subst 14447 14585 14583 14586 14673
subst 14447 14583 14449 14632 14674
subst 14447 14449 14444 14581 14675
mp 14445 14446 14676
intro 14677
mp 14439 14440 14678
intro 14679
mp 14433 2269 14680
intro 14681
gen 14682
mp 1240 2269 14683
intro 14684
dne 14685
mp 14424 2269 14686
intro 14687
gen 14688
mp 1243 2269 14689
intro 14690
dne 14691
mp 14416 2269 14692
intro 14693
gen 14694
mp 1293 2269 14695
intro 14696
dne 14697
intro 14698
intro 14699
gen 14700
gen 14701
gen 14702
gen 14703
mp 1300 14408 14704
intro 14705
spec 13306 1 2269
= 1270 1268
spec 13294 5 2269
+ 142 6817
= 1 14710
refl 1268
law 14712
subst 14711 1268 1270 2269 14713
mp 14708 14709 14714
intro 14715
mp 13296 14707 14716
intro 14717
mp 13308 2269 14718
intro 14719
gen 14720
mp 1273 2269 14721
intro 14722
dne 14723
mp 13299 2269 14724
intro 14725
gen 14726
mp 1276 2269 14727
intro 14728
dne 14729
intro 14730
gen 14731
gen 14732
gen 14733
mp 1290 14706 14734
intro 14735
= 14115 14409
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
= 14300 14417
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
+ 390 403
= 14751 14426
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
* 398 5
+ 393 14759
+ 681 3148
= 14760 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
* 393 148
+ 390 14769
= 14770 14426
imp 14771 89
all 14772
imp 14773 89
spec 14766 150 2269
* 390 150
+ 681 14776
* 390 25
+ 142 14778
= 14777 14779
spec 14772 25 2269
= 14770 1
+ 681 8976
+ 14783 9383
* 393 142
+ 390 14785
+ 14786 9035
= 14787 1
+ 364 14615
+ 14789 9383
+ 681 13641
+ 14791 9035
= 14792 1
+ 13311 14615
+ 681 9035
+ 14795 13641
= 14796 1
+ 14417 14615
+ 364 403
+ 14799 13641
= 14800 1
+ 14594 142
+ 6056 14802
* 393 150
+ 364 14804
= 1 14805
= 14805 1
+ 6056 14594
+ 142 14808
* 5 393
* 127 393
+ 14810 14811
+ 364 14812
= 14813 1
+ 142 14594
+ 6056 14815
+ 364 14811
+ 14810 14817
+ 14810 1
= 14818 14819
spec 7954 14594 7955
refl 14816
law 14822
subst 14820 14815 14802 14821 14823
+ 364 14819
+ 14810 6812
= 14825 14826
+ 681 8
+ 5 3549
= 14828 14829
all 14830
spec 34 142 2269
spec 14831 6056 14832
spec 14827 14594 14833
subst 14814 14816 14803 14824 14834
= 14805 6812
= 14804 1
* 390 42
+ 5 127
* 393 14839
= 14840 1
+ 3093 14615
+ 403 13641
= 14843 1
+ 6056 14615
+ 14810 13641
= 14846 14819
= 3120 5242
spec 66 390 2269
spec 14848 17 14849
refl 14845
law 14851
subst 14847 14615 14594 14850 14852
+ 1 13641
= 14843 14854
spec 14848 1 14849
refl 14842
law 14857
subst 14855 3093 6056 14856 14858
subst 14844 14845 14808 14853 14859
* 393 8
+ 403 3120
= 14861 14862
* 398 8
+ 14759 3148
= 14864 14865
all 14866
spec 74 390 2269
spec 14867 1 14868
spec 14863 17 14869
subst 14841 14842 14808 14860 14870
= 14804 3120
spec 9413 1 9414
refl 14778
law 14874
subst 14872 25 42 14873 14875
subst 14837 14838 14808 14871 14876
refl 14779
law 14878
subst 14836 14778 14808 14877 14879
subst 14807 14809 14803 14835 14880
subst 14806 14779 14803 14881 14879
+ 6056 142
+ 14883 14594
+ 14810 364
+ 14885 14811
= 14886 1
+ 14885 1
= 14888 14826
* 17 398
+ 14890 5
+ 14891 1
+ 14890 8
= 14892 14893
all 14894
spec 23 6056 2269
spec 14895 142 14896
spec 14889 14594 14897
subst 14887 14816 14803 14824 14898
+ 14883 14615
+ 14885 13641
= 14901 14888
refl 14900
law 14903
subst 14902 14615 14594 14850 14904
= 14800 14854
= 14799 1
+ 142 6056
spec 7954 6056 7955
= 14799 6812
refl 14417
law 14911
subst 14910 3093 6056 14856 14912
subst 14907 14908 14883 14909 14913
refl 14798
law 14915
subst 14906 14417 14883 14914 14916
subst 14801 14900 14884 14905 14917
subst 14801 14884 14803 14899 14918
subst 14801 14803 14779 14882 14919
= 14796 14854
refl 14794
law 14922
subst 14921 13311 14417 2269 14923
subst 14797 14798 14779 14920 14924
+ 14594 364
+ 14483 14926
= 1 14796
+ 14483 364
+ 14929 14594
+ 11161 681
+ 14931 14811
= 14932 1
+ 364 14594
+ 14483 14934
+ 681 14811
+ 11161 14936
+ 11161 1
= 14937 14938
spec 9146 14594 9147
refl 14935
law 14941
subst 14939 14934 14926 14940 14942
+ 14931 1
+ 11161 3549
= 14944 14945
+ 1757 5
+ 14947 1
+ 1757 8
= 14948 14949
all 14950
spec 23 14483 2269
spec 14951 364 14952
spec 14946 14594 14953
subst 14933 14935 14927 14943 14954
+ 14929 14615
+ 14931 13641
= 14957 14944
refl 14956
law 14959
subst 14958 14615 14594 14850 14960
= 14795 1
+ 364 14483
spec 9146 14483 9147
= 14795 3549
spec 14848 5 14849
refl 13311
law 14967
subst 14965 9383 14483 14966 14968
subst 14962 14963 14929 14964 14969
subst 14921 13311 14929 14970 14923
subst 14797 14956 14930 14961 14971
subst 14797 14930 14927 14955 14972
subst 14928 14794 14927 14973 14923
+ 14926 14483
+ 14811 681
+ 14976 11161
= 14977 1
+ 14594 14929
+ 14811 14938
+ 14811 1
+ 11161 14981
= 14980 14982
* 142 398
+ 14984 8
+ 14984 1
+ 5 14986
= 14985 14987
all 14988
spec 34 14594 2269
spec 14989 14483 14990
spec 14983 364 14991
+ 14594 14963
+ 681 11161
+ 14811 14994
= 14995 14981
refl 14993
law 14997
subst 14996 14963 14929 14964 14998
+ 14976 1
+ 14811 3549
= 15000 15001
+ 14984 5
+ 15003 1
= 15004 14985
all 15005
spec 23 14594 2269
spec 15006 364 15007
spec 15002 14483 15008
subst 14978 14993 14979 14999 15009
subst 14978 14979 14927 14992 15010
+ 14926 9383
+ 14976 9035
= 15013 15000
refl 15012
law 15015
subst 15014 9383 14483 14966 15016
+ 1 9035
= 14792 15018
= 14791 1
= 14791 3549
refl 14789
law 15022
subst 15021 14615 14594 14850 15023
subst 15020 14934 14926 14940 15024
refl 14790
law 15026
subst 15019 14789 14926 15025 15027
subst 14793 15012 14975 15017 15028
subst 14793 14975 14927 15011 15029
subst 14793 14927 14794 14974 15030
subst 14793 14794 14779 14925 15031
= 14787 15018
refl 14784
law 15034
subst 15033 14783 14789 2269 15035
subst 14788 14790 14779 15032 15036
+ 8281 681
+ 14483 15038
= 1 14787
+ 15038 14483
* 142 393
+ 15042 390
+ 15043 11161
= 15044 1
+ 14483 681
+ 8281 15046
+ 15042 14938
+ 15042 1
+ 11161 15049
= 15048 15050
* 364 398
+ 15052 8
+ 15052 1
+ 5 15054
= 15053 15055
all 15056
spec 34 8281 2269
spec 15057 14483 15058
spec 15051 681 15059
+ 681 14483
+ 8281 15061
+ 390 11161
+ 15042 15063
= 15064 15049
spec 5434 14483 5435
refl 15062
law 15067
subst 15065 15061 15046 15066 15068
+ 15043 1
+ 15042 5432
= 15070 15071
+ 15052 5
+ 15073 1
= 15074 15053
all 15075
spec 23 8281 2269
spec 15076 681 15077
spec 15072 14483 15078
subst 15045 15062 15047 15069 15079
subst 15045 15047 15039 15060 15080
+ 15038 9383
+ 15043 9035
= 15083 15070
refl 15082
law 15085
subst 15084 9383 14483 14966 15086
= 14786 1
+ 681 8281
spec 5434 8281 5435
= 14786 5432
spec 14848 127 14849
refl 14783
law 15093
subst 15091 8976 8281 15092 15094
subst 15088 15089 15038 15090 15095
subst 15033 14783 15038 15096 15035
subst 14788 15082 15041 15087 15097
subst 14788 15041 15039 15081 15098
subst 15040 14784 15039 15099 15035
+ 14483 8281
+ 681 15101
+ 11161 15042
+ 390 15103
= 15104 1
+ 14483 15089
+ 390 15042
+ 11161 15107
= 15108 14938
refl 15106
law 15110
subst 15109 15089 15038 15090 15111
+ 390 14938
+ 11161 5432
= 15113 15114
spec 5593 14483 5594
spec 15115 8281 15116
subst 15105 15106 15039 15112 15117
= 14770 5432
= 14769 1
* 390 14839
* 393 10970
= 15122 1
+ 9383 8976
+ 9035 14785
= 15125 1
+ 14483 8976
+ 11161 14785
= 15128 14938
refl 15127
law 15130
subst 15129 8976 8281 15092 15131
+ 1 14785
= 15125 15133
refl 15124
law 15135
subst 15134 9383 14483 14966 15136
subst 15126 15127 15101 15132 15137
* 393 25
+ 9035 3120
= 15139 15140
spec 14867 5 14868
spec 15141 127 15142
subst 15123 15124 15101 15138 15143
= 14769 3120
spec 7098 5 7099
refl 14776
law 15147
subst 15145 150 14839 15146 15148
subst 15120 15121 15101 15144 15149
refl 14777
law 15151
subst 15119 14776 15101 15150 15152
subst 14782 15102 15039 15118 15153
subst 14782 15039 14784 15100 15154
subst 14782 14784 14779 15037 15155
mp 14780 14781 15156
intro 15157
mp 14774 14775 15158
intro 15159
mp 14768 2269 15160
intro 15161
gen 15162
mp 14420 2269 15163
intro 15164
dne 15165
mp 14758 2269 15166
intro 15167
gen 15168
mp 14423 2269 15169
intro 15170
dne 15171
mp 14750 2269 15172
intro 15173
gen 15174
mp 1240 2269 15175
intro 15176
dne 15177
mp 14743 2269 15178
intro 15179
gen 15180
mp 1243 2269 15181
intro 15182
dne 15183
intro 15184
intro 15185
gen 15186
gen 15187
gen 15188
gen 15189
mp 1266 14736 15190
intro 15191
+ 127 161
= 1269 15193
imp 15194 89
all 15195
imp 15196 89
= 1269 161
imp 15198 89
all 15199
imp 15200 89
= 1236 8852
imp 15202 89
all 15203
imp 15204 89
imp 15205 12122
imp 12074 15206
= 2070 5
imp 15208 89
all 15209
imp 15210 89
= 2070 18
imp 15212 89
all 15213
imp 15214 89
= 2070 17
imp 15216 89
all 15217
imp 15218 89
imp 15215 15219
imp 15211 15220
all 15221
spec 1220 127 2269
spec 15222 17 15223
spec 15207 163 15224
= 163 163
spec 15199 5 2269
refl 163
law 15228
mp 15226 15227 15229
intro 15230
mp 15201 15225 15231
= 453 1222
spec 15195 1 2269
= 1 15193
refl 1222
law 15236
subst 15235 1222 1223 2269 15237
+ 0 1267
= 1 15239
= 15239 1
+ 0 1574
spec 3 1574 2269
= 15239 2
refl 1223
law 15245
subst 15244 453 1574 12164 15246
subst 15241 15242 1574 15243 15247
subst 15240 1223 1574 15248 15246
subst 12163 1574 1223 15249 12164
subst 12163 1223 1222 15238 15250
mp 15233 15234 15251
intro 15252
mp 15197 15232 15253
mp 1294 2269 15254
intro 15255
gen 15256
mp 1226 2269 15257
intro 15258
dne 15259
mp 457 2269 15260
intro 15261
gen 15262
mp 1229 2269 15263
intro 15264
dne 15265
intro 15266
gen 15267
gen 15268
mp 1233 15192 15269
intro 15270
= 453 7937
imp 15272 89
all 15273
imp 15274 89
= 1269 18
imp 15276 89
all 15277
imp 15278 89
imp 15279 12515
imp 12070 15280
= 1236 18
imp 15282 89
all 15283
imp 15284 89
imp 15285 12074
imp 12521 15286
all 15287
spec 1215 17 2269
spec 15288 1 15289
spec 15281 5 15290
mp 1211 15291 2269
spec 9165 1 9166
subst 12515 8 13 15293 2269
mp 15275 15292 15294
intro 15295
intro 15296
gen 15297
gen 15298
gen 15299
mp 1221 15271 15300
intro 15301
= 1269 3353
imp 15303 89
all 15304
+ 3365 1
= 15306 142
imp 15307 89
all 15308
imp 15309 89
spec 102 142 2269
subst 15211 0 17 7486 15311
intro 15312
spec 1132 17 2269
+ 127 142
+ 15315 1
+ 0 142
= 15316 15317
imp 15318 89
all 15319
imp 15320 89
+ 8852 1
+ 0 5
= 15322 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 7822
+ 648 1
= 15329 18
imp 15330 89
all 15331
imp 15332 89
= 6812 17
imp 15334 89
all 15335
imp 15336 89
imp 15333 15337
all 15338
spec 181 17 2269
spec 15339 0 15340
spec 15328 127 15341
= 15306 15317
imp 15343 89
all 15344
imp 15345 89
= 15316 3365
imp 15347 89
all 15348
imp 15349 89
+ 142 364
+ 15351 1
= 15352 3368
imp 15353 89
all 15354
imp 15355 89
+ 3368 1
= 15357 5
imp 15358 89
all 15359
imp 15360 89
= 15352 5
imp 15362 89
all 15363
imp 15364 89
imp 15361 15365
imp 15356 15366
+ 0 127
+ 364 681
+ 15369 1
= 15370 17
imp 15371 89
all 15372
imp 15373 89
= 15370 5
imp 15375 89
all 15376
imp 15377 89
imp 123 15378
imp 15374 15379
all 15380
spec 140 7797 2269
spec 15381 3353 15382
spec 15367 15368 15383
= 15315 1
imp 15385 15365
spec 125 7797 2269
spec 15386 3353 15387
mp 7798 15388 7806
mp 15350 15384 15389
= 143 15317
imp 15391 89
all 15392
imp 15393 89
= 15357 364
imp 15395 89
all 15396
imp 15397 89
imp 7826 15361
imp 15398 15399
+ 9122 1
= 15401 17
imp 15402 89
all 15403
imp 15404 89
= 15401 5
imp 15406 89
all 15407
imp 15408 89
imp 123 15409
imp 15405 15410
all 15411
spec 140 3353 2269
spec 15412 127 15413
spec 15400 15368 15414
mp 15310 15415 2269
= 127 15368
imp 7831 7826
spec 125 127 2269
spec 15418 15368 15419
= 1 15317
spec 3 127 2269
refl 15368
law 15423
subst 15421 15368 127 15422 15424
mp 15417 15420 15425
mp 15394 15416 15426
mp 15346 15390 15427
mp 15321 15342 15428
mp 7791 15314 15429
mp 295 15313 15430
intro 15431
= 11237 142
imp 15433 89
all 15434
imp 15435 89
= 15306 1234
imp 15437 89
all 15438
imp 15439 89
= 15357 2852
imp 15441 89
all 15442
imp 15443 89
= 11376 5
imp 15445 89
all 15446
imp 15447 89
imp 15448 15361
imp 15444 15449
spec 15412 1269 15413
spec 15450 127 15451
= 3353 1269
imp 10869 15361
spec 125 3353 2269
spec 15454 1269 15455
= 1 1234
refl 1269
law 15458
subst 15457 1269 3353 2269 15459
mp 15453 15456 15460
mp 15440 15452 15461
= 6818 142
imp 15463 89
all 15464
imp 15465 89
= 11237 6817
imp 15467 89
all 15468
imp 15469 89
* 681 127
= 11376 15471
imp 15472 89
all 15473
imp 15474 89
+ 15471 1
= 15476 5
imp 15477 89
all 15478
imp 15479 89
imp 15480 15448
imp 15475 15481
+ 8976 1
= 15483 17
imp 15484 89
all 15485
imp 15486 89
= 15483 5
imp 15488 89
all 15489
imp 15490 89
imp 123 15491
imp 15487 15492
all 15493
spec 140 1269 2269
spec 15494 1267 15495
spec 15482 127 15496
= 3549 681
imp 15498 89
all 15499
imp 15500 89
= 11376 1001
imp 15502 89
all 15503
imp 15504 89
imp 123 15505
imp 15501 15506
+ 14615 1
= 15508 9383
imp 15509 89
all 15510
imp 15511 89
imp 123 15512
imp 7194 15513
all 15514
= 5218 127
imp 15516 89
all 15517
imp 15518 89
+ 9035 1
= 15520 163
imp 15521 89
all 15522
imp 15523 89
imp 123 15524
imp 15519 15525
all 15526
all 15527
spec 172 142 2269
spec 15528 142 15529
spec 15515 1 15530
spec 15507 5 15531
spec 107 142 2269
mp 11364 15532 15533
imp 487 479
spec 221 5 2269
spec 15535 1 15536
mp 215 15537 2269
mp 219 15534 15538
mp 15470 15497 15539
= 1267 127
= 6817 1
imp 15542 15480
spec 125 1267 2269
spec 15543 127 15544
mp 15541 15545 2269
mp 15466 15540 15546
mp 15436 15462 15547
mp 15310 15432 15548
mp 12924 2269 15549
intro 15550
= 2070 142
imp 15552 89
all 15553
imp 15554 89
spec 15553 1 2269
= 13292 3365
+ 1 1001
= 15558 7097
= 1001 142
imp 15559 15560
+ 1 14615
= 15562 13
= 14615 5
imp 15563 15564
all 15565
spec 46 1236 2269
spec 15566 127 15567
spec 15561 142 15568
= 14115 1
+ 6817 1236
+ 15471 1001
= 15572 1
* 364 25
* 681 150
= 15575 1
= 15575 2070
refl 15574
law 15578
subst 15577 25 5 2269 15579
subst 15576 1234 3365 2269 15580
= 1 15575
* 681 128
+ 15471 2070
= 15583 15584
* 390 8
+ 9383 3093
= 15586 15587
all 15588
spec 74 364 2269
spec 15589 17 15590
spec 15585 1 15591
subst 15582 15574 15571 15592 15579
subst 15573 15574 3365 15581 15593
= 14115 15558
= 1 15471
refl 6817
law 15597
subst 15596 6817 142 2269 15598
refl 13292
law 15600
subst 15595 142 6817 15599 15601
subst 15570 15571 3365 15594 15602
mp 15557 15569 15603
mp 12921 15556 15604
intro 15605
mp 15555 2269 15606
intro 15607
gen 15608
mp 122 2269 15609
intro 15610
dne 15611
mp 12924 2269 15612
intro 15613
mp 215 15551 15614
intro 15615
dne 15616
mp 12924 2269 15617
intro 15618
gen 15619
mp 15305 2269 15620
intro 15621
dne 15622
mp 12070 2269 15623
intro 15624
gen 15625
mp 456 2269 15626
intro 15627
dne 15628
intro 15629
intro 15630
gen 15631
gen 15632
gen 15633
mp 1216 15302 15634
intro 15635
mp 1187 2269 2269
intro 15637
intro 15638
mp 1189 2269 15639
intro 15640
dne 15641
mp 483 2269 2269
intro 15643
intro 15644
mp 1186 15642 15645
intro 15646
dne 15647
mp 483 2269 15648
mp 1189 2269 14166
intro 15650
dne 15651
mp 608 2269 15652
imp 666 608
imp 560 15654
all 15655
imp 15656 89
imp 12255 15657
imp 15658 89
imp 15659 89
imp 12369 15660
mp 15659 2269 2269
intro 15662
intro 15663
mp 15661 2269 15664
intro 15665
dne 15666
mp 15656 2269 2269
intro 15668
intro 15669
mp 15658 15667 15670
intro 15671
dne 15672
spec 15655 1 15673
mp 666 15674 2269
mp 608 15675 2269
intro 15676
intro 15677
gen 15678
mp 1193 15653 15679
intro 15680
mp 1196 15649 15681
intro 15682
intro 15683
gen 15684
gen 15685
gen 15686
mp 1203 15636 15687
intro 15688
imp 2261 89
all 15690
imp 15691 89
imp 250 15692
spec 293 5 2269
spec 15693 1 15694
mp 250 15695 12012
imp 11861 89
imp 11904 89
all 15698
imp 15699 89
spec 15698 1 2269
imp 311 11904
imp 1345 11919
all 15703
imp 11405 11934
all 15705
all 15706
spec 1161 127 2269
spec 15707 17 15708
spec 15704 5 15709
spec 15702 1 15710
mp 285 15711 2269
mp 1157 15701 15712
intro 15713
mp 15700 2269 15714
intro 15715
gen 15716
mp 287 2269 15717
intro 15718
dne 15719
mp 15697 2269 15720
intro 15721
gen 15722
mp 290 15696 15723
intro 15724
dne 15725
mp 1179 2269 15726
intro 15727
= 5 5
imp 206 15729
+ 59 17
= 15731 17
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 201 15736
imp 15737 89
imp 250 15738
imp 15739 89
imp 15730 15740
imp 15741 89
spec 1177 5 2269
intro 7490
mp 15730 2269 15744
spec 10609 1 10610
mp 250 15746 2269
mp 4786 15747 7495
intro 15748
dne 15749
intro 15750
mp 15739 15745 15751
intro 15752
mp 15742 15743 15753
intro 15754
mp 1179 2269 15755
intro 15756
mp 207 15728 15757
intro 15758
dne 15759
gen 15760
gen 15761
mp 1181 15689 15762
intro 15763
spec 10609 17 10610
= 246 183
imp 15766 89
all 15767
imp 15768 89
imp 201 250
imp 15769 15770
spec 12000 208 12001
spec 15771 17 15772
spec 13774 1 13775
mp 112 15774 12007
mp 256 15773 15775
mp 280 15776 11741
mp 301 15765 15777
mp 7875 15778 7486
intro 15779
dne 15780
intro 15781
mp 1145 2269 15782
mp 280 2269 11741
spec 1148 5 2269
mp 282 15785 11733
intro 15786
mp 1150 15784 15787
intro 15788
intro 15789
mp 1154 15783 15790
intro 15791
intro 15792
gen 15793
gen 15794
gen 15795
gen 15796
mp 1162 15764 15797
intro 15798
mp 102 2269 12685
spec 92 1 2269
mp 92 2269 15801
intro 2269
intro 15803
gen 15804
mp 1136 15802 15805
intro 15806
mp 1139 15800 15807
intro 15808
gen 15809
mp 1143 15799 15810
intro 15811
spec 229 1 2269
spec 228 0 15813
mp 1131 15814 2269
mp 112 15815 12007
intro 15816
gen 15817
mp 1133 15812 15818
intro 15819
= 1621 17
imp 15821 89
all 15822
imp 15823 89
= 128 163
imp 15825 89
all 15826
imp 15827 89
= 143 161
imp 15829 89
all 15830
imp 15831 89
imp 11328 802
imp 15832 15833
imp 123 7826
imp 15337 15835
all 15836
spec 140 17 2269
spec 15837 70 15838
spec 15834 5 15839
= 143 1267
imp 15841 89
all 15842
imp 15843 89
imp 250 15844
spec 474 17 2269
spec 15845 1 15846
mp 250 15847 12012
mp 15828 15840 15848
imp 14373 11328
spec 125 70 2269
spec 15850 5 15851
mp 1121 15852 2269
mp 15824 15849 15853
intro 15854
= 163 453
subst 15856 1 0 2269 12357
subst 14373 13430 0 13443 15857
subst 1347 70 0 15858 14386
mp 296 2269 15859
intro 15860
mp 207 15855 15861
mp 132 2269 15862
intro 15863
gen 15864
mp 1123 2269 15865
intro 15866
dne 15867
intro 15868
intro 15869
gen 15870
gen 15871
mp 1128 15820 15872
intro 15873
* 1741 5
s 15875
= 353 15876
imp 15877 89
all 15878
imp 15879 89
* 1 15876
+ 15881 127
= 17 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15880 15887
imp 15888 89
= 353 1972
imp 15890 89
all 15891
imp 15892 89
imp 15893 1098
all 15894
all 15895
all 15896
imp 15897 89
imp 15889 15898
imp 15899 89
imp 15900 89
imp 352 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
imp 1117 15912
all 15913
= 353 339
imp 15915 89
all 15916
imp 15917 89
+ 344 127
= 17 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 15918 15924
imp 15925 89
imp 4794 206
= 7 941
imp 15928 89
all 15929
imp 15930 89
+ 14759 1
= 15932 1760
imp 15933 89
imp 15931 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
imp 1665 15939
imp 15940 89
imp 15927 15941
imp 15942 89
imp 15943 419
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 389 15948
imp 373 15949
imp 357 15950
all 15951
all 15952
all 15953
imp 15954 89
imp 15926 15955
imp 15956 89
imp 15957 89
imp 352 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
ind 1117
spec 15967 0 2269
= 15932 406
imp 15972 89
imp 15931 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 1665 15978
imp 15979 89
imp 15927 15980
imp 15981 89
imp 15982 419
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 389 15987
imp 373 15988
imp 357 15989
all 15990
all 15991
all 15992
imp 15993 89
imp 352 15994
imp 15995 89
imp 15996 89
imp 352 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
spec 443 5 2269
spec 16005 1 16006
mp 442 15971 16007
intro 16008
mp 15969 15970 16009
imp 1056 89
all 16011
imp 16012 89
imp 2890 206
= 11237 358
imp 16015 89
imp 11225 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 11220 16021
imp 16022 89
imp 16014 16023
imp 16024 89
imp 16025 89
all 16026
= 281 1003
imp 16028 89
imp 280 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 328 16034
imp 16035 89
imp 324 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
* 6 17
spec 336 16042 2269
spec 16041 127 16043
* 10757 5
s 16045
= 353 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 127
= 17 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
= 353 2816
imp 16060 89
all 16061
imp 16062 89
imp 16063 2163
all 16064
all 16065
all 16066
imp 16067 89
imp 16059 16068
imp 16069 89
imp 16070 89
imp 352 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
s 3365
+ 16083 1
= 16084 1022
imp 16085 89
all 16086
imp 16087 89
+ 1027 3365
= 17 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16088 16094
imp 16095 89
imp 16096 1045
imp 16097 89
imp 16098 89
imp 352 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
spec 16080 8 2269
= 18 25
imp 16109 89
imp 1014 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
= 2988 2115
imp 16116 89
all 16117
imp 16118 89
+ 2120 364
= 17 16120
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 16119 16125
imp 16126 89
imp 16127 2168
imp 16128 89
imp 16129 89
imp 352 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 2801 206
= 13629 1772
imp 16140 89
imp 13628 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 13186 16146
imp 16147 89
imp 16139 16148
imp 16149 89
= 5 128
imp 16151 89
imp 16150 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 16079
imp 16138 16158
= 729 2937
imp 16160 89
all 16161
imp 16162 89
+ 2942 142
= 17 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16163 16169
imp 16170 89
imp 16171 3005
imp 16172 89
imp 16173 89
imp 352 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
= 404 10742
imp 16183 89
imp 402 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 397 16189
imp 16190 89
imp 392 16191
imp 16192 89
imp 16193 419
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
* 10812 5
s 16199
= 353 16200
imp 16201 89
all 16202
imp 16203 89
* 1 16200
+ 16205 127
= 17 16206
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 16204 16211
imp 16212 89
= 353 3585
imp 16214 89
all 16215
imp 16216 89
imp 16217 2295
all 16218
all 16219
all 16220
imp 16221 89
imp 16213 16222
imp 16223 89
imp 16224 89
imp 352 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16198 16233
imp 16182 16234
all 16235
imp 940 2393
all 16237
all 16238
all 16239
imp 16240 89
imp 936 16241
imp 16242 89
imp 16243 89
imp 352 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 1040 2393
all 16253
all 16254
all 16255
imp 16256 89
imp 1035 16257
imp 16258 89
imp 16259 89
imp 352 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 15948 16268
imp 16252 16269
all 16270
all 16271
= 2558 956
imp 16273 89
imp 2556 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 2551 16279
imp 16280 89
imp 2547 16281
imp 16282 89
imp 16283 419
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 389 16288
imp 373 16289
imp 940 16290
all 16291
all 16292
all 16293
imp 16294 89
imp 936 16295
imp 16296 89
imp 16297 89
imp 352 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
= 1079 1003
imp 16307 89
imp 1077 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 1073 16313
imp 16314 89
imp 1069 16315
imp 16316 89
imp 16317 419
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 1040 16290
all 16323
all 16324
all 16325
imp 16326 89
imp 1035 16327
imp 16328 89
imp 16329 89
imp 352 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16322 16338
imp 16306 16339
all 16340
all 16341
all 16342
spec 1062 142 2269
spec 16343 127 16344
spec 16272 17 16345
spec 16236 5 16346
spec 16159 8 16347
mp 990 16348 2269
= 8 8
imp 16350 89
imp 16025 16351
imp 16352 89
spec 16113 1 2269
mp 16025 2269 2269
refl 8
law 16356
mp 16350 16355 16357
intro 16358
mp 16353 16354 16359
intro 16360
mp 16115 16349 16361
mp 16107 16108 16362
intro 16363
mp 16082 2269 16364
intro 16365
gen 16366
mp 16027 16044 16367
intro 16368
dne 16369
mp 16013 2269 16370
intro 16371
gen 16372
mp 1116 2269 16373
intro 16374
dne 16375
intro 16376
gen 16377
mp 15914 16010 16378
gen 16379
gen 16380
mp 1120 15874 16381
intro 16382
= 729 16046
imp 16384 89
all 16385
imp 16386 89
+ 16051 142
= 17 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16387 16393
imp 16394 89
imp 16395 16068
imp 16396 89
imp 16397 89
imp 352 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
= 2988 16200
imp 16407 89
all 16408
imp 16409 89
+ 16205 364
= 17 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16410 16416
imp 16417 89
imp 16418 16222
imp 16419 89
imp 16420 89
imp 352 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
= 184 2816
imp 16430 89
all 16431
imp 16432 89
= 7 573
imp 16434 89
all 16435
imp 16436 89
* 1 573
+ 16438 5
= 681 16439
imp 16440 89
all 16441
imp 16442 89
imp 16443 89
imp 16437 16444
imp 16445 89
imp 16446 521
imp 16433 16447
all 16448
all 16449
imp 16450 89
imp 16418 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
s 1036
* 16459 5
s 16460
= 353 16461
imp 16462 89
all 16463
imp 16464 89
* 1 16461
+ 16466 127
= 17 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16465 16472
imp 16473 89
= 184 3585
imp 16475 89
all 16476
imp 16477 89
imp 696 521
imp 16478 16479
all 16480
all 16481
imp 16482 89
imp 16474 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
= 398 857
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 855 16496
imp 16497 89
imp 16498 521
imp 849 16499
all 16500
all 16501
imp 16502 89
imp 845 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
all 16511
all 16512
spec 880 5 2269
spec 16513 1 16514
spec 878 405 16515
spec 16491 17 16516
= 3370 16461
imp 16518 89
all 16519
imp 16520 89
+ 16466 681
= 17 16522
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
imp 16521 16527
imp 16528 89
= 353 3689
imp 16530 89
all 16531
imp 16532 89
imp 16533 2393
all 16534
all 16535
all 16536
imp 16537 89
imp 16529 16538
imp 16539 89
imp 16540 89
imp 352 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
s 2816
* 16550 5
s 16551
= 3502 16552
imp 16553 89
all 16554
imp 16555 89
* 1 16552
+ 16557 390
= 17 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16556 16563
imp 16564 89
= 353 3892
imp 16566 89
all 16567
imp 16568 89
imp 16569 2576
all 16570
all 16571
all 16572
imp 16573 89
imp 16565 16574
imp 16575 89
imp 16576 89
imp 352 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
= 127 345
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
imp 343 16590
imp 16591 89
= 127 16522
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16521 16597
imp 16598 89
= 681 366
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 363 16604
imp 16605 89
= 681 382
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 380 16611
imp 16612 89
imp 16613 1897
imp 16606 16614
imp 16533 16615
all 16616
all 16617
all 16618
imp 16619 89
imp 16599 16620
imp 16621 89
imp 16622 89
imp 16592 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
spec 16583 5 2269
spec 16626 1 2269
= 246 1972
imp 16631 89
all 16632
imp 16633 89
= 246 1036
imp 16635 89
all 16636
imp 16637 89
= 7 3403
imp 16639 89
all 16640
imp 16641 89
+ 3408 5
= 364 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
= 7 3418
imp 16651 89
all 16652
imp 16653 89
+ 3423 5
= 127 16655
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16654 16660
imp 16661 89
imp 16650 16662
imp 16638 16663
spec 16449 0 2269
spec 16664 0 16665
spec 256 681 2269
mp 16634 16666 16667
mp 1863 16668 2269
mp 352 2269 16669
mp 16418 2269 2269
= 17 398
imp 16672 89
= 729 944
imp 16674 89
all 16675
imp 16676 89
s 406
= 353 16678
imp 16679 89
all 16680
imp 16681 89
* 1 16678
+ 16683 127
= 393 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16682 16689
imp 16690 89
* 1741 390
s 16692
= 7 16693
imp 16694 89
all 16695
imp 16696 89
* 1 16693
+ 16698 5
= 393 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16697 16704
imp 16705 89
= 1880 8383
imp 16707 89
imp 1878 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 1873 16713
imp 16714 89
imp 1869 16715
imp 16716 89
imp 16717 16152
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16706 16722
imp 16691 16723
imp 16677 16724
= 2988 949
imp 16726 89
all 16727
imp 16728 89
* 730 393
s 16730
= 184 16731
imp 16732 89
all 16733
imp 16734 89
* 1 16731
+ 16736 17
= 398 16737
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
imp 16735 16742
imp 16743 89
* 1020 393
s 16745
= 7 16746
imp 16747 89
all 16748
imp 16749 89
* 1 16746
+ 16751 5
= 398 16752
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
imp 16750 16757
imp 16758 89
* 2113 1711
= 2558 16760
imp 16761 89
imp 2556 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 2551 16767
imp 16768 89
imp 2547 16769
imp 16770 89
imp 16771 419
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16759 16776
imp 16744 16777
imp 16729 16778
all 16779
imp 3750 2724
imp 3735 16781
imp 3594 16782
all 16783
all 16784
spec 16785 17 2269
spec 16780 5 16786
spec 16725 1 16787
mp 1673 16788 2269
= 184 3892
imp 16790 89
all 16791
imp 16792 89
imp 16793 897
all 16794
all 16795
= 184 4089
imp 16797 89
all 16798
imp 16799 89
* 183 398
s 16801
= 7 16802
imp 16803 89
all 16804
imp 16805 89
* 1 16802
+ 16807 5
= 941 16808
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 16806 16813
imp 16814 89
imp 16815 864
imp 16800 16816
all 16817
all 16818
= 729 3689
imp 16820 89
all 16821
imp 16822 89
s 1003
= 7 16824
imp 16825 89
all 16826
imp 16827 89
* 1 16824
+ 16829 5
= 681 16830
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16828 16835
imp 16836 89
= 7 16678
imp 16838 89
all 16839
imp 16840 89
+ 16683 5
= 393 16842
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 16841 16847
imp 16848 89
imp 16837 16849
imp 16823 16850
imp 16819 16851
= 184 4263
imp 16853 89
all 16854
imp 16855 89
imp 8056 896
imp 16856 16857
all 16858
all 16859
imp 696 896
imp 16793 16861
imp 16860 16862
all 16863
* 183 944
s 16865
= 7 16866
imp 16867 89
all 16868
imp 16869 89
* 1 16866
+ 16871 5
= 949 16872
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
imp 16870 16877
imp 16878 89
imp 16879 16815
imp 680 16880
all 16881
all 16882
imp 864 16815
imp 904 16884
imp 16883 16885
all 16886
all 16887
= 944 689
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 687 16893
imp 16894 89
imp 9531 16895
imp 680 16896
all 16897
all 16898
= 398 810
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 808 16904
imp 16905 89
imp 16906 8056
imp 904 16907
imp 16899 16908
all 16909
all 16910
all 16911
* 183 1706
s 16913
= 7 16914
imp 16915 89
all 16916
imp 16917 89
* 1 16914
+ 16919 5
= 1711 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
imp 16927 696
imp 680 16928
all 16929
all 16930
imp 911 16879
imp 904 16932
imp 16931 16933
all 16934
all 16935
all 16936
all 16937
= 1874 889
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 887 16943
imp 16944 89
imp 16945 696
imp 680 16946
all 16947
all 16948
= 1706 689
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 687 16954
imp 16955 89
imp 911 16956
imp 904 16957
imp 16949 16958
all 16959
all 16960
all 16961
all 16962
all 16963
spec 920 681 2269
spec 16964 364 16965
spec 16938 142 16966
spec 16912 127 16967
spec 16888 2816 16968
spec 16864 17 16969
spec 16852 5 16970
mp 16796 16971 2269
= 4818 3585
imp 16973 89
all 16974
imp 16975 89
imp 4828 12059
imp 16677 16977
= 2988 17
imp 16979 89
all 16980
imp 16981 89
imp 123 10576
imp 16982 16983
all 16984
spec 140 183 2269
spec 16985 398 16986
spec 16978 2816 16987
mp 1673 16988 2269
spec 117 398 2269
mp 16976 16989 16990
mp 16217 16972 16991
mp 373 16992 2269
mp 1918 16789 16993
+ 374 1
= 16995 3585
imp 16996 89
all 16997
imp 16998 89
+ 1741 1
= 17000 3689
imp 17001 89
all 17002
imp 17003 89
= 7 1743
imp 17005 89
all 17006
imp 17007 89
+ 1748 5
= 681 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 17008 17014
imp 17015 89
imp 17016 16706
imp 17004 17017
imp 16819 17018
spec 16864 183 16969
spec 17019 1 17020
mp 16796 17021 2269
= 17000 6
imp 17023 89
all 17024
imp 17025 89
imp 12059 17026
spec 190 183 2269
spec 17027 398 17028
mp 1673 17029 2269
mp 16999 17022 17030
mp 389 17031 2269
mp 1933 16994 17032
intro 17033
imp 13614 12059
imp 802 17035
spec 225 17 2269
spec 17036 398 17037
imp 13793 802
spec 467 17 2269
spec 17039 398 17040
mp 16217 17041 2269
mp 7289 17038 17042
mp 16673 17043 2269
mp 1673 17034 17044
mp 1734 2269 17045
intro 17046
* 3585 142
s 17048
= 184 17049
imp 17050 89
all 17051
imp 17052 89
* 1 17049
+ 17054 17
= 364 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17053 17060
imp 17061 89
= 1880 16913
imp 17063 89
imp 1878 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 1873 17069
imp 17070 89
imp 1869 17071
imp 17072 89
= 17 128
imp 17074 89
imp 17073 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
subst 1144 17 398 2269 7485
* 3892 1706
= 1880 17082
imp 17083 89
imp 1878 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 1873 17089
imp 17090 89
imp 1869 17091
imp 17092 89
imp 17093 16152
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
s 3585
* 17099 142
s 17100
= 7 17101
imp 17102 89
all 17103
imp 17104 89
* 1 17101
+ 17106 5
= 364 17107
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17105 17112
imp 17113 89
= 1829 17101
imp 17115 89
all 17116
imp 17117 89
+ 17106 393
= 364 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17118 17124
imp 17125 89
s 3689
* 17127 364
s 17128
= 3397 17129
imp 17130 89
all 17131
imp 17132 89
* 1 17129
+ 17134 398
= 681 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17133 17140
imp 17141 89
= 7 17129
imp 17143 89
all 17144
imp 17145 89
+ 17134 5
= 681 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 17146 17152
imp 17153 89
= 393 1
imp 17154 17155
imp 17142 17156
s 3892
* 17158 681
s 17159
= 184 17160
imp 17161 89
all 17162
imp 17163 89
* 1 17160
+ 17165 17
= 390 17166
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 17164 17171
imp 17172 89
= 7 17160
imp 17174 89
all 17175
imp 17176 89
+ 17165 5
= 390 17178
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 17177 17183
imp 17184 89
imp 17185 119
imp 17173 17186
all 17187
imp 7375 119
imp 3446 17189
all 17190
all 17191
= 398 366
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 363 17197
imp 17198 89
= 398 784
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 783 17204
imp 17205 89
imp 17206 119
imp 17199 17207
all 17208
all 17209
all 17210
spec 797 142 2269
spec 17211 127 17212
spec 17192 2816 17213
spec 17188 390 17214
spec 17157 1 17215
mp 17126 17216 2269
* 8073 364
s 17218
= 184 17219
imp 17220 89
all 17221
imp 17222 89
* 1 17219
+ 17224 17
= 681 17225
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
imp 17223 17230
imp 17231 89
subst 17232 17 398 2269 2269
mp 17114 17217 17233
= 398 8
imp 17235 89
imp 17093 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
= 3397 17049
imp 17242 89
all 17243
imp 17244 89
+ 17054 398
= 364 17246
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 17245 17251
imp 17252 89
* 3689 364
s 17254
= 3586 17255
imp 17256 89
all 17257
imp 17258 89
* 1 17255
+ 17260 941
= 681 17261
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 17259 17266
imp 17267 89
= 7 17255
imp 17269 89
all 17270
imp 17271 89
+ 17260 5
= 681 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 17272 17278
imp 17279 89
= 398 1
imp 17280 17281
imp 17268 17282
* 3892 681
s 17284
= 184 17285
imp 17286 89
all 17287
imp 17288 89
* 1 17285
+ 17290 17
= 390 17291
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
imp 17289 17296
imp 17297 89
= 7 17285
imp 17299 89
all 17300
imp 17301 89
+ 17290 5
= 390 17303
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 17302 17308
imp 17309 89
imp 17310 119
imp 17298 17311
all 17312
spec 17192 398 17213
spec 17313 393 17314
spec 17283 5 17315
* 3585 681
s 17317
= 3397 17318
imp 17319 89
all 17320
imp 17321 89
* 1 17318
+ 17323 398
= 390 17324
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 17322 17329
imp 17330 89
= 3586 3585
imp 17332 89
all 17333
imp 17334 89
= 3690 3689
imp 17336 89
all 17337
imp 17338 89
* 3689 390
s 17340
= 7 17341
imp 17342 89
all 17343
imp 17344 89
* 1 17341
+ 17346 5
= 393 17347
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
imp 17345 17352
imp 17353 89
imp 17354 17280
imp 17339 17355
spec 16795 398 2269
spec 17356 393 17357
spec 107 2816 2269
mp 17335 17358 17359
mp 17331 17360 2269
mp 17253 17316 17361
mp 17062 17362 2269
subst 17241 393 5 17363 2269
subst 17098 390 1 17234 17364
subst 17080 398 17 17081 17365
intro 17366
s 7940
= 353 17368
imp 17369 89
all 17370
imp 17371 89
* 1 17368
+ 17373 127
= 681 17374
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 17372 17379
imp 17380 89
subst 17381 17 398 2269 2269
mp 17062 17367 17382
mp 1734 2269 17383
intro 17384
mp 16673 17047 17385
intro 17386
dne 17387
intro 17388
intro 17389
intro 17390
gen 17391
gen 17392
gen 17393
mp 16221 16671 17394
intro 17395
mp 16420 16670 17396
intro 17397
mp 16423 16630 17398
intro 17399
mp 16628 16629 17400
intro 17401
intro 17402
mp 16450 2269 2269
intro 17404
intro 17405
mp 16452 2269 17406
intro 17407
dne 17408
mp 16450 17403 17409
intro 17410
intro 16671
intro 17412
mp 16452 2269 17413
intro 17414
dne 17415
mp 16418 17411 17416
intro 17417
mp 16453 17418 2269
mp 16585 2269 17419
intro 17420
gen 17421
mp 16455 2269 17422
intro 17423
dne 17424
mp 16549 2269 17425
intro 17426
gen 17427
mp 16458 16517 17428
intro 17429
dne 17430
intro 17431
mp 978 2269 2269
intro 17433
intro 17434
mp 980 2269 17435
intro 17436
dne 17437
mp 978 17432 17438
intro 17439
mp 936 2269 2269
intro 17441
intro 17442
mp 980 2269 17443
intro 17444
dne 17445
mp 936 17440 17446
intro 17447
mp 981 2269 2269
intro 17449
intro 17450
mp 983 2269 17451
intro 17452
dne 17453
mp 981 17448 17454
intro 17455
mp 983 2269 6670
intro 17457
dne 17458
mp 352 17456 17459
intro 17460
mp 984 17461 2269
mp 16429 2269 17462
intro 17463
gen 17464
mp 986 2269 17465
intro 17466
dne 17467
mp 16406 2269 17468
intro 17469
gen 17470
mp 989 2269 17471
intro 17472
dne 17473
intro 17474
intro 17475
gen 17476
gen 17477
gen 17478
gen 17479
gen 17480
mp 1063 16383 17481
intro 17482
imp 7375 89
all 17484
imp 896 89
all 17486
imp 17487 89
= 941 514
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 503 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
all 17498
spec 531 681 2269
spec 17499 364 17500
spec 17488 5 17501
= 7 1765
imp 17503 89
all 17504
imp 17505 89
* 1 1765
+ 17507 5
= 398 17508
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
imp 17506 17513
imp 17514 89
= 7 576
imp 17516 89
all 17517
imp 17518 89
+ 3472 5
= 681 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
imp 17519 17525
imp 17526 89
* 405 681
s 17528
= 184 17529
imp 17530 89
all 17531
imp 17532 89
* 1 17529
+ 17534 17
= 390 17535
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 17533 17540
imp 17541 89
= 7 17529
imp 17543 89
all 17544
imp 17545 89
+ 17534 5
= 390 17547
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 17546 17552
imp 17553 89
imp 17554 119
imp 17542 17555
* 730 390
s 17557
= 184 17558
imp 17559 89
all 17560
imp 17561 89
* 1 17558
+ 17563 17
= 393 17564
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 17562 17569
imp 17570 89
= 7 17558
imp 17572 89
all 17573
imp 17574 89
+ 17563 5
= 393 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 17575 17581
imp 17582 89
imp 17583 119
imp 17571 17584
all 17585
imp 7436 119
imp 1688 17587
all 17588
all 17589
= 941 366
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 363 17595
imp 17596 89
= 941 784
imp 17598 89
all 17599
imp 17600 89
imp 17601 89
imp 783 17602
imp 17603 89
imp 17604 119
imp 17597 17605
all 17606
all 17607
all 17608
spec 797 364 2269
spec 17609 142 17610
spec 17590 17 17611
spec 17586 1 17612
spec 17556 5 17613
= 353 142
imp 17615 89
all 17616
imp 17617 89
= 729 364
imp 17619 89
all 17620
imp 17621 89
imp 17515 17554
imp 17622 17623
imp 849 16816
all 17625
spec 17626 17 2269
spec 17624 1 17627
mp 17618 17628 2269
mp 7375 17629 2269
mp 17527 17614 17630
mp 3480 17631 2269
subst 17515 1 5 17632 2269
mp 3446 2269 17633
intro 17634
gen 17635
mp 17485 17502 17636
intro 17637
dne 17638
intro 17639
intro 17640
intro 17641
gen 17642
gen 17643
gen 17644
gen 17645
gen 17646
gen 17647
gen 17648
mp 921 17483 17649
intro 17650
imp 556 483
imp 250 17652
all 17653
+ 364 17
+ 17655 1
= 17656 5
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17654 17661
imp 17662 89
imp 17663 89
imp 250 17664
imp 17665 89
imp 17666 89
all 17667
+ 681 127
+ 17669 1
= 17670 5
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 486 17675
imp 17676 89
imp 17677 89
imp 250 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
spec 496 128 2269
spec 17683 5 17684
imp 896 521
imp 13190 17686
all 17687
all 17688
imp 17689 89
imp 936 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 864 817
imp 849 17699
all 17700
all 17701
imp 17702 89
all 17703
imp 7830 483
imp 250 17705
all 17706
imp 896 817
imp 13190 17708
all 17709
all 17710
imp 17711 89
all 17712
imp 17713 89
imp 13812 17714
imp 17707 17715
imp 250 17716
= 5432 5
imp 17718 89
all 17719
imp 17720 89
imp 16815 817
imp 680 17722
all 17723
all 17724
imp 17725 89
all 17726
imp 17727 89
imp 17721 17728
imp 486 17729
imp 250 17730
all 17731
= 5218 5
imp 17733 89
all 17734
imp 17735 89
imp 16895 817
imp 680 17737
all 17738
all 17739
imp 17740 89
all 17741
imp 17742 89
imp 17736 17743
imp 486 17744
imp 250 17745
all 17746
all 17747
spec 830 142 2269
spec 17748 127 17749
spec 17732 17 17750
spec 17717 1 17751
mp 250 17752 2269
mp 17654 17753 2269
= 6812 17655
imp 17755 89
all 17756
imp 17757 89
= 3549 17669
imp 17759 89
all 17760
imp 17761 89
imp 17674 13812
imp 17762 17763
= 5432 17
imp 17765 89
all 17766
imp 17767 89
imp 123 17721
imp 17768 17769
all 17770
spec 140 142 2269
spec 17771 8852 17772
spec 17764 1 17773
= 8852 8852
spec 17756 5 2269
refl 8852
law 17777
mp 17775 17776 17778
intro 17779
mp 17758 17774 17780
mp 17660 17781 2269
mp 7826 17754 17782
= 184 393
imp 17784 89
all 17785
imp 17786 89
imp 16815 521
imp 17787 17788
all 17789
all 17790
imp 17791 89
imp 16127 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
s 6854
= 729 17801
imp 17802 89
all 17803
imp 17804 89
* 1 17801
+ 17806 142
= 5 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17805 17812
imp 17813 89
= 142 16439
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 16437 17819
imp 17820 89
= 127 16439
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 16437 17826
imp 17827 89
imp 17821 17828
imp 13190 17829
all 17830
all 17831
imp 17832 89
imp 17814 17833
imp 17834 89
imp 17835 89
all 17836
imp 7830 608
imp 250 17838
all 17839
imp 13816 666
imp 250 17841
all 17842
* 2113 142
s 17844
= 184 17845
imp 17846 89
all 17847
imp 17848 89
* 1 17845
+ 17850 17
= 5 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 17849 17856
imp 17857 89
= 364 689
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 687 17863
imp 17864 89
imp 17865 703
imp 17787 17866
all 17867
all 17868
imp 17869 89
imp 17858 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 479 17875
imp 17843 17876
imp 301 17877
imp 479 560
imp 250 17879
all 17880
= 5 3473
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 3471 17886
imp 17887 89
= 681 857
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 855 17893
imp 17894 89
= 127 857
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 855 17900
imp 17901 89
imp 17895 17902
imp 680 17903
all 17904
all 17905
imp 17906 89
imp 17888 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 556 17912
imp 17881 17913
imp 552 17914
all 17915
spec 719 1 2269
spec 718 5 17917
spec 17916 127 17918
spec 17878 17 17919
mp 328 17920 2269
mp 17840 17921 2269
= 17670 17
imp 17923 89
all 17924
imp 17925 89
= 128 17669
imp 17927 89
all 17928
imp 17929 89
+ 390 142
= 143 17931
imp 17932 89
all 17933
imp 17934 89
+ 17931 1
= 17936 5
imp 17937 89
all 17938
imp 17939 89
imp 17940 802
imp 17935 17941
spec 15837 17655 15838
spec 17942 5 17943
= 10178 17655
spec 17928 364 2269
spec 9413 364 9414
mp 17945 17946 17947
intro 17948
mp 17930 17944 17949
mp 17926 17950 2269
mp 132 17922 17951
= 3370 2937
imp 17953 89
all 17954
imp 17955 89
+ 2942 681
= 17 17957
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 17956 17962
imp 17963 89
= 184 398
imp 17965 89
all 17966
imp 17967 89
imp 8056 521
imp 17968 17969
all 17970
all 17971
imp 17972 89
imp 17964 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
spec 17979 1 2269
imp 896 17828
imp 13190 17983
all 17984
all 17985
imp 17986 89
imp 17814 17987
imp 17988 89
spec 17795 17 2269
mp 17814 2269 2269
= 364 7309
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 7308 17996
imp 17997 89
= 142 7309
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 7308 18003
imp 18004 89
imp 17998 18005
imp 940 18006
= 364 857
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 855 18012
imp 18013 89
imp 17895 18014
imp 17968 18015
all 18016
spec 18017 5 2269
spec 18007 1 18018
mp 13190 18019 2269
= 7 3722
imp 18021 89
all 18022
imp 18023 89
+ 3727 5
= 941 18025
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 18024 18030
imp 18031 89
imp 18032 17998
imp 940 18033
imp 8056 17895
imp 17968 18035
all 18036
spec 18037 5 2269
spec 18034 1 18038
mp 13190 18039 2269
mp 896 18040 2269
mp 17821 18020 18041
intro 18042
intro 18043
gen 18044
gen 18045
mp 17986 17991 18046
intro 18047
mp 17989 17990 18048
intro 18049
mp 17797 17982 18050
intro 18051
intro 18052
mp 17832 2269 2269
intro 18054
intro 18055
mp 17834 2269 18056
intro 18057
dne 18058
mp 17832 18053 18059
intro 18060
intro 17991
intro 18062
mp 17834 2269 18063
intro 18064
dne 18065
mp 17814 18061 18066
intro 18067
mp 17835 18068 2269
mp 17981 2269 18069
intro 18070
gen 18071
mp 17837 17952 18072
intro 18073
dne 18074
mp 17800 2269 18075
intro 18076
gen 18077
mp 17704 17783 18078
intro 18079
dne 18080
intro 18081
mp 17660 2269 2269
intro 18083
intro 18084
mp 17662 2269 18085
intro 18086
dne 18087
mp 17660 18082 18088
intro 18089
mp 17654 2269 2269
intro 18091
intro 18092
mp 17662 2269 18093
intro 18094
dne 18095
mp 17654 18090 18096
intro 18097
mp 17663 2269 2269
intro 18099
intro 18100
mp 17665 2269 18101
intro 18102
dne 18103
mp 17663 18098 18104
intro 18105
mp 250 2269 2269
intro 18107
intro 18108
mp 17665 2269 18109
intro 18110
dne 18111
mp 250 18106 18112
intro 18113
mp 17666 18114 2269
mp 17698 2269 18115
intro 18116
gen 18117
mp 17668 17685 18118
intro 18119
dne 18120
gen 18121
gen 18122
gen 18123
gen 18124
mp 881 17651 18125
intro 18126
imp 864 17828
imp 1390 18128
all 18129
all 18130
imp 18131 89
all 18132
imp 18133 89
imp 479 18134
all 18135
spec 18135 5 2269
mp 12972 18137 12994
intro 18138
= 184 405
imp 18140 89
all 18141
imp 18142 89
imp 18143 18128
all 18144
all 18145
imp 18146 89
all 18147
imp 18148 89
imp 280 18149
imp 18135 18150
all 18151
= 2 17
imp 18153 89
all 18154
imp 18155 89
= 184 0
imp 18157 89
all 18158
imp 18159 89
imp 18160 818
all 18161
all 18162
imp 18163 89
all 18164
imp 18165 89
imp 18156 18166
ind 18135
= 0 514
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
imp 503 18173
imp 18174 89
imp 16446 18175
imp 18160 18176
all 18177
all 18178
spec 18164 0 2269
imp 112 9247
imp 357 18181
spec 12062 0 12063
spec 18182 5 18183
mp 18160 18184 2269
spec 112 5 2269
mp 18156 18185 18186
mp 12048 12049 18187
intro 18188
dne 18189
intro 18190
intro 18191
gen 18192
gen 18193
mp 18179 18180 18194
intro 18195
intro 18196
mp 18167 18168 18197
mp 479 2269 2269
= 184 730
imp 18200 89
all 18201
imp 18202 89
imp 896 703
imp 18203 18204
all 18205
all 18206
imp 18207 89
all 18208
imp 18209 89
imp 7316 89
all 18211
spec 10684 5 10697
= 184 2113
imp 18214 89
all 18215
imp 18216 89
imp 16815 17902
imp 18217 18218
all 18219
all 18220
imp 18221 89
all 18222
imp 18223 89
= 184 16824
imp 18225 89
all 18226
imp 18227 89
+ 16829 17
= 5 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18228 18234
imp 18235 89
imp 18014 17902
imp 849 18237
all 18238
all 18239
imp 18240 89
imp 18236 18241
imp 18242 89
imp 18243 89
all 18244
imp 7830 1457
imp 250 18246
all 18247
= 184 1773
imp 18249 89
all 18250
imp 18251 89
+ 1778 17
= 5 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
= 681 889
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
imp 887 18265
imp 18266 89
= 127 889
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
imp 887 18272
imp 18273 89
imp 18267 18274
imp 13190 18275
all 18276
all 18277
imp 18278 89
imp 18260 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 7830 18284
imp 18248 18285
imp 11220 18286
imp 479 2062
imp 250 18288
all 18289
= 5 3439
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 3437 18295
imp 18296 89
= 390 16808
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 16806 18302
imp 18303 89
= 127 16808
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 16806 18309
imp 18310 89
imp 18304 18311
imp 680 18312
all 18313
all 18314
imp 18315 89
imp 18297 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 13816 18321
imp 18290 18322
imp 996 18323
all 18324
= 393 689
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 687 18330
imp 18331 89
imp 18332 703
imp 680 18333
all 18334
all 18335
imp 18336 89
imp 676 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 479 18342
imp 669 18343
imp 301 18344
all 18345
all 18346
spec 719 5 2269
spec 18347 127 18348
spec 18325 17 18349
spec 18287 1 18350
mp 552 18351 2269
= 8 390
imp 18353 89
all 18354
imp 18355 89
imp 18356 1457
imp 250 18357
spec 18358 1 2269
mp 250 18359 2269
= 143 681
imp 18361 89
all 18362
imp 18363 89
imp 7826 123
imp 9363 18365
spec 140 1 2269
spec 139 127 18367
spec 18366 364 18368
mp 556 18369 2269
mp 18364 18370 2269
mp 13816 18360 18371
intro 18372
intro 18373
gen 18374
mp 563 18352 18375
= 5432 142
imp 18377 89
all 18378
imp 18379 89
= 25 393
imp 18381 89
all 18382
imp 18383 89
imp 17736 123
imp 18384 18385
spec 139 681 18367
spec 18386 127 18387
= 8 393
imp 18389 89
all 18390
imp 18391 89
imp 16849 18392
= 8 398
imp 18394 89
all 18395
imp 18396 89
imp 896 18397
all 18398
= 8 941
imp 18400 89
all 18401
imp 18402 89
imp 17495 18403
all 18404
all 18405
spec 724 681 2269
spec 18406 364 18407
spec 18399 17 18408
spec 18393 1 18409
mp 7316 18410 2269
mp 18356 18388 18411
mp 18380 18412 2269
mp 556 18376 18413
= 184 1972
imp 18415 89
all 18416
imp 18417 89
imp 8056 18274
imp 18418 18419
all 18420
all 18421
imp 18422 89
all 18423
imp 18424 89
spec 18423 1 2269
= 5 364
imp 18427 89
= 681 7429
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 7428 18433
imp 18434 89
= 142 7429
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 7428 18440
imp 18441 89
imp 18435 18442
imp 1067 18443
= 364 16808
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 16806 18449
imp 18450 89
imp 18304 18451
imp 17787 18452
all 18453
spec 18454 5 2269
spec 18444 1 18455
mp 849 18456 2269
imp 7592 18435
imp 1067 18458
imp 16879 18304
imp 17787 18460
all 18461
spec 18462 5 2269
spec 18459 1 18463
mp 849 18464 2269
mp 16815 18465 2269
mp 18014 18457 18466
intro 18467
imp 1348 9247
imp 136 18469
spec 225 5 2269
spec 18470 364 18471
= 353 6
imp 18473 89
all 18474
imp 18475 89
imp 18476 136
spec 467 5 2269
spec 18477 364 18478
mp 18217 18479 2269
mp 10442 18472 18480
mp 18428 18481 2269
mp 849 18468 18482
mp 17902 2269 18483
intro 18484
= 142 7628
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
imp 7626 18490
imp 18491 89
subst 1163 5 364 2269 7490
* 2113 398
s 18494
= 7 18495
imp 18496 89
all 18497
imp 18498 89
* 1 18495
+ 18500 5
= 941 18501
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
imp 18499 18506
imp 18507 89
= 142 10954
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
imp 10953 18513
imp 18514 89
= 729 18495
imp 18516 89
all 18517
imp 18518 89
+ 18500 142
= 941 18520
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
imp 18519 18525
imp 18526 89
* 1972 941
s 18528
= 2988 18529
imp 18530 89
all 18531
imp 18532 89
* 1 18529
+ 18534 364
= 944 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 18533 18540
imp 18541 89
= 7 18529
imp 18543 89
all 18544
imp 18545 89
+ 18534 5
= 944 18547
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
imp 18546 18552
imp 18553 89
imp 18554 7831
imp 18542 18555
* 1036 944
s 18557
= 184 18558
imp 18559 89
all 18560
imp 18561 89
* 1 18558
+ 18563 17
= 949 18564
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 18562 18569
imp 18570 89
= 7 18558
imp 18572 89
all 18573
imp 18574 89
+ 18563 5
= 949 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 18575 18581
imp 18582 89
imp 18583 119
imp 18571 18584
all 18585
spec 7739 364 7760
spec 18586 127 18587
spec 18556 1 18588
mp 18527 18589 2269
mp 18508 18590 2269
subst 18515 127 1 18591 2269
intro 18592
= 184 7765
imp 18594 89
all 18595
imp 18596 89
+ 7770 17
= 944 18598
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 18597 18603
imp 18604 89
subst 2063 364 5 18493 10333
subst 18605 5 364 18606 2269
mp 18508 18593 18607
subst 18492 364 5 18493 18608
mp 17902 2269 18609
intro 18610
mp 18428 18485 18611
intro 18612
dne 18613
intro 18614
intro 18615
gen 18616
gen 18617
mp 18221 18426 18618
intro 18619
intro 18620
mp 18240 2269 2269
intro 18622
intro 18623
mp 18242 2269 18624
intro 18625
dne 18626
mp 18240 18621 18627
intro 18628
mp 18236 2269 2269
intro 18630
intro 18631
mp 18242 2269 18632
intro 18633
dne 18634
mp 18236 18629 18635
intro 18636
mp 18243 18637 2269
mp 18425 2269 18638
intro 18639
gen 18640
mp 18245 18414 18641
intro 18642
dne 18643
mp 18224 2269 18644
intro 18645
gen 18646
mp 18212 18213 18647
intro 18648
dne 18649
mp 18210 2269 18650
intro 18651
gen 18652
mp 18133 18199 18653
intro 18654
dne 18655
intro 18656
imp 201 123
imp 9239 18658
spec 139 208 18367
spec 18659 17 18660
spec 117 1 2269
mp 117 18661 18662
mp 280 18663 2269
mp 479 18657 18664
intro 18665
intro 18666
gen 18667
mp 18152 18198 18668
mp 18136 18139 18669
intro 18670
intro 18671
intro 18672
gen 18673
gen 18674
gen 18675
gen 18676
mp 831 18127 18677
intro 18678
+ 643 5
= 18680 364
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
imp 783 18685
imp 18686 89
+ 643 17
= 18688 364
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 363 18693
imp 18694 89
= 353 16824
imp 18696 89
all 18697
imp 18698 89
* 16824 1
+ 18700 127
= 18701 681
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 18699 18706
imp 18707 89
+ 18700 5
= 18709 681
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
imp 16828 18714
imp 18715 89
imp 18716 1347
imp 18708 18717
* 1773 1
+ 18719 17
= 18720 390
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18252 18725
imp 18726 89
+ 18719 5
= 18728 390
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 1777 18733
imp 18734 89
imp 18735 119
imp 18727 18736
all 18737
= 754 393
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
imp 753 18743
imp 18744 89
= 264 393
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
imp 262 18750
imp 18751 89
imp 18752 119
imp 18745 18753
all 18754
all 18755
spec 773 142 2269
spec 18756 498 18757
spec 18738 5 18758
spec 18718 1 18759
imp 16837 18716
* 683 1
+ 18762 5
= 18763 390
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 687 18768
imp 18769 89
imp 696 18770
all 18771
= 393 514
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
imp 503 18777
imp 18778 89
= 505 393
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 503 18784
imp 18785 89
imp 18779 18786
all 18787
all 18788
spec 778 142 2269
spec 18789 127 18790
spec 18772 17 18791
spec 18761 5 18792
mp 373 18793 2269
mp 18695 18760 18794
spec 18761 1 18792
mp 791 18796 2269
mp 18687 18795 18797
intro 18798
intro 18799
gen 18800
gen 18801
gen 18802
gen 18803
gen 18804
mp 798 18679 18805
intro 18806
mp 503 2269 2269
intro 18808
intro 18809
mp 520 2269 18810
intro 18811
dne 18812
mp 503 2269 18813
mp 518 2269 2269
intro 18815
intro 18816
mp 520 2269 18817
intro 18818
dne 18819
spec 18690 1 2269
* 359 5
+ 18822 17
= 18823 1
subst 9128 142 514 2269 9130
= 18823 42
= 643 365
spec 66 499 2269
spec 18827 1 18828
refl 505
law 18830
subst 18826 504 513 18829 18831
subst 18824 514 142 18825 18832
mp 506 18821 18833
intro 18834
mp 18692 2269 18835
intro 18836
gen 18837
mp 517 18820 18838
intro 18839
dne 18840
mp 509 18814 18841
intro 18842
intro 18843
gen 18844
gen 18845
gen 18846
gen 18847
mp 779 18807 18848
intro 18849
imp 740 89
all 18851
= 127 17
+ 735 17
= 736 18854
= 7097 8057
= 142 127
imp 18856 18857
spec 13934 17 13935
spec 18858 735 18859
* 730 17
+ 18861 142
= 18862 1
= 681 1
* 730 1
+ 18865 127
+ 18861 127
= 18866 18867
= 353 730
imp 18869 89
all 18870
imp 18871 89
= 729 2113
imp 18873 89
all 18874
imp 18875 89
+ 922 127
= 18877 681
+ 18865 142
= 18879 681
imp 18880 219
imp 18878 18881
imp 18876 18882
= 2988 1972
imp 18884 89
all 18885
imp 18886 89
+ 2114 142
= 18888 390
* 2113 1
+ 18890 364
= 18891 390
imp 18892 219
imp 18889 18893
imp 18887 18894
all 18895
= 3370 1036
imp 18897 89
all 18898
imp 18899 89
+ 2936 364
= 18901 393
* 1972 1
+ 18903 17
= 18904 393
imp 18905 219
imp 18902 18906
imp 18900 18907
all 18908
all 18909
= 729 2816
imp 18911 89
all 18912
imp 18913 89
+ 2905 127
= 18915 398
* 1036 1
+ 18917 17
= 18918 398
imp 18919 219
imp 18916 18920
imp 18914 18921
all 18922
all 18923
all 18924
all 13866
spec 748 364 2269
spec 18926 142 18927
spec 18925 17 18928
spec 18910 127 18929
spec 18896 1 18930
spec 18883 5 18931
mp 18872 18932 2269
mp 740 18933 2269
mp 737 18934 2269
mp 123 11191 18935
= 2988 2113
imp 18937 89
all 18938
imp 18939 89
= 18862 681
= 18866 681
imp 18942 479
imp 18941 18943
imp 18940 18944
= 3370 1972
imp 18946 89
all 18947
imp 18948 89
+ 2114 364
= 18950 390
+ 18890 142
= 18952 390
imp 18953 219
imp 18951 18954
imp 18949 18955
all 18956
= 3502 1036
imp 18958 89
all 18959
imp 18960 89
+ 2936 681
= 18962 393
imp 18963 18906
imp 18961 18964
all 18965
all 18966
spec 18925 127 18928
spec 18967 17 18968
spec 18957 5 18969
spec 18945 1 18970
mp 734 18971 2269
mp 737 18972 2269
mp 740 18973 2269
mp 219 18936 18974
subst 1163 5 1 18975 7490
subst 1552 1 5 18976 7494
refl 18854
law 18978
subst 18868 5 1 18977 18979
= 1 18877
refl 739
law 18982
subst 18981 739 364 2269 18983
subst 18864 739 18854 18980 18984
subst 18863 364 18854 18985 2269
mp 18855 18860 18986
mp 18853 2269 18987
intro 18988
gen 18989
mp 18852 2269 18990
intro 18991
dne 18992
mp 37 2269 18993
intro 18994
gen 18995
mp 757 2269 18996
intro 18997
dne 18998
intro 18999
mp 765 2269 2269
intro 19001
intro 19002
mp 767 2269 19003
intro 19004
dne 19005
mp 765 19000 19006
intro 19007
mp 262 2269 2269
intro 19009
intro 19010
mp 767 2269 19011
intro 19012
dne 19013
mp 262 19008 19014
intro 19015
mp 768 19016 2269
intro 19017
mp 758 2269 2269
intro 19019
intro 19020
mp 760 2269 19021
intro 19022
dne 19023
mp 758 19018 19024
intro 19025
mp 753 2269 2269
intro 19027
intro 19028
mp 760 2269 19029
intro 19030
dne 19031
mp 753 19026 19032
intro 19033
mp 761 19034 2269
intro 19035
intro 19036
gen 19037
gen 19038
gen 19039
gen 19040
mp 774 18850 19041
intro 19042
s 18862
+ 19044 1
= 19045 18862
imp 19046 89
all 19047
imp 19048 89
spec 196 736 2269
+ 18877 1
= 19051 18862
imp 19052 89
all 19053
imp 19054 89
= 19045 18877
imp 19056 89
all 19057
imp 19058 89
* 2113 127
+ 19060 364
s 19061
+ 19062 1
+ 7152 142
= 19063 19064
imp 19065 89
all 19066
imp 19067 89
+ 19064 1
= 19069 5
imp 19070 89
all 19071
imp 19072 89
= 19063 5
imp 19074 89
all 19075
imp 19076 89
imp 19073 19077
imp 19068 19078
* 1972 142
+ 19080 681
s 19081
+ 19082 1
= 19083 17
imp 19084 89
all 19085
imp 19086 89
= 19083 5
imp 19088 89
all 19089
imp 19090 89
imp 123 19091
imp 19087 19092
all 19093
s 736
spec 140 19095 2269
spec 19094 739 19096
spec 19079 736 19097
+ 18861 730
+ 19099 1
= 19100 18877
imp 19101 89
all 19102
imp 19103 89
= 19045 19099
imp 19105 89
all 19106
imp 19107 89
+ 19060 2113
= 19063 19109
imp 19110 89
all 19111
imp 19112 89
+ 19109 1
= 19114 5
imp 19115 89
all 19116
imp 19117 89
imp 19118 19077
imp 19113 19119
+ 735 405
spec 19094 19121 19096
spec 19120 739 19122
+ 18861 405
+ 19124 1
= 19125 19099
imp 19126 89
all 19127
imp 19128 89
= 19045 19124
imp 19130 89
all 19131
imp 19132 89
+ 19060 730
= 19063 19134
imp 19135 89
all 19136
imp 19137 89
+ 19134 1
= 19139 5
imp 19140 89
all 19141
imp 19142 89
imp 19143 19077
imp 19138 19144
+ 735 258
spec 19094 19146 19096
spec 19145 19121 19147
= 19095 19146
= 19044 1
imp 19150 19077
spec 125 19095 2269
spec 19151 19146 19152
= 1 19124
addS 735 127
law 19155
refl 19146
law 19157
subst 19154 19146 19095 19156 19158
mp 19149 19153 19159
mp 19133 19148 19160
+ 18861 1
= 19162 18861
imp 19163 89
all 19164
imp 19165 89
+ 19060 1
= 19167 19060
imp 19168 89
all 19169
imp 19170 89
+ 19060 5
= 19139 19172
imp 19173 89
all 19174
imp 19175 89
imp 10576 19176
imp 19171 19177
+ 19080 1
= 19179 19080
imp 19180 89
all 19181
imp 19182 89
+ 19080 17
+ 19184 1
+ 19080 5
= 19185 19186
imp 19187 89
all 19188
imp 19189 89
imp 123 19190
imp 19183 19191
all 19192
+ 1957 1
= 19194 127
imp 19195 89
all 19196
imp 19197 89
+ 1957 17
+ 19199 1
= 19200 150
imp 19201 89
all 19202
imp 19203 89
imp 123 19204
imp 19198 19205
all 19206
all 19207
spec 159 735 2269
spec 19208 735 19209
spec 19193 258 19210
spec 19178 405 19211
spec 107 735 2269
mp 19166 19212 19213
mp 734 19214 2269
mp 19129 19161 19215
mp 19108 19123 19216
+ 922 1
= 19218 18877
imp 19219 89
all 19220
imp 19221 89
= 19100 922
imp 19223 89
all 19224
imp 19225 89
= 19114 7152
imp 19227 89
all 19228
imp 19229 89
= 7153 5
imp 19231 89
all 19232
imp 19233 89
imp 19234 19118
imp 19230 19235
+ 19080 1972
+ 19237 1
= 19238 17
imp 19239 89
all 19240
imp 19241 89
= 19238 5
imp 19243 89
all 19244
imp 19245 89
imp 123 19246
imp 19242 19247
all 19248
spec 140 19121 2269
spec 19249 738 19250
spec 19236 739 19251
* 730 183
+ 19253 1
= 19254 922
imp 19255 89
all 19256
imp 19257 89
= 19100 19253
imp 19259 89
all 19260
imp 19261 89
* 2113 258
= 19114 19263
imp 19264 89
all 19265
imp 19266 89
+ 19263 1
= 19268 5
imp 19269 89
all 19270
imp 19271 89
imp 19272 19118
imp 19267 19273
* 405 6
spec 19249 19275 19250
spec 19274 738 19276
= 19121 19275
= 19099 1
imp 19279 19118
spec 125 19121 2269
spec 19280 19275 19281
= 1 19253
mulS 405 5
law 19284
refl 19275
law 19286
subst 19283 19275 19121 19285 19287
mp 19278 19282 19288
mp 19262 19277 19289
= 2988 730
imp 19291 89
all 19292
imp 19293 89
= 3370 2113
imp 19295 89
all 19296
imp 19297 89
= 19268 2114
imp 19299 89
all 19300
imp 19301 89
imp 9247 19302
imp 19298 19303
= 3502 1972
imp 19305 89
all 19306
imp 19307 89
= 7166 2936
imp 19309 89
all 19310
imp 19311 89
imp 123 19312
imp 19308 19313
all 19314
= 1829 127
imp 19316 89
all 19317
imp 19318 89
+ 3518 1
= 19320 163
imp 19321 89
all 19322
imp 19323 89
imp 123 19324
imp 19319 19325
all 19326
all 19327
spec 172 405 2269
spec 19328 405 19329
spec 19315 6 19330
spec 19304 1 19331
spec 107 405 2269
mp 19294 19332 19333
mp 201 19334 2269
mp 19258 19290 19335
mp 19226 19252 19336
= 739 739
spec 19220 17 2269
mp 19338 19339 18983
intro 19340
mp 19222 19337 19341
mp 19104 19217 19342
mp 19059 19098 19343
= 739 736
= 18877 1
imp 19346 19073
spec 125 739 2269
spec 19347 736 19348
= 1 18862
refl 736
law 19351
subst 19350 736 364 2269 19352
subst 19346 364 736 19353 2269
mp 19345 19349 19354
mp 19055 19344 19355
mp 19049 19050 19356
intro 19357
mp 201 19358 11518
intro 19359
dne 19360
intro 19361
intro 19362
intro 19363
gen 19364
gen 19365
gen 19366
gen 19367
gen 19368
gen 19369
mp 749 19043 19370
intro 19371
imp 1552 89
spec 225 1 2269
spec 224 5 19374
mp 219 19375 15538
imp 1347 136
spec 125 5 2269
spec 19377 1 19378
subst 1552 1 5 2269 7494
mp 119 19379 19380
mp 123 2269 19381
intro 19382
mp 19373 19376 19383
intro 19384
gen 19385
gen 19386
mp 728 19372 19387
intro 19388
+ 5 513
= 19390 142
spec 9361 513 2269
* 5 359
+ 17 19393
= 19394 1
spec 9165 513 9166
subst 19395 514 142 18825 19396
mp 19391 19392 19397
intro 19398
mp 9363 2269 19399
intro 19400
gen 19401
mp 517 18820 19402
intro 19403
dne 19404
intro 19405
gen 19406
gen 19407
gen 19408
gen 19409
mp 725 19389 19410
intro 19411
* 17368 1
* 16824 17
s 19414
= 19413 19415
imp 19416 89
all 19417
imp 19418 89
imp 305 19419
all 19420
imp 19421 89
all 19422
imp 219 560
imp 250 19424
all 19425
* 6 681
s 19427
* 19428 1
* 1905 17
s 19430
= 19429 19431
imp 19432 89
all 19433
imp 19434 89
imp 280 19435
all 19436
imp 19437 89
all 19438
imp 19439 89
imp 19426 19440
imp 552 19441
spec 628 17 2269
spec 19442 5 19443
mp 301 19444 2269
mp 669 19445 2269
+ 16829 127
= 5 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 18699 19452
imp 19453 89
imp 864 17902
imp 849 19455
all 19456
all 19457
imp 19458 89
imp 19454 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
s 18822
* 358 364
+ 19466 17
* 19465 19467
+ 364 19468
= 19469 366
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 363 19474
imp 19475 89
* 1773 127
s 19477
* 1772 390
+ 19479 142
* 19478 19480
+ 390 19481
= 19482 689
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 687 19487
imp 19488 89
imp 696 19489
imp 680 19490
all 19491
all 19492
imp 19493 89
imp 19476 19494
imp 19495 89
s 504
* 498 142
+ 19498 5
* 19497 19499
+ 142 19500
spec 19462 19501 2269
= 25 358
imp 19503 89
all 19504
imp 19505 89
imp 136 18476
spec 190 5 2269
spec 19507 498 19508
= 143 358
imp 19510 89
all 19511
imp 19512 89
imp 7826 136
imp 13808 19514
spec 9256 127 9257
spec 19515 498 19516
mp 12988 19517 2269
+ 3402 1
= 19519 358
imp 19520 89
all 19521
imp 19522 89
= 143 3402
imp 19524 89
all 19525
imp 19526 89
= 6812 1834
imp 19528 89
all 19529
imp 19530 89
+ 1834 1
= 19532 5
imp 19533 89
all 19534
imp 19535 89
imp 19536 7826
imp 19531 19537
= 3549 17
imp 19539 89
all 19540
imp 19541 89
imp 123 13812
imp 19542 19543
all 19544
spec 140 127 2269
spec 19545 1849 19546
spec 19538 498 19547
= 127 1849
spec 15418 1849 15419
= 1 3402
spec 56 127 2269
refl 1849
law 19553
subst 19551 1849 127 19552 19554
mp 19549 19550 19555
mp 19527 19548 19556
= 19532 735
imp 19558 89
all 19559
imp 19560 89
imp 7826 19561
imp 13769 19562
+ 3417 1
= 19564 922
imp 19565 89
all 19566
imp 19567 89
imp 123 19568
imp 10608 19569
all 19570
= 19564 163
imp 19572 89
all 19573
imp 19574 89
imp 123 19575
imp 301 19576
all 19577
all 19578
spec 172 51 2269
spec 19579 183 19580
spec 19571 127 19581
spec 19563 127 19582
spec 256 17 2269
mp 13765 19583 19584
spec 107 127 2269
mp 11354 19585 19586
mp 19523 19557 19587
mp 19513 19518 19588
mp 19506 19509 19589
mp 363 2269 19590
* 1 19499
+ 19592 142
* 19593 499
+ 19594 5
= 19501 19595
spec 19471 19593 2269
s 643
* 19598 19467
+ 364 19599
* 1 19467
+ 19601 364
* 19602 359
+ 19603 17
= 19600 19604
s 18700
* 1003 681
+ 19607 5
* 19606 19608
+ 681 19609
* 1 19608
+ 19611 681
* 19612 16824
+ 19613 5
= 19610 19614
all 19615
s 18719
* 1772 17
+ 19618 5
* 19617 19619
+ 17 19620
* 1 19619
+ 19622 17
* 19623 1773
+ 19624 5
= 19621 19625
all 19626
all 19627
spec 641 498 2269
spec 19628 142 19629
spec 19616 5 19630
spec 19605 1 19631
mp 19596 19597 19632
intro 19633
mp 19473 19591 19634
intro 19635
mp 19476 2269 19636
= 18762 19481
imp 19638 89
all 19639
imp 19640 89
* 3433 1
= 19642 5
imp 19643 89
all 19644
imp 19645 89
= 5837 3439
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
imp 3437 19651
imp 19652 89
imp 19646 19653
imp 3446 19654
+ 19607 127
* 19415 19656
= 184 1765
imp 19658 89
all 19659
imp 19660 89
+ 17507 17
= 398 19662
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 19661 19667
imp 19668 89
* 1765 1
= 19670 5
imp 19671 89
all 19672
imp 19673 89
= 5198 19662
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
imp 19661 19679
imp 19680 89
imp 19674 19681
imp 19669 19682
all 19683
* 3722 1
= 19685 5
imp 19686 89
all 19687
imp 19688 89
+ 941 5
= 19690 3728
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 3726 19695
imp 19696 89
imp 19689 19697
imp 3735 19698
all 19699
all 19700
= 944 366
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 363 19706
imp 19707 89
+ 944 5
= 19709 366
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 363 19714
imp 19715 89
imp 647 19716
imp 19708 19717
all 19718
all 19719
all 19720
spec 661 681 2269
spec 19721 364 19722
spec 19701 5 19723
spec 19684 1 19724
spec 19655 19657 19725
mp 696 19726 2269
= 18762 19478
imp 19728 89
all 19729
imp 19730 89
* 10743 142
s 19732
= 19642 19733
imp 19734 89
all 19735
imp 19736 89
* 19733 5
= 19642 19738
imp 19739 89
all 19740
imp 19741 89
imp 19737 19742
= 19670 17
imp 19744 89
all 19745
imp 19746 89
= 19670 69
imp 19748 89
all 19749
imp 19750 89
imp 19747 19751
all 19752
spec 464 17368 2269
spec 19753 19415 19754
spec 19743 19656 19755
* 6 390
s 19757
* 19758 1
= 19759 19733
imp 19760 89
all 19761
imp 19762 89
imp 11225 19763
spec 19764 5 2269
mp 680 19765 2269
mp 19731 19756 19766
mp 19641 19727 19767
intro 19768
intro 19769
gen 19770
gen 19771
mp 19493 19637 19772
intro 19773
mp 19496 19502 19774
intro 19775
mp 19464 2269 19776
intro 19777
gen 19778
mp 19423 19446 19779
intro 19780
dne 19781
intro 19782
intro 19783
intro 19784
gen 19785
gen 19786
gen 19787
gen 19788
mp 720 19412 19789
intro 19790
mp 363 2269 2269
intro 19792
intro 19793
mp 372 2269 19794
intro 19795
dne 19796
mp 363 2269 19797
mp 370 2269 2269
intro 19799
intro 19800
mp 372 2269 19801
intro 19802
dne 19803
= 8894 19447
imp 19805 89
all 19806
imp 19807 89
= 18700 17
imp 19809 89
all 19810
+ 1778 142
= 8935 19812
imp 19813 89
all 19814
imp 19815 89
* 8 16824
+ 19817 127
= 8894 19818
spec 19814 8 2269
* 18 1773
+ 19821 142
= 8057 19822
* 5 16824
+ 19824 127
refl 681
law 19826
subst 3086 681 19825 2269 19827
* 17 1773
+ 19829 142
+ 19830 1
= 19831 19822
* 1773 5
= 1 19833
refl 18700
law 19835
subst 19834 18700 17 2269 19836
subst 1144 17 18700 19837 7485
+ 19830 19833
= 19839 1
* 1 10882
* 5 10882
+ 8023 127
+ 19842 19843
+ 5 19844
+ 7965 19845
+ 19841 19846
+ 1 19847
= 1 19822
= 19822 1
+ 19842 8023
+ 5 19851
+ 7965 19852
+ 19841 19853
+ 1 19854
+ 19855 127
* 5 10937
* 17 10937
+ 19858 8193
+ 17 19859
+ 14592 19860
+ 19857 19861
+ 5 19862
+ 19863 142
= 19864 1
+ 19854 127
+ 1 19866
+ 19862 142
+ 5 19868
= 19869 8
= 19868 1
+ 19853 127
+ 19841 19872
+ 19861 142
+ 19857 19874
+ 19857 1
= 19875 19876
= 19874 1
+ 19852 127
+ 7965 19879
+ 19860 142
+ 14592 19881
+ 14592 1
= 19882 19883
= 19881 1
+ 19851 127
+ 5 19886
+ 19859 142
+ 17 19888
= 19889 25
+ 19859 1
+ 8193 1
+ 19858 19892
= 19891 19893
* 681 390
* 127 19895
+ 19896 5
+ 19897 1
+ 19896 8
= 19898 19899
all 19900
spec 23 19842 2269
spec 19901 8023 19902
spec 19894 127 19903
refl 19887
law 19905
subst 19890 19886 19844 19904 19906
+ 19860 1
+ 17 19891
= 19908 19909
spec 9219 19851 9220
spec 19910 127 19911
subst 19885 19887 19845 19907 19912
refl 19880
law 19914
subst 19884 19879 19845 19913 19915
+ 19861 1
+ 14592 19908
= 19917 19918
+ 14594 5
+ 19920 1
+ 14594 8
= 19921 19922
all 19923
spec 23 7965 2269
spec 19924 19852 19925
spec 19919 127 19926
subst 19878 19880 19846 19916 19927
refl 19873
law 19929
subst 19877 19872 19846 19928 19930
+ 19862 1
+ 19857 19917
= 19932 19933
* 17 19895
+ 19935 5
+ 19936 1
+ 19935 8
= 19937 19938
all 19939
spec 23 19841 2269
spec 19940 19853 19941
spec 19934 127 19942
subst 19871 19873 19847 19931 19943
refl 19867
law 19945
subst 19870 19866 19847 19944 19946
+ 19863 1
+ 5 19932
= 19948 19949
spec 23 1 2269
spec 22 19854 19951
spec 19950 127 19952
subst 19865 19867 19848 19947 19953
= 19822 7097
= 19821 1
+ 10882 364
+ 51 19957
* 13 19958
+ 10937 681
+ 51 19960
* 7937 19961
= 19962 1
+ 19841 7965
+ 1 19964
+ 19965 19852
+ 19857 14592
+ 5 19967
+ 19968 19860
= 19969 1
+ 19964 19852
+ 1 19971
+ 19967 19860
+ 5 19973
= 19974 8
+ 19967 1
+ 19857 19883
= 19976 19977
spec 19940 7965 19941
spec 19978 19852 19979
refl 19972
law 19981
subst 19975 19971 19854 19980 19982
+ 19968 1
+ 5 19976
= 19984 19985
spec 22 19964 19951
spec 19986 19852 19987
subst 19970 19972 19855 19983 19988
* 1 19958
* 5 19958
+ 19990 19991
* 5 19961
* 17 19961
+ 19993 19994
= 19995 1
+ 19965 19991
+ 19968 19994
= 19998 19984
= 19994 1
* 5 51
* 5 19957
+ 20001 20002
* 17 19960
+ 11688 20004
= 20005 1
+ 5 20002
+ 17 20004
= 20008 25
* 17 10938
+ 19858 70
= 20010 20011
* 127 8
+ 163 453
= 20013 20014
all 20015
spec 74 5 2269
spec 20016 10882 20017
spec 20012 364 20018
refl 20007
law 20020
subst 20009 20002 19851 20019 20021
+ 1 20004
= 20005 20023
spec 53 5 2269
refl 20003
law 20026
subst 20024 20001 5 20025 20027
subst 20006 20007 19852 20022 20028
* 17 246
+ 11688 70
= 20030 20031
spec 20016 51 20017
spec 20032 19957 20033
subst 20000 20003 19852 20029 20034
refl 19997
law 20036
subst 19999 19991 19852 20035 20037
+ 1 19994
= 19995 20039
= 19993 1
* 1 19957
+ 52 20042
* 5 19960
+ 20001 20044
= 20045 1
+ 1 20042
+ 5 20044
= 20048 8
* 5 10938
+ 19857 59
= 20050 20051
spec 74 1 2269
spec 73 10882 20053
spec 20052 364 20054
refl 20047
law 20056
subst 20049 20042 19964 20055 20057
+ 1 20044
= 20045 20059
spec 53 1 2269
refl 20043
law 20062
subst 20060 52 1 20061 20063
subst 20046 20047 19965 20058 20064
* 5 246
+ 20001 59
= 20066 20067
spec 73 51 20053
spec 20068 19957 20069
subst 20041 20043 19965 20065 20070
refl 19992
law 20072
subst 20040 19990 19965 20071 20073
subst 19996 19997 19966 20038 20074
* 7937 1
+ 59 70
= 20076 20077
spec 80 1 2269
spec 79 5 20079
spec 20078 19958 20080
subst 19963 19992 19966 20075 20081
subst 19963 19966 19855 19989 20082
* 13 16824
* 7937 1773
= 20085 20076
= 1773 1
+ 19957 51
+ 19960 51
= 20089 1
+ 10882 9195
+ 10937 246
+ 51 10938
= 20092 20093
+ 19895 8
+ 19895 1
+ 5 20096
= 20095 20097
all 20098
spec 34 10882 2269
spec 20099 51 20100
spec 20094 364 20101
+ 10882 9207
+ 10937 5431
= 20104 10938
refl 20103
law 20106
subst 20105 9207 9195 9211 20107
+ 19960 1
+ 10937 3549
= 20109 20110
+ 19895 5
+ 20112 1
= 20113 20095
all 20114
spec 23 10882 2269
spec 20115 364 20116
spec 20111 51 20117
subst 20090 20103 20091 20108 20118
subst 20090 20091 19958 20102 20119
s 19957
= 1 20089
+ 19957 0
s 20123
+ 19960 0
s 20125
= 20126 208
add0 19957
law 20128
refl 20124
law 20130
subst 20127 20123 19957 20129 20131
addS 19957 0
law 20133
subst 20090 20124 20121 20132 20134
refl 20088
law 20136
subst 20122 20088 20121 20135 20137
= 1773 208
= 1772 1
* 7068 364
* 9195 681
= 20142 1
+ 364 10882
spec 9146 10882 9147
+ 1834 10882
+ 3695 10937
= 20147 10939
spec 56 364 2269
refl 20146
law 20150
subst 20148 1834 364 20149 20151
* 9195 1
+ 55 1236
= 20153 20154
spec 5237 142 5238
spec 20155 364 20156
subst 20143 20146 20144 20152 20157
subst 20143 20144 19957 20145 20158
= 1772 8854
= 730 1
= 1 9207
= 9207 1
= 10917 208
add0 142
law 20165
refl 7107
law 20167
subst 20164 7106 142 20166 20168
addS 142 0
law 20170
subst 20163 7107 405 20169 20171
refl 7101
law 20173
subst 20162 7101 405 20172 20174
subst 20161 7101 7068 10356 20175
refl 1003
law 20177
subst 20160 405 7068 20176 20178
subst 20140 20141 19957 20159 20179
refl 16824
law 20181
subst 20139 1003 19957 20180 20182
subst 20087 20121 20088 20138 20183
subst 20087 20088 19958 20120 20184
refl 20084
law 20186
subst 20086 16824 19958 20185 20187
= 19821 1778
refl 19817
law 20190
subst 20189 8 13 15293 20191
subst 19956 20084 19959 20188 20192
subst 19956 19959 19855 20083 20193
refl 19818
law 20195
subst 19955 19817 19855 20194 20196
subst 19850 19856 19848 19954 20197
subst 19849 19818 19848 20198 20196
+ 19845 19965
+ 8193 142
+ 19858 20201
+ 17 20202
+ 20203 19968
= 20204 1
+ 7965 19844
+ 19841 20206
+ 1 20207
+ 5 20208
+ 14592 20202
+ 19857 20210
+ 5 20211
+ 17 20212
= 20213 1
+ 5 20207
+ 1 20215
+ 17 20211
+ 5 20217
= 20218 8
= 20217 1
+ 5 20206
+ 19841 20221
+ 17 20210
+ 19857 20223
= 20224 19876
+ 17 19883
+ 14592 25
= 20226 20227
spec 9203 7965 9204
spec 20228 19844 20229
refl 20222
law 20231
subst 20225 20221 19846 20230 20232
+ 17 19876
+ 19857 25
= 20234 20235
spec 9203 19841 9204
spec 20236 20206 20237
subst 20220 20222 19847 20233 20238
refl 20216
law 20240
subst 20219 20215 19847 20239 20241
spec 9203 1 9204
spec 32 20207 20243
subst 20214 20216 19848 20242 20244
+ 19844 19965
+ 5 20246
+ 20202 19968
+ 17 20248
= 20249 25
= 20248 1
+ 7965 19843
+ 19841 20252
+ 1 20253
+ 19842 20254
+ 14592 20201
+ 19857 20256
+ 5 20257
+ 19858 20258
= 20259 1
+ 19842 20253
+ 1 20261
+ 19858 20257
+ 5 20263
= 20264 8
= 20263 1
+ 19842 20252
+ 19841 20267
+ 19858 20256
+ 19857 20269
= 20270 19876
+ 19858 19883
+ 19858 1
+ 14592 20273
= 20272 20274
+ 19896 1
+ 5 20276
= 19899 20277
all 20278
spec 34 19842 2269
spec 20279 7965 20280
spec 20275 19843 20281
refl 20268
law 20283
subst 20271 20267 20206 20282 20284
+ 19858 19876
+ 19857 20273
= 20286 20287
spec 20279 19841 20280
spec 20288 20252 20289
subst 20266 20268 20207 20285 20290
refl 20262
law 20292
subst 20265 20261 20207 20291 20293
+ 19858 8
+ 5 20273
= 20295 20296
spec 20279 1 20280
spec 20297 20253 20298
subst 20260 20262 20208 20294 20299
+ 19843 19965
+ 19842 20301
+ 20201 19968
+ 19858 20303
= 20304 20273
= 20303 1
+ 7965 127
+ 19841 20307
+ 1 20308
+ 8023 20309
+ 14592 142
+ 19857 20311
+ 5 20312
+ 8193 20313
= 20314 1
+ 8023 20308
+ 1 20316
+ 8193 20312
+ 5 20318
= 20319 8
= 20318 1
+ 8023 20307
+ 19841 20322
+ 8193 20311
+ 19857 20324
= 20325 19876
+ 8193 19883
+ 14592 19892
= 20327 20328
+ 8281 8
+ 8281 1
+ 5 20331
= 20330 20332
all 20333
spec 34 8023 2269
spec 20334 7965 20335
spec 20329 127 20336
refl 20323
law 20338
subst 20326 20322 20252 20337 20339
+ 8193 19876
+ 19857 19892
= 20341 20342
spec 20334 19841 20335
spec 20343 20307 20344
subst 20321 20323 20253 20340 20345
refl 20317
law 20347
subst 20320 20316 20253 20346 20348
+ 8193 8
+ 5 19892
= 20350 20351
spec 20334 1 20335
spec 20352 20308 20353
subst 20315 20317 20254 20349 20354
+ 127 19965
+ 8023 20356
+ 142 19968
+ 8193 20358
= 20359 19892
= 20358 1
+ 127 19964
+ 1 20362
+ 142 19967
+ 5 20364
= 20365 8
= 20364 1
+ 127 7965
+ 19841 20368
+ 142 14592
+ 19857 20370
= 20371 19876
spec 7098 7965 7099
refl 20369
law 20374
subst 20372 20368 20307 20373 20375
+ 142 19876
+ 19857 143
= 20377 20378
+ 364 8
+ 5 6812
= 20380 20381
all 20382
spec 34 127 2269
spec 20383 19841 20384
spec 20379 7965 20385
subst 20367 20369 20308 20376 20386
refl 20363
law 20388
subst 20366 20362 20308 20387 20389
+ 142 8
+ 5 143
= 20391 20392
spec 20383 1 20384
spec 20393 19964 20394
subst 20361 20363 20309 20390 20395
refl 20357
law 20397
subst 20360 20356 20309 20396 20398
+ 20201 1
+ 8193 143
= 20400 20401
+ 8281 5
+ 20403 1
= 20404 20330
all 20405
spec 23 8023 2269
spec 20406 127 20407
spec 20402 19965 20408
subst 20306 20357 20310 20399 20409
subst 20306 20310 20254 20355 20410
refl 20302
law 20412
subst 20305 20301 20254 20411 20413
+ 20202 1
+ 19858 20400
= 20415 20416
spec 19901 19843 19902
spec 20417 19965 20418
subst 20251 20302 20255 20414 20419
subst 20251 20255 20208 20300 20420
refl 20247
law 20422
subst 20250 20246 20208 20421 20423
+ 20203 1
+ 17 20415
= 20425 20426
spec 9219 19844 9220
spec 20427 19965 20428
subst 20205 20247 20209 20424 20429
subst 20205 20209 19848 20245 20430
+ 19845 18700
+ 20203 19833
= 20433 20425
= 19833 1
* 19958 1
* 19961 5
= 20437 1
* 19957 1
+ 55 20439
* 19960 5
+ 338 20441
= 20442 1
+ 1 20439
+ 5 20441
= 20445 8
= 20441 1
+ 12774 1236
* 10937 5
+ 20449 1001
= 20450 1
+ 19841 1236
+ 19857 1001
= 20453 19876
spec 8855 1 8856
refl 20452
law 20456
subst 20454 1236 7965 20455 20457
= 20450 15558
= 20449 1
* 142 7965
* 364 14592
= 20462 1
* 6926 364
* 8023 1
* 5 1236
= 20465 20466
spec 85 142 12844
spec 20467 364 20468
* 1269 364
* 1234 681
= 20471 8854
refl 20470
law 20473
subst 20472 1269 6926 7968 20474
= 1 20471
spec 12942 1 12943
spec 12759 364 20477
subst 20476 20470 20461 20478 20474
subst 20463 20470 20464 20475 20479
subst 20463 20464 19841 20469 20480
* 364 1001
= 20482 1236
refl 12775
law 20484
subst 20483 1236 7965 20455 20485
* 10937 1
* 364 2070
= 20487 20488
spec 12942 364 12943
spec 20489 1 20490
subst 20460 12775 20461 20486 20491
subst 20460 20461 19841 20481 20492
refl 20448
law 20494
subst 20459 12774 19841 20493 20495
subst 20451 20452 19964 20458 20496
* 19960 1
+ 20487 2070
= 20498 20499
* 20112 1
* 19895 1
+ 20502 59
= 20501 20503
all 20504
spec 80 10882 2269
spec 20505 364 20506
spec 20500 1 20507
subst 20447 20448 19964 20497 20508
refl 20444
law 20510
subst 20446 20439 19964 20509 20511
+ 1 20441
= 20442 20513
spec 56 1 2269
refl 20440
law 20516
subst 20514 55 1 20515 20517
subst 20443 20444 19965 20512 20518
* 19961 1
+ 55 20498
= 20520 20521
spec 5237 19957 5238
spec 20522 1 20523
subst 20438 20440 19965 20519 20524
= 19833 64
subst 20526 16824 19958 20185 19836
subst 20435 20436 19965 20525 20527
refl 20432
law 20529
subst 20434 18700 19965 20528 20530
+ 1 19833
= 19839 20532
= 19830 1
= 19830 7097
= 19829 1
= 19829 70
refl 19824
law 20538
subst 20537 16824 19958 20185 20539
subst 20536 19991 19852 20035 20540
refl 19825
law 20542
subst 20535 19824 19852 20541 20543
subst 20534 19879 19845 19913 20544
+ 19825 18700
refl 20546
law 20547
subst 20533 19825 19845 20545 20548
subst 19840 20432 20200 20531 20549
subst 19840 20200 19848 20431 20550
subst 19840 19848 19818 20199 20551
subst 19832 18700 17 19838 20552
subst 19823 19825 681 19828 20553
mp 19819 19820 20554
intro 20555
mp 19816 2269 20556
intro 20557
gen 20558
mp 19811 2269 20559
intro 20560
dne 20561
mp 19808 2269 20562
intro 20563
gen 20564
mp 369 19804 20565
intro 20566
dne 20567
mp 652 19798 20568
intro 20569
intro 20570
intro 20571
gen 20572
gen 20573
gen 20574
gen 20575
gen 20576
mp 662 19791 20577
intro 20578
* 832 1332
+ 127 20580
= 20581 1
* 1 6914
* 127 127
* 17 20584
* 1 20585
+ 17 1477
+ 5 20587
+ 20586 20588
+ 12827 20589
+ 20583 20590
+ 64 20591
* 5 1332
+ 20593 127
* 20594 405
+ 20595 17
= 1 20596
= 20596 1
+ 20586 20587
+ 12827 20599
+ 20583 20600
+ 64 20601
+ 20602 5
* 5 1472
* 142 142
* 127 20605
* 5 20606
+ 127 12216
+ 20607 20608
+ 12730 20609
+ 20604 20610
+ 1573 20611
+ 20612 17
= 20613 1
+ 20601 5
+ 64 20615
+ 20611 17
+ 1573 20617
= 20618 11588
= 20617 1
+ 20600 5
+ 20583 20621
+ 20610 17
+ 20604 20623
+ 20604 1
= 20624 20625
= 20623 1
+ 20599 5
+ 12827 20628
+ 20609 17
+ 12730 20630
+ 12730 1
= 20631 20632
= 20630 1
+ 20587 5
+ 20586 20635
+ 20608 17
+ 20607 20637
+ 20607 1
= 20638 20639
= 20637 1
+ 5 1477
+ 17 20642
+ 127 25
= 20644 10974
all 20393
spec 34 17 2269
spec 20646 5 20647
spec 20645 1477 20648
+ 1477 5
+ 17 20650
+ 12216 17
+ 127 20652
= 20653 128
+ 12216 1
+ 1 12216
= 20655 20656
spec 15 1477 2269
spec 20657 5 20658
refl 20651
law 20660
subst 20654 20650 20642 20659 20661
+ 20608 1
+ 127 20655
= 20663 20664
= 15322 20391
all 20666
spec 23 17 2269
spec 20667 1477 20668
spec 20665 5 20669
subst 20641 20651 20643 20662 20670
subst 20641 20643 20588 20649 20671
refl 20636
law 20673
subst 20640 20635 20588 20672 20674
+ 20609 1
+ 20607 20663
= 20676 20677
* 364 364
* 142 20679
* 17 20680
+ 20681 5
+ 20682 1
+ 20681 8
= 20683 20684
all 20685
spec 23 20586 2269
spec 20686 20587 20687
spec 20678 5 20688
subst 20634 20636 20589 20675 20689
refl 20629
law 20691
subst 20633 20628 20589 20690 20692
+ 20610 1
+ 12730 20676
= 20694 20695
* 17 10882
+ 20697 5
+ 20698 1
+ 20697 8
= 20699 20700
all 20701
spec 23 12827 2269
spec 20702 20599 20703
spec 20696 5 20704
subst 20627 20629 20590 20693 20705
refl 20622
law 20707
subst 20626 20621 20590 20706 20708
+ 20611 1
+ 20604 20694
= 20710 20711
* 17 12421
+ 20713 5
+ 20714 1
+ 20713 8
= 20715 20716
all 20717
spec 23 20583 2269
spec 20718 20600 20719
spec 20712 5 20720
subst 20620 20622 20591 20709 20721
refl 20616
law 20723
subst 20619 20615 20591 20722 20724
+ 20612 1
+ 1573 20710
= 20726 20727
+ 20650 1
+ 1477 8
= 20729 20730
all 20731
spec 23 64 2269
spec 20732 20601 20733
spec 20728 5 20734
subst 20614 20616 20592 20725 20735
= 20596 42
= 20595 1
+ 12827 17
+ 64 20739
* 20740 7066
+ 12730 127
+ 1573 20742
* 20743 7068
= 20744 1
+ 64 20583
+ 20746 20600
+ 1573 20604
+ 20748 1
+ 1573 20625
= 20749 20750
spec 20732 20583 20733
spec 20751 20600 20752
* 64 7066
* 20739 7066
+ 20754 20755
* 1573 7068
* 20742 7068
+ 20757 20758
= 20759 1
+ 20746 20755
+ 20748 20758
= 20762 20749
= 20758 1
+ 12827 20586
+ 20765 20587
+ 12730 20607
+ 20767 1
+ 12730 20639
= 20768 20769
spec 20702 20586 20703
spec 20770 20587 20771
* 12827 7066
* 17 7066
+ 20773 20774
* 12730 7068
* 127 7068
+ 20776 20777
= 20778 1
+ 20765 20774
+ 20767 20777
= 20781 20768
= 20777 1
+ 11688 1477
+ 11690 12216
= 20785 20656
refl 20784
law 20787
subst 20786 11688 17 11699 20788
spec 11706 127 11712
subst 20783 20784 20587 20789 20790
refl 20780
law 20792
subst 20782 20774 20587 20791 20793
+ 1 20777
= 20778 20795
= 20776 1
* 12827 51
* 12827 127
+ 20798 20799
* 12730 51
* 12730 142
+ 20801 20802
= 20803 1
+ 12827 20799
+ 12730 20802
= 20806 20632
= 20802 1
* 1477 127
* 1 20809
* 12216 142
* 5 20811
= 20812 59
spec 12895 127 12896
refl 20810
law 20815
subst 20813 20809 20585 20814 20816
* 12730 1
* 5 12893
= 20818 20819
spec 85 1477 12844
spec 20820 127 20821
subst 20808 20810 20586 20817 20822
refl 20805
law 20824
subst 20807 20799 20586 20823 20825
+ 1 20802
= 20803 20827
spec 53 12827 2269
refl 20800
law 20830
subst 20828 20798 12827 20829 20831
subst 20804 20805 20765 20826 20832
* 12730 246
+ 20801 20818
= 20834 20835
* 20697 8
* 20697 5
* 20697 1
+ 20838 20839
= 20837 20840
all 20841
spec 74 12827 2269
spec 20842 51 20843
spec 20836 127 20844
subst 20797 20800 20765 20833 20845
refl 20775
law 20847
subst 20796 20773 20765 20846 20848
subst 20779 20780 20766 20794 20849
* 20742 1
+ 20818 453
= 20851 20852
* 20698 1
+ 20839 59
= 20854 20855
all 20856
spec 80 12827 2269
spec 20857 17 20858
spec 20853 7066 20859
subst 20764 20775 20766 20850 20860
subst 20764 20766 20600 20772 20861
refl 20761
law 20863
subst 20763 20755 20600 20862 20864
+ 1 20758
= 20759 20866
= 20757 1
* 64 51
* 64 127
+ 20869 20870
* 1573 51
* 1573 142
+ 20872 20873
= 20874 1
+ 64 20870
+ 1573 20873
= 20877 11588
* 1573 1
* 5 70
= 20879 20880
spec 85 5 12844
spec 20881 127 20882
refl 20876
law 20884
subst 20878 20870 20583 20883 20885
+ 1 20873
= 20874 20887
spec 53 64 2269
refl 20871
law 20890
subst 20888 20869 64 20889 20891
subst 20875 20876 20746 20886 20892
* 1573 246
+ 20872 20879
= 20894 20895
* 1477 8
* 1477 5
+ 20898 12865
= 20897 20899
all 20900
spec 74 64 2269
spec 20901 51 20902
spec 20896 127 20903
subst 20868 20871 20746 20893 20904
refl 20756
law 20906
subst 20867 20754 20746 20905 20907
subst 20760 20761 20747 20865 20908
* 20743 1
+ 20879 20851
= 20910 20911
* 20650 1
+ 12865 59
= 20913 20914
all 20915
spec 80 64 2269
spec 20916 20739 20917
spec 20912 7066 20918
subst 20745 20756 20747 20909 20919
subst 20745 20747 20602 20753 20920
* 20740 258
* 20743 405
= 20923 20910
refl 20922
law 20925
subst 20924 258 7066 7120 20926
* 1 405
= 20595 20928
= 20594 1
+ 64 12827
+ 20931 17
+ 1573 12730
+ 20933 1
+ 1573 20632
= 20934 20935
spec 20732 12827 20733
spec 20936 17 20937
= 20594 8057
= 20593 1
* 1 20642
* 5 25
+ 1573 59
= 20942 20943
spec 73 5 20053
spec 20944 1477 20945
= 20593 59
= 1332 1
= 1332 42
refl 631
law 20950
subst 20949 306 1477 12836 20951
subst 20948 20650 20642 20659 20952
refl 634
law 20954
subst 20947 631 20642 20953 20955
subst 20940 20941 20931 20946 20956
refl 635
law 20958
subst 20939 634 20931 20957 20959
subst 20930 20932 20740 20938 20960
refl 636
law 20962
subst 20929 635 20740 20961 20963
subst 20738 20922 20741 20927 20964
subst 20738 20741 20602 20921 20965
refl 637
law 20967
subst 20737 636 20602 20966 20968
subst 20598 20603 20592 20736 20969
subst 20597 637 20592 20970 20968
+ 20586 20642
+ 12827 20972
+ 20583 20973
+ 64 20974
+ 17 20975
+ 17 12216
+ 20607 20977
+ 12730 20978
+ 20604 20979
+ 1573 20980
+ 127 20981
= 20982 1
+ 17 20974
+ 64 20984
+ 127 20980
+ 1573 20986
= 20987 11588
= 20986 1
+ 17 20973
+ 20583 20990
+ 127 20979
+ 20604 20992
= 20993 20625
= 20992 1
+ 17 20972
+ 12827 20996
+ 127 20978
+ 12730 20998
= 20999 20632
= 20998 1
+ 20586 20643
+ 127 20977
+ 20607 21003
= 21004 20639
refl 21002
law 21006
subst 21005 20643 20588 20649 21007
+ 127 20639
+ 20607 128
= 21009 21010
spec 20646 20586 20647
spec 21011 20642 21012
subst 21001 21002 20589 21008 21013
refl 20997
law 21015
subst 21000 20996 20589 21014 21016
+ 127 20632
+ 12730 128
= 21018 21019
spec 20646 12827 20647
spec 21020 20972 21021
subst 20995 20997 20590 21017 21022
refl 20991
law 21024
subst 20994 20990 20590 21023 21025
+ 127 20625
+ 20604 128
= 21027 21028
spec 20646 20583 20647
spec 21029 20973 21030
subst 20989 20991 20591 21026 21031
refl 20985
law 21033
subst 20988 20984 20591 21032 21034
+ 127 11588
+ 1573 128
= 21036 21037
spec 20646 64 20647
spec 21038 20974 21039
subst 20983 20985 20592 21035 21040
= 20581 128
= 20580 1
+ 1 1574
+ 51 21044
* 21045 20642
+ 5 9532
+ 51 21047
* 21048 20977
= 21049 1
+ 20583 20765
+ 64 21051
+ 20642 21052
+ 20604 20767
+ 1573 21054
+ 20977 21055
= 21056 1
+ 20586 1477
+ 12827 21058
+ 20583 21059
+ 64 21060
+ 5 21061
+ 20607 12216
+ 12730 21063
+ 20604 21064
+ 1573 21065
+ 17 21066
= 21067 1
+ 5 21060
+ 64 21069
+ 17 21065
+ 1573 21071
= 21072 11588
= 21071 1
+ 5 21059
+ 20583 21075
+ 17 21064
+ 20604 21077
= 21078 20625
= 21077 1
+ 5 21058
+ 12827 21081
+ 17 21063
+ 12730 21083
= 21084 20632
+ 17 20639
+ 20607 25
= 21086 21087
spec 9203 20586 9204
spec 21088 1477 21089
refl 21082
law 21091
subst 21085 21081 20972 21090 21092
+ 17 20632
+ 12730 25
= 21094 21095
spec 9203 12827 9204
spec 21096 21058 21097
subst 21080 21082 20973 21093 21098
refl 21076
law 21100
subst 21079 21075 20973 21099 21101
+ 17 20625
+ 20604 25
= 21103 21104
spec 9203 20583 9204
spec 21105 21059 21106
subst 21074 21076 20974 21102 21107
refl 21070
law 21109
subst 21073 21069 20974 21108 21110
+ 17 11588
+ 1573 25
= 21112 21113
spec 9203 64 9204
spec 21114 21060 21115
subst 21068 21070 20975 21111 21116
+ 1477 21052
+ 5 21118
+ 12216 21055
+ 17 21120
= 21121 25
= 21120 1
+ 1477 21051
+ 64 21124
+ 12216 21054
+ 1573 21126
= 21127 11588
= 21126 1
+ 1477 20765
+ 20583 21130
+ 12216 20767
+ 20604 21132
= 21133 20625
= 21132 1
+ 1477 20586
+ 12827 21136
+ 12216 20607
+ 12730 21138
= 21139 20632
spec 20657 20586 20658
refl 21137
law 21142
subst 21140 21136 21058 21141 21143
+ 12216 20632
+ 12730 20655
= 21145 21146
+ 10882 8
+ 10882 1
+ 5 21149
= 21148 21150
all 21151
spec 34 1477 2269
spec 21152 12827 21153
spec 21147 20586 21154
subst 21135 21137 21059 21144 21155
refl 21131
law 21157
subst 21134 21130 21059 21156 21158
+ 12216 20625
+ 20604 20655
= 21160 21161
spec 21152 20583 21153
spec 21162 20765 21163
subst 21129 21131 21060 21159 21164
refl 21125
law 21166
subst 21128 21124 21060 21165 21167
+ 12216 11588
+ 1573 20655
= 21169 21170
spec 21152 64 21153
spec 21171 21051 21172
subst 21123 21125 21061 21168 21173
refl 21119
law 21175
subst 21122 21118 21061 21174 21176
+ 20977 1
+ 17 20655
= 21178 21179
spec 9219 1477 9220
spec 21180 21052 21181
subst 21057 21119 21062 21177 21182
subst 21057 21062 20975 21117 21183
* 51 20642
* 21044 20642
+ 21185 21186
* 51 20977
* 21047 20977
+ 21188 21189
= 21190 1
+ 20642 21186
+ 20977 21189
= 21193 21178
= 21189 1
+ 20583 20586
+ 20931 21196
+ 20604 20607
+ 20933 21198
= 21199 1
+ 12827 21196
+ 64 21201
+ 12730 21198
+ 1573 21203
= 21204 11588
+ 12730 20625
+ 20604 20632
= 21206 21207
+ 20697 1
+ 5 21209
= 20700 21210
all 21211
spec 34 12827 2269
spec 21212 20583 21213
spec 21208 20586 21214
refl 21202
law 21216
subst 21205 21201 21051 21215 21217
spec 20936 21196 20937
subst 21200 21202 21052 21218 21219
* 1574 20642
+ 20941 21221
* 5 20977
* 9532 20977
+ 21223 21224
= 21225 1
+ 20931 21221
+ 20933 21224
= 21228 20934
= 21224 1
* 1574 5
* 1574 1477
+ 21231 21232
* 9532 17
* 9532 12216
+ 21234 21235
= 21236 1
+ 20583 21232
+ 20604 21235
= 21239 20625
= 21235 1
* 127 1477
* 1 21242
* 142 12216
* 5 21244
= 21245 59
= 21244 1
* 306 127
* 1331 142
= 21249 6926
refl 21248
law 21251
subst 21250 306 1477 12836 21252
= 1 21249
* 142 453
= 12814 21255
spec 12760 17 12761
spec 21256 127 21257
subst 21254 21248 21242 21258 21252
subst 21247 21248 20809 21253 21259
subst 21247 20809 20585 20814 21260
refl 21243
law 21262
subst 21246 21242 20585 21261 21263
spec 12843 1477 12845
subst 21241 21243 20586 21264 21265
refl 21238
law 21267
subst 21240 21232 20586 21266 21268
+ 1 21235
= 21236 21270
= 21234 1
* 1 163
* 5 161
= 21274 59
refl 21273
law 21276
subst 21275 163 6914 6929 21277
spec 12843 5 12845
subst 21272 21273 20583 21278 21279
refl 21233
law 21281
subst 21271 21231 20583 21280 21282
subst 21237 21238 21196 21269 21283
* 9532 25
+ 21234 12841
= 21285 21286
* 1467 8
* 1467 5
* 1467 1
+ 21289 21290
= 21288 21291
all 21292
spec 74 1574 2269
spec 21293 5 21294
spec 21287 1477 21295
subst 21230 21233 21196 21284 21296
refl 21227
law 21298
subst 21229 21221 21196 21297 21299
+ 1 21224
= 21225 21301
refl 21222
law 21303
subst 21302 20941 20931 20946 21304
subst 21226 21227 21197 21300 21305
* 21047 1
+ 59 12841
= 21307 21308
spec 79 1574 20079
spec 21309 20642 21310
subst 21195 21222 21197 21306 21311
subst 21195 21197 21052 21220 21312
refl 21192
law 21314
subst 21194 21186 21052 21313 21315
+ 1 21189
= 21190 21317
= 21188 1
* 51 1477
+ 338 21320
* 51 12216
+ 3417 21322
= 21323 1
+ 5 21320
+ 17 21322
= 21326 25
spec 56 1477 2269
refl 21325
law 21329
subst 21327 21320 1477 21328 21330
+ 1 21322
= 21323 21332
refl 21321
law 21334
subst 21333 338 5 7082 21335
subst 21324 21325 20642 21331 21336
* 51 25
+ 3417 55
= 21338 21339
spec 5643 5 5644
spec 21340 1477 21341
subst 21319 21321 20642 21337 21342
refl 21187
law 21344
subst 21318 21185 20642 21343 21345
subst 21191 21192 21053 21316 21346
* 21048 1
+ 55 21307
= 21348 21349
spec 5237 21044 5238
spec 21350 20642 21351
subst 21050 21187 21053 21347 21352
subst 21050 21053 20975 21184 21353
* 21045 631
* 21048 1332
= 21356 21348
refl 21355
law 21358
subst 21357 631 20642 20953 21359
* 1 1332
= 20580 21361
= 832 1
+ 21044 51
+ 21047 51
= 21365 1
+ 51 1574
+ 1 21367
+ 5 246
= 21369 5603
spec 34 1 2269
spec 33 51 21371
spec 21370 1574 21372
+ 1574 51
+ 1 21374
+ 9532 51
+ 5 21376
= 21377 8
+ 1 9532
= 11978 21379
spec 15 1574 2269
spec 21380 51 21381
refl 21375
law 21383
subst 21378 21374 21367 21382 21384
+ 21047 1
+ 5 11978
= 21386 21387
spec 22 1574 19951
spec 21388 51 21389
subst 21366 21375 21368 21385 21390
subst 21366 21368 21045 21373 21391
s 21044
= 1 21365
+ 21044 0
s 21395
+ 21047 0
s 21397
= 21398 208
add0 21044
law 21400
refl 21396
law 21402
subst 21399 21395 21044 21401 21403
addS 21044 0
law 21405
subst 21366 21396 21393 21404 21406
refl 21364
law 21408
subst 21394 21364 21393 21407 21409
= 832 208
= 735 1
* 7066 1
* 7068 5
= 21414 1
+ 55 453
+ 338 1267
= 21417 1
+ 1 453
+ 5 1267
= 21420 8
refl 21419
law 21422
subst 21421 453 1574 12164 21423
+ 1 1267
= 21417 21425
refl 21416
law 21427
subst 21426 55 1 20515 21428
subst 21418 21419 21044 21424 21429
spec 7089 1 7090
subst 21415 21416 21044 21430 21431
= 735 64
refl 263
law 21434
subst 21433 258 7066 7120 21435
subst 21412 21413 21044 21432 21436
refl 630
law 21438
subst 21411 263 21044 21437 21439
subst 21363 21393 21364 21410 21440
subst 21363 21364 21045 21392 21441
refl 632
law 21443
subst 21362 630 21045 21442 21444
subst 21043 21355 21046 21360 21445
subst 21043 21046 20975 21354 21446
refl 633
law 21448
subst 21042 632 20975 21447 21449
subst 20582 20976 20592 21041 21450
subst 20582 20592 637 20971 21451
gen 21452
gen 21453
gen 21454
gen 21455
mp 642 20579 21456
intro 21457
imp 280 19419
all 21459
imp 21460 89
all 21461
imp 21462 89
imp 219 21463
all 21464
spec 21464 1 2269
mp 107 21466 6832
intro 21467
imp 262 19419
all 21469
imp 21470 89
all 21471
imp 21472 89
imp 571 21473
imp 21464 21474
all 21475
= 7 0
imp 21477 89
all 21478
imp 21479 89
imp 21480 620
all 21481
imp 21482 89
all 21483
imp 21484 89
imp 112 21485
ind 21464
s 13825
* 21488 1
* 499 0
s 21490
= 21489 21491
imp 21492 89
all 21493
imp 21494 89
imp 21480 21495
all 21496
spec 21483 0 2269
spec 196 1 2269
imp 112 201
imp 18160 21500
spec 13090 0 13091
spec 21501 1 21502
mp 21480 21503 2269
mp 112 21504 12007
mp 195 21499 21505
intro 21506
dne 21507
intro 21508
gen 21509
mp 21497 21498 21510
intro 21511
intro 21512
mp 21486 21487 21513
spec 18659 5 18660
mp 117 21515 18662
mp 571 21516 2269
mp 219 2269 21517
* 1773 17
s 21519
= 19429 21520
imp 21521 89
all 21522
imp 21523 89
imp 13079 21524
all 21525
imp 21526 89
all 21527
imp 21528 89
* 576 5
= 21530 19606
imp 21531 89
all 21532
imp 21533 89
imp 21534 89
all 21535
* 683 5
= 21537 19617
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 305 21544
imp 11354 21545
imp 18248 21546
imp 11220 21547
imp 13816 2062
imp 250 21549
all 21550
* 851 5
s 19642
= 21552 21553
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 571 21560
imp 9363 21561
imp 21551 21562
imp 996 21563
all 21564
imp 556 3085
imp 250 21566
all 21567
* 883 5
* 1675 1
s 21570
= 21569 21571
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 571 21578
imp 567 21579
imp 21568 21580
imp 13186 21581
all 21582
all 21583
spec 592 127 2269
spec 21584 17 21585
spec 21565 17 21586
spec 21548 5 21587
mp 552 21588 2269
mp 563 21589 2269
mp 11350 21590 11389
mp 904 21591 2269
= 7 730
imp 21593 89
all 21594
imp 21595 89
* 10743 17
s 21597
= 19759 21598
imp 21599 89
all 21600
imp 21601 89
imp 21596 21602
all 21603
imp 21604 89
all 21605
imp 21606 89
= 7 2113
imp 21608 89
all 21609
imp 21610 89
* 7622 1
* 10798 17
s 21613
= 21612 21614
imp 21615 89
all 21616
imp 21617 89
imp 21611 21618
all 21619
imp 21620 89
all 21621
imp 21622 89
* 142 21598
+ 21624 17
* 10743 21625
s 21626
= 19759 21627
imp 21628 89
all 21629
imp 21630 89
imp 21596 21631
all 21632
* 17 19606
+ 21634 1
spec 21621 21635 2269
* 883 1
= 21637 5
imp 21638 89
all 21639
imp 21640 89
s 19833
* 19478 21642
* 127 21642
+ 21644 5
* 1773 21645
s 21646
= 1 21627
* 10743 1
s 21649
* 142 21650
+ 21651 1
* 10743 21652
s 21653
* 19733 21650
= 21654 21655
* 10798 1
s 21657
* 5 21658
+ 21659 1
* 10798 21660
s 21661
* 10798 5
s 21663
* 21664 21658
= 21662 21665
all 21666
spec 603 1773 2269
spec 21667 127 21668
spec 21656 5 21669
refl 21647
law 21671
subst 21648 21647 21643 21670 21672
imp 1565 89
* 19733 21598
= 19759 21675
imp 21676 89
all 21677
imp 21678 89
* 10798 364
s 21680
= 21637 21681
imp 21682 89
all 21683
imp 21684 89
* 21681 5
= 21637 21686
imp 21687 89
all 21688
imp 21689 89
imp 21685 21690
= 19685 17
imp 21692 89
all 21693
imp 21694 89
= 19685 69
imp 21696 89
all 21697
imp 21698 89
imp 21695 21699
all 21700
* 208 681
s 21702
spec 464 21703 2269
spec 21701 19478 21704
spec 21691 21642 21705
= 21612 21681
imp 21707 89
all 21708
imp 21709 89
imp 11225 21710
spec 21711 1 2269
spec 224 142 19374
spec 466 142 13080
mp 21596 21714 2269
mp 7830 21713 21715
mp 21674 21716 2269
mp 1340 21712 21717
mp 19763 21706 21718
mp 21679 2269 21719
intro 21720
* 10798 127
s 21722
* 21681 21723
= 21612 21724
imp 21725 89
all 21726
imp 21727 89
subst 1552 1 142 2269 7494
* 2113 393
s 21730
* 21731 1
= 21732 5
imp 21733 89
all 21734
imp 21735 89
* 21642 19478
= 1 21675
* 19733 1
* 1 19733
= 21739 21740
spec 66 19478 2269
spec 21741 21642 21742
refl 21643
law 21744
subst 21738 21643 21737 21743 21745
* 17558 1
= 21747 21598
imp 21748 89
all 21749
imp 21750 89
= 21732 21723
imp 21752 89
all 21753
imp 21754 89
* 21723 5
= 21732 21756
imp 21757 89
all 21758
imp 21759 89
imp 21755 21760
* 1972 398
s 21762
* 21763 1
= 21764 17
imp 21765 89
all 21766
imp 21767 89
= 21764 69
imp 21769 89
all 21770
imp 21771 89
imp 21768 21772
all 21773
spec 464 17529 2269
spec 21774 21642 21775
spec 21761 19478 21776
* 17529 17
= 21778 21642
spec 21749 17 2269
mp 21779 21780 2269
intro 21781
mp 21751 21777 21782
subst 21736 21737 21643 21746 21783
subst 21728 142 1 21729 21784
mp 21679 2269 21785
intro 21786
mp 21674 21721 21787
intro 21788
dne 21789
subst 21641 21643 21647 21673 21790
intro 21791
gen 21792
mp 21633 21636 21793
intro 21794
mp 21623 2269 21795
intro 21796
gen 21797
mp 21533 2269 21798
intro 21799
dne 21800
mp 21607 2269 21801
intro 21802
gen 21803
mp 21536 21592 21804
intro 21805
dne 21806
mp 21529 2269 21807
intro 21808
gen 21809
mp 21462 21518 21810
intro 21811
dne 21812
intro 21813
intro 21814
gen 21815
mp 21476 21514 21816
mp 21465 21468 21817
intro 21818
intro 21819
gen 21820
gen 21821
mp 629 21458 21822
intro 21823
* 17 2041
+ 21825 5
* 127 21826
s 21827
= 21828 1
* 17 17
* 5 21830
* 1 21831
+ 7093 1573
+ 21832 21833
+ 51 21834
s 306
* 21836 2041
= 1 21837
= 21837 1
+ 51 1573
+ 51 7093
* 21840 21841
+ 51 1477
* 21843 6915
= 21844 1
+ 21832 1573
+ 21841 21846
* 5 20585
+ 21848 1477
+ 6915 21849
= 21850 1
+ 7093 21846
+ 51 21852
+ 6914 21849
+ 51 21854
= 21855 246
+ 21848 1
+ 6914 21857
+ 6914 1
+ 21848 21859
= 21858 21860
+ 1472 8
+ 5 6919
= 21862 21863
all 21864
spec 34 7093 2269
spec 21865 21832 21866
spec 21861 1573 21867
refl 21853
law 21869
subst 21856 21852 21834 21868 21870
+ 6915 1
+ 51 21859
= 21872 21873
spec 5605 7093 5606
spec 21874 21846 21875
subst 21851 21853 21835 21871 21876
* 51 21841
* 1573 21841
+ 21878 21879
* 51 6915
* 1477 6915
+ 21881 21882
= 21883 1
+ 21841 21879
+ 6915 21882
= 21886 21872
= 21882 1
+ 1573 21832
spec 11591 21832 11592
* 1573 7093
+ 20872 21891
* 1477 51
* 1477 6914
+ 21893 21894
= 21895 1
+ 1573 21891
+ 1477 21894
= 21898 11589
= 21894 1
* 1 21830
* 5 21901
* 5 20584
* 17 21903
= 21904 1
* 64 21830
spec 20881 21830 20882
* 59 21830
* 69 20584
* 1 20584
= 21909 21910
= 70 7093
spec 66 5 2269
spec 21912 1 21913
refl 21908
law 21915
subst 21911 59 64 21914 21916
= 1 21909
spec 12745 1 12746
spec 84 21830 21919
subst 21918 21908 21902 21920 21916
subst 21905 21908 21906 21917 21921
subst 21905 21906 21832 21907 21922
* 17 7093
* 5 21924
* 127 6914
* 17 21926
= 21927 70
= 21926 1
* 7093 17
spec 12872 17 12873
* 70 17
* 163 127
= 21933 1574
refl 21932
law 21935
subst 21934 70 7093 12355 21936
= 1 21933
spec 12744 17 12883
subst 21938 21932 21924 21939 21936
subst 21929 21932 21930 21937 21940
subst 21929 21930 21901 21931 21941
refl 21925
law 21943
subst 21928 21924 21901 21942 21944
spec 14598 7093 14599
subst 21900 21925 21902 21945 21946
subst 21900 21902 21832 21923 21947
refl 21897
law 21949
subst 21899 21891 21832 21948 21950
+ 1 21894
= 21895 21952
spec 53 1573 2269
refl 21892
law 21955
subst 21953 20872 1573 21954 21956
subst 21896 21897 21889 21951 21957
* 1477 246
+ 21893 12865
= 21959 21960
* 12216 8
+ 12732 12893
= 21962 21963
all 21964
spec 74 1573 2269
spec 21965 51 21966
spec 21961 7093 21967
subst 21888 21892 21889 21958 21968
subst 21888 21889 21846 21890 21969
refl 21885
law 21971
subst 21887 21879 21846 21970 21972
+ 1 21882
= 21883 21974
= 21881 1
* 51 7093
+ 5619 21977
* 51 6914
+ 5619 21979
= 21980 1
+ 51 21977
+ 51 21979
= 21983 246
spec 56 7093 2269
refl 21982
law 21986
subst 21984 21977 7093 21985 21987
+ 1 21979
= 21980 21989
refl 21978
law 21991
subst 21990 5619 51 5632 21992
subst 21981 21982 21841 21988 21993
spec 5639 7093 5645
subst 21976 21978 21841 21994 21995
refl 21880
law 21997
subst 21975 21878 21841 21996 21998
subst 21884 21885 21847 21973 21999
* 21843 1
+ 55 12865
= 22001 22002
spec 5237 1573 5238
spec 22003 21841 22004
subst 21845 21880 21847 22000 22005
subst 21845 21847 21835 21877 22006
* 21840 594
* 21843 2041
= 22009 22001
= 2041 1
+ 7093 51
+ 1 6914
= 21859 22013
spec 15 7093 2269
spec 22014 51 22015
s 7093
= 1 6918
= 6918 1
+ 7093 0
s 22020
= 6940 208
add0 7093
law 22023
refl 22021
law 22025
subst 22022 22020 7093 22024 22026
addS 7093 0
law 22028
subst 22019 22021 22017 22027 22029
refl 22012
law 22031
subst 22018 22012 22017 22030 22032
= 2041 208
refl 594
law 22035
subst 22034 70 7093 12355 22036
subst 22011 22017 22012 22033 22037
subst 22011 22012 21841 22016 22038
refl 22008
law 22040
subst 22010 594 21841 22039 22041
* 1 2041
= 21837 22043
= 21836 1
+ 1573 51
spec 11591 51 11592
s 1573
+ 1477 51
= 1 22049
= 22049 1
+ 1573 0
s 22052
+ 1477 0
s 22054
= 22055 208
add0 1573
law 22057
refl 22053
law 22059
subst 22056 22052 1573 22058 22060
addS 1573 0
law 22062
subst 22051 22053 22048 22061 22063
refl 22046
law 22065
subst 22050 22046 22048 22064 22066
= 21836 208
refl 599
law 22069
subst 22068 69 1573 11583 22070
subst 22045 22048 22046 22067 22071
subst 22045 22046 21840 22047 22072
refl 600
law 22074
subst 22044 599 21840 22073 22075
subst 21839 22008 21842 22042 22076
subst 21839 21842 21835 22007 22077
subst 21838 600 21835 22078 22075
+ 21834 51
+ 6914 1477
+ 21848 22081
+ 22082 51
= 22083 1
+ 51 21833
+ 21832 22085
+ 21848 246
+ 51 21857
= 22087 22088
* 17 20606
+ 22090 8
+ 22090 1
+ 5 22092
= 22091 22093
all 22094
spec 34 21832 2269
spec 22095 51 22096
spec 22089 21833 22097
+ 21833 51
+ 21832 22099
+ 22081 51
+ 21848 22101
= 22102 21857
= 22101 1
+ 7093 21840
+ 6914 246
= 22106 21873
spec 21865 51 21866
spec 22107 1573 22108
+ 7093 22046
+ 6914 22049
= 22111 21859
refl 22110
law 22113
subst 22112 22046 21840 22047 22114
+ 22081 1
+ 6914 11589
= 22116 22117
+ 1472 5
+ 22119 1
= 22120 21862
all 22121
spec 23 7093 2269
spec 22122 1573 22123
spec 22118 51 22124
subst 22104 22110 22105 22115 22125
subst 22104 22105 22085 22109 22126
refl 22100
law 22128
subst 22103 22099 22085 22127 22129
+ 22082 1
+ 21848 22116
= 22131 22132
+ 22090 5
+ 22134 1
= 22135 22091
all 22136
spec 23 21832 2269
spec 22137 21833 22138
spec 22133 51 22139
subst 22084 22100 22086 22130 22140
subst 22084 22086 21835 22098 22141
s 21834
= 1 22083
+ 21834 0
s 22145
+ 22082 0
s 22147
= 22148 208
add0 21834
law 22150
refl 22146
law 22152
subst 22149 22145 21834 22151 22153
addS 21834 0
law 22155
subst 22084 22146 22143 22154 22156
refl 22080
law 22158
subst 22144 22080 22143 22157 22159
= 21828 208
= 21827 1
* 1 1573
+ 22163 5
+ 1 22164
* 17 22165
* 5 1477
+ 22167 17
+ 5 22168
* 127 22169
= 22170 1
* 17 22164
+ 70 22172
* 127 22168
+ 163 22174
= 22175 1
+ 7093 22172
+ 6914 22174
= 22178 21859
= 22174 1
* 17 22163
+ 22181 69
* 127 22167
+ 22183 306
= 22184 1
+ 21832 69
+ 21848 306
= 22187 21857
refl 22186
law 22189
subst 22188 69 1573 11583 22190
= 22184 11697
= 22183 1
* 17 1573
* 1 22194
* 5 21242
= 22196 59
= 21242 1
* 1573 17
spec 14598 17 14599
* 69 17
= 21248 1574
refl 22201
law 22203
subst 22202 69 1573 11583 22204
= 1 21248
spec 14608 17 14609
subst 22206 22201 22194 22207 22204
subst 22198 22201 22199 22205 22208
subst 22198 22199 21831 22200 22209
refl 22195
law 22211
subst 22197 22194 21831 22210 22212
* 7093 1573
spec 12872 1573 12873
* 70 1573
* 163 1477
= 22217 12827
refl 22216
law 22219
subst 22218 70 7093 12355 22220
= 1 22217
spec 12744 1573 12883
subst 22222 22216 22181 22223 22220
subst 22193 22216 22214 22221 22224
subst 22193 22214 22195 22215 22225
subst 22193 22195 21832 22213 22226
refl 22182
law 22228
subst 22192 22181 21832 22227 22229
subst 22185 22186 21846 22191 22230
+ 22167 1
* 127 22232
+ 22183 453
= 22233 22234
spec 11710 22163 11711
spec 22235 5 22236
subst 22180 22182 21846 22231 22237
refl 22177
law 22239
subst 22179 22172 21846 22238 22240
+ 1 22174
= 22175 22242
refl 22173
law 22244
subst 22243 70 7093 12355 22245
subst 22176 22177 21852 22241 22246
spec 11710 1 11711
spec 20015 22164 22248
subst 22171 22173 21852 22247 22249
subst 22171 21852 21834 21868 22250
= 21827 453
= 21826 1
+ 22164 1
+ 22168 5
= 22255 1
+ 22163 13
+ 22167 8
+ 5 22232
= 22258 22259
* 17 12216
+ 22261 8
+ 22261 1
+ 5 22263
= 22262 22264
all 22265
spec 34 22163 2269
spec 22266 1 22267
spec 22260 5 22268
+ 22163 8
+ 22167 18
= 22271 22232
refl 22270
law 22273
subst 22272 8 13 15293 22274
+ 22168 1
+ 22167 25
= 22276 22277
+ 22261 5
+ 22279 1
= 22280 22262
all 22281
spec 23 22163 2269
spec 22282 5 22283
spec 22278 1 22284
subst 22256 22270 22257 22275 22285
subst 22256 22257 22165 22269 22286
= 21826 13
= 21825 1
* 5 21841
* 17 6915
= 22291 1
+ 5 22163
spec 9165 22163 9166
* 5 7093
+ 20001 22295
* 17 6914
+ 11688 22297
= 22298 1
+ 5 22295
+ 17 22297
= 22301 25
= 22297 1
* 64 17
spec 20881 17 20882
* 59 17
* 69 127
= 22307 1574
refl 22306
law 22309
subst 22308 59 64 21914 22310
= 1 22307
spec 84 17 21919
subst 22312 22306 22295 22313 22310
subst 22303 22306 22304 22311 22314
subst 22303 22304 22163 22305 22315
refl 22300
law 22317
subst 22302 22295 22163 22316 22318
+ 1 22297
= 22298 22320
refl 22296
law 22322
subst 22321 20001 5 20025 22323
subst 22299 22300 22293 22319 22324
spec 20032 7093 20033
subst 22292 22296 22293 22325 22326
subst 22292 22293 22164 22294 22327
= 21825 70
refl 595
law 22330
subst 22329 594 21841 22039 22331
subst 22289 22290 22164 22328 22332
refl 596
law 22334
subst 22288 595 22164 22333 22335
subst 22253 22254 22165 22287 22336
refl 597
law 22338
subst 22252 596 22165 22337 22339
subst 22162 22166 21834 22251 22340
refl 598
law 22342
subst 22161 597 21834 22341 22343
subst 21829 22143 22080 22160 22344
subst 21829 22080 21835 22142 22345
subst 21829 21835 600 22079 22346
gen 22347
gen 22348
gen 22349
mp 604 21824 22350
intro 22351
* 1905 5
* 17529 1
s 22354
= 22353 22355
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
all 22360
imp 22361 89
= 58 364
imp 22363 89
all 22364
spec 18247 208 2269
spec 256 1 2269
mp 256 22366 22367
spec 13087 127 13092
+ 208 5
= 22370 17
spec 278 5 2269
+ 6 17
= 22373 1
+ 51 13
+ 183 5
= 1 22376
= 22376 1
+ 9139 5
= 22379 1
+ 51 18
= 22381 246
refl 5603
law 22383
subst 22382 8 13 15293 22384
spec 10342 1 10343
subst 22380 5603 22375 22385 22386
= 22376 13
refl 7
law 22389
subst 22388 6 5233 9185 22390
subst 22378 5602 22375 22387 22391
subst 22377 7 22375 22392 22390
+ 246 5
spec 5605 1 5606
spec 5604 5 22395
= 22373 42
refl 22370
law 22398
subst 22397 208 246 8013 22399
subst 22374 22394 22375 22396 22400
subst 22374 22375 7 22393 22401
subst 22374 7 17 2269 22402
mp 22371 22372 22403
intro 22404
mp 280 22369 22405
mp 6794 22406 2269
mp 305 22368 22407
* 16678 5
s 21747
= 22409 22410
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
* 1905 1
* 1904 1904
* 1904 22419
s 22420
= 22418 22421
imp 22422 89
all 22423
= 246 1904
imp 22425 89
all 22426
imp 22427 89
spec 540 572 2269
= 246 735
imp 22430 89
all 22431
imp 22432 89
imp 250 22433
imp 13769 22434
spec 451 183 2269
spec 22435 364 22436
mp 13765 22437 19584
mp 996 22438 2269
mp 22428 22429 22439
* 16731 5
s 21732
= 22441 22442
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
* 405 406
* 6844 22450
+ 22451 5
* 16678 22452
= 22453 22410
imp 22454 89
all 22455
imp 22456 89
* 258 1904
* 6880 22458
+ 22459 1
spec 22447 22460 2269
* 1905 22460
* 17529 22459
s 22463
= 22462 22464
spec 22455 22459 2269
= 22453 1
* 1905 22459
+ 22468 22418
* 16678 22451
+ 22470 22409
= 22471 1
+ 22468 22421
* 406 406
* 406 22474
s 22475
+ 22470 22476
= 22477 1
* 682 22459
s 22479
+ 22468 22480
* 3432 22451
s 22482
+ 22470 22483
= 22484 1
+ 1905 682
* 22486 22459
s 22487
+ 16678 3432
* 22489 22451
s 22490
* 1 22451
s 22492
= 22491 22493
= 1 17558
= 17558 1
+ 258 183
* 22497 681
s 22498
+ 405 258
* 22500 390
s 22501
= 22502 1
+ 1904 682
s 22504
= 1 22489
+ 16678 1
+ 406 1
s 22508
= 22507 22509
spec 11 1904 2269
spec 22510 682 22511
refl 22486
law 22513
subst 22506 22486 22505 22512 22514
= 22502 208
* 22500 1
+ 738 263
= 22517 22518
+ 730 5
* 22520 1
+ 18865 59
= 22521 22522
all 22523
spec 80 258 2269
spec 22524 183 22525
spec 22519 681 22526
refl 22499
law 22528
subst 22516 22498 22504 22527 22529
subst 22503 22505 22486 22515 22530
s 6056
= 17558 22532
+ 258 17
s 22534
= 1 22500
addS 258 17
law 22537
refl 22497
law 22539
subst 22536 22497 22535 22538 22540
= 730 208
+ 405 127
= 1 22543
refl 22534
law 22545
subst 22544 22534 142 2269 22546
refl 405
law 22548
subst 22542 142 22534 22547 22549
subst 20161 22535 22497 22541 22550
refl 17529
law 22552
subst 22533 405 22497 22551 22553
subst 22496 22499 22486 22531 22554
subst 22495 17529 22486 22555 22553
refl 22488
law 22557
subst 22494 22486 17529 22556 22558
+ 22468 22479
s 22560
+ 22470 22482
s 22562
= 22563 208
= 1 22490
* 22489 1
* 16678 1
* 3432 1
+ 22567 22568
= 22566 22569
+ 16731 5
* 22571 1
* 16731 1
+ 22573 59
= 22572 22574
all 22575
spec 80 1905 2269
spec 22576 682 22577
spec 22570 22459 22578
refl 22487
law 22580
subst 22565 22487 22560 22579 22581
refl 22561
law 22583
subst 22564 22560 22487 22582 22584
addS 22468 22479
law 22586
subst 22485 22561 22488 22585 22587
subst 22485 22488 22464 22559 22588
+ 22470 208
= 22477 22590
= 1 22482
= 22482 1
* 183 6880
* 681 22458
* 22594 22595
* 390 22450
* 1 22597
= 22598 22475
* 258 6844
= 1 22600
= 22600 1
* 258 13837
* 405 1790
= 22604 738
refl 22603
law 22606
subst 22605 13837 681 2269 22607
+ 22167 6914
+ 1573 22609
+ 5 22610
= 1 22604
= 22604 1
+ 5 1573
* 7066 22614
* 7068 20587
= 22616 1
+ 22614 22609
+ 20587 1
+ 17 11589
= 22619 22620
spec 9219 1573 9220
spec 22621 22609 22622
* 51 22614
* 127 22614
+ 22624 22625
* 51 20587
* 142 20587
+ 22627 22628
= 22629 1
+ 22614 22625
+ 20587 22628
= 22632 22619
= 22628 1
+ 6914 22167
spec 6921 22167 6922
* 127 1573
+ 163 22637
* 142 1477
+ 161 22639
= 22640 1
+ 6914 22637
+ 1472 22639
= 22643 6919
= 22639 1
* 5 306
* 17 1331
= 22647 70
refl 22646
law 22649
subst 22648 306 1477 12836 22650
* 6914 17
spec 12741 17 12747
* 163 17
* 161 127
= 22655 1574
refl 22654
law 22657
subst 22656 163 6914 6929 22658
= 1 22655
spec 12756 17 12762
subst 22660 22654 22637 22661 22658
subst 22645 22654 22652 22659 22662
subst 22645 22652 22646 22653 22663
subst 22645 22646 22167 22651 22664
refl 22642
law 22666
subst 22644 22637 22167 22665 22667
+ 1 22639
= 22640 22669
refl 22638
law 22671
subst 22670 163 6914 6929 22672
subst 22641 22642 22635 22668 22673
* 142 25
+ 161 1269
= 22675 22676
* 364 8
+ 1234 1236
= 22678 22679
all 22680
spec 74 127 2269
spec 22681 5 22682
spec 22677 1573 22683
subst 22634 22638 22635 22674 22684
subst 22634 22635 22609 22636 22685
refl 22631
law 22687
subst 22633 22625 22609 22686 22688
+ 1 22628
= 22629 22690
= 22627 1
* 51 1573
+ 338 22693
+ 3417 21320
= 22695 1
+ 5 22693
+ 17 21320
= 22698 25
spec 56 1573 2269
refl 22697
law 22701
subst 22699 22693 1573 22700 22702
+ 1 21320
= 22695 22704
refl 22694
law 22706
subst 22705 338 5 7082 22707
subst 22696 22697 22614 22703 22708
spec 21340 1573 21341
subst 22692 22694 22614 22709 22710
refl 22626
law 22712
subst 22691 22624 22614 22711 22713
subst 22630 22631 22618 22689 22714
spec 7089 22614 7090
subst 22617 22626 22618 22715 22716
subst 22617 22618 22611 22623 22717
* 7066 13837
* 7068 1790
= 22720 7087
= 1790 1
* 9139 5
* 7066 17
= 22724 1
+ 338 69
+ 3417 306
= 22727 1
+ 5 69
+ 17 306
= 22730 25
refl 22729
law 22732
subst 22731 69 1573 11583 22733
= 22727 11697
refl 22726
law 22736
subst 22735 338 5 7082 22737
subst 22728 22729 22614 22734 22738
= 21413 21416
spec 5237 17 5238
spec 22740 5 22741
subst 22725 22726 22614 22739 22742
= 1790 7093
= 258 1
spec 9413 51 9414
= 1 7096
= 7096 1
= 7105 208
add0 17
law 22750
refl 9172
law 22752
subst 22749 9171 17 22751 22753
addS 17 0
law 22755
subst 22748 9172 183 22754 22756
refl 9168
law 22758
subst 22747 9168 183 22757 22759
subst 22745 9168 9139 22746 22760
refl 13837
law 22762
subst 22744 183 9139 22761 22763
subst 22722 22723 22614 22743 22764
refl 22719
law 22766
subst 22721 13837 22614 22765 22767
* 1 1790
= 22604 22769
subst 22770 258 7066 7120 22607
subst 22613 22719 22615 22768 22771
subst 22613 22615 22611 22718 22772
subst 22612 22603 22611 22773 22607
* 9139 7063
+ 17 1472
* 7066 22776
= 22777 1
+ 1573 22167
+ 7063 22779
+ 1477 22261
+ 22776 22781
= 22782 1
+ 6914 22779
+ 5 22784
+ 1472 22781
+ 17 22786
= 22787 25
= 22786 1
+ 1573 22635
+ 1472 22261
+ 1477 22791
= 22792 11589
refl 22790
law 22794
subst 22793 22635 22609 22636 22795
+ 1472 11589
+ 1477 6919
= 22797 22798
+ 12421 8
+ 12421 1
+ 5 22801
= 22800 22802
all 22803
spec 34 6914 2269
spec 22804 1573 22805
spec 22799 22167 22806
subst 22789 22790 22610 22796 22807
refl 22785
law 22809
subst 22788 22784 22610 22808 22810
+ 22776 1
+ 17 6919
= 22812 22813
spec 9219 6914 9220
spec 22814 22779 22815
subst 22783 22785 22611 22811 22816
* 51 7063
* 17 7063
+ 22818 22819
* 51 22776
* 127 22776
+ 22821 22822
= 22823 1
+ 7063 22819
+ 22776 22822
= 22826 22812
= 22822 1
+ 69 22297
* 127 1472
+ 306 22830
= 22831 1
+ 1573 22297
+ 1477 22830
= 22834 11589
= 22830 1
* 1573 127
spec 14598 127 14599
* 306 142
= 22839 6926
refl 22307
law 22841
subst 22840 69 1573 11583 22842
= 1 22839
spec 14608 127 14609
subst 22844 22307 22297 22845 22842
subst 22836 22307 22837 22843 22846
subst 22836 22837 22167 22838 22847
refl 22833
law 22849
subst 22835 22297 22167 22848 22850
+ 1 22830
= 22831 22852
refl 22829
law 22854
subst 22853 69 1573 11583 22855
subst 22832 22833 22779 22851 22856
* 127 25
+ 306 453
= 22858 22859
spec 11710 5 11711
spec 22860 6914 22861
subst 22828 22829 22779 22857 22862
refl 22825
law 22864
subst 22827 22819 22779 22863 22865
+ 1 22822
= 22823 22867
= 22821 1
+ 338 21979
* 51 1472
+ 3417 22871
= 22872 1
+ 5 21979
+ 17 22871
= 22875 25
spec 56 6914 2269
refl 22874
law 22878
subst 22876 21979 6914 22877 22879
+ 1 22871
= 22872 22881
refl 22870
law 22883
subst 22882 338 5 7082 22884
subst 22873 22874 7063 22880 22885
spec 21340 6914 21341
subst 22869 22870 7063 22886 22887
refl 22820
law 22889
subst 22868 22818 7063 22888 22890
subst 22824 22825 22780 22866 22891
spec 22740 7063 22741
subst 22778 22820 22780 22892 22893
subst 22778 22780 22611 22817 22894
* 9139 6880
* 7066 6844
= 22897 21413
refl 22896
law 22899
subst 22898 6880 7063 7124 22900
* 1 6844
= 22600 22902
refl 22594
law 22904
subst 22903 183 9139 22761 22905
subst 22602 22896 22775 22901 22906
subst 22602 22775 22611 22895 22907
subst 22602 22611 22603 22774 22908
subst 22602 22603 1904 22608 22909
subst 22601 22594 1904 22910 22905
* 406 1
= 22912 22475
= 1 22597
= 22597 1
* 681 258
* 22916 1904
* 390 405
* 22918 406
* 1 406
= 22919 22920
spec 14476 258 14477
refl 22917
law 22923
subst 22921 22916 1904 22922 22924
= 1 22919
* 22918 1
* 390 738
= 22927 22928
spec 14503 258 14504
spec 22929 1904 22930
subst 22926 22917 22595 22931 22924
subst 22915 22917 22419 22925 22932
refl 22595
law 22934
subst 22914 22595 22419 22933 22935
refl 22420
law 22937
subst 22913 22419 22595 22936 22938
subst 22599 1904 22594 22911 22939
* 6844 1
* 3432 22941
* 22600 3093
= 22942 22943
* 1760 59
* 735 3120
= 22945 22946
all 22947
* 18861 59
* 922 70
= 22949 22950
all 22951
all 22952
spec 547 183 2269
spec 22953 681 22954
spec 22948 6880 22955
spec 22944 22458 22956
subst 22593 22596 22420 22940 22957
refl 22479
law 22959
subst 22592 22479 22420 22958 22960
refl 22473
law 22962
subst 22591 22420 22479 22961 22963
subst 22478 22481 22464 22589 22964
+ 22470 1
= 22471 22966
refl 22469
law 22968
subst 22967 22418 22421 2269 22969
subst 22472 22473 22464 22965 22970
+ 22451 1
* 16678 22972
+ 22470 22567
= 22973 22974
* 16731 8
+ 22441 22573
= 22976 22977
all 22978
spec 74 1905 2269
spec 22979 22459 22980
spec 22975 1 22981
subst 22467 22469 22464 22971 22982
mp 22465 22466 22983
intro 22984
mp 22457 22461 22985
intro 22986
mp 22449 2269 22987
intro 22988
gen 22989
mp 22424 22440 22990
intro 22991
dne 22992
mp 22417 2269 22993
intro 22994
gen 22995
mp 22365 22408 22996
intro 22997
dne 22998
mp 22362 2269 22999
intro 23000
gen 23001
mp 570 2269 23002
intro 23003
dne 23004
intro 23005
intro 23006
intro 23007
intro 23008
gen 23009
gen 23010
gen 23011
gen 23012
mp 593 22352 23013
intro 23014
* 1331 69
= 23016 1
* 127 83
* 127 69
* 142 23019
= 23020 1
* 127 20880
* 161 163
= 1 23023
spec 12756 70 12762
refl 543
law 23026
subst 23024 543 23022 23025 23027
= 23020 1269
= 23019 1
* 17 163
= 1 23031
= 23031 1
= 23031 70
refl 20880
law 23035
subst 23034 70 7093 12355 23036
subst 23033 22295 22163 22316 23037
subst 23032 20880 22163 23038 23036
* 17 64
= 22637 1
* 1 69
= 22646 59
refl 23042
law 23044
subst 23043 69 1573 11583 23045
* 7093 5
spec 12872 5 12873
* 70 5
= 22654 7093
refl 23049
law 23051
subst 23050 70 7093 12355 23052
= 1 22654
spec 12744 5 12883
subst 23054 23049 23040 23055 23052
subst 23041 23049 23047 23053 23056
subst 23041 23047 23042 23048 23057
subst 23041 23042 22163 23046 23058
= 23019 453
refl 83
law 23061
subst 23060 59 64 21914 23062
subst 23030 23040 22163 23059 23063
subst 23030 22163 20880 23039 23064
refl 23018
law 23066
subst 23029 83 20880 23065 23067
subst 23021 23022 543 23028 23068
spec 21256 59 21257
subst 23017 23018 543 23069 23070
gen 23071
gen 23072
gen 23073
gen 23074
mp 548 23015 23075
intro 23076
spec 251 1 2269
mp 250 23078 2269
* 17 21830
s 23080
= 13840 23081
imp 23082 89
all 23083
imp 23084 89
s 59
* 6 23086
= 23087 535
spec 23083 23086 2269
s 64
* 208 23090
* 1 1
* 1 23092
s 23093
= 23091 23094
subst 1163 5 208 2269 7490
* 6 5
s 23097
* 8073 23098
= 23099 1
+ 23092 23093
+ 23092 23101
+ 23092 23102
+ 1 23103
+ 1 23104
+ 1 23105
+ 51 23106
+ 51 23107
* 208 208
* 208 23109
s 23110
* 6 6
* 6 23112
s 23113
= 1 23114
= 23114 1
+ 23107 51
+ 533 534
+ 533 23118
+ 533 23119
+ 5 23120
+ 5 23121
+ 5 23122
+ 51 23123
+ 23124 51
= 23125 1
+ 23106 51
+ 51 23127
+ 23123 51
+ 51 23129
= 23130 246
= 23129 1
+ 51 23105
+ 1 23133
spec 21370 23105 21372
+ 23105 51
+ 1 23136
+ 23122 51
+ 5 23138
= 23139 8
= 23138 1
+ 51 23104
+ 1 23142
spec 21370 23104 21372
+ 23104 51
+ 1 23145
+ 23121 51
+ 5 23147
= 23148 8
= 23147 1
+ 51 23103
+ 1 23151
spec 21370 23103 21372
+ 23103 51
+ 1 23154
+ 23120 51
+ 5 23156
= 23157 8
= 23156 1
+ 51 23102
+ 23092 23160
+ 533 246
+ 533 1
+ 51 23163
= 23162 23164
+ 21830 8
+ 21830 1
+ 5 23167
= 23166 23168
all 23169
spec 34 23092 2269
spec 23170 51 23171
spec 23165 23102 23172
+ 23102 51
+ 23092 23174
+ 23119 51
+ 533 23176
= 23177 23163
= 23176 1
+ 51 23101
+ 23092 23180
spec 23165 23101 23172
+ 23101 51
+ 23092 23183
+ 23118 51
+ 533 23185
= 23186 23163
= 23185 1
+ 51 23093
+ 23092 23189
spec 23165 23093 23172
+ 23093 51
+ 23092 23192
+ 534 51
+ 533 23194
= 23195 23163
+ 534 1
+ 1 534
= 23197 23198
spec 15 23093 2269
spec 23199 51 23200
refl 23193
law 23202
subst 23196 23192 23189 23201 23203
+ 23118 1
+ 533 23197
= 23205 23206
+ 21830 5
+ 23208 1
= 23209 23166
all 23210
spec 23 23092 2269
spec 23211 23093 23212
spec 23207 51 23213
subst 23188 23193 23190 23204 23214
subst 23188 23190 23180 23191 23215
refl 23184
law 23217
subst 23187 23183 23180 23216 23218
+ 23119 1
+ 533 23205
= 23220 23221
spec 23211 23101 23212
spec 23222 51 23223
subst 23179 23184 23181 23219 23224
subst 23179 23181 23160 23182 23225
refl 23175
law 23227
subst 23178 23174 23160 23226 23228
+ 23120 1
+ 533 23220
= 23230 23231
spec 23211 23102 23212
spec 23232 51 23233
subst 23159 23175 23161 23229 23234
subst 23159 23161 23151 23173 23235
refl 23155
law 23237
subst 23158 23154 23151 23236 23238
+ 23121 1
+ 5 23230
= 23240 23241
spec 22 23103 19951
spec 23242 51 23243
subst 23150 23155 23152 23239 23244
subst 23150 23152 23142 23153 23245
refl 23146
law 23247
subst 23149 23145 23142 23246 23248
+ 23122 1
+ 5 23240
= 23250 23251
spec 22 23104 19951
spec 23252 51 23253
subst 23141 23146 23143 23249 23254
subst 23141 23143 23133 23144 23255
refl 23137
law 23257
subst 23140 23136 23133 23256 23258
+ 23123 1
+ 5 23250
= 23260 23261
spec 22 23105 19951
spec 23262 51 23263
subst 23132 23137 23134 23259 23264
subst 23132 23134 23107 23135 23265
refl 23128
law 23267
subst 23131 23127 23107 23266 23268
+ 23124 1
+ 51 23260
= 23270 23271
spec 5605 23106 5606
spec 23272 51 23273
subst 23126 23128 23108 23269 23274
s 23107
= 1 23125
+ 23107 0
s 23278
+ 23124 0
s 23280
= 23281 208
add0 23107
law 23283
refl 23279
law 23285
subst 23282 23278 23107 23284 23286
addS 23107 0
law 23288
subst 23126 23279 23276 23287 23289
refl 23117
law 23291
subst 23277 23117 23276 23290 23292
= 23114 208
= 23113 1
+ 1 23092
+ 1 23296
+ 51 23297
* 246 23298
+ 5 533
+ 5 23300
+ 51 23301
* 5233 23302
= 23303 1
+ 1 23102
+ 23298 23305
+ 5 23119
+ 23302 23307
= 23308 1
+ 23297 23305
+ 51 23310
+ 23301 23307
+ 51 23312
= 23313 246
= 23312 1
+ 23296 23305
+ 1 23316
+ 23300 23307
+ 5 23318
= 23319 8
= 23318 1
+ 23092 23305
+ 1 23322
+ 533 23307
+ 5 23324
= 23325 8
+ 533 8
+ 5 23163
= 23327 23328
spec 23170 1 23171
spec 23329 23102 23330
refl 23323
law 23332
subst 23326 23322 23104 23331 23333
+ 23300 1
= 23335 23328
spec 22 23092 19951
spec 23336 23305 23337
subst 23321 23323 23105 23334 23338
refl 23317
law 23340
subst 23320 23316 23105 23339 23341
+ 23301 1
+ 5 23335
= 23343 23344
spec 22 23296 19951
spec 23345 23305 23346
subst 23315 23317 23106 23342 23347
refl 23311
law 23349
subst 23314 23310 23106 23348 23350
+ 23302 1
+ 51 23343
= 23352 23353
spec 5605 23297 5606
spec 23354 23305 23355
subst 23309 23311 23107 23351 23356
* 51 23298
* 1 23298
+ 23358 23359
* 51 23302
* 5 23302
+ 23361 23362
= 23363 1
+ 23298 23359
+ 23302 23362
= 23366 23352
= 23362 1
* 1 23297
+ 52 23369
* 5 23301
+ 20001 23371
= 23372 1
+ 1 23369
+ 5 23371
= 23375 8
= 23371 1
* 1 23296
+ 23092 23378
* 5 23300
+ 533 23380
= 23381 23163
* 5 8
+ 533 59
= 23383 23384
spec 73 1 20053
spec 23385 23092 23386
refl 23379
law 23388
subst 23382 23378 23101 23387 23389
spec 23385 23296 23386
subst 23377 23379 23102 23390 23391
refl 23374
law 23393
subst 23376 23369 23102 23392 23394
+ 1 23371
= 23372 23396
refl 23370
law 23398
subst 23397 52 1 20061 23399
subst 23373 23374 23305 23395 23400
spec 20068 23297 20069
subst 23368 23370 23305 23401 23402
refl 23365
law 23404
subst 23367 23359 23305 23403 23405
+ 1 23362
= 23363 23407
= 23361 1
* 51 23297
+ 5619 23410
* 51 23301
+ 5619 23412
= 23413 1
+ 51 23410
+ 51 23412
= 23416 246
= 23412 1
* 51 23296
+ 55 23419
* 51 23300
+ 338 23421
= 23422 1
+ 1 23419
+ 5 23421
= 23425 8
= 23421 1
* 51 23092
+ 55 23428
* 51 533
+ 338 23430
= 23431 1
+ 1 23428
+ 5 23430
= 23434 8
spec 56 23092 2269
refl 23433
law 23437
subst 23435 23428 23092 23436 23438
+ 1 23430
= 23431 23440
refl 23429
law 23442
subst 23441 55 1 20515 23443
subst 23432 23433 23296 23439 23444
spec 5643 1 5644
spec 5642 23092 23446
subst 23427 23429 23296 23445 23447
refl 23424
law 23449
subst 23426 23419 23296 23448 23450
+ 1 23421
= 23422 23452
refl 23420
law 23454
subst 23453 55 1 20515 23455
subst 23423 23424 23297 23451 23456
spec 5642 23296 23446
subst 23418 23420 23297 23457 23458
refl 23415
law 23460
subst 23417 23410 23297 23459 23461
+ 1 23412
= 23413 23463
refl 23411
law 23465
subst 23464 5619 51 5632 23466
subst 23414 23415 23298 23462 23467
spec 5639 23297 5645
subst 23409 23411 23298 23468 23469
refl 23360
law 23471
subst 23408 23358 23298 23470 23472
subst 23364 23365 23306 23406 23473
spec 5236 23298 8031
subst 23304 23360 23306 23474 23475
subst 23304 23306 23107 23357 23476
* 246 23109
* 5233 23112
= 23479 5234
= 23112 1
* 246 246
* 5233 5233
= 23483 1
+ 246 23296
spec 5604 23296 22395
* 1 246
+ 5637 23487
* 51 5233
* 5 5233
+ 23489 23490
= 23491 1
+ 246 23487
+ 5233 23490
= 23494 5602
= 23490 1
+ 52 23092
+ 20001 533
+ 1 533
= 23498 23499
refl 23497
law 23501
subst 23500 52 1 20061 23502
spec 20068 1 20069
subst 23496 23497 23296 23503 23504
refl 23493
law 23506
subst 23495 23487 23296 23505 23507
+ 1 23490
= 23491 23509
= 23489 1
+ 5619 338
= 23512 1
+ 51 55
+ 51 338
= 23515 246
refl 23514
law 23517
subst 23516 55 1 20515 23518
+ 1 338
= 23512 23520
refl 5638
law 23522
subst 23521 5619 51 5632 23523
subst 23513 23514 246 23519 23524
spec 5639 1 5645
subst 23511 5638 246 23525 23526
refl 23488
law 23528
subst 23510 5637 246 23527 23529
subst 23492 23493 23485 23508 23530
spec 5236 246 8031
subst 23484 23488 23485 23531 23532
subst 23484 23485 23298 23486 23533
* 246 208
* 5233 6
= 23536 5234
refl 23535
law 23538
subst 23537 208 246 8013 23539
* 1 6
= 23112 23541
refl 23109
law 23543
subst 23542 208 246 8013 23544
subst 23481 23535 23482 23540 23545
subst 23481 23482 23298 23534 23546
refl 23478
law 23548
subst 23480 23109 23298 23547 23549
* 1 23112
= 23113 23551
refl 23110
law 23553
subst 23552 208 246 8013 23554
subst 23295 23478 23299 23550 23555
subst 23295 23299 23107 23477 23556
refl 23111
law 23558
subst 23294 23110 23107 23557 23559
subst 23116 23276 23117 23293 23560
subst 23116 23117 23108 23275 23561
subst 23115 23111 23108 23562 23559
+ 51 246
+ 51 23296
* 23564 23565
+ 51 5233
+ 51 23300
* 23567 23568
= 23569 1
+ 1 23305
+ 51 23571
+ 23565 23572
+ 5 23307
+ 51 23574
+ 23568 23575
= 23576 1
+ 23296 23572
+ 51 23578
+ 23300 23575
+ 51 23580
= 23581 246
= 23580 1
+ 23092 23572
+ 1 23584
+ 533 23575
+ 5 23586
= 23587 8
= 23586 1
+ 23092 23571
+ 51 23590
+ 533 23574
+ 51 23592
= 23593 246
= 23592 1
spec 23329 23305 23330
subst 23595 23323 23105 23334 23596
refl 23591
law 23598
subst 23594 23590 23105 23597 23599
spec 23165 23571 23172
subst 23589 23591 23133 23600 23601
refl 23585
law 23603
subst 23588 23584 23133 23602 23604
spec 23336 23572 23337
subst 23583 23585 23134 23605 23606
subst 23583 23134 23107 23135 23607
refl 23579
law 23609
subst 23582 23578 23107 23608 23610
+ 23568 1
+ 51 23335
= 23612 23613
spec 5605 23296 5606
spec 23614 23572 23615
subst 23577 23579 23108 23611 23616
* 51 23565
* 246 23565
+ 23618 23619
* 51 23568
* 5233 23568
+ 23621 23622
= 23623 1
+ 23565 23619
+ 23568 23622
= 23626 23612
= 23622 1
+ 1 23101
+ 23565 23629
+ 5 23118
+ 23568 23631
= 23632 1
+ 23296 23629
+ 51 23634
+ 23300 23631
+ 51 23636
= 23637 246
= 23636 1
+ 23092 23629
+ 1 23640
+ 533 23631
+ 5 23642
= 23643 8
spec 23329 23101 23330
refl 23641
law 23646
subst 23644 23640 23305 23645 23647
spec 23336 23629 23337
subst 23639 23641 23571 23648 23649
refl 23635
law 23651
subst 23638 23634 23571 23650 23652
spec 23614 23629 23615
subst 23633 23635 23572 23653 23654
* 1 23565
+ 23618 23656
* 5 23568
+ 23621 23658
= 23659 1
+ 23565 23656
+ 23568 23658
= 23662 23612
= 23658 1
+ 52 23378
+ 20001 23380
= 23666 1
+ 1 23378
+ 5 23380
= 23669 8
refl 23668
law 23671
subst 23670 23378 23101 23387 23672
+ 1 23380
= 23666 23674
refl 23665
law 23676
subst 23675 52 1 20061 23677
subst 23667 23668 23629 23673 23678
spec 20068 23296 20069
subst 23664 23665 23629 23679 23680
refl 23661
law 23682
subst 23663 23656 23629 23681 23683
+ 1 23658
= 23659 23685
= 23621 1
+ 5619 23419
+ 5619 23421
= 23689 1
+ 51 23419
+ 51 23421
= 23692 246
refl 23691
law 23694
subst 23693 23419 23296 23448 23695
= 23689 23452
refl 23688
law 23698
subst 23697 5619 51 5632 23699
subst 23690 23691 23565 23696 23700
spec 5639 23296 5645
subst 23687 23688 23565 23701 23702
refl 23657
law 23704
subst 23686 23618 23565 23703 23705
subst 23660 23661 23630 23684 23706
spec 5236 23565 8031
subst 23628 23657 23630 23707 23708
subst 23628 23630 23572 23655 23709
refl 23625
law 23711
subst 23627 23619 23572 23710 23712
+ 1 23622
= 23623 23714
refl 23620
law 23716
subst 23715 23618 23565 23703 23717
subst 23624 23625 23573 23713 23718
* 23567 1
+ 55 5234
= 23720 23721
spec 5237 246 5238
spec 23722 23565 23723
subst 23570 23620 23573 23719 23724
subst 23570 23573 23108 23617 23725
* 208 1
s 23727
* 23564 23728
* 23567 23098
= 23730 23720
= 23098 1
+ 23296 51
+ 23300 51
= 23734 1
+ 51 23092
+ 1 23736
spec 21370 23092 21372
+ 23092 51
+ 1 23739
+ 533 51
+ 5 23741
= 23742 8
= 23163 23499
spec 15 23092 2269
spec 23744 51 23745
refl 23740
law 23747
subst 23743 23739 23736 23746 23748
spec 23336 51 23337
subst 23735 23740 23737 23749 23750
subst 23735 23737 23565 23738 23751
s 23296
= 1 23734
+ 23296 0
s 23755
+ 23300 0
s 23757
= 23758 208
add0 23296
law 23760
refl 23756
law 23762
subst 23759 23755 23296 23761 23763
addS 23296 0
law 23765
subst 23735 23756 23753 23764 23766
refl 23733
law 23768
subst 23754 23733 23753 23767 23769
= 23098 208
= 23097 1
* 246 1
* 5233 5
= 23774 1
+ 55 23092
+ 338 533
= 23777 23499
refl 23776
law 23779
subst 23778 55 1 20515 23780
spec 5236 1 8031
subst 23775 23776 23296 23781 23782
= 23097 64
refl 23727
law 23785
subst 23784 208 246 8013 23786
subst 23772 23773 23296 23783 23787
refl 23728
law 23789
subst 23771 23727 23296 23788 23790
subst 23732 23753 23733 23770 23791
subst 23732 23733 23565 23752 23792
refl 23729
law 23794
subst 23731 23728 23565 23793 23795
* 1 23098
= 23099 23797
s 208
= 8073 1
+ 246 51
+ 5233 51
= 23802 1
+ 51 6924
+ 51 7995
= 23805 246
refl 23804
law 23807
subst 23806 6924 246 7994 23808
spec 5604 51 22395
subst 23803 23804 23564 23809 23810
s 246
= 1 23802
+ 246 0
s 23814
+ 5233 0
s 23816
= 23817 208
add0 246
law 23819
refl 23815
law 23821
subst 23818 23814 246 23820 23822
addS 246 0
law 23824
subst 23803 23815 23812 23823 23825
refl 23801
law 23827
subst 23813 23801 23812 23826 23828
= 8073 208
refl 23799
law 23831
subst 23830 208 246 8013 23832
subst 23800 23812 23801 23829 23833
subst 23800 23801 23564 23811 23834
* 23799 23728
refl 23836
law 23837
subst 23798 23799 23564 23835 23838
subst 23100 23729 23566 23796 23839
subst 23100 23566 23108 23726 23840
subst 23100 23108 23111 23563 23841
subst 23095 208 5 23096 23842
mp 23088 23089 23843
intro 23844
mp 23085 2269 23845
intro 23846
gen 23847
mp 211 23079 23848
intro 23849
dne 23850
intro 23851
gen 23852
mp 541 23077 23853
intro 23854
imp 512 89
all 23856
= 18680 17
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
imp 783 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
* 208 5
spec 275 23868 2269
spec 23867 17 23869
imp 791 89
all 23871
imp 23872 89
spec 23871 1 2269
imp 18687 791
* 573 1
+ 23876 5
= 23877 681
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
imp 16437 23882
imp 23883 89
imp 23884 16446
all 23885
= 505 390
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
imp 503 23891
imp 23892 89
= 390 514
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
imp 503 23898
imp 23899 89
imp 23893 23900
all 23901
all 23902
spec 525 127 2269
spec 23903 17 23904
spec 23886 5 23905
spec 23875 1 23906
mp 512 23907 2269
mp 521 23874 23908
intro 23909
mp 23873 2269 23910
intro 23911
gen 23912
mp 23857 23870 23913
intro 23914
dne 23915
gen 23916
gen 23917
gen 23918
mp 532 23855 23919
intro 23920
mp 511 2269 18810
intro 23922
dne 23923
mp 503 2269 23924
mp 509 2269 2269
intro 23926
intro 23927
mp 511 2269 23928
intro 23929
dne 23930
spec 368 1 2269
= 1 18823
subst 23933 505 142 2269 18831
subst 11012 505 514 18832 23934
mp 515 23932 23935
intro 23936
mp 370 2269 23937
intro 23938
gen 23939
mp 508 23931 23940
intro 23941
dne 23942
mp 518 23925 23943
intro 23944
intro 23945
gen 23946
gen 23947
gen 23948
gen 23949
mp 526 23921 23950
intro 23951
= 8 258
imp 23953 89
all 23954
imp 23955 89
imp 23956 483
imp 250 23957
all 23958
imp 23959 487
imp 23960 89
imp 23961 89
imp 250 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
imp 495 23967
all 23968
imp 1131 483
imp 250 23970
all 23971
imp 23972 215
imp 23973 89
imp 23974 89
imp 250 23975
imp 23976 89
imp 23977 89
all 23978
imp 23979 89
ind 495
= 59 183
imp 23982 89
all 23983
imp 23984 89
imp 1131 23985
imp 250 23986
all 23987
imp 117 89
imp 23988 23989
imp 23990 89
imp 23991 89
imp 256 23992
imp 23993 89
spec 23978 208 2269
mp 256 2269 22367
spec 12000 1 12001
spec 11999 0 23997
mp 250 23998 2269
mp 1131 23999 2269
mp 11976 11977 24000
intro 24001
dne 24002
intro 24003
intro 24004
gen 24005
mp 23988 2269 24006
mp 117 24007 18662
intro 24008
mp 23991 23996 24009
intro 24010
mp 23994 23995 24011
intro 24012
mp 23980 23981 24013
= 8 405
imp 24015 89
all 24016
imp 24017 89
imp 24018 483
imp 250 24019
all 24020
imp 802 89
imp 24021 24022
imp 24023 89
imp 24024 89
imp 250 24025
imp 24026 89
imp 24027 89
all 24028
imp 24029 89
* 5 183
= 246 24031
imp 24032 89
all 24033
imp 24034 89
* 17 258
= 59 24036
imp 24037 89
all 24038
imp 24039 89
imp 23956 24040
imp 250 24041
all 24042
= 128 24031
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
imp 24043 24048
imp 24049 89
imp 24050 89
imp 24035 24051
imp 24052 89
spec 24028 23541 2269
spec 450 6 12004
mp 250 24055 2269
spec 256 5 2269
mp 15769 24056 24057
mp 24035 2269 24058
= 1 183
imp 24060 89
spec 12260 183 12262
imp 556 608
imp 250 24063
spec 24064 1 2269
mp 250 24065 2269
spec 466 17 13080
spec 224 183 19374
mp 23956 24068 2269
mp 24061 24069 2269
mp 262 24067 24070
mp 479 24066 24071
mp 483 24062 24072
mp 24040 2269 24073
intro 24074
= 64 24031
spec 24038 5 2269
= 7093 24036
subst 1552 1 183 2269 7494
* 1 258
= 263 24080
spec 66 183 2269
spec 24081 5 24082
subst 24078 183 1 24079 24083
mp 24076 24077 24084
intro 24085
mp 24040 2269 24086
intro 24087
mp 24061 24075 24088
intro 24089
dne 24090
intro 24091
intro 24092
gen 24093
mp 24043 2269 24094
= 8 24031
imp 24096 89
all 24097
imp 24098 89
spec 15837 1 15838
spec 9255 23541 24100
mp 136 24101 2269
spec 474 1 2269
spec 473 6 24103
mp 15769 24104 24057
mp 24099 24102 24105
mp 24047 24095 24106
intro 24107
mp 24050 24059 24108
intro 24109
mp 24053 24054 24110
intro 24111
intro 24112
mp 136 2269 2269
intro 24114
intro 24115
mp 488 2269 24116
intro 24117
dne 24118
mp 136 24113 24119
intro 24120
mp 486 2269 2269
intro 24122
intro 24123
mp 488 2269 24124
intro 24125
dne 24126
mp 486 24121 24127
intro 24128
mp 489 2269 2269
intro 24130
intro 24131
mp 491 2269 24132
intro 24133
dne 24134
mp 489 24129 24135
intro 24136
mp 491 2269 18109
intro 24138
dne 24139
mp 250 24137 24140
intro 24141
mp 492 24142 2269
mp 24030 2269 24143
intro 24144
gen 24145
mp 494 2269 24146
intro 24147
dne 24148
intro 24149
gen 24150
mp 23969 24014 24151
gen 24152
mp 497 23952 24153
intro 24154
+ 11688 1
= 24156 69
imp 24157 89
all 24158
imp 24159 89
= 25 11688
imp 24161 89
all 24162
imp 24163 89
= 128 11690
imp 24165 89
all 24166
imp 24167 89
+ 11690 1
= 24169 5
imp 24170 89
all 24171
imp 24172 89
imp 24173 136
imp 24168 24174
spec 9256 20001 9257
spec 24175 59 24176
= 5 20001
spec 19377 20001 19378
= 1 11688
refl 20001
law 24181
subst 24180 20001 5 20025 24182
mp 24178 24179 24183
mp 24164 24177 24184
= 24169 163
imp 24186 89
all 24187
imp 24188 89
imp 250 24189
imp 11350 24190
all 11471
spec 6826 5 6827
spec 24192 51 24193
spec 24191 1 24194
mp 12972 24195 12994
mp 250 24196 2269
mp 24160 24185 24197
intro 24198
gen 24199
gen 24200
mp 475 24155 24201
intro 24202
+ 9168 1
= 24204 7995
imp 24205 89
all 24206
imp 24207 89
= 15322 18
imp 24209 89
all 24210
imp 24211 89
imp 24212 9253
all 24213
spec 181 5 2269
spec 24214 1 24215
spec 179 51 24216
= 184 7995
imp 24218 89
all 24219
imp 24220 89
= 24204 183
imp 24222 89
all 24223
imp 24224 89
+ 7096 1
= 24226 258
imp 24227 89
all 24228
imp 24229 89
= 24226 5
imp 24231 89
all 24232
imp 24233 89
imp 9247 24234
imp 24230 24235
+ 7101 1
= 24237 17
imp 24238 89
all 24239
imp 24240 89
= 24237 5
imp 24242 89
all 24243
imp 24244 89
imp 123 24245
imp 24241 24246
all 24247
spec 140 7995 2269
spec 24248 6 24249
spec 24236 6924 24250
= 7995 6
imp 9170 24234
spec 125 7995 2269
spec 24253 6 24254
refl 6
law 24256
subst 24060 6 5233 9185 24257
subst 9170 5233 6 24258 9167
mp 24252 24255 24259
mp 24225 24251 24260
= 7 7995
imp 24262 89
all 24263
imp 24264 89
imp 201 9247
imp 13824 24266
spec 12062 208 12063
spec 24267 6924 24268
mp 188 24269 2269
= 208 6924
imp 7992 201
spec 125 208 2269
spec 24272 6924 24273
subst 7996 6924 246 7994 8011
subst 7992 246 6924 24275 8013
mp 24271 24274 24276
mp 24265 24270 24277
mp 24221 24261 24278
mp 24208 24217 24279
intro 24280
gen 24281
gen 24282
mp 468 24203 24283
intro 24284
* 127 64
= 24286 69
spec 12080 64 2269
* 142 1573
= 24289 1
* 453 5
* 1267 17
= 24292 7093
refl 24291
law 24294
subst 24293 453 17 2269 24295
= 1 24292
spec 12855 5 12856
subst 24297 24291 24286 24298 24295
subst 24290 24291 69 24296 24299
mp 24287 24288 24300
intro 24301
mp 12082 2269 24302
intro 24303
gen 24304
mp 456 2269 24305
intro 24306
dne 24307
intro 24308
gen 24309
gen 24310
gen 24311
mp 465 24285 24312
intro 24313
+ 5619 1
= 24315 69
imp 24316 89
all 24317
imp 24318 89
= 246 5619
imp 24320 89
all 24321
imp 24322 89
= 24315 5
imp 24324 89
all 24325
imp 24326 89
imp 24327 250
imp 24323 24328
spec 12000 5619 12001
spec 24329 59 24330
= 51 5619
= 51 1
imp 24333 250
spec 125 51 2269
spec 24334 5619 24335
= 1 5619
refl 5619
law 24338
subst 24337 5619 51 5632 24339
mp 24332 24336 24340
mp 24323 24331 24341
= 24315 163
imp 24343 89
all 24344
imp 24345 89
imp 250 24346
imp 301 24347
= 19564 1267
imp 24349 89
all 24350
imp 24351 89
imp 123 24352
imp 552 24353
all 24354
spec 19579 5 19580
spec 24355 51 24356
spec 24348 1 24357
mp 328 24358 2269
mp 250 24359 2269
mp 24319 24342 24360
intro 24361
intro 24362
gen 24363
gen 24364
mp 452 24314 24365
intro 24366
= 0 345
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
imp 343 24372
imp 24373 89
= 0 366
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
imp 363 24379
imp 24380 89
= 0 382
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
imp 380 24386
imp 24387 89
= 13629 17528
imp 24389 89
imp 13628 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 13186 24395
imp 24396 89
imp 16139 24397
imp 24398 89
imp 24399 419
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 24388 24404
imp 24381 24405
imp 357 24406
all 24407
all 24408
all 24409
imp 24410 89
imp 24374 24411
imp 24412 89
imp 24413 89
imp 24374 24414
imp 24415 89
imp 24416 89
all 24417
imp 24418 89
spec 440 0 2269
* 51 0
s 24421
= 246 24422
imp 24423 89
all 24424
imp 24425 89
* 1 24422
+ 24427 0
= 0 24428
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
imp 24426 24433
imp 24434 89
* 258 0
s 24436
= 184 24437
imp 24438 89
all 24439
imp 24440 89
* 1 24437
+ 24442 17
= 0 24443
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
imp 24441 24448
imp 24449 89
* 374 0
s 24451
= 7 24452
imp 24453 89
all 24454
imp 24455 89
* 1 24452
+ 24457 5
= 0 24458
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
imp 24456 24463
imp 24464 89
imp 24465 1019
imp 24450 24466
imp 357 24467
all 24468
all 24469
all 24470
imp 24471 89
imp 24435 24472
imp 24473 89
imp 24474 89
imp 24435 24475
imp 24476 89
spec 24417 0 2269
= 4943 24422
spec 24424 0 2269
= 4943 1
= 1 24422
= 24422 208
mul0 51
law 24484
refl 24422
law 24486
subst 24483 24421 0 24485 24487
subst 24482 24422 51 24488 24487
subst 24481 51 24422 24489 4947
mp 24479 24480 24490
intro 24491
mp 24426 2269 24492
* 0 24422
+ 24494 0
= 0 24495
spec 24430 0 2269
= 1 24495
= 24495 1
= 24495 4963
= 24494 1
* 0 51
spec 49 51 2269
= 24494 48
refl 24494
law 24505
subst 24504 24422 51 24488 24506
subst 24501 24502 0 24503 24507
refl 24495
law 24509
subst 24500 24494 0 24508 24510
subst 24499 7496 0 7505 24511
subst 24498 24495 0 24512 24510
mp 24496 24497 24513
intro 24514
mp 24432 24493 24515
intro 24516
mp 24435 2269 24517
= 353 127
imp 24519 89
all 24520
imp 24521 89
spec 196 17 2269
= 729 0
imp 24524 89
all 24525
imp 24526 89
imp 112 12059
imp 24527 24528
spec 16985 0 16986
spec 24529 17 24530
mp 357 24531 2269
mp 7787 24532 7811
mp 24522 24523 24533
intro 24534
dne 24535
intro 24536
intro 24537
intro 24538
gen 24539
gen 24540
gen 24541
mp 24471 24518 24542
intro 24543
mp 24474 24518 24544
intro 24545
mp 24477 24478 24546
intro 24547
mp 24419 24420 24548
intro 24549
gen 24550
gen 24551
mp 444 24367 24552
intro 24553
imp 13403 89
imp 11400 89
all 24556
imp 24557 89
spec 24556 5 2269
imp 311 11891
imp 1345 11236
all 24561
imp 11405 11260
all 24563
all 24564
spec 322 127 2269
spec 24565 17 24566
spec 24562 5 24567
spec 24560 1 24568
mp 285 24569 2269
mp 318 24559 24570
intro 24571
mp 24558 2269 24572
intro 24573
gen 24574
mp 287 2269 24575
intro 24576
dne 24577
mp 24555 2269 24578
intro 24579
gen 24580
mp 290 15696 24581
intro 24582
dne 24583
mp 335 2269 24584
intro 24585
= 0 0
imp 206 24587
* 5 0
+ 24589 1
= 24590 17
imp 24591 89
imp 571 24592
imp 24593 89
imp 24594 89
all 24595
imp 24596 89
imp 250 24597
imp 24598 89
imp 24588 24599
imp 24600 89
spec 333 0 2269
intro 4811
mp 24588 2269 24603
mp 24598 24604 15751
intro 24605
mp 24601 24602 24606
intro 24607
mp 335 2269 24608
intro 24609
mp 207 24586 24610
intro 24611
dne 24612
gen 24613
gen 24614
mp 337 24554 24615
intro 24616
mp 297 2269 15782
spec 312 1 2269
mp 285 24619 2269
intro 24620
intro 24621
mp 315 24618 24622
intro 24623
intro 24624
gen 24625
gen 24626
gen 24627
gen 24628
mp 323 24617 24629
intro 24630
imp 1642 89
all 24632
imp 24633 89
imp 13410 89
all 24635
imp 24636 89
= 7 183
imp 24638 89
all 24639
imp 24640 89
+ 13840 5
= 24642 142
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
imp 24641 24647
imp 24648 89
imp 24649 89
all 24650
spec 275 1 2269
spec 274 17 24652
+ 6880 1
= 24654 364
imp 24655 89
imp 13079 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
+ 735 1
= 24665 681
imp 24666 89
imp 21596 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
spec 24673 1 2269
imp 753 24644
imp 24677 89
spec 24659 5 2269
mp 24643 19027 2269
intro 24680
mp 24678 24679 24681
intro 24682
mp 24661 24676 24683
intro 24684
mp 24675 2269 24685
intro 24686
gen 24687
mp 24645 2269 24688
intro 24689
dne 24690
intro 24691
mp 24646 2269 2269
intro 24693
intro 24694
mp 24648 2269 24695
intro 24696
dne 24697
mp 24646 24692 24698
intro 24699
mp 24641 2269 2269
intro 24701
intro 24702
mp 24648 2269 24703
intro 24704
dne 24705
mp 24641 24700 24706
intro 24707
mp 24649 24708 2269
mp 24664 2269 24709
intro 24710
gen 24711
mp 24651 24653 24712
intro 24713
dne 24714
subst 24637 208 5 23096 24715
mp 24634 2269 24716
intro 24717
gen 24718
mp 211 23079 24719
intro 24720
dne 24721
intro 24722
gen 24723
gen 24724
mp 294 24631 24725
intro 24726
= 264 183
imp 24728 89
all 24729
imp 24730 89
imp 24731 89
imp 262 24732
imp 24733 89
imp 24734 89
all 24735
imp 24736 89
imp 274 24737
all 24738
= 24642 0
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
imp 24641 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
ind 274
+ 58 0
= 24751 0
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
imp 256 24756
imp 24757 89
spec 24747 0 2269
* 208 0
+ 24760 0
= 24761 0
spec 24753 0 2269
* 6 0
+ 24764 0
= 24765 1
mul0 208
law 24767
add0 24760
law 24769
subst 24766 24760 0 24768 24770
mp 24762 24763 24771
intro 24772
mp 24755 23996 24773
intro 24774
mp 24758 24759 24775
intro 24776
mp 24749 24750 24777
+ 738 5
= 24779 258
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
imp 13079 24784
imp 24785 89
imp 24786 89
all 24787
imp 24788 89
mp 268 2269 2269
intro 24790
intro 24791
mp 270 2269 24792
intro 24793
dne 24794
+ 18865 5
= 24796 405
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
imp 21596 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
= 6 258
imp 24807 89
+ 8150 1
= 24809 405
imp 24810 89
all 24811
imp 24812 89
+ 738 183
= 24814 258
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
imp 24813 24819
imp 24820 89
spec 24804 6 2269
imp 9164 89
= 16995 5
imp 24824 89
all 24825
imp 24826 89
imp 24823 24827
imp 9247 24828
spec 225 6 2269
spec 24829 258 24830
mp 18143 24831 2269
mp 24808 24832 2269
mp 24813 2269 24833
+ 263 6
= 24835 183
spec 24816 1 2269
+ 735 183
= 24838 1
s 264
s 18854
= 24841 208
refl 24840
law 24843
subst 24842 264 17 2269 24844
addS 263 5
law 24846
subst 24839 24840 183 24845 24847
mp 24836 24837 24848
intro 24849
mp 24818 24834 24850
intro 24851
mp 24821 24822 24852
intro 24853
mp 24806 2269 24854
intro 24855
+ 738 0
= 24857 258
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
imp 13769 24862
imp 24863 89
spec 24804 0 2269
spec 256 127 2269
mp 13769 2269 24866
* 258 208
+ 24868 0
= 24869 183
spec 24859 208 2269
+ 19275 0
= 24872 1
+ 263 258
= 19121 1
+ 64 1
+ 64 183
= 24876 24877
= 1 405
subst 24060 6 258 2269 24257
subst 24879 258 6 24880 11604
+ 58 6
refl 24882
law 24883
subst 24878 6 258 24881 24884
subst 24875 24835 183 24848 24885
mulS 258 1
law 24887
add0 24868
law 24889
subst 24873 24868 24874 24888 24890
subst 24873 24874 183 24886 24891
mp 24870 24871 24892
intro 24893
mp 24861 24867 24894
intro 24895
mp 24864 24865 24896
intro 24897
mp 24806 2269 24898
intro 24899
mp 24808 24856 24900
intro 24901
dne 24902
mp 24806 2269 24903
intro 24904
gen 24905
mp 267 24795 24906
intro 24907
dne 24908
intro 24909
mp 270 2269 19011
intro 24911
dne 24912
mp 262 24910 24913
mp 24789 2269 24914
intro 24915
gen 24916
mp 273 2269 24917
intro 24918
dne 24919
intro 24920
gen 24921
mp 24739 24778 24922
gen 24923
mp 276 24727 24924
intro 24925
gen 15775
mp 257 24926 24927
intro 24928
spec 213 1 2269
mp 207 24930 15749
intro 24931
gen 24932
mp 252 24929 24933
intro 24934
imp 132 89
= 236 235
= 235 12709
imp 24938 13123
imp 6794 24939
= 12709 236
imp 24941 1346
imp 9253 24942
all 24943
spec 241 5 2269
spec 24944 17 24945
spec 24940 1 24946
imp 24022 556
spec 221 17 2269
spec 24948 5 24949
mp 24936 24950 2269
mp 567 24947 24951
* 127 6
= 1 24953
refl 235
law 24955
subst 24954 235 236 2269 24956
mp 24937 24952 24957
subst 1163 5 17 24958 7490
mp 37 2269 24959
intro 24960
= 12709 235
imp 24962 18853
imp 147 24963
= 7945 236
imp 24965 13599
imp 15337 24966
all 24967
spec 241 17 2269
spec 24968 5 24969
spec 24964 1 24970
mp 132 24971 2269
mp 237 24972 2269
mp 37 2269 24973
intro 24974
mp 24936 24961 24975
intro 24976
dne 24977
intro 24978
gen 24979
gen 24980
gen 24981
mp 245 24935 24982
intro 24983
= 23541 0
= 142 143
= 1 7106
refl 7104
law 24988
subst 24987 7104 127 7110 24989
subst 24986 0 1 7495 24990
subst 7831 128 17 2269 24991
intro 24992
= 24876 0
= 11588 0
imp 24995 206
spec 233 64 2269
spec 24996 1 24997
+ 1573 5
= 24999 1
= 1 24031
mulS 1 5
law 25002
refl 23541
law 25004
subst 25001 23541 24876 25003 25005
subst 25000 23541 0 2269 25006
mp 24994 24998 25007
mp 206 24993 25008
intro 25009
+ 24953 23541
+ 24953 0
= 25011 25012
+ 1 24031
= 25014 4963
= 24031 0
imp 25015 25016
+ 1 24036
= 25018 13
= 24036 5
imp 25019 25020
all 25021
spec 46 23541 2269
spec 25022 0 25023
spec 25017 24953 25024
* 142 183
+ 25026 24031
= 25027 1
* 128 6
* 8852 183
= 25030 1
+ 25026 0
= 1 25032
add0 24953
law 25034
refl 25012
law 25036
subst 25033 25012 24953 25035 25037
= 1 25026
refl 24953
law 25040
subst 25039 24953 1611 2269 25041
subst 11682 24953 25012 25038 25042
* 1 183
= 25030 25044
refl 25029
law 25046
subst 25045 128 17 2269 25047
subst 25031 1611 25012 25043 25048
+ 6914 127
+ 64 25050
+ 1 25051
= 1 25030
* 8057 5233
* 8850 9139
= 25055 1
+ 1 64
+ 25057 25050
+ 22614 1
+ 5 11588
= 25059 25060
spec 22 64 19951
spec 25061 25050 25062
* 1 5233
* 127 5233
+ 25064 25065
* 5 9139
* 142 9139
+ 25067 25068
= 25069 1
+ 25057 25065
+ 22614 25068
= 25072 25059
= 25068 1
+ 127 6914
spec 7098 6914 7099
+ 11690 163
+ 7957 161
= 25078 1
+ 127 163
+ 142 161
= 25081 143
refl 25080
law 25083
subst 25082 163 6914 6929 25084
= 25078 7080
spec 53 127 2269
refl 25077
law 25088
subst 25086 11690 127 25087 25089
subst 25079 25080 25075 25085 25090
= 7949 7958
spec 22681 51 22682
spec 25092 5 25093
subst 25074 25077 25075 25091 25094
subst 25074 25075 25050 25076 25095
refl 25071
law 25097
subst 25073 25065 25050 25096 25098
+ 1 25068
= 25069 25100
= 25067 1
+ 52 64
+ 20001 1573
= 25104 11578
refl 25103
law 25106
subst 25105 52 1 20061 25107
spec 20068 5 20069
subst 25102 25103 25057 25108 25109
refl 25066
law 25111
subst 25101 25064 25057 25110 25112
subst 25070 25071 25058 25099 25113
* 8850 1
+ 59 1269
= 25115 25116
spec 79 127 20079
spec 25117 5233 25118
subst 25056 25066 25058 25114 25119
subst 25056 25058 25052 25063 25120
* 8057 6
* 8850 183
= 25123 25115
refl 25122
law 25125
subst 25124 6 5233 9185 25126
subst 25045 128 8057 9404 25047
subst 25031 25122 25054 25127 25128
subst 25031 25054 25052 25121 25129
subst 25053 25029 25052 25130 25047
+ 25050 25057
+ 1472 142
+ 25133 22614
= 25134 1
+ 64 127
+ 1 25136
+ 6914 25137
+ 1573 142
+ 5 25139
+ 1472 25140
= 25141 1
+ 6914 25136
+ 1 25143
+ 1472 25139
+ 5 25145
= 25146 8
+ 1472 11588
+ 1573 6919
= 25148 25149
spec 22804 64 22805
spec 25150 127 25151
refl 25144
law 25153
subst 25147 25143 25051 25152 25154
spec 22804 1 22805
spec 21864 25136 25156
subst 25142 25144 25052 25155 25157
+ 127 25057
+ 6914 25159
+ 142 22614
+ 1472 25161
= 25162 6919
= 25161 1
+ 127 64
+ 1 25165
+ 142 1573
+ 5 25167
= 25168 8
spec 7098 64 7099
refl 25166
law 25171
subst 25169 25165 25136 25170 25172
spec 20393 64 20394
subst 25164 25166 25137 25173 25174
refl 25160
law 25176
subst 25163 25159 25137 25175 25177
+ 25133 1
+ 1472 143
= 25179 25180
+ 12421 5
+ 25182 1
= 25183 22800
all 25184
spec 23 6914 2269
spec 25185 127 25186
spec 25181 25057 25187
subst 25135 25160 25138 25178 25188
subst 25135 25138 25052 25158 25189
+ 25050 23541
+ 25133 24031
= 25192 25179
= 24031 1
= 24031 59
subst 25195 6 5233 9185 25005
subst 25194 25064 25057 25110 25196
refl 25191
law 25198
subst 25193 23541 25057 25197 25199
= 25027 25014
= 25026 1
= 25026 1269
subst 25203 6 5233 9185 25041
subst 25202 25065 25050 25096 25204
refl 25011
law 25206
subst 25201 24953 25050 25205 25207
subst 25028 25191 25132 25200 25208
subst 25028 25132 25052 25190 25209
subst 25028 25052 25029 25131 25210
subst 25028 25029 25012 25049 25211
mp 25013 25025 25212
mp 24985 25010 25213
mp 18853 2269 25214
intro 25215
gen 25216
mp 131 2269 25217
intro 25218
dne 25219
intro 25220
intro 25221
gen 25222
gen 25223
gen 25224
mp 242 24984 25225
intro 25226
+ 5 208
= 25228 0
= 208 0
imp 25229 25230
imp 232 25231
all 25232
= 4963 0
imp 25234 24587
ind 232
mp 25235 25236 24603
= 9 0
nz 8
law 25239
s 18
= 25241 1
+ 17 6
= 1 25243
addS 5 1
law 25245
refl 25228
law 25247
subst 25244 25228 9 25246 25248
subst 25242 25228 0 2269 25249
mp 25238 25240 25250
intro 25251
dne 25252
intro 25253
intro 25254
gen 25255
mp 25233 25237 25256
gen 25257
mp 234 25227 25258
intro 25259
spec 12062 1 12063
spec 13089 5 25261
spec 18470 1 18471
mp 123 25263 2269
mp 202 25264 2269
mp 201 25262 25265
mp 219 25266 2269
mp 12048 12049 25267
intro 25268
dne 25269
intro 25270
intro 25271
gen 25272
gen 25273
mp 230 25260 25274
intro 25275
mp 207 24930 2269
spec 1596 1 2269
+ 405 5
= 25279 1
= 1 148
refl 150
law 25282
subst 25281 150 17 2269 25283
subst 1144 17 150 25284 7485
= 25279 143
+ 51 8057
+ 127 208
+ 142 6
= 1 25289
= 25289 1
+ 127 246
+ 142 5233
= 25293 1
+ 51 128
+ 51 8852
= 25296 246
refl 25295
law 25298
subst 25297 128 8057 9404 25299
+ 142 246
+ 51 143
= 25301 25302
spec 20383 51 20384
spec 25303 1 25304
subst 25294 25295 25287 25300 25305
= 25289 143
refl 25288
law 25308
subst 25307 208 246 8013 25309
subst 25291 25292 25287 25306 25310
subst 25290 25288 25287 25311 25309
+ 7066 1
+ 7068 5
= 25314 1
+ 7068 1
= 25316 25302
spec 5605 127 5606
spec 25317 1 25318
subst 25315 25295 25287 25300 25319
= 25279 13
refl 353
law 25322
subst 25321 258 7066 7120 25323
subst 25280 25313 25287 25320 25324
subst 25280 25287 25288 25312 25325
subst 25286 208 5 23096 25326
subst 25280 150 17 25285 25327
mp 2047 25278 25328
intro 25329
mp 1598 2269 25330
intro 25331
gen 25332
mp 211 25277 25333
intro 25334
dne 25335
mp 2050 2269 25336
intro 25337
= 127 128
= 1 7104
refl 9171
law 25341
subst 25340 9171 17 22751 25342
subst 25339 0 1 7495 25343
subst 7792 25 5 2269 25344
mp 37 2269 25345
intro 25346
dne 25347
mp 2050 2269 25348
intro 25349
mp 207 25338 25350
intro 25351
dne 25352
mp 2050 2269 25353
intro 25354
gen 25355
mp 122 2269 25356
intro 25357
dne 25358
intro 25359
intro 25360
gen 25361
gen 25362
mp 226 25276 25363
intro 25364
= 8 183
imp 25366 89
all 25367
imp 25368 89
imp 1585 25369
all 25370
imp 221 25371
all 25372
imp 112 89
imp 25374 1131
all 25375
ind 221
mp 112 2269 12007
intro 25378
dne 25379
intro 25380
gen 25381
mp 25376 25377 25382
spec 190 1 2269
spec 189 17 25384
spec 24948 1 2269
imp 802 13793
spec 190 17 2269
spec 25387 1 25388
mp 136 25389 2269
subst 12059 208 5 23096 25390
mp 2050 2269 25391
intro 25392
mp 487 25386 25393
mp 479 25385 25394
subst 24018 208 5 23096 25395
mp 13003 2269 25396
intro 25397
gen 25398
mp 211 25277 25399
intro 25400
dne 25401
mp 25369 2269 25402
intro 25403
spec 112 6 2269
subst 23956 0 1 7495 25405
mp 25369 2269 25406
intro 25407
mp 207 25404 25408
intro 25409
dne 25410
intro 25411
gen 25412
intro 25413
gen 25414
mp 25373 25383 25415
mp 222 25365 25416
intro 25417
imp 25230 89
= 6 208
imp 25420 89
all 25421
imp 25422 89
imp 25419 25423
imp 213 25424
all 25425
imp 24587 89
= 0 208
imp 25428 89
all 25429
imp 25430 89
imp 25427 25431
ind 213
mp 24587 2269 4811
intro 25434
dne 25435
intro 25436
mp 25432 25433 25437
= 208 208
spec 25421 1 2269
refl 208
law 25441
mp 25439 25440 25442
intro 25443
intro 25444
intro 25445
gen 25446
mp 25426 25438 25447
mp 214 25418 25448
intro 25449
mp 201 25262 2269
spec 125 1 2269
spec 124 5 25452
subst 1163 5 1 2269 7490
mp 1552 25453 25454
mp 219 25451 25455
mp 12048 12049 25456
intro 25457
intro 25458
gen 25459
gen 25460
mp 205 25450 25461
intro 25462
nz 1
law 25464
= 25228 7999
+ 1 6
= 25467 4963
= 6 0
imp 25468 25469
+ 1 183
= 25471 13
= 183 5
imp 25472 25473
all 25474
spec 46 208 2269
spec 25475 0 25476
spec 25470 5 25477
= 25243 1
= 1 9171
refl 7999
law 25481
subst 25480 7999 5 9175 25482
subst 22378 5 7999 25483 2269
+ 17 5233
= 25485 1
spec 9199 1 9205
subst 25486 5603 22375 22385 25487
= 25243 25
subst 25489 208 246 8013 25248
subst 25479 21369 22375 25488 25490
subst 25479 22375 7 22393 25491
subst 25479 7 7999 25484 25492
mp 25466 25478 25493
mp 25230 25465 25494
mp 89 2269 25495
intro 25496
gen 25497
mp 194 2269 25498
intro 25499
dne 25500
intro 25501
gen 25502
mp 197 25463 25503
intro 25504
spec 13822 1 2269
= 11800 208
= 1 150
refl 25
law 25509
subst 25508 25 5 2269 25510
subst 1163 5 25 25511 7490
= 11800 1
+ 51 42
s 25
= 1 11801
= 11801 1
+ 42 51
+ 14839 51
= 25519 1
+ 1 9139
spec 21370 17 21372
+ 1 9168
+ 5 7096
= 25524 8
refl 25523
law 25526
subst 25525 9168 9139 22746 25527
+ 14839 1
= 25529 9201
spec 22 17 19951
spec 25530 51 25531
subst 25520 25523 25521 25528 25532
subst 25520 25521 25514 25522 25533
s 42
= 1 25519
+ 42 0
s 25537
+ 14839 0
s 25539
= 25540 208
add0 42
law 25542
refl 25538
law 25544
subst 25541 25537 42 25543 25545
addS 42 0
law 25547
subst 25520 25538 25535 25546 25548
refl 25518
law 25550
subst 25536 25518 25535 25549 25551
= 11801 208
refl 25515
law 25554
subst 25553 25 42 14873 25555
subst 25517 25535 25518 25552 25556
subst 25517 25518 25514 25534 25557
subst 25516 25515 25514 25558 25555
+ 7066 5
= 25560 1
+ 51 150
= 25562 246
refl 9198
law 25564
subst 25563 25 42 14873 25565
= 25313 25295
spec 5605 17 5606
spec 25567 1 25568
subst 25561 9198 25514 25566 25569
= 11800 13
refl 184
law 25572
subst 25571 183 9139 22761 25573
subst 25513 10341 25514 25570 25574
subst 25513 25514 25515 25559 25575
subst 25507 25 5 25512 25576
mp 185 25506 25577
intro 25578
mp 13824 2269 25579
intro 25580
gen 25581
mp 122 2269 25582
intro 25583
dne 25584
intro 25585
gen 25586
gen 25587
mp 191 25505 25588
intro 25589
spec 145 1 2269
+ 128 5
= 25592 18
= 15322 128
= 8852 127
imp 25594 25595
= 17656 8
= 17655 5
imp 25597 25598
all 25599
spec 40 128 2269
spec 25600 17 25601
spec 25596 5 25602
+ 8852 17
= 25604 1
+ 1 14839
+ 148 5
= 1 25607
= 25607 1
+ 10970 5
= 25610 1
+ 5 8057
spec 32 127 20243
+ 17 8852
= 25614 25
refl 9201
law 25616
subst 25615 128 8057 9404 25617
+ 10970 1
+ 17 143
= 25619 25620
spec 9219 127 9220
spec 25621 1 25622
subst 25611 9201 25612 25618 25623
subst 25611 25612 25606 25613 25624
= 25607 13
refl 174
law 25627
subst 25626 150 14839 15146 25628
subst 25609 25529 25606 25625 25629
subst 25608 174 25606 25630 25628
+ 8057 5
= 10873 1
+ 1 150
= 10979 8
refl 25634
law 25636
subst 25635 150 14839 15146 25637
+ 8850 1
= 25639 20392
spec 22 127 19951
spec 25640 5 25641
subst 25633 25634 25606 25638 25642
= 25604 42
refl 25592
law 25645
subst 25644 128 8057 9404 25646
subst 25605 25632 25606 25643 25647
subst 25605 25606 174 25631 25648
subst 25605 174 18 2269 25649
mp 25593 25603 25650
mp 129 25591 25651
intro 25652
mp 147 2269 25653
intro 25654
gen 25655
mp 177 2269 25656
intro 25657
dne 25658
intro 25659
gen 25660
gen 25661
gen 25662
mp 182 25590 25663
intro 25664
= 7007 161
imp 25666 89
all 25667
imp 25668 89
= 7019 6773
imp 25670 89
all 25671
imp 25672 89
+ 6914 1269
+ 6773 25674
= 25675 161
spec 25671 25674 2269
+ 1472 64
+ 6866 25678
= 25679 1574
= 1 8894
refl 648
law 25682
subst 25681 648 142 2269 25683
subst 9128 142 648 25684 9130
* 8894 5
+ 1472 25686
+ 6866 25687
* 8894 1
= 25688 25689
subst 9403 128 17 2269 9406
subst 1144 17 128 25691 7485
= 25688 1
+ 6914 12421
+ 7965 25694
+ 64 25695
* 648 128
* 8894 8852
= 1 25698
= 25698 1
* 9132 8057
* 9192 8850
= 25702 1
+ 64 6914
+ 7965 12421
+ 25704 25705
+ 1573 1472
+ 14592 12431
+ 25707 25708
= 25709 1
+ 6914 25705
+ 64 25711
+ 1472 25708
+ 1573 25713
= 25714 11588
+ 1472 19883
+ 14592 6919
= 25716 25717
spec 22804 7965 22805
spec 25718 12421 25719
refl 25712
law 25721
subst 25715 25711 25695 25720 25722
+ 25707 1
= 25724 25149
spec 20732 6914 20733
spec 25725 25705 25726
subst 25710 25712 25696 25723 25727
* 5 8057
* 364 8057
+ 25729 25730
* 17 8850
* 681 8850
+ 25732 25733
= 25734 1
+ 25704 25730
+ 25707 25733
= 25737 25724
= 25733 1
+ 1236 6773
+ 1001 6866
= 25741 1
+ 7965 6773
+ 14592 6866
= 25744 19883
spec 8855 127 8856
refl 25743
law 25747
subst 25745 6773 12421 25746 25748
+ 1 6866
= 25741 25750
refl 25740
law 25752
subst 25751 1236 7965 20455 25753
subst 25742 25743 25705 25749 25754
spec 15589 1 15590
spec 7984 127 25756
subst 25739 25740 25705 25755 25757
refl 25736
law 25759
subst 25738 25730 25705 25758 25760
+ 1 25733
= 25734 25762
= 25732 1
+ 59 6914
+ 69 1472
= 25766 6920
refl 25765
law 25768
subst 25767 59 64 21914 25769
spec 20016 1 20017
spec 72 127 25771
subst 25764 25765 25704 25770 25772
refl 25731
law 25774
subst 25763 25729 25704 25773 25775
subst 25735 25736 25706 25761 25776
* 9192 1
+ 70 2070
= 25778 25779
* 150 1
+ 453 59
= 25781 25782
all 25783
spec 80 5 2269
spec 25784 364 25785
spec 25780 8057 25786
subst 25703 25731 25706 25777 25787
subst 25703 25706 25696 25728 25788
* 9132 128
* 9192 8852
= 25791 25778
refl 25790
law 25793
subst 25792 128 8057 9404 25794
* 1 8852
= 25698 25796
refl 25697
law 25798
subst 25797 648 9132 9148 25799
subst 25700 25790 25701 25795 25800
subst 25700 25701 25696 25789 25801
subst 25699 25697 25696 25802 25799
+ 7965 6914
+ 64 25804
+ 12421 25805
+ 14592 1472
+ 1573 25807
+ 12431 25808
= 25809 1
+ 12421 25804
+ 64 25811
+ 12431 25807
+ 1573 25813
= 25814 11588
= 25813 1
+ 12421 6914
+ 7965 25817
+ 12431 1472
+ 14592 25819
= 25820 19883
+ 12431 1
+ 1 12431
= 25822 25823
spec 15 12421 2269
spec 25824 6914 25825
refl 25818
law 25827
subst 25821 25817 25694 25826 25828
+ 12431 19883
+ 14592 25822
= 25830 25831
+ 12536 8
+ 12536 1
+ 5 25834
= 25833 25835
all 25836
spec 34 12421 2269
spec 25837 7965 25838
spec 25832 6914 25839
subst 25816 25818 25695 25829 25840
refl 25812
law 25842
subst 25815 25811 25695 25841 25843
+ 12431 11588
+ 1573 25822
= 25845 25846
spec 25837 64 25838
spec 25847 25804 25848
subst 25810 25812 25696 25844 25849
* 648 1
+ 6914 25851
+ 12421 25852
+ 12431 25687
= 25854 25822
= 25687 1
+ 64 7965
+ 6914 25857
+ 1573 14592
+ 1472 25859
= 25860 1
+ 6914 7965
+ 64 25862
+ 1472 14592
+ 1573 25864
= 25865 11588
spec 6921 7965 6922
refl 25863
law 25868
subst 25866 25862 25804 25867 25869
spec 25150 7965 25151
subst 25861 25863 25805 25870 25871
= 25687 6919
= 25686 1
* 9132 1
* 9192 5
= 25876 1
+ 59 1236
+ 69 1001
= 25879 1
+ 64 1236
+ 1573 1001
= 25882 11588
refl 25881
law 25884
subst 25883 1236 7965 20455 25885
= 25879 15558
refl 25878
law 25888
subst 25887 59 64 21914 25889
subst 25880 25881 25857 25886 25890
spec 25780 1 25786
subst 25877 25878 25857 25891 25892
= 25686 64
refl 25851
law 25895
subst 25894 648 9132 9148 25896
subst 25874 25875 25857 25893 25897
refl 25852
law 25899
subst 25873 25851 25857 25898 25900
subst 25856 25858 25805 25872 25901
refl 25853
law 25903
subst 25855 25852 25805 25902 25904
+ 1 25687
= 25688 25906
+ 6773 25852
refl 25908
law 25909
subst 25907 6773 12421 25746 25910
subst 25693 25853 25806 25905 25911
subst 25693 25806 25696 25850 25912
subst 25693 25696 25697 25803 25913
subst 25690 128 17 25692 25914
subst 25680 648 142 25685 25915
mp 25676 25677 25916
intro 25917
mp 25673 2269 25918
intro 25919
gen 25920
mp 131 2269 25921
intro 25922
dne 25923
mp 25669 2269 25924
intro 25925
gen 25926
mp 146 2269 25927
intro 25928
dne 25929
intro 25930
intro 25931
gen 25932
gen 25933
gen 25934
gen 25935
mp 173 25665 25936
intro 25937
+ 10980 1
= 25939 148
imp 25940 89
all 25941
imp 25942 89
+ 11786 1
= 25944 10980
imp 25945 89
all 25946
imp 25947 89
+ 10980 8
= 25949 148
spec 25946 8 2269
+ 11786 18
= 25952 8057
= 25952 9109
= 25952 1
+ 127 364
+ 5 25956
+ 1 25957
+ 648 128
+ 8894 8852
= 1 25960
= 25960 1
+ 9132 8057
+ 9192 8850
= 25964 1
+ 1 25956
+ 5 25966
spec 32 25956 20243
+ 364 8057
+ 5 25969
+ 681 8850
+ 17 25971
= 25972 25
= 25971 1
+ 1 10980
+ 5 11786
= 25976 8
spec 9146 127 9147
refl 25975
law 25979
subst 25977 10980 25956 25978 25980
spec 9158 1 9159
spec 14830 127 25982
subst 25974 25975 25966 25981 25983
refl 25970
law 25985
subst 25973 25969 25966 25984 25986
spec 9217 8057 9221
subst 25965 25970 25967 25987 25988
subst 25965 25967 25958 25968 25989
+ 9132 128
+ 9192 8852
= 25992 9215
refl 25991
law 25994
subst 25993 128 8057 9404 25995
+ 1 8852
= 25960 25997
refl 25959
law 25999
subst 25998 648 9132 9148 26000
subst 25962 25991 25963 25996 26001
subst 25962 25963 25958 25990 26002
subst 25961 25959 25958 26003 26000
+ 25956 13
+ 142 681
+ 26006 7937
= 26007 1
+ 1 9132
+ 127 26009
+ 5 9192
+ 142 26011
= 26012 1
+ 127 9132
+ 1 26014
+ 142 9192
+ 5 26016
= 26017 8
+ 142 25
= 26019 25620
spec 20383 5 20384
spec 26020 364 26021
refl 26015
law 26023
subst 26018 26014 25957 26022 26024
spec 20393 9132 20394
subst 26013 26015 25958 26025 26026
+ 364 13
+ 127 26028
+ 681 7937
+ 142 26030
= 26031 143
= 26030 1
+ 1 648
+ 5 8894
= 26035 8
refl 26034
law 26037
subst 26036 648 9132 9148 26038
spec 14830 5 25982
subst 26033 26034 26009 26039 26040
refl 26029
law 26042
subst 26032 26028 26009 26041 26043
+ 26006 1
+ 142 3549
= 26045 26046
= 15329 20380
all 26048
spec 23 127 2269
spec 26049 364 26050
spec 26047 13 26051
subst 26008 26029 26010 26044 26052
subst 26008 26010 25958 26027 26053
+ 25956 8
+ 26006 18
= 26056 26045
refl 26055
law 26058
subst 26057 8 13 15293 26059
+ 1 18
= 25952 26061
refl 25949
law 26063
subst 26062 10980 25956 25978 26064
subst 25955 26055 26005 26060 26065
subst 25955 26005 25958 26054 26066
subst 25955 25958 25959 26004 26067
subst 25954 128 17 25692 26068
subst 25953 648 142 25685 26069
mp 25950 25951 26070
intro 26071
mp 25948 2269 26072
intro 26073
gen 26074
mp 131 2269 26075
intro 26076
dne 26077
mp 25943 2269 26078
intro 26079
gen 26080
mp 146 2269 26081
intro 26082
dne 26083
intro 26084
intro 26085
gen 26086
gen 26087
gen 26088
gen 26089
mp 160 25938 26090
intro 26091
= 20391 17
spec 6814 8 2269
+ 364 18
= 26095 1
= 26095 13
= 1 17655
subst 26098 8852 127 2269 17778
subst 1565 127 8852 26099 7481
+ 1 8850
+ 17655 5
= 1 26102
= 26102 1
+ 10178 5
= 26105 1
+ 5 7097
spec 32 142 20243
+ 17 648
= 26109 25
spec 7954 1 7955
refl 20392
law 26112
subst 26110 143 7097 26111 26113
spec 10361 1 10362
subst 26106 20392 26107 26114 26115
subst 26106 26107 26101 26108 26116
= 26102 13
spec 7954 5 7955
refl 15322
law 26120
subst 26118 8852 8850 26119 26121
subst 26104 25639 26101 26117 26122
subst 26103 15322 26101 26123 26121
+ 142 13
+ 364 7937
= 26126 1
+ 5 17655
= 26128 8
refl 25997
law 26130
subst 26129 8852 8850 26119 26131
spec 14831 1 14832
spec 20382 5 26133
subst 26127 25997 26101 26132 26134
= 26095 6812
refl 20391
law 26137
subst 26136 8 13 15293 26138
subst 26096 26125 26101 26135 26139
subst 26096 26101 15322 26124 26140
subst 26097 8852 127 26100 26141
subst 26096 128 17 25692 26142
mp 26093 26094 26143
intro 26144
mp 6816 2269 26145
intro 26146
gen 26147
mp 131 2269 26148
intro 26149
dne 26150
mp 9253 2269 26151
intro 26152
gen 26153
mp 131 2269 26154
intro 26155
dne 26156
intro 26157
intro 26158
gen 26159
gen 26160
gen 26161
mp 141 26092 26162
intro 26163
= 7999 1
spec 121 0 2269
= 9171 1
subst 26167 5 1 2269 9175
mp 26165 26166 26168
intro 26169
intro 26170
gen 26171
gen 26172
mp 126 26164 26173
intro 26174
= 6924 208
spec 115 51 2269
= 1 6
subst 26178 208 246 8013 25442
subst 7997 246 208 26179 7994
mp 26176 26177 26180
intro 26181
gen 26182
mp 118 26175 26183
intro 26184
spec 110 1 2269
mp 3 26186 13533
intro 26187
gen 26188
mp 113 26185 26189
intro 26190
= 4963 1
spec 105 0 2269
mp 26192 26193 8003
intro 26194
gen 26195
mp 108 26191 26196
intro 26197
* 1 0
= 26199 0
spec 100 0 2269
mul0 1
law 26202
mp 26200 26201 26203
intro 26204
gen 26205
mp 103 26198 26206
intro 26207
spec 95 1 2269
mp 56 26209 20515
intro 26210
gen 26211
mp 98 26208 26212
intro 26213
spec 90 51 2269
mp 53 26215 20061
intro 26216
gen 26217
mp 93 26214 26218
intro 26219
* 69 208
* 17 236
= 26221 26222
imp 84 26223
all 26224
* 59 0
* 5 26199
= 26226 26227
ind 84
* 69 0
= 26230 1
= 13430 70
= 1 24589
refl 26199
law 26234
subst 26233 26199 0 26203 26235
refl 24589
law 26237
subst 26232 0 26199 26236 26238
= 1 13430
mul0 5
law 26241
subst 26240 24589 0 26242 26238
subst 4786 24589 26227 26239 26243
mul0 59
law 26245
subst 26231 0 26227 26244 26246
mp 26228 26229 26247
* 306 6
= 26249 1
+ 82 69
* 306 5
+ 26252 306
= 26253 1
+ 83 69
+ 23019 306
= 26256 1
+ 59 5
* 17 26258
+ 69 17
* 127 26260
= 26261 453
= 1 1611
mulS 5 1
law 26264
refl 236
law 26266
subst 26263 236 26258 26265 26267
refl 26259
law 26269
subst 26262 26258 236 26268 26270
= 1 26261
* 127 281
+ 23019 453
= 26273 26274
spec 11710 59 11711
spec 26275 5 26276
subst 26272 26259 26255 26277 26270
subst 26257 26259 26222 26271 26278
= 26253 11697
refl 26251
law 26281
subst 26280 82 83 2269 26282
subst 26254 26255 26222 26279 26283
mulS 69 1
law 26285
subst 26250 26251 26222 26284 26286
intro 26287
gen 26288
mp 26225 26248 26289
gen 26290
gen 26291
mp 87 26220 26292
intro 26293
* 3353 5
= 26295 1
* 1 18
* 5 3353
= 26298 1
+ 7093 64
+ 6914 1573
= 26301 1
+ 70 64
+ 163 1573
= 26304 1621
spec 66 1 2269
spec 65 5 26306
refl 26303
law 26308
subst 26305 64 59 26307 26309
= 26301 11578
spec 65 17 26306
refl 26300
law 26313
subst 26311 7093 70 26312 26314
subst 26302 26303 77 26310 26315
* 5 128
+ 6914 59
= 26317 26318
spec 73 17 20053
spec 26319 5 26320
subst 26299 26300 77 26316 26321
* 3353 1
* 1 3353
= 26323 26324
spec 66 18 2269
spec 26325 1 26326
subst 26296 26297 77 26322 26327
gen 26328
gen 26329
gen 26330
mp 81 26294 26331
intro 26332
* 17 25228
+ 69 235
= 26334 26335
imp 72 26336
all 26337
* 5 4963
+ 59 24589
= 26339 26340
ind 72
* 17 7999
= 26343 1
= 69 1
+ 59 0
+ 69 0
= 26347 281
refl 26346
law 26349
subst 26348 0 24589 26243 26350
= 1 26347
add0 59
law 26353
subst 26352 26346 59 26354 26350
subst 26345 26346 26340 26351 26355
= 26343 70
refl 26339
law 26358
subst 26357 4963 1 8003 26359
subst 26344 59 26340 26356 26360
mp 26341 26342 26361
* 127 25243
= 26363 1
* 17 9
* 127 25241
= 26366 1
+ 68 17
* 127 18
+ 26369 127
= 26370 1
+ 71 17
+ 306 163
+ 26373 127
= 26374 1
+ 70 17
+ 69 26376
+ 163 127
+ 306 26378
= 26379 307
mulS 17 1
law 26381
subst 24954 235 26376 26382 24956
refl 26377
law 26384
subst 26380 26376 235 26383 26385
+ 26373 1
+ 306 1621
= 26387 26388
+ 13583 1
+ 1331 8
= 26390 26391
all 26392
spec 23 69 2269
spec 26393 70 26394
spec 26389 17 26395
subst 26375 26377 26335 26386 26396
= 26370 8057
refl 26368
law 26399
subst 26398 68 71 2269 26400
subst 26371 26372 26335 26397 26401
mulS 17 8
law 26403
subst 26367 26368 26335 26402 26404
= 26363 453
refl 26334
law 26407
subst 26406 25228 9 25246 26408
subst 26364 26365 26335 26405 26409
intro 26410
gen 26411
mp 26338 26362 26412
gen 26413
gen 26414
mp 75 26333 26415
intro 26416
= 236 23868
imp 65 26418
all 26419
= 26199 48
ind 65
= 24589 1
= 1 13535
spec 49 1 2269
refl 48
law 26426
subst 26424 48 0 26425 26427
subst 26423 0 48 26428 26203
mp 26421 26422 26429
= 1611 1
= 26260 1
+ 64 5
= 1 16042
spec 62 1 2269
spec 61 5 26435
refl 23868
law 26437
subst 26434 23868 26433 26436 26438
= 26260 42
refl 26258
law 26441
subst 26440 59 64 2269 26442
subst 26432 26433 23868 26439 26443
subst 26431 26258 23868 26444 26265
intro 26445
gen 26446
mp 26420 26430 26447
gen 26448
mp 67 26417 26449
intro 26450
* 6 208
+ 236 208
= 26452 26453
imp 61 26454
all 26455
+ 26199 0
= 24760 26457
ind 61
= 24764 1
+ 24589 0
= 1 26461
add0 26199
law 26463
refl 26457
law 26465
subst 26462 26457 26199 26464 26466
subst 4786 26199 26457 26467 26236
subst 26460 0 26457 26468 24768
mp 26458 26459 26469
* 183 6
= 26471 1
+ 13837 183
= 26473 1
+ 60 6
+ 69 5
+ 26476 183
= 26477 1
+ 60 5
s 26479
+ 26476 17
s 26481
= 26482 1
+ 26258 1
s 26484
+ 26260 5
s 26486
= 26487 1
+ 26258 208
+ 26260 6
= 26490 25467
refl 26489
law 26492
subst 26491 26258 236 26268 26493
= 1 26490
addS 26258 1
law 26496
subst 26495 26489 26485 26497 26493
subst 26488 26489 26453 26494 26498
= 26482 208
+ 26476 1
+ 281 5
= 26501 26502
+ 631 1
+ 307 5
= 26504 26505
all 26506
spec 29 59 2269
spec 26507 1 26508
spec 26503 5 26509
refl 26480
law 26511
subst 26500 26479 26484 26510 26512
subst 26483 26485 26453 26499 26513
addS 60 5
law 26515
subst 26478 26480 26453 26514 26516
= 26473 25471
subst 26518 58 60 2269 24884
subst 26474 26475 26453 26517 26519
mulS 6 1
law 26521
subst 26472 24882 26453 26520 26522
intro 26523
gen 26524
mp 26456 26470 26525
gen 26526
mp 63 26451 26527
intro 26528
* 51 208
= 26530 208
imp 56 26531
all 26532
= 24421 0
ind 56
mp 26534 26535 24485
* 51 6
= 26537 1
+ 55 51
+ 338 51
= 26540 1
+ 55 0
s 26542
+ 338 0
s 26544
= 26545 1
s 55
= 339 208
refl 26547
law 26549
subst 26548 55 1 2269 26550
= 26545 208
add0 55
law 26553
refl 26543
law 26555
subst 26552 26542 55 26554 26556
subst 26546 26547 208 26551 26557
addS 55 0
law 26559
subst 26541 26543 208 26558 26560
mulS 51 1
law 26562
subst 26538 26539 208 26561 26563
intro 26564
gen 26565
mp 26533 26536 26566
mp 57 26529 26567
intro 26568
= 20001 1
+ 26199 1
+ 24589 5
= 26572 1
= 26572 13
refl 26571
law 26575
subst 26574 26199 0 26203 26576
subst 26573 2 1 13533 26577
mulS 1 0
law 26579
subst 26570 26571 1 26578 26580
gen 26581
mp 54 26569 26582
intro 26583
* 0 208
= 26585 0
imp 49 26586
all 26587
= 7487 0
ind 49
mp 26589 26590 7500
* 0 6
= 26592 1
+ 48 0
+ 13535 0
= 26595 1
add0 48
law 26597
subst 26596 48 0 2269 26598
mulS 0 1
law 26600
subst 26593 26594 0 26599 26601
intro 26602
gen 26603
mp 26588 26591 26604
mp 50 26584 26605
intro 26606
= 128 25
imp 26608 18853
= 143 8
imp 26610 13599
all 26611
spec 40 17 2269
spec 26612 5 26613
spec 26609 1 26614
= 150 1
= 14839 1
spec 14 5 7993
subst 26617 13 8 26618 2269
subst 26616 42 8 26619 14873
mp 36 26615 26620
intro 26621
gen 26622
gen 26623
gen 26624
mp 47 26607 26625
intro 26626
+ 17 208
= 26628 25228
imp 26629 37
imp 38 26630
all 26631
= 7999 4963
imp 26633 119
ind 38
subst 26167 4963 1 8003 2269
subst 1347 7999 1 26636 25483
intro 26637
mp 26634 26635 26638
= 25515 9
inj 25 8
law 26641
+ 127 6
= 26643 1
subst 26644 25228 9 25246 2269
= 1 26643
addS 17 1
law 26647
refl 26628
law 26649
subst 26646 26628 25515 26648 26650
subst 25517 26628 9 26645 26651
mp 26640 26642 26652
mp 36 2269 26653
intro 26654
intro 26655
gen 26656
mp 26632 26639 26657
gen 26658
gen 26659
mp 41 26627 26660
intro 26661
+ 127 18
= 26663 1
+ 3353 5
= 26665 1
+ 7937 1
spec 10975 1 10976
= 26665 13
refl 19
law 26670
subst 26669 18 7937 9415 26671
subst 26666 26667 31 26668 26672
= 1 26665
+ 3353 1
= 26675 20644
spec 20667 5 20668
spec 26676 1 26677
subst 26674 19 20 26678 26671
subst 26664 19 31 26673 26679
gen 26680
gen 26681
gen 26682
mp 35 26662 26683
intro 26684
+ 17 13
+ 150 17
= 1 26687
spec 20667 1 20668
spec 9218 5 26689
refl 26
law 26691
subst 26688 26 26686 26690 26692
= 26663 128
refl 20
law 26695
subst 26694 8 13 15293 26696
subst 26664 26686 26 26693 26697
subst 26666 20 26 26698 26678
gen 26699
gen 26700
gen 26701
mp 30 26685 26702
intro 26703
+ 18 208
+ 17 25228
= 26705 26706
imp 21 26707
all 26708
+ 8 0
+ 5 4963
= 26710 26711
ind 21
+ 18 0
= 26714 1
= 1 7999
refl 4963
law 26717
subst 26716 4963 1 8003 26718
subst 16109 1 4963 26719 16357
add0 8
law 26721
subst 26715 8 26711 26720 26722
mp 26712 26713 26723
+ 3353 6
= 26725 1
s 19
s 26665
= 26728 1
s 20
s 26663
= 26731 1
+ 17 9
+ 127 25241
= 26734 128
refl 26733
law 26736
subst 26735 9 25228 25249 26737
= 1 26734
addS 17 8
law 26740
subst 26739 26733 26730 26741 26737
subst 26732 26733 26706 26738 26742
= 26728 208
refl 26727
law 26745
subst 26744 19 20 2269 26746
subst 26729 26730 26706 26743 26747
addS 18 1
law 26749
subst 26726 26727 26706 26748 26750
intro 26751
gen 26752
mp 26709 26724 26753
gen 26754
gen 26755
mp 24 26704 26756
intro 26757
= 25228 22370
imp 14 26759
all 26760
= 4963 2
ind 14
= 1 15323
refl 2
law 26765
subst 26764 2 1 13533 26766
subst 26165 1 2 26767 8003
mp 26762 26763 26768
s 13
= 1 22373
spec 11 1 2269
spec 10 5 26772
subst 26771 22370 26770 26773 22399
= 25241 208
refl 9
law 26776
subst 26775 8 13 2269 26777
subst 25242 26770 22370 26774 26778
subst 25479 9 22370 26779 25246
intro 26780
gen 26781
mp 26761 26769 26782
gen 26783
mp 16 26758 26784
intro 26785
+ 6 208
s 25228
= 26787 26788
imp 10 26789
all 26790
+ 208 0
= 26792 7998
ind 10
+ 6 0
= 26795 1
subst 25420 1 4963 26719 25442
add0 208
law 26798
subst 26796 208 7998 26797 26799
mp 26793 26794 26800
+ 183 6
= 26802 1
s 7
s 22376
= 26805 1
s 9
s 25241
= 26808 208
refl 26807
law 26810
subst 26809 9 25228 25249 26811
= 26805 208
refl 26804
law 26814
subst 26813 7 9 2269 26815
subst 26806 26807 26788 26812 26816
addS 6 1
law 26818
subst 26803 26804 26788 26817 26819
intro 26820
gen 26821
mp 26791 26801 26822
gen 26823
mp 12 26786 26824
intro 26825
+ 0 208
= 26827 208
imp 3 26828
all 26829
= 7496 0
ind 3
mp 26831 26832 7505
+ 0 6
= 26834 1
s 2
s 15323
= 26837 208
refl 26836
law 26839
subst 26838 2 1 2269 26840
addS 0 1
law 26842
subst 26835 26836 208 26841 26843
intro 26844
gen 26845
mp 26830 26833 26846
mp 4 26826 26847"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n0 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → ((((n0 * n11) + n12) = ((Nat.succ n8) * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n9 + n11)) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n1 = 0) → (n11 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n1) → False)) → False) → ((((n1 * n11) + n12) = ((Nat.succ n8) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n9 + n11)) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 + n5) = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n6) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n6) = n1))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → (∃ n11 : Nat, ((((n0 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n0)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (((n0 * n11) + n12) = ((Nat.succ n8) * n1)))))) ∧ (n10 = (n9 + n11)))))))))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → (∃ n11 : Nat, ((((n1 = 0) → (n11 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n1)) ∧ (((n1 * n11) + n12) = ((Nat.succ n8) * n0)))))) ∧ (n10 = (n9 + n11)))))))))))))) ∧ ((n4 + n5) = (n2 * n3)))))))))))))) :=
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
