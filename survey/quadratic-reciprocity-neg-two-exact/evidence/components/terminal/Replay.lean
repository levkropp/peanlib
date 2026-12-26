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
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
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
v n5
v n3
+ 28 28
s 29
= 27 30
* 5 3
= 32 27
imp 33 7
all 34
imp 35 7
imp 36 7
* 1 11
s 38
= 4 39
imp 40 7
all 41
imp 42 7
v n2
* 3 39
+ 45 1
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
s 44
+ 54 3
v n8
= 55 56
imp 57 7
all 58
imp 59 7
s 11
+ 61 3
* 54 28
s 63
= 62 64
imp 65 7
all 66
imp 67 7
v n4
* 3 64
+ 70 11
= 69 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 68 76
imp 77 7
v n9
* 11 79
s 80
+ 81 3
s 54
* 83 28
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 80
= 69 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 78 98
imp 60 99
all 100
all 101
s 27
+ 103 3
s 5
* 105 11
s 106
= 104 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 27
= 44 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 120 7
imp 102 121
imp 122 7
imp 123 7
imp 53 124
imp 125 7
imp 126 7
all 127
imp 128 7
imp 129 7
all 130
imp 131 7
+ 1 3
= 133 39
imp 134 7
all 135
imp 136 7
+ 45 0
= 44 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 137 143
imp 144 7
v n10
= 146 0
* 79 54
= 3 148
imp 147 149
v n11
= 133 151
imp 152 7
all 153
imp 154 7
= 62 151
imp 156 7
all 157
imp 158 7
* 151 3
+ 160 11
s 28
* 146 162
= 161 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 159 168
imp 169 7
imp 155 170
imp 171 7
imp 150 172
imp 173 7
s 79
+ 175 3
= 176 11
imp 177 7
all 178
imp 179 7
imp 180 7
imp 174 181
imp 182 7
imp 183 7
all 184
imp 185 7
s 61
+ 187 3
= 188 85
imp 189 7
all 190
imp 191 7
+ 90 61
= 69 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 192 198
imp 199 7
imp 186 200
imp 186 7
= 62 85
imp 203 7
all 204
imp 205 7
+ 90 11
= 69 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 206 212
imp 213 7
imp 202 214
imp 215 7
imp 201 216
imp 217 7
imp 78 218
imp 60 219
all 220
all 221
s 69
+ 223 3
= 224 107
imp 225 7
all 226
imp 227 7
+ 112 69
= 44 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 228 234
imp 235 7
imp 236 7
imp 222 237
imp 238 7
imp 239 7
imp 145 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
= 55 5
imp 249 7
all 250
imp 251 7
+ 56 56
* 11 253
s 254
+ 255 3
= 256 85
imp 257 7
all 258
imp 259 7
+ 90 254
= 69 261
imp 262 7
all 263
imp 264 7
imp 265 7
imp 260 266
imp 267 7
imp 78 268
imp 252 269
all 270
all 271
+ 162 3
* 223 11
s 274
= 273 275
imp 276 7
all 277
imp 278 7
* 3 275
+ 280 28
= 44 281
imp 282 7
all 283
imp 284 7
imp 285 7
imp 279 286
imp 287 7
imp 288 7
imp 272 289
imp 290 7
imp 291 7
imp 53 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
* 13 11
+ 69 301
* 13 3
+ 44 303
= 302 304
imp 305 7
all 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 300 311
imp 248 312
imp 132 313
imp 37 314
imp 31 315
imp 26 316
all 317
all 318
all 319
all 320
all 321
all 322
* 54 13
s 324
= 62 325
imp 326 7
all 327
imp 328 7
* 3 325
+ 330 11
= 56 331
imp 332 7
all 333
imp 334 7
imp 335 7
imp 329 336
imp 337 7
imp 338 78
imp 252 339
all 340
all 341
imp 342 7
imp 288 343
imp 344 7
imp 345 7
all 346
imp 347 7
imp 348 7
all 349
imp 350 7
all 351
all 352
all 353
all 354
= 4 28
imp 356 7
all 357
imp 358 7
= 12 69
imp 360 7
all 361
imp 362 7
= 3 28
imp 19 364
imp 363 365
all 366
imp 367 7
imp 359 368
imp 369 7
* 69 11
+ 27 371
* 69 3
+ 0 373
= 372 374
imp 375 7
all 376
imp 377 7
imp 378 7
all 379
imp 380 7
imp 381 7
= 2 0
= 11 0
imp 383 384
= 133 2
imp 386 7
all 387
imp 388 7
= 62 2
imp 390 7
all 391
imp 392 7
* 2 44
+ 394 3
= 395 28
imp 396 7
imp 393 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 389 402
imp 403 7
imp 385 404
imp 405 7
* 11 56
s 407
+ 408 3
= 409 85
imp 410 7
all 411
imp 412 7
+ 90 407
= 69 414
imp 415 7
all 416
imp 417 7
imp 418 7
imp 413 419
imp 420 7
imp 78 421
imp 252 422
all 423
all 424
imp 425 289
imp 426 7
imp 427 7
imp 53 428
imp 429 7
imp 430 7
all 431
imp 432 7
imp 433 7
all 434
imp 435 7
* 44 44
* 27 11
+ 437 438
* 27 3
+ 5 440
= 439 441
imp 442 7
all 443
imp 444 7
imp 445 7
all 446
imp 447 7
imp 448 7
all 449
imp 450 7
+ 44 371
+ 1 373
= 452 453
imp 454 7
all 455
imp 456 7
imp 457 7
all 458
imp 459 7
imp 451 460
imp 460 451
imp 462 7
imp 461 463
imp 464 7
imp 436 465
imp 406 466
imp 382 467
imp 370 468
all 469
all 470
all 471
all 472
= 4 69
imp 474 7
all 475
imp 476 7
= 12 27
imp 478 7
all 479
imp 480 7
= 3 69
imp 19 482
imp 481 483
all 484
imp 485 7
imp 477 486
imp 487 7
+ 5 438
+ 0 440
= 489 490
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 7
= 133 69
imp 499 7
all 500
imp 501 7
+ 1 44
= 503 28
imp 502 504
+ 69 3
= 506 1
imp 507 7
all 508
imp 509 7
= 44 0
imp 510 511
imp 512 7
imp 505 513
imp 514 7
= 395 69
imp 516 7
imp 393 517
imp 518 7
imp 519 7
all 520
imp 521 7
imp 389 522
imp 523 7
imp 385 524
imp 525 7
imp 252 99
all 527
all 528
imp 529 289
imp 530 7
imp 531 7
imp 53 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 7
all 538
imp 539 7
+ 44 438
+ 69 440
= 541 542
imp 543 7
all 544
imp 545 7
imp 546 7
all 547
imp 548 7
imp 549 7
+ 1 440
= 541 551
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 550 558
imp 540 559
imp 526 560
imp 515 561
imp 498 562
imp 488 563
all 564
all 565
all 566
all 567
all 568
imp 569 7
imp 473 570
imp 571 7
imp 572 7
imp 355 573
imp 574 7
= 4 44
imp 576 7
all 577
imp 578 7
= 12 28
imp 580 7
all 581
imp 582 7
= 3 44
imp 19 584
imp 583 585
all 586
imp 587 7
imp 579 588
imp 589 7
= 11 2
imp 591 7
s 3
s 593
= 11 594
+ 437 371
+ 28 373
= 596 597
imp 598 7
all 599
imp 600 7
imp 601 7
all 602
imp 603 7
imp 604 7
all 605
imp 606 7
s 2
s 608
s 609
s 610
s 611
s 612
= 613 0
= 1 11
imp 614 615
= 133 613
imp 617 7
all 618
imp 619 7
= 4 613
imp 621 7
all 622
imp 623 7
* 613 3
+ 625 1
= 626 44
imp 627 7
all 628
imp 629 7
imp 630 7
imp 624 631
imp 632 7
imp 620 633
imp 634 7
imp 616 635
imp 636 7
imp 637 7
= 608 11
imp 614 639
+ 609 3
= 641 613
imp 642 7
all 643
imp 644 7
+ 625 608
= 646 44
imp 647 7
all 648
imp 649 7
imp 650 7
imp 645 651
imp 652 7
imp 620 653
imp 654 7
imp 640 655
imp 656 7
imp 638 657
imp 607 658
imp 658 607
imp 660 7
imp 659 661
imp 662 7
imp 595 663
imp 592 664
imp 590 665
all 666
all 667
imp 575 668
imp 323 669"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
+ 51 1
= 226 5
imp 227 89
all 228
imp 229 89
= 25 69
imp 231 89
all 232
imp 233 89
imp 230 234
all 235
all 236
= 70 5
imp 238 89
all 239
imp 240 89
imp 202 118
imp 241 242
all 243
all 244
imp 230 207
all 246
= 226 6
imp 248 89
all 249
imp 250 89
all 251
s 122
= 7 253
imp 254 89
all 255
imp 256 89
* 253 1
+ 258 5
= 259 17
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
imp 266 89
all 267
imp 268 89
all 269
all 270
= 7 122
imp 272 89
all 273
imp 274 89
+ 69 1
= 276 122
imp 277 89
imp 275 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
imp 230 286
all 287
all 288
= 17 0
= 5 0
imp 290 291
= 226 122
imp 293 89
all 294
imp 295 89
= 7 137
imp 297 89
all 298
imp 299 89
* 122 17
+ 301 1
= 302 137
imp 303 89
imp 300 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 296 309
imp 310 89
imp 292 311
imp 312 89
imp 280 313
all 314
all 315
all 316
all 317
imp 291 201
= 226 17
imp 320 89
all 321
imp 322 89
imp 323 283
imp 324 89
imp 319 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
all 331
= 1 122
imp 290 333
* 122 1
+ 335 5
= 336 137
imp 337 89
all 338
imp 339 89
imp 340 89
imp 275 341
imp 342 89
imp 296 343
imp 344 89
imp 334 345
imp 346 89
imp 280 347
all 348
all 349
all 350
all 351
= 1 17
imp 291 353
= 7 17
imp 355 89
all 356
imp 357 89
+ 70 5
= 359 122
imp 360 89
all 361
imp 362 89
imp 363 89
imp 358 364
imp 365 89
imp 323 366
imp 367 89
imp 354 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
imp 210 358
all 376
all 377
s 137
+ 379 1
v n5
s 381
= 380 382
imp 383 89
all 384
imp 385 89
* 379 5
+ 387 122
= 388 381
* 379 1
+ 390 17
= 391 381
imp 392 214
imp 389 393
imp 386 394
all 395
all 396
all 397
all 398
all 399
all 400
+ 253 1
= 402 381
imp 403 89
all 404
imp 405 89
* 137 122
+ 407 17
= 408 381
imp 409 89
imp 406 410
imp 411 89
= 7 381
imp 413 89
all 414
imp 415 89
* 137 5
+ 417 1
= 418 381
imp 419 89
imp 416 420
imp 421 89
= 122 5
= 17 1
imp 424 89
imp 423 425
imp 426 89
imp 422 427
imp 412 428
all 429
all 430
all 431
all 432
all 433
all 434
imp 347 280
imp 313 436
imp 296 437
all 438
all 439
all 440
all 441
imp 347 277
imp 313 443
all 444
all 445
all 446
all 447
imp 183 118
all 449
all 450
s 51
= 452 0
= 1 5
imp 453 454
= 226 452
imp 456 89
all 457
imp 458 89
= 7 452
imp 460 89
all 461
imp 462 89
* 452 1
+ 464 5
= 465 17
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 459 472
imp 473 89
imp 455 474
imp 475 89
= 1 51
imp 202 477
imp 476 478
all 479
all 480
+ 1 1
= 5 482
imp 483 89
all 484
imp 485 89
= 464 5
imp 487 89
all 488
imp 489 89
imp 486 490
imp 490 486
imp 492 89
imp 491 493
imp 494 89
all 495
= 8 0
imp 497 89
all 498
imp 499 89
imp 500 201
all 501
= 335 17
imp 503 89
all 504
imp 505 89
= 335 18
imp 507 89
all 508
imp 509 89
= 335 5
imp 511 89
all 512
imp 513 89
imp 510 514
imp 506 515
all 516
all 517
all 518
imp 510 506
imp 514 520
all 521
all 522
all 523
+ 17 158
+ 0 335
= 525 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 533 241
all 534
all 535
+ 122 417
* 137 1
+ 17 538
= 537 539
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
+ 17 417
+ 122 538
= 547 548
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 546 555
all 556
all 557
all 558
+ 137 335
= 525 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 370 567
all 568
all 569
all 570
+ 17 137
* 381 5
+ 572 573
+ 17 122
* 381 1
+ 575 576
= 574 577
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
+ 137 573
+ 122 576
= 585 586
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 584 593
all 594
all 595
all 596
all 597
imp 593 584
all 599
all 600
all 601
all 602
imp 241 533
all 604
all 605
+ 122 17
+ 607 538
= 537 608
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 514
imp 514 615
imp 617 89
imp 616 618
imp 619 89
all 620
all 621
all 622
+ 575 1
= 624 5
imp 625 89
all 626
imp 627 89
imp 196 628
imp 546 629
all 630
all 631
all 632
+ 5 122
= 179 634
imp 635 89
all 636
imp 637 89
imp 638 118
imp 546 639
all 640
all 641
all 642
= 179 122
imp 644 89
all 645
imp 646 89
imp 275 114
imp 647 648
imp 546 649
all 650
all 651
all 652
+ 122 573
+ 17 576
= 654 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
= 585 655
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 662 669
imp 593 670
all 671
all 672
all 673
all 674
+ 17 335
= 525 676
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
all 684
* 0 5
+ 122 686
+ 17 48
= 687 688
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 114
imp 114 695
imp 697 89
imp 696 698
imp 699 89
all 700
all 701
= 137 0
= 5 122
imp 703 704
= 226 381
imp 706 89
all 707
imp 708 89
= 179 381
imp 710 89
all 711
imp 712 89
+ 576 17
= 714 137
imp 715 89
all 716
imp 717 89
imp 718 89
imp 713 719
imp 720 89
imp 709 721
imp 722 89
imp 705 723
imp 724 89
imp 703 353
+ 576 5
= 727 122
imp 728 89
all 729
imp 730 89
imp 731 89
imp 416 732
imp 733 89
imp 709 734
imp 735 89
imp 726 736
imp 737 89
v n6
* 739 5
+ 381 740
* 739 1
+ 137 742
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 114
imp 114 750
imp 752 89
imp 751 753
imp 754 89
imp 738 755
imp 725 756
all 757
all 758
all 759
all 760
all 761
imp 290 704
+ 335 17
= 764 137
imp 765 89
all 766
imp 767 89
imp 768 89
imp 647 769
imp 770 89
imp 296 771
imp 772 89
imp 763 773
imp 774 89
imp 347 114
imp 775 776
all 777
all 778
all 779
all 780
= 359 0
imp 782 89
all 783
imp 784 89
imp 785 89
imp 358 786
imp 787 89
imp 323 788
imp 789 89
imp 319 790
imp 791 89
imp 792 201
all 793
all 794
= 70 122
imp 796 89
all 797
imp 798 89
imp 201 799
imp 799 201
imp 801 89
imp 800 802
imp 803 89
imp 370 804
all 805
all 806
all 807
+ 137 69
+ 122 70
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 291 333
= 359 137
imp 819 89
all 820
imp 821 89
imp 822 89
imp 358 823
imp 824 89
imp 323 825
imp 826 89
imp 818 827
imp 828 89
imp 829 353
all 830
imp 196 831
imp 817 832
all 833
all 834
all 835
imp 476 201
all 837
imp 486 838
imp 838 486
imp 840 89
imp 839 841
imp 842 89
all 843
imp 486 89
imp 476 477
all 846
imp 845 847
imp 847 845
imp 849 89
imp 848 850
imp 851 89
all 852
* 452 5
+ 854 51
= 464 855
imp 856 89
all 857
all 858
imp 858 89
imp 860 89
all 861
= 855 482
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
+ 464 51
= 5 869
imp 870 89
all 871
imp 872 89
imp 845 873
imp 873 845
imp 875 89
imp 874 876
imp 877 89
all 878
imp 490 89
imp 873 880
all 881
= 5 452
imp 883 89
imp 241 884
imp 873 885
all 886
all 887
* 0 0
+ 889 1
= 890 0
imp 891 89
all 892
imp 893 89
* 51 51
= 226 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
imp 196 89
imp 903 214
all 904
all 905
* 5 5
s 907
+ 908 1
* 6 6
= 909 910
imp 911 89
all 912
imp 913 89
all 914
+ 907 1
= 916 907
imp 917 89
all 918
imp 919 89
imp 914 89
imp 920 921
imp 922 89
all 923
= 916 17
imp 925 89
all 926
imp 927 89
= 179 910
imp 929 89
all 930
imp 931 89
imp 932 89
imp 928 933
imp 934 89
= 916 253
imp 936 89
all 937
imp 938 89
s 253
+ 940 1
= 941 910
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 935 951
all 952
all 953
imp 935 89
all 955
imp 956 89
all 957
= 5 51
imp 959 89
+ 452 1
= 961 5
imp 962 89
all 963
imp 964 89
= 59 17
imp 966 89
all 967
imp 968 89
imp 477 89
imp 970 454
imp 969 971
all 972
imp 973 89
imp 965 974
imp 975 89
imp 976 89
imp 197 977
imp 960 978
imp 241 979
all 980
all 981
= 961 17
imp 983 89
all 984
imp 985 89
imp 196 977
imp 986 987
imp 241 988
all 989
all 990
= 380 122
imp 992 89
all 993
imp 994 89
s 156
+ 996 1
= 997 158
imp 998 89
all 999
imp 1000 89
imp 118 1001
imp 323 1002
imp 995 1003
all 1004
all 1005
all 1006
all 1007
= 7 907
imp 1009 89
all 1010
imp 1011 89
imp 965 1012
all 1013
imp 935 358
imp 986 1015
all 1016
all 1017
all 1015
imp 965 1019
all 1020
imp 454 89
imp 1022 89
imp 970 1023
imp 1024 89
imp 1025 89
imp 969 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 977 1031
imp 965 1032
all 1033
= 48 5
imp 1035 89
all 1036
imp 1037 89
imp 1038 201
all 1039
imp 291 89
imp 202 1041
imp 241 1042
all 1043
all 1044
imp 358 89
imp 965 1046
imp 1047 89
imp 1048 89
imp 969 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 977 1054
imp 965 1055
all 1056
* 17 17
+ 1058 1
= 1059 122
imp 1060 89
all 1061
imp 1062 89
= 916 122
imp 1064 89
all 1065
imp 1066 89
= 402 910
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1067 1072
imp 1073 89
imp 1074 118
imp 1063 1075
all 1076
all 1077
all 1078
all 1075
imp 969 89
imp 1080 1081
imp 965 1082
all 1083
imp 1084 89
imp 965 1085
imp 1086 89
imp 976 1087
imp 1087 976
imp 1089 89
imp 1088 1090
imp 1091 89
all 1092
= 59 122
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 214 1098
imp 965 1099
all 1100
imp 970 353
imp 1097 1102
all 1103
imp 1104 89
imp 986 1105
imp 1106 89
imp 1101 1107
imp 932 1108
imp 986 1109
all 1110
all 1111
= 961 452
imp 1113 89
all 1114
imp 1115 89
= 59 452
imp 1117 89
all 1118
imp 1119 89
= 1 452
imp 970 1121
imp 1120 1122
all 1123
imp 1124 89
imp 1116 1125
imp 1126 89
imp 1121 89
imp 847 1128
imp 1128 847
imp 1130 89
imp 1129 1131
imp 1132 89
imp 976 1133
all 1134
imp 453 201
+ 854 1
= 1137 17
imp 1138 89
imp 463 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 459 1144
imp 1145 89
imp 1136 1146
imp 1147 89
s 482
= 5 1149
imp 1148 1150
imp 884 1151
imp 1107 1152
all 1153
all 1154
* 51 5
s 1156
= 226 1157
imp 1158 89
all 1159
imp 1160 89
* 1 1157
+ 1162 0
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
= 179 0
imp 1171 89
all 1172
imp 1173 89
* 178 122
s 1175
= 7 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 5
= 137 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
v n7
= 1190 0
* 739 178
= 1 1192
imp 1191 1193
v n8
= 226 1195
imp 1196 89
all 1197
imp 1198 89
= 7 1195
imp 1200 89
all 1201
imp 1202 89
* 1195 1
+ 1204 5
* 1190 253
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1203 1211
imp 1212 89
imp 1199 1213
imp 1214 89
imp 1194 1215
imp 1216 89
s 739
+ 1218 1
= 1219 5
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
s 6
+ 1230 1
s 178
* 1232 122
s 1233
= 1231 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 6
= 137 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1229 1247
imp 1229 89
= 7 1234
imp 1250 89
all 1251
imp 1252 89
+ 1239 5
= 137 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
imp 1249 1261
imp 1262 89
imp 1248 1263
imp 1264 89
imp 1189 1265
imp 1174 1266
all 1267
all 1268
imp 1170 89
imp 1269 1270
imp 1271 89
imp 1272 89
imp 1170 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
all 1281
all 1282
all 1283
= 226 69
imp 1285 89
all 1286
imp 1287 89
imp 230 1288
imp 323 1289
all 1290
all 1291
= 335 69
imp 1293 89
all 1294
imp 1295 89
imp 506 1296
all 1297
all 1298
all 1299
= 8 122
imp 1301 89
all 1302
imp 1303 89
imp 1304 969
imp 230 1305
all 1306
imp 131 89
imp 1307 1308
imp 1309 89
imp 1310 89
imp 230 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
all 1316
all 1317
* 1176 1
+ 1319 5
= 1320 137
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1180 1325
imp 1326 89
imp 1327 1189
all 1328
all 1329
all 1330
all 1331
imp 1189 89
all 1333
imp 1334 89
all 1335
all 1336
all 1337
* 5 907
s 1339
= 58 1340
imp 1341 89
all 1342
imp 1343 89
imp 230 1344
all 1345
* 301 59
* 158 70
= 1347 1348
all 1349
all 1350
all 1351
all 1352
= 226 137
imp 1354 89
all 1355
imp 1356 89
= 8 137
imp 1358 89
all 1359
imp 1360 89
= 59 381
imp 1362 89
all 1363
imp 1364 89
imp 1361 1365
imp 230 1366
all 1367
= 25 122
imp 1369 89
all 1370
imp 1371 89
* 178 381
s 1373
* 1374 5
* 253 381
s 1376
* 1377 1
s 1378
= 1375 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 358 1386
imp 1372 1387
imp 1368 1388
imp 1357 1389
all 1390
all 1391
all 1392
all 1393
s 70
* 5 1395
+ 1396 1
* 17 1397
s 1398
s 69
* 1400 1395
= 1399 1401
all 1402
all 1403
all 1404
imp 214 1097
imp 230 1406
all 1407
* 6 137
s 1409
* 1410 1
* 253 137
s 1412
* 1413 17
s 1414
= 1411 1415
imp 1416 89
all 1417
imp 1418 89
imp 275 1419
all 1420
imp 1421 89
all 1422
imp 1423 89
imp 1408 1424
imp 323 1425
all 1426
all 1427
s 258
+ 301 5
* 1429 1430
+ 17 1431
* 1 1430
+ 1433 17
* 1434 253
+ 1435 5
= 1432 1436
all 1437
all 1438
all 1439
all 1440
= 179 1413
imp 1442 89
all 1443
imp 1444 89
* 1 1413
+ 1446 17
= 381 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
* 1413 1
= 1455 5
imp 1456 89
all 1457
imp 1458 89
+ 381 5
= 1460 1447
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1445 1465
imp 1466 89
imp 1459 1467
imp 1454 1468
all 1469
all 1470
all 1471
all 1472
all 1473
= 59 137
imp 1475 89
all 1476
imp 1477 89
imp 1304 1478
imp 230 1479
all 1480
= 5 1447
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1445 1486
imp 1487 89
* 178 739
s 1489
= 7 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 5
= 1190 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
= 122 1496
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1494 1508
imp 1509 89
imp 1503 1510
imp 713 1511
all 1512
all 1513
imp 1514 89
imp 1488 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1304 1520
imp 1481 1521
imp 296 1522
all 1523
all 1524
all 1525
all 1526
imp 1189 1361
all 1528
all 1529
all 1530
all 1531
= 179 253
imp 1533 89
all 1534
imp 1535 89
+ 258 17
= 1537 137
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1536 1542
imp 1543 89
= 259 137
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 257 1549
imp 1550 89
imp 1551 114
imp 1544 1552
all 1553
all 1554
all 1555
all 1556
imp 1189 1327
all 1558
all 1559
all 1560
all 1561
= 7 1413
imp 1563 89
all 1564
imp 1565 89
+ 1446 5
= 381 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 114
imp 1454 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 138 5
imp 1582 89
all 1583
imp 1584 89
* 178 137
s 1586
= 7 1587
imp 1588 89
all 1589
imp 1590 89
* 1 1587
+ 1592 5
= 122 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
imp 1503 1600
imp 713 1601
all 1602
all 1603
imp 1604 89
all 1605
imp 1606 89
imp 1585 1607
imp 1307 1608
imp 230 1609
all 1610
all 1611
all 1612
all 1613
s 387
= 402 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 122
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
= 179 739
imp 1629 89
all 1630
imp 1631 89
* 178 1190
s 1633
= 7 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 5
= 1195 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1647 1189
imp 1632 1648
all 1649
all 1650
imp 1651 89
imp 1628 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
all 1660
all 1661
all 1662
all 1663
* 178 1195
s 1665
= 7 1666
imp 1667 89
all 1668
imp 1669 89
v n9
* 1 1666
+ 1672 5
= 1671 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1670 1678
imp 1679 89
imp 1680 1503
imp 713 1681
all 1682
all 1683
= 381 1593
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1591 1689
imp 1690 89
imp 1691 1503
imp 647 1692
imp 1684 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
= 1671 0
* 1195 178
= 1 1703
imp 1702 1704
v n10
= 226 1706
imp 1707 89
all 1708
imp 1709 89
= 7 1706
imp 1711 89
all 1712
imp 1713 89
* 1706 1
+ 1715 5
* 1671 253
= 1716 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1714 1722
imp 1723 89
imp 1710 1724
imp 1725 89
imp 1705 1726
imp 1727 89
s 1195
+ 1729 1
= 1730 5
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 1247
imp 1740 89
imp 1742 1261
imp 1743 89
imp 1741 1744
imp 1745 89
imp 1189 1746
imp 1632 1747
all 1748
all 1749
imp 1628 89
imp 1750 1751
imp 1752 89
imp 1753 89
imp 1170 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 381 0
* 137 178
= 1 1764
imp 1763 1765
= 226 739
imp 1767 89
all 1768
imp 1769 89
= 7 739
imp 1771 89
all 1772
imp 1773 89
+ 742 5
* 381 253
= 1775 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1770 1783
imp 1784 89
imp 1766 1785
imp 1786 89
= 380 5
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1787 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
= 179 1218
imp 1799 89
all 1800
imp 1801 89
imp 1802 1747
all 1803
all 1804
s 379
* 1806 5
s 1807
= 402 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 122
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1805 1822
imp 1823 89
imp 1824 89
imp 1170 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1798 1833
imp 1762 1834
all 1835
all 1836
all 1837
all 1838
all 1839
= 941 1808
imp 1841 89
all 1842
imp 1843 89
+ 1813 253
= 17 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1844 1850
imp 1851 89
imp 1852 89
imp 1805 1853
imp 1854 89
imp 1855 89
imp 1170 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1797 1864
imp 1762 1865
all 1866
all 1867
all 1868
all 1869
all 1870
imp 1762 89
all 1872
imp 1873 89
all 1874
all 1875
all 1876
all 1877
= 961 1157
imp 1879 89
all 1880
imp 1881 89
+ 1162 51
= 17 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
* 5 381
s 1891
+ 1892 1
= 1893 1234
imp 1894 89
all 1895
imp 1896 89
+ 1239 1891
= 137 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1189 1905
imp 1174 1906
all 1907
all 1908
imp 1890 89
imp 1909 1910
imp 1911 89
imp 1912 89
imp 1890 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
all 1921
* 5 1190
s 1923
+ 1924 1
= 1925 1234
imp 1926 89
all 1927
imp 1928 89
+ 1239 1923
= 137 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1189 1937
imp 1632 1938
all 1939
all 1940
imp 1941 1751
imp 1942 89
imp 1943 89
imp 1890 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1802 1938
all 1953
all 1954
* 122 381
s 1956
+ 1957 1
= 1958 1808
imp 1959 89
all 1960
imp 1961 89
+ 1813 1956
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1970 89
imp 1955 1971
imp 1972 89
imp 1973 89
imp 1890 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1952 1982
all 1983
all 1984
all 1985
imp 1952 89
all 1987
imp 1988 89
all 1989
all 1990
= 1195 0
* 1190 178
= 1 1993
imp 1992 1994
= 226 1671
imp 1996 89
all 1997
imp 1998 89
= 7 1671
imp 2000 89
all 2001
imp 2002 89
* 1671 1
+ 2004 5
* 1195 253
= 2005 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2003 2011
imp 2012 89
imp 1999 2013
imp 2014 89
imp 1995 2015
imp 2016 89
s 1190
+ 2018 1
= 2019 5
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 1247
imp 2029 89
imp 2031 1261
imp 2032 89
imp 2030 2033
imp 2034 89
imp 1189 2035
imp 1174 2036
all 2037
all 2038
= 402 1157
imp 2040 89
all 2041
imp 2042 89
+ 1162 122
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2051 89
imp 2039 2052
imp 2053 89
imp 2054 89
imp 1170 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 201
all 2064
all 2065
all 2066
all 2067
= 179 1190
imp 2069 89
all 2070
imp 2071 89
= 1706 0
* 1671 178
= 1 2074
imp 2073 2075
v n11
= 226 2077
imp 2078 89
all 2079
imp 2080 89
= 7 2077
imp 2082 89
all 2083
imp 2084 89
* 2077 1
+ 2086 5
* 1706 253
= 2087 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2085 2093
imp 2094 89
imp 2081 2095
imp 2096 89
imp 2076 2097
imp 2098 89
s 1671
+ 2100 1
= 2101 5
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 1247
imp 2111 89
imp 2113 1261
imp 2114 89
imp 2112 2115
imp 2116 89
imp 1189 2117
imp 2072 2118
all 2119
all 2120
* 382 5
s 2122
= 402 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 122
= 17 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 2121 2137
imp 2138 89
imp 2139 89
imp 1170 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
= 739 0
= 1 1776
imp 2149 2150
= 226 1190
imp 2152 89
all 2153
imp 2154 89
= 7 1190
imp 2156 89
all 2157
imp 2158 89
* 1190 1
+ 2160 5
* 739 379
= 2161 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2159 2167
imp 2168 89
imp 2155 2169
imp 2170 89
imp 2151 2171
imp 2172 89
+ 382 1
= 2174 5
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 204
imp 2184 89
imp 2186 114
imp 2187 89
imp 2185 2188
imp 2189 89
imp 2190 89
imp 2148 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 1833 2196
all 2197
all 2198
all 2199
all 2200
all 2201
= 380 2123
imp 2203 89
all 2204
imp 2205 89
+ 2128 137
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 2121 2215
imp 2216 89
imp 2217 89
imp 1170 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2148 114
imp 2226 2227
all 2228
all 2229
all 2230
all 2231
all 2232
all 2233
= 179 2018
imp 2235 89
all 2236
imp 2237 89
imp 2238 2118
all 2239
all 2240
s 382
* 2242 5
s 2243
= 402 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 122
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
imp 2257 89
imp 2241 2258
imp 2259 89
imp 2260 89
imp 1170 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
= 1 6
imp 2184 2270
imp 2186 454
imp 2272 89
imp 2271 2273
imp 2274 89
imp 2269 2275
imp 2226 2276
all 2277
all 2278
all 2279
all 2280
all 2281
all 2282
+ 17 17
s 2284
= 137 2285
= 137 940
* 452 17
+ 2288 1
= 2289 122
imp 2290 89
all 2291
imp 2292 89
s 2288
= 123 2294
imp 2295 89
all 2296
imp 2297 89
* 137 6
= 1 2299
imp 1763 2300
* 381 178
= 1775 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 1774 2307
imp 2308 89
imp 1770 2309
imp 2310 89
imp 2301 2311
imp 2312 89
imp 2313 1792
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 358
imp 358 2318
imp 2320 89
imp 2319 2321
imp 2322 89
imp 275 2323
imp 2298 2324
imp 2293 2325
imp 2287 2326
imp 2286 2327
all 2328
all 2329
all 2330
all 2331
all 2332
+ 5 5
s 2334
= 122 2335
= 122 1232
all 1139
imp 2338 89
s 854
= 25 2340
imp 2341 89
all 2342
imp 2343 89
= 25 137
imp 2345 89
all 2346
imp 2347 89
imp 1632 2118
all 2349
all 2350
imp 2351 1751
imp 2352 89
imp 2353 89
imp 1170 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 1372 454
imp 127 353
imp 2364 89
imp 2363 2365
imp 2366 89
imp 2362 2367
imp 2348 2368
all 2369
all 2370
imp 2344 2371
imp 2339 2372
imp 2337 2373
imp 2336 2374
all 2375
all 2376
all 2377
all 2378
imp 2072 1747
all 2380
all 2381
imp 2382 2137
imp 2383 89
imp 2384 89
imp 1170 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 454
imp 2298 2394
imp 2293 2395
imp 2287 2396
imp 2286 2397
all 2398
all 2399
all 2400
all 2401
all 2402
+ 122 122
s 2404
= 381 2405
= 381 1806
s 452
s 2408
= 2409 0
imp 2410 704
= 226 2409
imp 2412 89
all 2413
imp 2414 89
= 179 2409
imp 2416 89
all 2417
imp 2418 89
* 2409 1
+ 2420 17
= 2421 137
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
imp 2415 2428
imp 2429 89
imp 2411 2430
imp 2431 89
imp 2410 290
= 7 2409
imp 2434 89
all 2435
imp 2436 89
* 2409 122
+ 2438 1
= 2439 137
imp 2440 89
imp 2437 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2415 2446
imp 2447 89
imp 2433 2448
imp 2449 89
= 179 1195
imp 2451 89
all 2452
imp 2453 89
imp 2454 2118
all 2455
all 2456
* 1218 5
s 2458
= 402 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 122
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
imp 2457 2473
imp 2474 89
imp 2475 89
imp 1170 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 5 2408
s 2409
s 2486
s 2487
s 2488
= 2489 0
= 51 381
imp 2490 2491
= 226 2489
imp 2493 89
all 2494
imp 2495 89
= 961 2489
imp 2497 89
all 2498
imp 2499 89
* 2489 1
+ 2501 51
= 2502 739
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2496 2509
imp 2510 89
imp 2492 2511
imp 2512 89
imp 2513 89
= 2408 381
imp 2490 2515
+ 2409 1
= 2517 2489
imp 2518 89
all 2519
imp 2520 89
+ 2501 2408
= 2522 739
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2496 2529
imp 2530 89
imp 2516 2531
imp 2532 89
imp 2514 2533
imp 486 2534
imp 2534 486
imp 2536 89
imp 2535 2537
imp 2538 89
imp 2485 2539
imp 2484 2540
imp 2450 2541
imp 2432 2542
imp 2407 2543
imp 2406 2544
all 2545
all 2546
all 2547
all 2548
all 2549
all 2550
imp 883 2539
imp 2484 2552
imp 2450 2553
imp 2432 2554
imp 2407 2555
imp 2406 2556
all 2557
all 2558
all 2559
all 2560
all 2561
all 2562
imp 959 2539
imp 2484 2564
imp 2450 2565
imp 2432 2566
imp 2407 2567
imp 2406 2568
all 2569
all 2570
all 2571
all 2572
all 2573
all 2574
imp 291 2539
imp 2484 2576
imp 2450 2577
imp 2432 2578
imp 2407 2579
imp 2406 2580
all 2581
all 2582
all 2583
all 2584
all 2585
all 2586
imp 1632 2036
all 2588
all 2589
imp 2590 1751
imp 2591 89
imp 2592 89
imp 1170 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 51 122
imp 2490 2602
= 2502 137
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2500 2608
imp 2609 89
imp 2496 2610
imp 2611 89
imp 2603 2612
imp 2613 89
imp 2614 89
= 2408 122
imp 2490 2616
= 2522 137
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2521 2622
imp 2623 89
imp 2496 2624
imp 2625 89
imp 2617 2626
imp 2627 89
imp 2615 2628
imp 486 2629
imp 2629 486
imp 2631 89
imp 2630 2632
imp 2633 89
imp 2601 2634
imp 2337 2635
imp 2336 2636
all 2637
all 2638
all 2639
all 2640
* 5 739
s 2642
+ 2643 1
= 2644 1234
imp 2645 89
all 2646
imp 2647 89
+ 1239 2642
= 137 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
imp 1189 2656
imp 1174 2657
all 2658
all 2659
imp 2660 2052
imp 2661 89
imp 2662 89
imp 1890 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 477
all 2672
all 2673
imp 1955 1822
imp 2675 89
imp 2676 89
imp 1890 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
* 5 1195
s 2686
+ 2687 1
= 2688 1234
imp 2689 89
all 2690
imp 2691 89
+ 1239 2686
= 137 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
imp 1189 2700
imp 2072 2701
all 2702
all 2703
imp 2704 2137
imp 2705 89
imp 2706 89
imp 1890 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
* 1 122
= 5 2716
imp 2717 89
imp 2715 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2685 2723
all 2724
all 2725
all 2726
+ 156 573
+ 301 576
= 2728 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 593 2736
all 2737
all 2738
all 2739
all 2740
= 51 482
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
+ 122 854
+ 17 464
= 2747 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 17 482
imp 2756 89
all 2757
imp 2758 89
imp 2759 486
imp 486 2759
imp 2761 89
imp 2760 2762
imp 2763 89
imp 2755 2764
imp 2764 2755
imp 2766 89
imp 2765 2767
imp 2768 89
all 2769
all 2770
+ 143 573
+ 607 576
= 2772 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 593
all 2781
all 2782
all 2783
all 2784
imp 593 2780
all 2786
all 2787
all 2788
all 2789
= 18 482
imp 2791 89
all 2792
imp 2793 89
imp 2794 2764
imp 2764 2794
imp 2796 89
imp 2795 2797
imp 2798 89
all 2799
all 2800
+ 5 51
= 2802 482
imp 2803 89
all 2804
imp 2805 89
imp 2806 845
imp 845 2806
imp 2808 89
imp 2807 2809
imp 2810 89
all 2811
+ 1058 158
+ 51 335
= 2813 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 230 2821
imp 204 2822
all 2823
all 2824
+ 17 573
+ 51 576
= 2826 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2759 2834
imp 2759 89
+ 137 576
= 2826 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2836 2844
imp 2845 89
imp 2835 2846
imp 2847 89
imp 1952 2848
all 2849
all 2850
imp 230 2851
imp 204 2852
all 2853
all 2854
imp 976 970
all 2856
imp 976 965
all 2858
= 961 739
imp 2860 89
all 2861
imp 2862 89
= 59 1190
imp 2864 89
all 2865
imp 2866 89
= 1 739
imp 970 2868
imp 2867 2869
all 2870
imp 2871 89
imp 2863 2872
imp 2873 89
= 381 452
imp 2875 89
= 381 253
* 1190 5
+ 122 2878
+ 17 2160
= 2879 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
* 1195 5
+ 1058 2888
+ 1190 1204
= 2889 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
+ 51 2160
= 2879 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2900 2908
imp 2908 2900
imp 2910 89
imp 2909 2911
imp 2912 89
= 122 482
imp 2914 89
all 2915
imp 2916 89
imp 2900 2917
imp 2917 2900
imp 2919 89
imp 2918 2920
imp 2921 89
imp 2913 2922
imp 2887 2923
imp 2715 2924
imp 2877 2925
imp 2876 2926
imp 2874 2927
all 2928
all 2929
all 2930
all 2931
all 2932
all 2933
= 742 381
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
* 5 1671
s 2940
+ 2941 1
= 2942 1234
imp 2943 89
all 2944
imp 2945 89
+ 1239 2940
= 137 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 1189 2954
imp 2454 2955
all 2956
all 2957
= 2174 2459
imp 2959 89
all 2960
imp 2961 89
+ 2464 381
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2962 2968
imp 2969 89
imp 2970 89
imp 2958 2971
imp 2972 89
imp 2973 89
imp 1890 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
= 380 2459
imp 2983 89
all 2984
imp 2985 89
+ 2464 137
= 17 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
imp 2457 2995
imp 2996 89
imp 2997 89
imp 1170 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
+ 1195 1195
* 5 3007
s 3008
+ 3009 1
= 3010 1234
imp 3011 89
all 3012
imp 3013 89
+ 1239 3008
= 137 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 1189 3022
imp 1632 3023
all 3024
all 3025
imp 3026 1751
imp 3027 89
imp 3028 89
imp 1890 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
+ 137 2878
= 3038 2880
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3037 3045
imp 3006 3046
imp 2982 3047
imp 2939 3048
imp 2406 3049
imp 2874 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
= 961 122
imp 3058 89
all 3059
imp 3060 89
imp 970 333
imp 1478 3062
all 3063
imp 3064 89
imp 3061 3065
imp 3066 89
+ 381 417
+ 0 538
= 3068 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 453 291
imp 463 2291
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 459 3083
imp 3084 89
imp 3078 3085
imp 3086 89
imp 1632 2701
all 3088
all 3089
imp 3090 1751
imp 3091 89
imp 3092 89
imp 1890 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
+ 1058 573
+ 739 576
= 3102 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
+ 51 538
= 547 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3113 3121
imp 3121 3113
imp 3123 89
imp 3122 3124
imp 3125 89
imp 3101 3126
imp 3087 3127
imp 3077 3128
imp 3067 3129
all 3130
all 3131
all 3132
all 3133
= 961 137
imp 3135 89
all 3136
imp 3137 89
= 1 137
imp 970 3139
imp 1365 3140
all 3141
imp 3142 89
imp 3138 3143
imp 3144 89
+ 739 573
+ 0 576
= 3146 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
+ 51 17
= 3156 122
imp 1357 3157
= 138 51
imp 3159 89
all 3160
imp 3161 89
imp 3162 290
imp 3163 89
imp 3158 3164
imp 3165 89
= 2289 137
imp 3167 89
imp 463 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 459 3173
imp 3174 89
imp 3078 3175
imp 3176 89
imp 1632 2955
all 3178
all 3179
imp 3180 1751
imp 3181 89
imp 3182 89
imp 1890 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 2844 89
imp 3192 2834
imp 3191 3193
imp 3177 3194
imp 3166 3195
imp 3155 3196
imp 3145 3197
all 3198
all 3199
all 3200
all 3201
all 3202
imp 3203 89
imp 3134 3204
imp 3205 89
imp 3206 89
imp 1664 3207
imp 3208 89
s 203
= 5 3210
+ 1058 417
= 3212 548
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
= 51 5
imp 2490 3223
= 2502 17
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 2500 3229
imp 3230 89
imp 2496 3231
imp 3232 89
imp 3224 3233
imp 3234 89
imp 3235 89
= 2408 5
imp 2490 3237
= 2522 17
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 2521 3243
imp 3244 89
imp 2496 3245
imp 3246 89
imp 3238 3247
imp 3248 89
imp 3236 3249
imp 3222 3250
imp 3250 3222
imp 3252 89
imp 3251 3253
imp 3254 89
imp 3211 3255
imp 884 3256
imp 1107 3257
imp 3209 3258
imp 3057 3259
all 3260
all 3261
= 17 452
imp 3263 89
= 17 3210
= 3102 586
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 51 17
imp 2490 3276
= 2502 122
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 2500 3282
imp 3283 89
imp 2496 3284
imp 3285 89
imp 3277 3286
imp 3287 89
imp 3288 89
= 2408 17
imp 2490 3290
= 2522 122
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 2521 3296
imp 3297 89
imp 2496 3298
imp 3299 89
imp 3291 3300
imp 3301 89
imp 3289 3302
imp 3275 3303
imp 3303 3275
imp 3305 89
imp 3304 3306
imp 3307 89
imp 3265 3308
imp 3264 3309
imp 3067 3310
imp 3209 3311
imp 3057 3312
hyp
spec 3261 5 3314
spec 3313 1 3315
mp 3057 3316 3314
mp 3209 3317 3314
mp 1107 3318 3314
mp 884 3319 3314
mp 3211 3320 3314
intro 3321
intro 3322
intro 3323
gen 3324
gen 3325
intro 3326
intro 3327
intro 3328
imp 241 89
= 1137 122
imp 3331 89
imp 463 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 459 3337
imp 3338 89
imp 1136 3339
imp 3340 89
imp 3341 89
all 3342
= 276 137
imp 3344 89
imp 275 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 323 3350
imp 3351 89
imp 319 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
spec 331 5 3314
spec 3357 452 3358
= 3102 2837
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 3303
imp 3303 3369
imp 3371 89
imp 3370 3372
imp 3373 89
= 17 1149
imp 2601 89
all 3376
imp 2099 1735
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 1247
imp 3382 89
imp 3384 1261
imp 3385 89
imp 3383 3386
imp 3387 89
imp 1189 3388
imp 1632 3389
all 3390
all 3391
imp 3392 1751
imp 3393 89
imp 3394 89
imp 1170 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
all 3406
= 2077 0
imp 3408 1704
v n12
= 226 3410
imp 3411 89
all 3412
imp 3413 89
= 7 3410
imp 3415 89
all 3416
imp 3417 89
* 3410 1
+ 3419 5
= 3420 1717
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3414 3427
imp 3428 89
imp 3409 3429
imp 3430 89
imp 3431 1735
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 1247
imp 3436 89
imp 3438 1261
imp 3439 89
imp 3437 3440
imp 3441 89
imp 1189 3442
imp 1632 3443
all 3444
all 3445
imp 3446 1751
imp 3447 89
imp 3448 89
imp 1170 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
all 3460
all 3461
spec 1877 17 3314
spec 3462 5 3463
spec 3407 1 3464
spec 1874 1 3465
+ 1058 740
+ 381 742
= 3467 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 2629
imp 2629 3478
imp 3480 89
imp 3479 3481
imp 3482 89
imp 2715 89
all 3484
imp 3191 89
all 3486
imp 3487 89
spec 1990 17 3314
spec 3488 5 3489
+ 1058 2878
+ 739 2160
= 3491 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
= 51 137
imp 2490 3503
= 2502 381
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 2500 3509
imp 3510 89
imp 2496 3511
imp 3512 89
imp 3504 3513
imp 3514 89
imp 3515 89
= 2408 137
imp 2490 3517
= 2522 381
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 2521 3523
imp 3524 89
imp 2496 3525
imp 3526 89
imp 3518 3527
imp 3528 89
imp 3516 3529
imp 3502 3530
imp 3530 3502
imp 3532 89
imp 3531 3533
imp 3534 89
imp 2072 3023
all 3536
all 3537
imp 3538 2137
imp 3539 89
imp 3540 89
imp 1890 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
+ 1671 1671
* 5 3552
s 3553
+ 3554 1
= 3555 1234
imp 3556 89
all 3557
imp 3558 89
+ 1239 3553
= 137 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
imp 1189 3567
imp 1632 3568
all 3569
all 3570
imp 3571 1751
imp 3572 89
imp 3573 89
imp 1890 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
spec 1990 2284 3314
spec 3585 5 3586
imp 2900 2534
imp 2534 2900
imp 3589 89
imp 3588 3590
imp 3591 89
imp 2917 2534
imp 2534 2917
imp 3594 89
imp 3593 3595
imp 2457 2971
imp 3597 89
imp 3598 89
imp 1170 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
+ 137 137
s 3608
= 739 3609
= 739 2242
= 179 1671
imp 3612 89
all 3613
imp 3614 89
* 1706 178
= 1 3616
imp 3408 3617
* 2077 253
= 3420 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3418 3624
imp 3625 89
imp 3414 3626
imp 3627 89
imp 3618 3628
imp 3629 89
s 1706
+ 3631 1
= 3632 5
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 1247
imp 3642 89
imp 3644 1261
imp 3645 89
imp 3643 3646
imp 3647 89
imp 1189 3648
imp 3615 3649
all 3650
all 3651
* 2018 5
s 3653
= 402 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 122
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
imp 3667 89
imp 3652 3668
imp 3669 89
imp 3670 89
imp 1170 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
= 51 739
imp 2490 3680
= 2502 1190
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 2500 3686
imp 3687 89
imp 2496 3688
imp 3689 89
imp 3681 3690
imp 3691 89
imp 3692 89
= 2408 739
imp 2490 3694
= 2522 1190
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 2521 3700
imp 3701 89
imp 2496 3702
imp 3703 89
imp 3695 3704
imp 3705 89
imp 3693 3706
imp 486 3707
imp 3707 486
imp 3709 89
imp 3708 3710
imp 3711 89
imp 3679 3712
imp 3611 3713
imp 3610 3714
= 1190 2335
s 1218
= 1190 3717
= 3410 0
* 2077 178
= 1 3720
imp 3719 3721
v n13
= 226 3723
imp 3724 89
all 3725
imp 3726 89
= 7 3723
imp 3728 89
all 3729
imp 3730 89
* 3723 1
+ 3732 5
* 3410 253
= 3733 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3731 3739
imp 3740 89
imp 3727 3741
imp 3742 89
imp 3722 3743
imp 3744 89
imp 3745 2024
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 1247
imp 3750 89
imp 3752 1261
imp 3753 89
imp 3751 3754
imp 3755 89
imp 1189 3756
imp 1632 3757
all 3758
all 3759
imp 3760 1751
imp 3761 89
imp 3762 89
imp 1170 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 51 1190
imp 2490 3772
= 2502 1195
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 2500 3778
imp 3779 89
imp 2496 3780
imp 3781 89
imp 3773 3782
imp 3783 89
imp 3784 89
= 2408 1190
imp 2490 3786
= 2522 1195
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 2521 3792
imp 3793 89
imp 2496 3794
imp 3795 89
imp 3787 3796
imp 3797 89
imp 3785 3798
imp 486 3799
imp 3799 486
imp 3801 89
imp 3800 3802
imp 3803 89
imp 3771 3804
imp 3718 3805
imp 3716 3806
all 3807
= 1195 2335
= 1195 1232
= 3723 0
imp 3811 1994
v n14
= 226 3813
imp 3814 89
all 3815
imp 3816 89
= 7 3813
imp 3818 89
all 3819
imp 3820 89
* 3813 1
+ 3822 5
= 3823 2006
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3817 3830
imp 3831 89
imp 3812 3832
imp 3833 89
imp 3834 2024
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 1247
imp 3839 89
imp 3841 1261
imp 3842 89
imp 3840 3843
imp 3844 89
imp 1189 3845
imp 1632 3846
all 3847
all 3848
imp 3849 1751
imp 3850 89
imp 3851 89
imp 1170 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 51 1195
imp 2490 3861
= 2502 1671
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 2500 3867
imp 3868 89
imp 2496 3869
imp 3870 89
imp 3862 3871
imp 3872 89
imp 3873 89
= 2408 1195
imp 2490 3875
= 2522 1671
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 2521 3881
imp 3882 89
imp 2496 3883
imp 3884 89
imp 3876 3885
imp 3886 89
imp 3874 3887
imp 486 3888
imp 3888 486
imp 3890 89
imp 3889 3891
imp 3892 89
imp 3860 3893
imp 3810 3894
imp 3809 3895
all 3896
all 3897
spec 2640 381 3314
spec 3898 137 3899
spec 3808 122 3900
spec 3715 17 3901
mp 2406 3902 3314
mp 2407 3903 3314
mp 3607 3904 3314
mp 3593 3314 3314
intro 3906
intro 3907
mp 3596 3905 3908
intro 3909
dne 3910
= 961 1190
imp 3912 89
all 3913
imp 3914 89
= 59 1195
imp 3916 89
all 3917
imp 3918 89
= 1 1190
imp 970 3920
imp 3919 3921
all 3922
imp 3923 89
imp 3915 3924
imp 3925 89
= 739 452
imp 3927 89
imp 2454 3568
all 3929
all 3930
imp 3931 2473
imp 3932 89
imp 3933 89
imp 1890 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
+ 137 2888
+ 17 1204
= 3943 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
* 1671 5
+ 1058 3952
+ 1195 2004
= 3953 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
+ 51 1204
= 3943 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3964 3972
imp 3972 3964
imp 3974 89
imp 3973 3975
imp 3976 89
= 137 482
imp 3978 89
all 3979
imp 3980 89
imp 3964 3981
imp 3981 3964
imp 3983 89
imp 3982 3984
imp 3985 89
imp 3977 3986
imp 3951 3987
imp 3942 3988
imp 3610 3989
imp 3928 3990
imp 3926 3991
= 961 1195
imp 3993 89
all 3994
imp 3995 89
= 59 1671
imp 3997 89
all 3998
imp 3999 89
= 1 1195
imp 970 4001
imp 4000 4002
all 4003
imp 4004 89
imp 3996 4005
imp 4006 89
= 1190 452
imp 4008 89
+ 381 381
s 4010
= 1190 4011
+ 1706 1706
* 5 4013
s 4014
+ 4015 1
= 4016 1234
imp 4017 89
all 4018
imp 4019 89
+ 1239 4014
= 137 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 1189 4028
imp 3615 4029
all 4030
all 4031
imp 4032 3668
imp 4033 89
imp 4034 89
imp 1890 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
+ 122 3952
+ 17 2004
= 4044 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
* 1706 5
+ 1058 4053
+ 1671 1715
= 4054 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
+ 51 2004
= 4044 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4065 4073
imp 4073 4065
imp 4075 89
imp 4074 4076
imp 4077 89
= 381 482
imp 4079 89
all 4080
imp 4081 89
imp 4065 4082
imp 4082 4065
imp 4084 89
imp 4083 4085
imp 4086 89
imp 4078 4087
imp 4052 4088
imp 4043 4089
imp 4012 4090
imp 4009 4091
imp 4007 4092
all 4093
= 961 1671
imp 4095 89
all 4096
imp 4097 89
= 59 1706
imp 4099 89
all 4100
imp 4101 89
= 1 1671
imp 970 4103
imp 4102 4104
all 4105
imp 4106 89
imp 4098 4107
imp 4108 89
= 1195 452
imp 4110 89
+ 739 739
s 4112
= 1195 4113
+ 2077 2077
* 5 4115
s 4116
+ 4117 1
= 4118 1234
imp 4119 89
all 4120
imp 4121 89
+ 1239 4116
= 137 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 1189 4130
imp 2072 4131
all 4132
all 4133
imp 4134 2137
imp 4135 89
imp 4136 89
imp 1890 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
+ 122 4053
+ 17 1715
= 4146 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
* 2077 5
+ 1058 4155
+ 1706 2086
= 4156 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
+ 51 1715
= 4146 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4167 4175
imp 4175 4167
imp 4177 89
imp 4176 4178
imp 4179 89
imp 4167 2917
imp 2917 4167
imp 4182 89
imp 4181 4183
imp 4184 89
imp 4180 4185
imp 4154 4186
imp 4145 4187
imp 4114 4188
imp 4111 4189
imp 4109 4190
all 4191
all 4192
= 961 1706
imp 4194 89
all 4195
imp 4196 89
= 59 2077
imp 4198 89
all 4199
imp 4200 89
= 1 1706
imp 970 4202
imp 4201 4203
all 4204
imp 4205 89
imp 4197 4206
imp 4207 89
= 1671 452
imp 4209 89
= 1671 253
+ 122 4155
+ 17 2086
= 4212 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
* 3410 5
+ 1058 4221
+ 2077 3419
= 4222 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
+ 51 2086
= 4212 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4233 4241
imp 4241 4233
imp 4243 89
imp 4242 4244
imp 4245 89
imp 4233 2917
imp 2917 4233
imp 4248 89
imp 4247 4249
imp 4250 89
imp 4246 4251
imp 4220 4252
imp 2715 4253
imp 4211 4254
imp 4210 4255
imp 4208 4256
all 4257
all 4258
all 4259
= 961 2077
imp 4261 89
all 4262
imp 4263 89
= 59 3410
imp 4265 89
all 4266
imp 4267 89
= 1 2077
imp 970 4269
imp 4268 4270
all 4271
imp 4272 89
imp 4264 4273
imp 4274 89
= 1706 452
imp 4276 89
= 1706 253
+ 122 4221
+ 17 3419
= 4279 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
* 3723 5
+ 1058 4288
+ 1190 3732
= 4289 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 51 3419
= 4279 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4300 4308
imp 4308 4300
imp 4310 89
imp 4309 4311
imp 4312 89
imp 4300 2917
imp 2917 4300
imp 4315 89
imp 4314 4316
imp 4317 89
imp 4313 4318
imp 4287 4319
imp 2715 4320
imp 4278 4321
imp 4277 4322
imp 4275 4323
all 4324
all 4325
all 4326
all 4327
spec 2933 381 3314
spec 4328 137 4329
spec 4260 2404 4330
spec 4193 17 4331
spec 4094 5 4332
spec 3992 1 4333
mp 2874 4334 3314
mp 2876 4335 3314
mp 2406 4336 3314
mp 3549 4337 3314
imp 2958 2995
imp 4339 89
imp 4340 89
imp 1890 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
= 2160 739
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
* 5 1706
s 4355
+ 4356 1
= 4357 1234
imp 4358 89
all 4359
imp 4360 89
+ 1239 4355
= 137 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 1189 4369
imp 3615 4370
all 4371
all 4372
= 2174 3654
imp 4374 89
all 4375
imp 4376 89
+ 3659 381
= 17 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 4385 89
imp 4373 4386
imp 4387 89
imp 4388 89
imp 1890 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
= 1219 3654
imp 4398 89
all 4399
imp 4400 89
+ 3659 739
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4401 4407
imp 4408 89
imp 4409 89
imp 3652 4410
imp 4411 89
imp 4412 89
imp 1170 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 3942 3951
imp 4421 4422
imp 4397 4423
imp 4354 4424
imp 3610 4425
imp 3926 4426
= 1204 1190
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
= 179 1706
imp 4433 89
all 4434
imp 4435 89
* 5 2077
s 4437
+ 4438 1
= 4439 1234
imp 4440 89
all 4441
imp 4442 89
+ 1239 4437
= 137 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
imp 1189 4451
imp 4436 4452
all 4453
all 4454
* 1729 5
s 4456
= 1219 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 739
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 89
imp 4455 4471
imp 4472 89
imp 4473 89
imp 1890 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
s 2077
+ 4483 1
= 4484 5
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 3745 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 1247
imp 4494 89
imp 4496 1261
imp 4497 89
imp 4495 4498
imp 4499 89
imp 1189 4500
imp 4436 4501
all 4502
all 4503
= 380 4457
imp 4505 89
all 4506
imp 4507 89
+ 4462 137
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 89
imp 4504 4517
imp 4518 89
imp 4519 89
imp 1170 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 1632 4029
all 4529
all 4530
imp 4531 1751
imp 4532 89
imp 4533 89
imp 1890 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
+ 381 3952
= 4543 4045
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4542 4550
imp 4528 4551
imp 4482 4552
imp 4432 4553
imp 4012 4554
imp 4007 4555
all 4556
= 2004 1195
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
= 179 2077
imp 4563 89
all 4564
imp 4565 89
* 5 3410
s 4567
+ 4568 1
= 4569 1234
imp 4570 89
all 4571
imp 4572 89
+ 1239 4567
= 137 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 1189 4581
imp 4566 4582
all 4583
all 4584
* 2100 5
s 4586
= 2174 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 381
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 89
imp 4585 4601
imp 4602 89
imp 4603 89
imp 1890 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
* 3410 178
= 1 4613
imp 3811 4614
* 3723 253
= 3823 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 3821 4621
imp 4622 89
imp 3817 4623
imp 4624 89
imp 4615 4625
imp 4626 89
s 3410
+ 4628 1
= 4629 5
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4627 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 1247
imp 4639 89
imp 4641 1261
imp 4642 89
imp 4640 4643
imp 4644 89
imp 1189 4645
imp 4566 4646
all 4647
all 4648
= 380 4587
imp 4650 89
all 4651
imp 4652 89
+ 4592 137
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 89
imp 4649 4662
imp 4663 89
imp 4664 89
imp 1170 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 1632 4131
all 4674
all 4675
imp 4676 1751
imp 4677 89
imp 4678 89
imp 1890 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
+ 137 4053
= 4688 4147
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4687 4695
imp 4673 4696
imp 4612 4697
imp 4562 4698
imp 4114 4699
imp 4109 4700
all 4701
all 4702
= 1671 2405
= 1715 1671
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
* 5 3723
s 4710
+ 4711 1
= 4712 1234
imp 4713 89
all 4714
imp 4715 89
+ 1239 4710
= 137 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
imp 1189 4724
imp 2454 4725
all 4726
all 4727
imp 4728 2971
imp 4729 89
imp 4730 89
imp 1890 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
= 3813 0
* 3723 178
= 1 4741
imp 4740 4742
v n15
= 226 4744
imp 4745 89
all 4746
imp 4747 89
= 7 4744
imp 4749 89
all 4750
imp 4751 89
* 4744 1
+ 4753 5
* 3813 253
= 4754 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4752 4760
imp 4761 89
imp 4748 4762
imp 4763 89
imp 4743 4764
imp 4765 89
imp 4766 2106
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 1247
imp 4771 89
imp 4773 1261
imp 4774 89
imp 4772 4775
imp 4776 89
imp 1189 4777
imp 2454 4778
all 4779
all 4780
imp 4781 2995
imp 4782 89
imp 4783 89
imp 1170 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
+ 137 4155
= 4793 4213
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 3037 4800
imp 4792 4801
imp 4739 4802
imp 4709 4803
imp 4704 4804
imp 4208 4805
all 4806
all 4807
all 4808
= 1706 2405
= 2086 381
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
= 4744 0
imp 4816 2075
v n16
= 226 4818
imp 4819 89
all 4820
imp 4821 89
= 7 4818
imp 4823 89
all 4824
imp 4825 89
* 4818 1
+ 4827 5
= 4828 2088
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
imp 4822 4835
imp 4836 89
imp 4817 4837
imp 4838 89
imp 4839 2106
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 1247
imp 4844 89
imp 4846 1261
imp 4847 89
imp 4845 4848
imp 4849 89
imp 1189 4850
imp 2454 4851
all 4852
all 4853
imp 4854 2995
imp 4855 89
imp 4856 89
imp 1170 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
+ 137 4221
= 4866 4280
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 3037 4873
imp 4865 4874
imp 2982 4875
imp 4815 4876
imp 4810 4877
imp 4275 4878
all 4879
all 4880
all 4881
all 4882
spec 3056 381 3314
spec 4883 137 4884
spec 4809 122 4885
spec 4703 5 4886
spec 4557 17 4887
spec 4427 1 4888
mp 2874 4889 3314
mp 2406 4890 3314
mp 2939 4891 3314
mp 4349 4892 3314
mp 3607 4893 3314
mp 3549 4894 3314
mp 2887 4338 4895
= 122 0
imp 453 4897
* 452 137
+ 4899 1
= 4900 739
imp 4901 89
imp 463 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 459 4907
imp 4908 89
imp 4898 4909
imp 4910 89
+ 739 2878
+ 0 2160
= 4912 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
+ 1190 2888
+ 0 1204
= 4922 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 453 703
* 452 381
+ 4933 1
= 4934 1190
imp 4935 89
imp 463 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 459 4941
imp 4942 89
imp 4932 4943
imp 4944 89
imp 4373 3668
imp 4946 89
imp 4947 89
imp 1890 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
+ 17 2888
= 4957 3965
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 3964 4964
imp 4964 3964
imp 4966 89
imp 4965 4967
imp 4968 89
imp 4956 4969
imp 4945 4970
imp 4931 4971
imp 3926 4972
+ 1195 3952
+ 0 2004
= 4974 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
= 2289 1195
imp 4984 89
imp 463 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 459 4990
imp 4991 89
imp 3078 4992
imp 4993 89
imp 1632 4452
all 4995
all 4996
imp 4997 1751
imp 4998 89
imp 4999 89
imp 1890 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
+ 17 3952
= 5009 4066
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4065 5016
imp 5016 4065
imp 5018 89
imp 5017 5019
imp 5020 89
imp 5008 5021
imp 4994 5022
imp 4983 5023
imp 4007 5024
all 5025
+ 1671 417
= 5027 3069
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 1632 4582
all 5036
all 5037
imp 5038 1751
imp 5039 89
imp 5040 89
imp 1890 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
+ 1706 576
= 3102 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 3121
imp 3121 5060
imp 5062 89
imp 5061 5063
imp 5064 89
imp 5049 5065
imp 3087 5066
imp 5035 5067
imp 3067 5068
all 5069
all 5070
mp 3206 3314 3314
intro 5072
intro 5073
mp 3208 3314 5074
intro 5075
dne 5076
mp 3134 3314 3314
intro 5078
intro 5079
mp 3205 5077 5080
intro 5081
dne 5082
spec 3133 137 5083
spec 5071 381 5084
spec 5026 122 5085
spec 4973 5 5086
mp 2874 5087 3314
= 4957 4923
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
= 2160 5
imp 5096 89
all 5097
imp 5098 89
imp 5095 5099
spec 535 381 3314
spec 5100 137 5101
mp 4920 5102 3314
mp 2938 3314 5103
intro 5104
mp 4921 5088 5105
mp 4911 5106 3314
mp 4349 5107 3314
mp 2913 4896 5108
mp 2918 3314 3314
intro 5110
intro 5111
mp 2921 5109 5112
intro 5113
dne 5114
mp 2900 5115 3314
mp 2917 3911 5116
intro 5117
mp 3588 3314 5118
mp 2919 3314 3314
intro 5120
intro 5121
mp 2921 5109 5122
intro 5123
dne 5124
mp 3594 3314 3314
intro 5126
intro 5127
mp 3596 3905 5128
intro 5129
dne 5130
mp 2534 5131 3314
mp 2917 5125 5132
intro 5133
mp 3589 5119 5134
intro 5135
mp 3592 3314 5136
intro 5137
gen 5138
mp 3551 3587 5139
intro 5140
dne 5141
mp 3535 3314 5142
intro 5143
gen 5144
mp 3485 3490 5145
intro 5146
dne 5147
mp 3483 3314 5148
intro 5149
gen 5150
mp 3377 3466 5151
intro 5152
dne 5153
intro 5154
= 122 452
imp 5156 89
= 1137 137
imp 5158 89
imp 463 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 459 5164
imp 5165 89
imp 1136 5166
imp 5167 89
= 122 1149
imp 5168 5169
imp 5157 5170
imp 3145 5171
spec 1154 17 3314
spec 5172 1 5173
mp 3067 5174 3314
mp 3264 5175 3314
mp 3341 5176 3314
mp 3375 5155 5177
mp 3374 3314 5178
intro 5179
gen 5180
mp 3343 3359 5181
intro 5182
dne 5183
intro 5184
spec 191 1 3314
imp 131 196
imp 647 5187
= 402 17
imp 5189 89
all 5190
imp 5191 89
= 402 5
imp 5193 89
all 5194
imp 5195 89
imp 118 5196
imp 5192 5197
all 5198
spec 135 203 3314
spec 5199 5 5200
spec 5188 1 5201
= 7 6
imp 5203 89
all 5204
imp 5205 89
= 179 178
imp 5207 89
all 5208
imp 5209 89
imp 196 196
imp 5210 5211
spec 5199 203 5200
spec 5212 5 5213
= 203 203
= 6 1
imp 5216 196
spec 120 203 3314
spec 5217 203 5218
refl 203
law 5220
mp 5215 5219 5221
mp 5206 5214 5222
= 1231 17
imp 5224 89
all 5225
imp 5226 89
= 7 1230
imp 5228 89
all 5229
imp 5230 89
= 179 1232
imp 5232 89
all 5233
imp 5234 89
+ 1232 1
= 5236 5
imp 5237 89
all 5238
imp 5239 89
imp 5240 196
imp 5235 5241
spec 5199 3210 5200
spec 5242 5 5243
spec 112 203 3314
mp 5231 5244 5245
= 3210 5
= 1230 1
imp 5248 5240
spec 120 3210 3314
spec 5249 5 5250
refl 5
law 5252
subst 353 5 3210 3314 5253
mp 5247 5251 5254
mp 5227 5246 5255
mp 358 5223 5256
mp 358 5202 5257
imp 202 131
imp 514 5259
spec 244 5 3314
spec 5260 1 5261
mp 241 5262 3314
= 3210 452
refl 1
law 5265
subst 454 1 0 3314 5266
refl 452
law 5268
subst 5264 0 1 5267 5269
subst 424 3210 452 5270 3314
mp 883 3314 5271
intro 5272
mp 202 5263 5273
mp 118 5258 5274
mp 190 5186 5275
intro 5276
mp 3330 5185 5277
intro 5278
intro 5279
intro 5280
intro 5281
intro 5282
gen 5283
gen 5284
mp 3262 3329 5285
intro 5286
= 122 51
= 739 1
= 203 452
refl 122
law 5291
subst 3139 122 51 3314 5292
subst 5290 51 122 5293 5269
subst 5289 253 452 5294 3314
mp 2875 3314 5295
intro 5296
= 380 739
imp 5298 89
all 5299
imp 5300 89
+ 381 2878
= 5302 2901
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
+ 739 2888
= 5310 3944
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 2174 1190
imp 5318 89
all 5319
imp 5320 89
= 137 1
imp 2159 5322
imp 5321 5323
imp 5317 5324
imp 1203 114
imp 2454 5326
imp 4052 5327
all 5328
spec 652 381 3314
spec 5329 122 5330
spec 5325 51 5331
+ 17 2878
= 5333 2901
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
= 5302 2880
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
+ 122 1204
= 5310 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
+ 122 2888
= 5356 3944
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 5317
imp 5355 5364
+ 1190 3952
+ 122 2004
= 5366 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
= 5366 4045
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 4052 5381
imp 5374 5382
all 5383
+ 122 1715
= 4688 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 4154 4695
imp 5392 5393
all 5394
all 5395
spec 674 381 3314
spec 5396 122 5397
spec 5384 1 5398
spec 5365 51 5399
+ 381 2160
= 5333 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
= 4957 5348
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5363 5415
= 5009 5367
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 4052 5423
all 5424
spec 558 381 3314
spec 5425 1 5426
spec 5416 122 5427
imp 2917 89
imp 2917 5340
imp 5429 5408
imp 5431 89
imp 5430 5432
imp 2958 2473
imp 5434 89
imp 5435 89
imp 1890 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 3981 4964
imp 3981 89
+ 739 1204
= 4957 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5446 5454
imp 5455 89
imp 5445 5456
imp 5457 89
imp 5444 5458
imp 1632 4370
all 5460
all 5461
imp 5462 1751
imp 5463 89
imp 5464 89
imp 1890 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 2759 5016
+ 1190 2004
= 5009 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 2836 5482
imp 5483 89
imp 5474 5484
imp 5485 89
imp 5473 5486
all 5487
= 739 203
+ 17 4053
= 5490 4168
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 2759 5497
+ 137 1715
= 5490 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 2836 5506
imp 5507 89
imp 5498 5508
imp 5509 89
imp 1952 5510
all 5511
all 5512
imp 230 5513
imp 5489 5514
spec 2854 381 3314
spec 5515 122 5516
mp 2877 5517 3314
= 0 122
imp 5519 89
= 2 137
imp 5521 89
all 5522
imp 5523 89
= 0 1
imp 5525 89
imp 5526 230
imp 107 5527
spec 220 0 3314
spec 5528 122 5529
spec 107 122 3314
mp 5524 5530 5531
= 381 51
spec 2856 381 3314
mp 2874 5534 3314
= 203 51
subst 3139 122 0 3314 5292
refl 51
law 5538
subst 5536 0 122 5537 5539
subst 5289 253 51 5540 3314
mp 5533 5535 5541
intro 5542
refl 0
law 5544
subst 201 0 122 3314 5545
mp 4897 5543 5546
intro 5547
mp 5520 5532 5548
mp 1357 5518 5549
spec 5488 17 5550
spec 5459 1 5551
mp 2715 5552 3314
mp 5431 3314 3314
intro 5554
intro 5555
mp 5433 5553 5556
intro 5557
dne 5558
mp 5429 5559 3314
mp 5408 5428 5560
mp 5347 5400 5561
+ 122 2160
= 5333 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
+ 137 1204
= 5356 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 3951 5363
imp 5578 5579
+ 137 3952
= 5581 5367
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
= 5581 4045
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 4052 5595
imp 5588 5596
all 5597
spec 5396 1 5397
spec 5598 5 5599
spec 5580 51 5600
= 4957 5571
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 3951 5608
spec 5425 5 5426
spec 5609 1 5610
mp 2887 5611 3314
mp 5570 5601 5612
mp 2909 3314 3314
intro 5614
intro 5615
mp 2912 3314 5616
intro 5617
dne 5618
mp 2900 5619 3314
mp 2908 5613 5620
mp 5340 5562 5621
mp 5309 5332 5622
refl 381
law 5624
subst 2868 381 253 3314 5625
spec 102 253 3314
subst 2178 253 381 5626 5627
mp 5301 5623 5628
spec 2858 381 3314
mp 2874 5630 3314
mp 2863 5629 5631
mp 5288 5297 5632
intro 5633
dne 5634
intro 5635
mp 2918 3314 5636
mp 2910 3314 3314
intro 5638
intro 5639
mp 2912 3314 5640
intro 5641
dne 5642
= 3943 5348
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5363 3951
imp 5650 5651
= 4543 5367
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 4052 4550
imp 5659 5660
all 5661
spec 5396 5 5397
spec 5662 1 5663
spec 5652 51 5664
mp 2887 5665 3314
mp 5430 3314 3314
intro 5667
intro 5668
mp 5433 5553 5669
intro 5670
dne 5671
mp 2917 5672 3314
mp 5340 5666 5673
mp 2908 5643 5674
intro 5675
mp 2919 5637 5676
intro 5677
intro 5678
intro 5679
intro 5680
intro 5681
intro 5682
intro 5683
gen 5684
gen 5685
gen 5686
gen 5687
gen 5688
gen 5689
mp 2934 5287 5690
intro 5691
mp 965 3314 3314
intro 5693
intro 5694
mp 975 3314 5695
intro 5696
dne 5697
intro 5698
gen 5699
mp 2859 5692 5700
intro 5701
= 51 1
imp 5703 89
imp 965 5704
spec 199 51 3314
spec 5705 1 5706
mp 965 5707 5698
subst 454 1 51 3314 5266
mp 5703 5708 5709
intro 5710
intro 5711
gen 5712
mp 2857 5702 5713
intro 5714
= 178 482
imp 5716 89
all 5717
imp 5718 89
imp 5719 2834
imp 5719 89
imp 5721 2844
imp 5722 89
imp 5720 5723
imp 5724 89
imp 2685 5725
all 5726
imp 2850 5727
all 5728
= 0 482
imp 5730 89
all 5731
imp 5732 89
imp 5733 3121
imp 5733 89
imp 5735 555
imp 5736 89
imp 5734 5737
imp 5738 89
imp 2671 5739
all 5740
ind 2850
imp 1174 1938
all 5743
all 5744
imp 5745 2052
imp 5746 89
imp 5747 89
imp 1890 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 477
spec 2673 5 3314
spec 5757 1 5758
mp 2671 5759 3314
subst 454 1 51 5760 5266
= 2826 655
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
spec 684 17 3314
spec 5768 51 5769
subst 2834 51 1 5761 5770
intro 5771
mp 5734 3314 5772
+ 0 0
= 0 5774
spec 5731 0 3314
= 1 5774
add0 0
law 5778
refl 5774
law 5780
subst 5777 5774 0 5779 5781
mp 5775 5776 5782
intro 5783
mp 5733 3314 5784
intro 5785
dne 5786
intro 5787
mp 5736 5773 5788
intro 5789
intro 5790
gen 5791
mp 5741 5742 5792
imp 2238 2701
all 5794
all 5795
imp 5796 2258
imp 5797 89
imp 5798 89
imp 1890 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
* 1 137
= 5 5808
imp 5809 89
imp 5444 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5807 5815
imp 1802 2955
all 5817
all 5818
imp 5819 1822
imp 5820 89
imp 5821 89
imp 1890 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 2072 4370
all 5831
all 5832
imp 5833 2137
imp 5834 89
imp 5835 89
imp 1890 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
* 1 381
= 5 5845
imp 5846 89
imp 5844 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5830 5852
all 5853
spec 2726 17 3314
spec 5854 5 5855
spec 5816 1 5856
mp 2685 5857 3314
= 253 482
imp 5859 89
all 5860
imp 5861 89
+ 122 740
+ 51 742
= 5863 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5862 5871
imp 5862 89
= 5863 3468
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5873 5880
imp 5881 89
imp 5872 5882
imp 5883 89
subst 353 5 2716 3314 5253
* 381 381
+ 5886 740
= 5887 5864
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
* 17 381
+ 5895 740
+ 5886 742
= 5896 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
* 122 739
+ 5905 2878
* 739 739
+ 5907 2160
= 5906 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
+ 5907 2878
= 5916 2880
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
= 5906 2880
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5923 5930
imp 5915 5931
* 137 1190
+ 5933 2888
= 5934 5348
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
= 5934 3944
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5363 5948
imp 5941 5949
all 5950
* 122 122
all 5598
spec 674 137 3314
spec 5953 2716 5954
spec 5951 5952 5955
spec 5932 51 5956
+ 17 740
= 5958 3468
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 2879 3492
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
+ 301 2878
* 739 17
+ 5974 2160
= 5973 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5972 5982
+ 156 2888
+ 301 1204
= 5984 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5650 5992
all 5993
+ 156 3952
+ 301 2004
= 5995 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 5588 6003
all 6004
all 6005
spec 2740 137 3314
spec 6006 1 6007
spec 5994 122 6008
spec 5983 122 6009
= 5958 5864
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 2917 6017
imp 5429 5965
imp 6019 89
imp 6018 6020
imp 3981 5340
= 5333 3492
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 5446 6029
imp 6030 89
imp 6022 6031
imp 6032 89
imp 5444 6033
spec 6034 1 3314
mp 2715 6035 3314
mp 6019 3314 3314
intro 6037
intro 6038
mp 6021 6036 6039
intro 6040
dne 6041
+ 122 51
= 6043 482
imp 6044 89
all 6045
imp 6046 89
imp 6047 5429
imp 5429 6047
imp 6049 89
imp 6048 6050
spec 2811 17 3314
mp 6048 3314 3314
intro 6053
intro 6054
mp 6051 6052 6055
intro 6056
dne 6057
+ 17 51
= 253 1
= 1 6043
+ 1 122
= 123 6062
spec 15 17 3314
spec 6063 51 6064
refl 6059
law 6066
subst 6061 6059 3156 6065 6067
= 6043 1
+ 17 0
s 6070
+ 122 0
s 6072
= 6073 203
add0 17
law 6075
refl 6071
law 6077
subst 6074 6070 17 6076 6078
addS 17 0
law 6080
subst 6069 6071 178 6079 6081
subst 6061 6059 178 6082 6067
subst 6060 6059 3156 6065 6083
subst 6060 3156 6059 6068 6084
subst 486 178 6059 6085 3314
mp 6047 6058 6086
mp 5429 6042 6087
mp 5965 6010 6088
mp 5904 5957 6089
= 137 253
= 381 203
= 3491 2901
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 230 6099
imp 6092 6100
spec 2824 137 3314
spec 6101 122 6102
mp 6091 6103 3314
mp 1357 6104 3314
mp 5894 6090 6105
subst 5340 2716 5 5885 6106
intro 6107
mp 5872 3314 6108
* 51 122
spec 56 122 3314
* 51 739
+ 6112 2160
= 5333 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
refl 2716
law 6121
* 51 17
+ 6123 2160
= 5973 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 2908 6131
spec 5994 51 6008
spec 6132 122 6133
mp 6018 3314 3314
intro 6135
intro 6136
mp 6021 6036 6137
intro 6138
dne 6139
= 1 253
refl 178
law 6142
subst 6141 178 3156 6084 6143
subst 6069 3156 178 6144 6065
mp 6049 3314 3314
intro 6146
intro 6147
mp 6051 6052 6148
intro 6149
dne 6150
mp 5429 6151 3314
subst 486 6059 178 6145 6152
mp 5862 3314 6153
intro 6154
dne 6155
mp 2917 6140 6156
mp 6017 6134 6157
subst 6120 2716 2716 6122 6158
subst 5930 6110 122 6111 6159
subst 6029 2716 5 5885 6160
intro 6161
mp 5881 6109 6162
intro 6163
intro 6164
mp 2717 3314 3314
intro 6166
intro 6167
mp 2719 3314 6168
intro 6169
dne 6170
mp 2717 6165 6171
intro 6172
mp 2715 3314 3314
intro 6174
intro 6175
mp 2719 3314 6176
intro 6177
dne 6178
mp 2715 6173 6179
intro 6180
mp 2720 6181 3314
mp 5884 3314 6182
intro 6183
gen 6184
mp 2722 5858 6185
intro 6186
dne 6187
intro 6188
gen 6189
intro 6190
gen 6191
mp 5729 5793 6192
intro 6193
intro 6194
gen 6195
gen 6196
mp 2855 5715 6197
intro 6198
spec 246 1 3314
mp 230 6200 3314
+ 5952 417
= 6202 3114
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
* 122 0
+ 1058 6210
= 6211 2814
imp 6212 89
all 6213
imp 6214 89
spec 6207 0 3314
* 17 0
+ 907 6217
+ 51 70
= 6218 6219
spec 6213 1 3314
* 1 0
+ 1058 6222
+ 51 64
= 6223 6224
refl 17
law 6226
subst 333 17 6 3314 6227
* 1 1
* 203 0
+ 6229 6230
* 203 5
+ 51 6232
= 6231 6233
subst 353 5 203 3314 5253
* 1230 0
+ 910 6236
= 6237 1
+ 1 6229
+ 1 6239
+ 51 6240
* 3210 1
+ 51 6242
* 1230 5
+ 51 6244
= 1 6245
= 6245 226
= 6244 1
+ 51 226
* 6249 1
+ 51 5
+ 51 6251
* 6252 5
= 6253 1
* 226 1
+ 55 6255
* 6251 5
+ 1156 6257
= 6258 1
+ 1 6255
+ 5 6257
= 6261 8
= 6257 1
+ 55 6229
+ 1156 907
+ 1 907
= 6265 6266
spec 56 1 3314
refl 6264
law 6269
subst 6267 55 1 6268 6270
* 6251 1
+ 55 59
= 6272 6273
all 6274
spec 80 51 3314
spec 6275 1 6276
spec 6274 1 6277
subst 6263 6264 6239 6271 6278
refl 6260
law 6280
subst 6262 6255 6239 6279 6281
+ 1 6257
= 6258 6283
refl 6256
law 6285
subst 6284 55 1 6268 6286
subst 6259 6260 6240 6282 6287
* 6252 1
+ 55 6272
= 6289 6290
spec 6275 226 6276
spec 6291 1 6292
subst 6254 6256 6240 6288 6293
= 6244 64
+ 226 51
+ 6251 51
= 6297 1
+ 1 51
+ 51 6299
+ 51 2802
= 6301 226
spec 15 1 3314
spec 14 51 6303
refl 6300
law 6305
subst 6302 6299 226 6304 6306
+ 6251 1
+ 51 8
= 6308 6309
all 6310
spec 23 51 3314
spec 6311 1 6312
spec 6310 51 6313
subst 6298 6300 6249 6307 6314
s 226
= 1 6297
+ 226 0
s 6318
+ 6251 0
s 6320
= 6321 203
add0 226
law 6323
refl 6319
law 6325
subst 6322 6318 226 6324 6326
addS 226 0
law 6328
subst 6298 6319 6316 6327 6329
refl 6296
law 6331
subst 6317 6296 6316 6330 6332
= 1230 203
= 1 2802
= 2802 1
+ 1 0
s 6337
+ 5 0
s 6339
= 6340 203
add0 1
law 6342
refl 6338
law 6344
subst 6341 6337 1 6343 6345
addS 1 0
law 6347
subst 6336 6338 203 6346 6348
refl 6299
law 6350
subst 6335 6299 203 6349 6351
subst 5216 6299 226 6304 6352
refl 3210
law 6354
subst 6334 203 226 6353 6355
subst 5248 6316 6296 6333 6356
subst 5248 6296 6249 6315 6357
refl 6242
law 6359
subst 6295 3210 6249 6358 6360
subst 6248 6250 6240 6294 6361
refl 6243
law 6363
subst 6247 6242 6240 6362 6364
subst 6246 6243 6241 6365 6364
+ 6241 0
add0 6241
law 6368
* 3210 0
+ 6241 6370
+ 5 907
+ 5 6372
+ 51 6373
+ 6374 6236
+ 6374 1
= 6375 6376
= 6236 1
* 6249 0
mul0 6249
law 6380
= 6236 6222
refl 6370
law 6383
subst 6382 3210 6249 6358 6384
subst 6378 6379 0 6381 6385
refl 6371
law 6387
subst 6377 6370 0 6386 6388
+ 1 6236
= 6237 6390
* 203 203
= 910 1
* 226 226
* 6251 6251
= 6395 1
+ 226 6239
spec 6310 6239 6313
* 51 226
* 1 226
+ 6399 6400
* 51 6251
* 5 6251
+ 6402 6403
= 6404 1
+ 226 6400
+ 6251 6403
= 6407 6308
= 6403 1
+ 52 6229
* 5 51
+ 6411 907
= 6412 6266
spec 53 1 3314
refl 6410
law 6415
subst 6413 52 1 6414 6416
* 5 226
+ 6411 59
= 6418 6419
spec 74 1 3314
spec 73 51 6421
spec 6420 1 6422
subst 6409 6410 6239 6417 6423
refl 6406
law 6425
subst 6408 6400 6239 6424 6426
+ 1 6403
= 6404 6428
= 6402 1
+ 895 55
+ 895 1156
= 6432 1
+ 51 55
+ 51 1156
= 6435 226
refl 6434
law 6437
subst 6436 55 1 6268 6438
+ 1 1156
= 6432 6440
spec 56 51 3314
refl 6431
law 6443
subst 6441 895 51 6442 6444
subst 6433 6434 226 6439 6445
= 6399 6431
* 51 8
+ 1156 55
= 6448 6449
all 6450
spec 74 51 3314
spec 6451 51 6452
spec 6447 1 6453
subst 6430 6431 226 6446 6454
refl 6401
law 6456
subst 6429 6399 226 6455 6457
subst 6405 6406 6397 6427 6458
spec 6274 226 6277
subst 6396 6401 6397 6459 6460
subst 6396 6397 6241 6398 6461
* 226 203
* 6251 6
= 6464 6272
refl 6463
law 6466
subst 6465 203 226 6353 6467
* 1 6
= 910 6469
refl 6392
law 6471
subst 6470 203 226 6353 6472
subst 6393 6463 6394 6468 6473
subst 6393 6394 6241 6462 6474
+ 6392 6370
refl 6476
law 6477
subst 6391 6392 6241 6475 6478
subst 6238 6371 6367 6389 6479
subst 6238 6367 6241 6369 6480
subst 6238 6241 6243 6366 6481
subst 6234 203 5 6235 6482
subst 6225 6 17 6228 6483
mp 6220 6221 6484
intro 6485
mp 6215 6216 6486
intro 6487
mp 6209 3314 6488
intro 6489
gen 6490
mp 206 6201 6491
intro 6492
dne 6493
intro 6494
intro 6495
gen 6496
gen 6497
mp 2825 6199 6498
intro 6499
imp 486 2745
imp 2745 486
imp 6502 89
imp 6501 6503
imp 6504 89
imp 2806 6505
imp 6505 2806
imp 6507 89
imp 6506 6508
spec 2800 1 3314
spec 2799 51 6510
mp 6506 3314 3314
intro 6512
intro 6513
mp 6509 6511 6514
intro 6515
dne 6516
mp 2806 6517 3314
mp 6501 3314 3314
intro 6519
intro 6520
mp 6504 6518 6521
intro 6522
dne 6523
mp 486 6524 3314
mp 2745 3314 6525
intro 6526
intro 6527
mp 2807 3314 6528
mp 6507 3314 3314
intro 6530
intro 6531
mp 6509 6511 6532
intro 6533
dne 6534
mp 486 3314 3314
intro 6536
dne 6537
intro 6538
mp 6501 3314 6539
mp 2745 3314 3314
intro 6541
dne 6542
intro 6543
mp 6502 6540 6544
intro 6545
mp 6505 6535 6546
intro 6547
mp 2808 6529 6548
intro 6549
gen 6550
mp 2812 6500 6551
intro 6552
+ 137 854
= 6554 2748
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 2917 486
imp 486 2917
imp 6563 89
imp 6562 6564
imp 6565 89
imp 6561 6566
imp 6566 6561
imp 6568 89
imp 6567 6569
imp 6570 89
spec 2770 5 3314
spec 6571 1 6572
mp 2765 3314 3314
intro 6574
intro 6575
mp 2768 6573 6576
intro 6577
dne 6578
+ 607 854
+ 2284 464
= 6580 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
+ 143 854
+ 607 464
= 6589 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
+ 122 464
= 6554 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6597 6605
+ 381 17
+ 6607 854
= 6608 6590
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
+ 381 854
= 6616 6598
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6615 6623
all 6624
all 6606
all 6626
spec 2784 452 3314
spec 6627 5 6628
spec 6625 1 6629
spec 6606 1 6630
+ 0 854
= 6632 6581
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
+ 0 464
= 6580 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
+ 137 122
+ 6648 854
= 6649 6640
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
= 6632 2748
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
= 6649 2748
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6663 6670
imp 6656 6671
+ 381 137
+ 6673 854
= 6674 6598
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
= 6674 2748
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 2755 6688
imp 6681 6689
all 6690
imp 2755 6561
imp 6605 6692
all 6693
all 6694
spec 674 452 3314
spec 6695 8 6696
spec 6691 0 6697
spec 6672 482 6698
= 464 18
imp 6700 89
all 6701
imp 6702 89
+ 17 854
= 6704 6640
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 490 6711
spec 605 452 3314
spec 6712 8 6713
imp 2794 6703
imp 6703 2794
imp 6716 89
imp 6715 6717
spec 495 8 3314
mp 6715 3314 3314
intro 6720
intro 6721
mp 6718 6719 6722
intro 6723
dne 6724
mp 2794 6725 3314
mp 6703 6714 6726
mp 6647 6699 6727
+ 2284 854
= 6729 6640
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
+ 2404 854
= 6737 2748
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
+ 2404 464
= 6704 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6744 6752
= 6704 6598
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 2755 6760
all 6761
spec 558 452 3314
spec 6762 482 6763
spec 6753 0 6764
= 464 2334
imp 6766 89
all 6767
imp 6768 89
spec 6712 482 6713
= 2334 482
imp 6771 89
all 6772
imp 6773 89
imp 6774 6769
imp 6769 6774
imp 6776 89
imp 6775 6777
spec 495 482 3314
mp 6775 3314 3314
intro 6780
intro 6781
mp 6778 6779 6782
intro 6783
dne 6784
= 482 482
spec 6772 1 3314
refl 482
law 6788
mp 6786 6787 6789
intro 6790
mp 6774 6785 6791
mp 6769 6770 6792
mp 6736 6765 6793
mp 6639 6728 6794
mp 6588 6631 6795
mp 2755 6579 6796
intro 6797
mp 2795 3314 6798
mp 6716 3314 3314
intro 6800
intro 6801
mp 6718 6719 6802
intro 6803
dne 6804
imp 6711 490
spec 535 452 3314
spec 6806 8 6807
= 6649 6745
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6744 6670
imp 6815 6816
spec 6691 482 6697
spec 6817 0 6818
imp 6605 6597
imp 6623 6615
all 6821
all 6820
all 6823
spec 2789 452 3314
spec 6824 5 6825
spec 6822 1 6826
spec 6820 1 6827
mp 2766 3314 3314
intro 6829
intro 6830
mp 2768 6573 6831
intro 6832
dne 6833
mp 2764 6834 3314
mp 2755 6828 6835
mp 6588 6819 6836
mp 6736 6837 6793
mp 6647 6808 6838
mp 6703 6805 6839
intro 6840
mp 2796 6799 6841
intro 6842
gen 6843
gen 6844
mp 2801 6553 6845
intro 6846
+ 381 122
+ 6848 740
+ 6648 742
= 6849 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
+ 739 137
+ 6858 2878
+ 6673 2160
= 6859 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
+ 6848 5974
= 6868 6850
imp 6869 89
all 6870
imp 6871 89
spec 6865 5 3314
spec 6870 1 3314
= 6868 1
+ 585 17
+ 381 5974
+ 6877 122
= 6878 1
+ 586 17
+ 137 740
+ 6881 122
= 6882 1
+ 5845 575
+ 6648 740
= 1 6885
= 6885 1
+ 575 5845
+ 122 137
+ 6889 2642
= 6890 1
+ 5845 122
+ 17 6892
+ 2642 1
+ 122 6894
+ 2642 123
= 6895 6896
+ 137 8
+ 5 138
= 6898 6899
all 6900
spec 34 17 3314
spec 6901 5845 6902
spec 6897 122 6903
+ 122 5845
+ 17 6905
+ 137 2642
+ 122 6907
= 6908 123
+ 1 137
= 138 6910
spec 15 122 3314
spec 6911 5845 6912
refl 6906
law 6914
subst 6909 6905 6892 6913 6915
+ 6889 1
+ 122 138
= 6917 6918
+ 137 5
+ 6920 1
= 6921 6898
all 6922
spec 23 17 3314
spec 6923 122 6924
spec 6919 5845 6925
subst 6891 6906 6893 6916 6926
subst 6891 6893 6884 6904 6927
+ 6889 740
= 6929 6917
* 1 739
= 742 6931
spec 66 381 3314
spec 6932 1 6933
refl 577
law 6935
subst 6930 576 5845 6934 6936
+ 1 740
= 6885 6938
spec 6911 17 6912
refl 2773
law 6941
subst 6939 607 575 6940 6942
subst 6887 577 6888 6937 6943
subst 6887 6888 6884 6928 6944
subst 6886 2773 6884 6945 6942
+ 6892 17
+ 2642 137
+ 6948 122
= 6949 1
+ 5845 607
+ 2642 6648
= 6952 6894
refl 6951
law 6954
subst 6953 607 575 6940 6955
+ 6948 1
+ 2642 138
= 6957 6958
* 17 1190
+ 6960 5
+ 6961 1
+ 6960 8
= 6962 6963
all 6964
spec 23 5845 3314
spec 6965 122 6966
spec 6959 17 6967
subst 6950 6951 6884 6956 6968
= 6882 6062
= 6881 1
= 6881 138
refl 586
law 6973
subst 6972 576 5845 6934 6974
subst 6971 6905 6892 6913 6975
refl 6880
law 6977
subst 6970 586 6892 6976 6978
subst 6883 6947 6884 6969 6979
subst 6883 6884 2773 6946 6980
= 6878 6062
refl 6876
law 6983
subst 6982 585 586 3314 6984
subst 6879 6880 2773 6981 6985
+ 1891 572
= 1 6878
+ 1891 137
+ 6989 17
* 17 739
+ 6991 381
+ 6992 122
= 6993 1
+ 1891 143
+ 6991 6848
+ 6991 1
= 6996 6997
+ 381 1
+ 1 381
= 6999 7000
spec 15 137 3314
spec 7001 17 7002
refl 6995
law 7004
subst 6998 143 572 7003 7005
+ 6992 1
+ 6991 6999
= 7007 7008
* 122 1190
+ 7010 5
+ 7011 1
+ 7010 8
= 7012 7013
all 7014
spec 23 1891 3314
spec 7015 137 7016
spec 7009 17 7017
subst 6994 6995 6987 7006 7018
= 6877 1
+ 137 1891
spec 7001 1891 7002
= 6877 6999
spec 6932 5 6933
refl 585
law 7025
subst 7023 573 1891 7024 7026
subst 7020 7021 6989 7022 7027
subst 6982 585 6989 7028 6984
subst 6879 6990 6987 7019 7029
subst 6988 6876 6987 7030 6984
+ 572 1891
+ 122 381
+ 7033 6991
= 7034 1
+ 17 6989
+ 122 6997
+ 6991 123
= 7037 7038
spec 6901 1891 6902
spec 7039 137 7040
+ 17 7021
+ 381 6991
+ 122 7043
= 7044 123
refl 7042
law 7046
subst 7045 7021 6989 7022 7047
+ 7033 1
+ 122 6999
= 7049 7050
spec 6923 137 6924
spec 7051 1891 7052
subst 7035 7042 7036 7048 7053
subst 7035 7036 6987 7041 7054
+ 7033 5974
= 7056 7049
refl 574
law 7058
subst 7057 573 1891 7024 7059
+ 1 5974
= 6868 7061
refl 2772
law 7063
subst 7062 143 572 7003 7064
subst 6875 574 7032 7060 7065
subst 6875 7032 6987 7055 7066
subst 6875 6987 6876 7031 7067
subst 6875 6876 2773 6986 7068
mp 2774 6874 7069
intro 7070
mp 6872 6873 7071
intro 7072
mp 6867 3314 7073
intro 7074
gen 7075
mp 589 3314 7076
intro 7077
dne 7078
mp 6857 3314 7079
intro 7080
gen 7081
mp 592 3314 7082
intro 7083
dne 7084
intro 7085
gen 7086
gen 7087
gen 7088
gen 7089
mp 2790 6847 7090
intro 7091
= 4912 5401
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 6877 743
imp 7100 89
all 7101
imp 7102 89
spec 7097 5 3314
spec 7101 1 3314
+ 17 585
+ 17 586
= 7106 7107
+ 1 6877
+ 1 6881
= 7109 7110
= 6877 6881
imp 7111 7112
* 1190 122
+ 739 7114
+ 1 7115
= 7116 13
= 7115 5
imp 7117 7118
all 7119
spec 46 585 3314
spec 7120 586 7121
spec 7113 17 7122
+ 122 6877
= 7124 1
+ 122 6881
= 1 7126
= 7126 1
= 7126 123
refl 7107
law 7130
subst 7129 586 6892 6976 7131
subst 7128 6893 6884 6904 7132
subst 7127 7107 6884 7133 7131
subst 6887 6884 7107 7134 6945
subst 6875 2773 7107 7135 3314
= 1 6868
subst 7137 2772 6987 7067 7064
= 7124 123
refl 7106
law 7140
subst 7139 585 6989 7028 7141
subst 7125 7036 6987 7041 7142
subst 7125 6987 2772 7138 7143
subst 7125 2772 7107 7136 7144
mp 7108 7123 7145
mp 587 7105 7146
intro 7147
mp 7103 7104 7148
intro 7149
mp 7099 3314 7150
intro 7151
gen 7152
mp 2776 3314 7153
intro 7154
dne 7155
mp 750 3314 7156
intro 7157
gen 7158
mp 2779 3314 7159
intro 7160
dne 7161
intro 7162
gen 7163
gen 7164
gen 7165
gen 7166
mp 2785 7092 7167
intro 7168
spec 495 1 3314
mp 492 3314 3314
intro 7171
intro 7172
mp 494 7170 7173
intro 7174
dne 7175
spec 6806 1 6807
= 2747 6640
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
+ 137 464
= 2747 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 6561 2755
imp 7192 7193
spec 6695 1 6696
spec 6694 5 7195
spec 7194 0 7196
= 6704 7185
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 6561 7204
spec 6762 5 6763
spec 7205 1 7206
mp 2755 7207 3314
mp 6760 7197 7208
= 464 17
imp 7210 89
all 7211
imp 7212 89
spec 6712 5 6713
imp 2759 7213
imp 7213 2759
imp 7216 89
imp 7215 7217
spec 495 5 3314
mp 7215 3314 3314
intro 7220
intro 7221
mp 7218 7219 7222
intro 7223
dne 7224
mp 2759 7225 3314
mp 7213 7214 7226
mp 7184 7209 7227
mp 6711 7177 7228
mp 490 7176 7229
intro 7230
mp 2760 3314 7231
mp 7216 3314 3314
intro 7233
intro 7234
mp 7218 7219 7235
intro 7236
dne 7237
spec 6806 5 6807
= 6616 2748
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 2755 7246
imp 6623 7247
all 7248
spec 6695 5 6696
spec 7249 1 7250
spec 6693 0 7251
spec 6762 1 6763
spec 6761 5 7253
mp 6760 7254 7208
mp 2755 7252 7255
spec 6712 1 6713
mp 491 3314 3314
intro 7258
intro 7259
mp 494 7170 7260
intro 7261
dne 7262
mp 486 7263 3314
mp 490 7257 7264
mp 6711 7256 7265
mp 7184 7239 7266
mp 7213 7238 7267
intro 7268
mp 2761 7232 7269
intro 7270
intro 7271
mp 2765 3314 7272
+ 51 854
= 7274 2748
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
+ 51 464
= 2747 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
= 6554 7282
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7281 6561
imp 7296 7297
spec 7249 51 7250
spec 7298 1 7299
imp 453 353
= 465 122
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 463 7306
imp 7307 89
imp 459 7308
imp 7309 89
imp 7301 7310
imp 7311 89
imp 7312 89
all 7313
imp 829 89
all 7315
imp 7316 89
spec 374 5 3314
spec 7317 452 7318
imp 453 333
= 465 137
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 463 7325
imp 7326 89
imp 459 7327
imp 7328 89
imp 7320 7329
imp 7330 89
imp 7331 477
all 7332
imp 5429 7333
imp 7333 5429
imp 7335 89
imp 7334 7336
spec 852 17 3314
mp 7334 3314 3314
intro 7339
intro 7340
mp 7337 7338 7341
intro 7342
dne 7343
mp 5429 7344 3314
spec 7332 1 7345
mp 7312 7346 3314
spec 6761 17 7253
+ 381 464
= 6704 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7331 7356
imp 291 3139
= 359 381
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 358 7363
imp 7364 89
imp 323 7365
imp 7366 89
imp 7358 7367
imp 7368 89
+ 739 335
= 525 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7369 7377
all 7378
spec 570 17 3314
spec 7379 452 7380
spec 7357 1 7381
mp 7312 7382 3314
mp 7204 7348 7383
subst 7246 1 51 7347 7384
mp 7296 3314 7385
intro 7386
gen 7387
mp 7314 7319 7388
intro 7389
dne 7390
mp 7289 7300 7391
= 6704 7282
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
spec 6761 51 7253
imp 476 89
all 7401
spec 374 1 3314
spec 373 452 7403
imp 7312 477
all 7405
imp 2836 7406
imp 7406 2836
imp 7408 89
imp 7407 7409
spec 852 5 3314
mp 7407 3314 3314
intro 7412
intro 7413
mp 7410 7411 7414
intro 7415
dne 7416
imp 2917 2759
imp 2759 2917
imp 7419 89
imp 7418 7420
mp 7419 3314 3314
intro 7422
intro 7423
mp 7421 3314 7424
intro 7425
dne 7426
mp 2759 7427 3314
mp 2917 3314 7428
intro 7429
mp 2836 7417 7430
spec 7405 1 7431
mp 476 7432 3314
imp 7312 7204
+ 381 335
= 525 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 829 7442
all 7443
spec 570 5 3314
spec 7444 452 7445
spec 7434 1 7446
mp 476 7447 3314
mp 6760 7254 7448
subst 6561 1 51 7433 7449
mp 7289 3314 7450
intro 7451
gen 7452
mp 7402 7404 7453
intro 7454
dne 7455
mp 7399 7400 7456
mp 7281 7392 7457
mp 2755 3314 7458
intro 7459
= 6554 6640
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 6663 6561
imp 7467 7468
spec 7249 0 7250
spec 7469 1 7470
mp 7184 7471 7227
spec 6761 0 7253
mp 2760 3314 3314
intro 7474
intro 7475
mp 2763 3314 7476
intro 7477
dne 7478
mp 2759 7479 3314
mp 486 7263 7480
mp 490 7257 7481
mp 6711 7473 7482
mp 6663 7472 7483
mp 2755 3314 7484
intro 7485
mp 2836 7460 7486
intro 7487
dne 7488
intro 7489
mp 2766 7273 7490
intro 7491
gen 7492
gen 7493
mp 2771 7169 7494
intro 7495
imp 453 477
= 465 51
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 463 7502
imp 7503 89
imp 459 7504
imp 7505 89
imp 7497 7506
imp 7507 89
imp 7508 477
all 7509
imp 2746 7510
imp 7510 2746
imp 7512 89
imp 7511 7513
spec 852 51 3314
mp 7512 3314 3314
intro 7516
intro 7517
mp 7514 7515 7518
intro 7519
dne 7520
= 7274 7282
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
+ 51 69
= 7529 6219
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 291 477
= 359 51
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 358 7542
imp 7543 89
imp 323 7544
imp 7545 89
imp 7537 7546
imp 7547 89
imp 7548 477
all 7549
imp 965 7550
imp 7536 7551
= 7529 810
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7548 353
all 7560
imp 196 7561
imp 7559 7562
all 7563
spec 835 51 3314
spec 7564 51 7565
spec 7552 452 7566
= 6704 2748
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
spec 684 452 3314
spec 7574 51 7575
mp 7528 7567 7576
+ 452 0
= 7578 452
spec 1114 0 3314
= 7578 1
+ 51 51
= 1 7582
= 7582 1
+ 51 0
s 7585
= 7586 203
add0 51
law 7588
refl 7586
law 7590
subst 7587 7585 51 7589 7591
addS 51 0
law 7593
subst 7584 7586 452 7592 7594
refl 7582
law 7596
subst 7583 7582 452 7595 7597
subst 1121 452 7582 7598 5269
+ 7582 0
add0 7582
law 7601
= 7578 6337
refl 7578
law 7604
subst 7603 452 7582 7598 7605
subst 7581 7600 7582 7602 7606
subst 7581 7582 452 7599 7607
mp 7579 7580 7608
intro 7609
mp 1116 7577 7610
mp 7510 7521 7611
mp 2746 7496 7612
intro 7613
* 381 122
+ 7615 740
+ 407 742
= 7616 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
* 739 137
+ 7625 2878
* 381 137
+ 7627 2160
= 7626 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
* 739 301
+ 7615 7636
= 7637 7617
imp 7638 89
all 7639
imp 7640 89
spec 7633 69 3314
* 381 69
+ 156 7643
* 381 70
+ 301 7645
= 7644 7646
spec 7639 70 3314
= 7637 1
* 585 17
* 6877 122
= 7651 1
* 586 17
* 6881 122
= 7654 1
* 1 5895
* 17 122
+ 7656 7657
* 739 158
+ 407 7659
= 1 7660
= 7660 1
+ 7657 7656
* 122 137
+ 7664 1
+ 1 7664
= 7665 7666
spec 15 7657 3314
spec 7667 7656 7668
+ 7657 7645
+ 7664 7659
= 7671 7665
= 7659 1
* 1 17
* 381 7674
* 5 122
* 739 7676
= 7677 1
* 381 17
* 1 7679
* 739 122
* 5 7681
= 7682 59
spec 6932 17 6933
refl 7680
law 7685
subst 7683 7679 5895 7684 7686
* 5845 17
* 2642 1
* 5 742
= 7689 7690
spec 86 1 3314
spec 85 381 7692
spec 7691 17 7693
* 576 17
* 740 122
= 7696 2716
refl 7695
law 7698
subst 7697 576 5845 6934 7699
= 1 7696
* 740 1
* 739 59
= 7702 7703
* 2878 1
* 1190 59
= 7705 7706
all 7707
spec 86 381 3314
spec 7708 1 7709
spec 7704 17 7710
subst 7701 7695 7675 7711 7699
subst 7678 7695 7688 7700 7712
subst 7678 7688 7680 7694 7713
subst 7678 7680 7656 7687 7714
= 7659 742
= 335 2716
spec 66 17 3314
spec 7717 1 7718
refl 7645
law 7720
subst 7716 70 7674 7719 7721
subst 7673 7675 7656 7715 7722
refl 7670
law 7724
subst 7672 7645 7656 7723 7725
+ 1 7659
= 7660 7727
= 538 5808
spec 66 122 3314
spec 7729 17 7730
refl 7646
law 7732
subst 7728 301 7657 7731 7733
subst 7662 7670 7663 7726 7734
subst 7662 7663 7658 7669 7735
subst 7661 7646 7658 7736 7733
* 6892 17
* 6948 122
= 7739 1
+ 7688 301
* 2642 122
+ 7742 407
= 7743 1
+ 7656 301
* 5 5905
+ 7746 407
+ 7746 1
= 7747 7748
refl 7745
law 7750
subst 7749 301 7657 7731 7751
+ 1 407
= 7743 7753
= 7742 1
subst 7755 7680 7656 7687 7694
refl 7741
law 7757
subst 7754 7688 7656 7756 7758
subst 7744 7745 7658 7752 7759
* 6948 1
+ 7689 538
= 7761 7762
* 6961 1
* 6960 1
+ 7765 59
= 7764 7766
all 7767
spec 80 5845 3314
spec 7768 122 7769
spec 7763 17 7770
subst 7740 7741 7658 7760 7771
= 7654 2716
refl 7653
law 7774
subst 7773 586 6892 6976 7775
subst 7655 7738 7658 7772 7776
subst 7655 7658 7646 7737 7777
= 7651 2716
refl 7650
law 7780
subst 7779 585 586 3314 7781
subst 7652 7653 7646 7778 7782
* 5 5895
* 17 137
+ 7784 7785
= 1 7651
* 6989 17
* 6992 122
= 7789 1
* 1891 17
+ 7791 156
* 6991 122
+ 7793 7615
= 7794 1
+ 7784 156
* 17 5905
+ 7797 7615
+ 7797 1
= 7798 7799
= 576 5845
spec 66 137 3314
spec 7801 17 7802
refl 7796
law 7804
subst 7800 156 7785 7803 7805
+ 1 7615
= 7794 7807
= 7793 1
* 5 7679
* 17 7681
= 7811 70
refl 7810
law 7813
subst 7812 7679 5895 7684 7814
* 6991 1
* 17 742
= 7816 7817
* 158 1
* 122 59
= 7819 7820
all 7821
spec 86 5 3314
spec 7822 381 7823
spec 7818 17 7824
subst 7809 7810 7784 7815 7825
refl 7792
law 7827
subst 7808 7791 7784 7826 7828
subst 7795 7796 7786 7806 7829
* 6992 1
+ 7816 576
= 7831 7832
* 7011 1
* 7010 1
+ 7835 59
= 7834 7836
all 7837
spec 80 1891 3314
spec 7838 137 7839
spec 7833 17 7840
subst 7790 7792 7786 7830 7841
subst 7779 585 6989 7028 7781
subst 7652 7788 7786 7842 7843
subst 7787 7650 7786 7844 7781
+ 7785 7784
+ 1956 1
+ 1 1956
= 7847 7848
spec 15 7785 3314
spec 7849 7784 7850
+ 7785 7643
+ 1956 7636
= 7853 7847
= 7636 1
* 5 17
* 381 7856
* 739 7657
= 7858 1
* 573 17
* 5974 122
= 7861 2716
refl 7860
law 7863
subst 7862 573 1891 7024 7864
= 1 7861
* 5974 1
* 739 70
= 7867 7868
spec 7708 5 7709
spec 7869 17 7870
subst 7866 7860 7857 7871 7864
subst 7859 7860 7791 7865 7872
subst 7859 7791 7810 7825 7873
subst 7859 7810 7784 7815 7874
= 7636 742
spec 7717 5 7718
refl 7643
law 7878
subst 7876 69 7856 7877 7879
subst 7855 7857 7784 7875 7880
refl 7852
law 7882
subst 7854 7643 7784 7881 7883
+ 1 7636
= 7637 7885
refl 7644
law 7887
subst 7886 156 7785 7803 7888
subst 7649 7852 7846 7884 7889
subst 7649 7846 7786 7851 7890
subst 7649 7786 7650 7845 7891
subst 7649 7650 7646 7783 7892
mp 7647 7648 7893
intro 7894
mp 7641 7642 7895
intro 7896
mp 7635 3314 7897
intro 7898
gen 7899
mp 589 3314 7900
intro 7901
dne 7902
mp 7624 3314 7903
intro 7904
gen 7905
mp 592 3314 7906
intro 7907
dne 7908
intro 7909
gen 7910
gen 7911
gen 7912
gen 7913
mp 2741 7614 7914
intro 7915
= 17 5808
imp 7917 89
imp 5444 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
= 122 5845
imp 7924 89
imp 4956 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
* 382 17
s 7931
= 7 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 5
= 122 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
imp 7945 89
all 7946
= 381 1182
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 1180 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
all 7957
spec 1337 5 3314
spec 7958 1 7959
spec 1335 122 7960
= 402 4457
imp 7962 89
all 7963
imp 7964 89
+ 4462 122
= 17 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
imp 7973 89
imp 4455 7974
imp 7975 89
imp 7976 89
imp 1890 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
= 137 6931
imp 7986 89
imp 7985 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
spec 7990 1 3314
= 137 1883
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 1882 7998
imp 7999 89
= 739 1182
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 1180 8005
imp 8006 89
= 739 2947
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 2946 8012
imp 8013 89
imp 8007 8014
imp 2454 8015
all 8016
all 8017
= 179 2459
imp 8019 89
all 8020
imp 8021 89
+ 2464 17
= 137 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8022 8028
imp 8029 89
imp 8030 89
imp 8018 8031
imp 8032 89
imp 8033 89
imp 8000 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
spec 4954 17 3314
s 6123
= 961 8041
imp 8042 89
all 8043
imp 8044 89
* 1 8041
+ 8046 51
= 122 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
* 1232 137
s 8055
= 2688 8056
imp 8057 89
all 8058
imp 8059 89
* 1 8056
+ 8061 2686
= 381 8062
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
imp 8060 8067
imp 8068 89
imp 1691 8069
imp 2072 8070
all 8071
all 8072
imp 8073 7946
imp 8074 89
imp 8075 89
imp 8054 8076
imp 8077 89
spec 8037 5 3314
mp 8054 3314 3314
= 402 1729
imp 8081 89
all 8082
imp 8083 89
= 7 1377
imp 8085 89
all 8086
imp 8087 89
* 1 1377
+ 8089 5
= 739 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8088 8095
imp 8096 89
* 940 381
s 8098
= 2942 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 2940
= 739 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
imp 8097 8112
imp 8084 8113
= 179 2100
imp 8115 89
all 8116
imp 8117 89
* 1232 739
s 8119
= 4357 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 4355
= 1190 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
imp 1503 8133
imp 8118 8134
all 8135
spec 8136 5 3314
spec 8114 1 8137
+ 1190 1
= 8139 2018
imp 8140 89
all 8141
imp 8142 89
= 402 1195
imp 8144 89
all 8145
imp 8146 89
+ 1195 1
= 8148 5
imp 8149 89
all 8150
imp 8151 89
imp 8152 5196
imp 8147 8153
= 380 17
imp 8155 89
all 8156
imp 8157 89
imp 118 1791
imp 8158 8159
all 8160
spec 135 6 3314
spec 8161 739 8162
spec 8154 1218 8163
mp 2072 8164 3314
spec 112 739 3314
mp 8143 8165 8166
mp 2238 8138 8167
mp 1691 8168 3314
intro 8169
intro 8170
gen 8171
gen 8172
mp 8073 3314 8173
mp 7945 8174 3314
intro 8175
mp 8075 8080 8176
intro 8177
mp 8078 8079 8178
intro 8179
mp 8039 8040 8180
intro 8181
mp 4956 3314 8182
* 2242 17
s 8184
= 2644 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 2642
= 122 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
= 380 8185
imp 8199 89
all 8200
imp 8201 89
+ 8190 137
= 122 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8202 8208
imp 8209 89
* 3717 122
s 8211
= 2174 8212
imp 8213 89
all 8214
imp 8215 89
* 1 8212
+ 8217 381
= 137 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8216 8223
imp 8224 89
= 7 8212
imp 8226 89
all 8227
imp 8228 89
+ 8217 5
= 137 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8229 8235
imp 8236 89
imp 8237 5322
imp 8225 8238
s 2018
* 8240 137
s 8241
= 179 8242
imp 8243 89
all 8244
imp 8245 89
* 1 8242
+ 8247 17
= 381 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8246 8253
imp 8254 89
= 7 8242
imp 8256 89
all 8257
imp 8258 89
+ 8247 5
= 381 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8259 8265
imp 8266 89
imp 8267 114
imp 8255 8268
all 8269
= 179 1377
imp 8271 89
all 8272
imp 8273 89
+ 8089 17
= 739 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8097 114
imp 8282 8283
all 8284
all 8285
= 1190 1447
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 1445 8291
imp 8292 89
= 1190 1567
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 1566 8298
imp 8299 89
imp 8300 114
imp 8293 8301
all 8302
all 8303
all 8304
spec 1580 17 3314
spec 8305 5 8306
spec 8286 379 8307
spec 8270 122 8308
spec 8239 5845 8309
mp 8210 8310 3314
= 2174 382
imp 8312 89
all 8313
imp 8314 89
= 1219 1218
imp 8316 89
all 8317
imp 8318 89
* 1218 122
s 8320
= 7 8321
imp 8322 89
all 8323
imp 8324 89
* 1 8321
+ 8326 5
= 137 8327
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 8325 8332
imp 8333 89
= 1925 8212
imp 8335 89
all 8336
imp 8337 89
+ 8217 1923
= 137 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8334 8346
imp 8319 8347
imp 2238 8070
all 8349
spec 8350 137 3314
spec 8348 1 8351
spec 102 379 3314
mp 8315 8352 8353
mp 7945 8354 3314
mp 8198 8311 8355
mp 7924 8183 8356
intro 8357
mp 7927 7993 8358
intro 8359
mp 7992 3314 8360
intro 8361
gen 8362
mp 7947 7961 8363
intro 8364
dne 8365
intro 8366
mp 1821 3314 3314
intro 8368
intro 8369
mp 2675 3314 8370
intro 8371
dne 8372
mp 1821 8367 8373
intro 8374
mp 1955 3314 3314
intro 8376
intro 8377
mp 2675 3314 8378
intro 8379
dne 8380
mp 1955 8375 8381
intro 8382
mp 2676 3314 3314
intro 8384
intro 8385
mp 2678 3314 8386
intro 8387
dne 8388
mp 2676 8383 8389
intro 8390
mp 1890 3314 3314
intro 8392
intro 8393
mp 2678 3314 8394
intro 8395
dne 8396
mp 1890 8391 8397
intro 8398
mp 2679 8399 3314
mp 7930 3314 8400
intro 8401
gen 8402
mp 2681 3314 8403
intro 8404
dne 8405
mp 7923 3314 8406
intro 8407
gen 8408
mp 2684 3314 8409
intro 8410
dne 8411
intro 8412
gen 8413
gen 8414
gen 8415
mp 2727 7916 8416
intro 8417
= 17 51
= 380 8041
imp 8420 89
all 8421
imp 8422 89
+ 8046 137
= 122 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
= 7 8041
imp 8432 89
all 8433
imp 8434 89
+ 8046 5
= 122 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8435 8441
imp 8442 89
= 122 1
imp 8443 8444
imp 8431 8445
s 6110
= 179 8447
imp 8448 89
all 8449
imp 8450 89
* 1 8447
+ 8452 17
= 137 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8451 8458
imp 8459 89
= 7 8447
imp 8461 89
all 8462
imp 8463 89
+ 8452 5
= 137 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8464 8470
imp 8471 89
imp 8472 114
imp 8460 8473
all 8474
= 739 1447
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 1445 8480
imp 8481 89
= 739 1567
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 1566 8487
imp 8488 89
imp 8489 114
imp 8482 8490
all 8491
all 8492
all 8493
spec 1580 5 3314
spec 8494 1 8495
spec 1578 0 8496
spec 8475 17 8497
spec 8446 51 8498
mp 2051 8499 3314
mp 1890 8500 3314
intro 8501
mp 2051 3314 3314
intro 8503
intro 8504
mp 2661 3314 8505
intro 8506
dne 8507
mp 2051 8502 8508
intro 8509
mp 2660 3314 3314
intro 8511
intro 8512
mp 2661 3314 8513
intro 8514
dne 8515
mp 2660 8510 8516
intro 8517
mp 2662 3314 3314
intro 8519
intro 8520
mp 2664 3314 8521
intro 8522
dne 8523
mp 2662 8518 8524
intro 8525
mp 2664 3314 8394
intro 8527
dne 8528
mp 1890 8526 8529
intro 8530
mp 2665 8531 3314
mp 8419 3314 8532
intro 8533
gen 8534
mp 2667 3314 8535
intro 8536
dne 8537
mp 959 3314 8538
intro 8539
gen 8540
mp 2670 3314 8541
intro 8542
dne 8543
intro 8544
gen 8545
gen 8546
mp 2674 8418 8547
intro 8548
imp 2410 201
* 2409 5
+ 8551 1
= 8552 122
imp 8553 89
imp 2437 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 2415 8559
imp 8560 89
imp 8550 8561
imp 8562 89
imp 8563 89
all 8564
spec 3357 2409 3358
imp 2759 3530
imp 3530 2759
imp 8568 89
imp 8567 8569
imp 8570 89
imp 2410 333
+ 2420 5
= 8573 137
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 2437 8578
imp 8579 89
imp 2415 8580
imp 8581 89
imp 8572 8582
imp 8583 89
imp 8584 89
all 8585
imp 7369 89
all 8587
imp 8588 89
spec 374 17 3314
spec 8589 2409 8590
imp 3596 89
= 1 2408
imp 2410 291
* 2409 17
+ 8595 1
= 8596 137
imp 8597 89
imp 2437 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 2415 8603
imp 8604 89
imp 8594 8605
imp 8606 89
= 5 137
imp 2410 8608
= 2421 381
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 2419 8614
imp 8615 89
imp 2415 8616
imp 8617 89
imp 8609 8618
imp 8619 89
= 2439 381
imp 8621 89
imp 2437 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 2415 8627
imp 8628 89
imp 2433 8629
imp 8630 89
imp 2485 3712
imp 3679 8632
imp 8631 8633
imp 8620 8634
imp 3611 8635
imp 3610 8636
= 5 381
imp 2410 8638
= 2421 739
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 2419 8644
imp 8645 89
imp 2415 8646
imp 8647 89
imp 8639 8648
imp 8649 89
imp 2410 4897
* 2409 137
+ 8652 1
= 8653 739
imp 8654 89
imp 2437 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 2415 8660
imp 8661 89
imp 8651 8662
imp 8663 89
imp 4504 7974
imp 8665 89
imp 8666 89
imp 1170 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 2485 3804
imp 8675 8676
imp 8664 8677
imp 8650 8678
imp 3718 8679
imp 4012 8680
all 8681
= 1195 8240
= 5 739
imp 2410 8684
= 2421 1190
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 2419 8690
imp 8691 89
imp 2415 8692
imp 8693 89
imp 8685 8694
imp 8695 89
= 2439 1190
imp 8697 89
imp 2437 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 2415 8703
imp 8704 89
imp 2433 8705
imp 8706 89
= 402 4587
imp 8708 89
all 8709
imp 8710 89
+ 4592 122
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 4649 8720
imp 8721 89
imp 8722 89
imp 1170 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 2485 3893
imp 8731 8732
imp 8707 8733
imp 8696 8734
imp 8683 8735
imp 4114 8736
all 8737
all 8738
s 1729
= 1671 8740
imp 4781 2473
imp 8742 89
imp 8743 89
imp 1170 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
= 51 1671
imp 2490 8753
= 2502 1706
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 2500 8759
imp 8760 89
imp 2496 8761
imp 8762 89
imp 8754 8763
imp 8764 89
imp 8765 89
= 2408 1671
imp 2490 8767
= 2522 1706
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 2521 8773
imp 8774 89
imp 2496 8775
imp 8776 89
imp 8768 8777
imp 8778 89
imp 8766 8779
imp 486 8780
imp 8780 486
imp 8782 89
imp 8781 8783
imp 8784 89
imp 2485 8785
imp 8752 8786
imp 2450 8787
imp 2432 8788
imp 8741 8789
imp 4704 8790
all 8791
all 8792
all 8793
= 1706 1806
imp 4854 2473
imp 8796 89
imp 8797 89
imp 1170 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
= 51 1706
imp 2490 8807
= 2502 2077
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 2500 8813
imp 8814 89
imp 2496 8815
imp 8816 89
imp 8808 8817
imp 8818 89
imp 8819 89
= 2408 1706
imp 2490 8821
= 2522 2077
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 2521 8827
imp 8828 89
imp 2496 8829
imp 8830 89
imp 8822 8831
imp 8832 89
imp 8820 8833
imp 486 8834
imp 8834 486
imp 8836 89
imp 8835 8837
imp 8838 89
imp 2485 8839
imp 8806 8840
imp 2450 8841
imp 2432 8842
imp 8795 8843
imp 4810 8844
all 8845
all 8846
all 8847
all 8848
spec 2550 381 3314
spec 8849 137 8850
spec 8794 122 8851
spec 8739 5 8852
spec 8682 1 8853
spec 8637 17 8854
mp 2406 8855 3314
mp 2407 8856 3314
mp 8584 8857 3314
mp 8607 8858 3314
mp 3607 8859 3314
mp 8593 8860 3314
intro 8861
+ 2408 1
= 8863 5
imp 8864 89
all 8865
imp 8866 89
= 8 2408
imp 8868 89
all 8869
imp 8870 89
spec 224 1 3314
spec 223 2408 8872
spec 450 1 3314
spec 449 2408 8874
mp 8581 3314 3314
intro 8876
intro 8877
mp 8583 3314 8878
intro 8879
dne 8880
spec 251 2408 3314
mp 2415 8881 8882
mp 2437 3314 3314
intro 8884
intro 8885
mp 8579 8883 8886
intro 8887
dne 8888
mp 2437 8875 8889
mp 8871 8873 8890
= 7 2408
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
spec 905 1 3314
spec 904 2408 8897
= 8 452
imp 8899 89
all 8900
imp 8901 89
spec 223 452 8872
spec 449 452 8874
mp 8895 8904 3314
mp 8902 8903 8905
imp 463 89
spec 904 452 8897
= 8 51
imp 8909 89
all 8910
imp 8911 89
spec 223 51 8872
spec 449 51 8874
mp 463 8914 3314
mp 8912 8913 8915
= 7 51
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
spec 904 51 8897
spec 223 0 8872
spec 449 0 8874
mp 8920 8924 3314
mp 500 8923 8925
spec 107 1 3314
mp 107 8926 8927
mp 201 3314 8928
intro 8929
mp 8921 8922 8930
mp 230 8916 8931
mp 477 3314 8932
intro 8933
mp 8907 8908 8934
mp 965 8906 8935
mp 1121 3314 8936
intro 8937
mp 8896 8898 8938
mp 8867 8891 8939
mp 8593 8862 8940
mp 8592 3314 8941
intro 8942
imp 883 3712
imp 3679 8944
imp 8631 8945
imp 8620 8946
imp 3611 8947
imp 3610 8948
imp 883 3804
imp 8675 8950
imp 8664 8951
imp 8650 8952
imp 3718 8953
imp 4012 8954
all 8955
imp 883 3893
imp 8731 8957
imp 8707 8958
imp 8696 8959
imp 8683 8960
imp 4114 8961
all 8962
all 8963
imp 883 8785
imp 8752 8965
imp 2450 8966
imp 2432 8967
imp 8741 8968
imp 4704 8969
all 8970
all 8971
all 8972
imp 883 8839
imp 8806 8974
imp 2450 8975
imp 2432 8976
imp 8795 8977
imp 4810 8978
all 8979
all 8980
all 8981
all 8982
spec 2562 381 3314
spec 8983 137 8984
spec 8973 122 8985
spec 8964 5 8986
spec 8956 1 8987
spec 8949 17 8988
mp 2406 8989 3314
mp 2407 8990 3314
mp 8584 8991 3314
mp 8607 8992 3314
mp 3607 8993 3314
mp 1121 8994 3314
mp 8592 3314 8995
intro 8996
mp 1128 8943 8997
intro 8998
dne 8999
mp 8592 3314 9000
intro 9001
imp 959 3712
imp 3679 9003
imp 8631 9004
imp 8620 9005
imp 3611 9006
imp 3610 9007
imp 959 3804
imp 8675 9009
imp 8664 9010
imp 8650 9011
imp 3718 9012
imp 4012 9013
all 9014
imp 959 3893
imp 8731 9016
imp 8707 9017
imp 8696 9018
imp 8683 9019
imp 4114 9020
all 9021
all 9022
imp 959 8785
imp 8752 9024
imp 2450 9025
imp 2432 9026
imp 8741 9027
imp 4704 9028
all 9029
all 9030
all 9031
imp 959 8839
imp 8806 9033
imp 2450 9034
imp 2432 9035
imp 8795 9036
imp 4810 9037
all 9038
all 9039
all 9040
all 9041
spec 2574 381 3314
spec 9042 137 9043
spec 9032 122 9044
spec 9023 5 9045
spec 9015 1 9046
spec 9008 17 9047
mp 2406 9048 3314
mp 2407 9049 3314
mp 8584 9050 3314
mp 8607 9051 3314
mp 3607 9052 3314
mp 477 9053 3314
mp 8592 3314 9054
intro 9055
mp 970 9002 9056
intro 9057
dne 9058
mp 8592 3314 9059
intro 9060
imp 291 3712
imp 3679 9062
imp 8631 9063
imp 8620 9064
imp 3611 9065
imp 3610 9066
imp 291 3804
imp 8675 9068
imp 8664 9069
imp 8650 9070
imp 3718 9071
imp 4012 9072
all 9073
imp 291 3893
imp 8731 9075
imp 8707 9076
imp 8696 9077
imp 8683 9078
imp 4114 9079
all 9080
all 9081
imp 291 8785
imp 8752 9083
imp 2450 9084
imp 2432 9085
imp 8741 9086
imp 4704 9087
all 9088
all 9089
all 9090
imp 291 8839
imp 8806 9092
imp 2450 9093
imp 2432 9094
imp 8795 9095
imp 4810 9096
all 9097
all 9098
all 9099
all 9100
spec 2586 381 3314
spec 9101 137 9102
spec 9091 122 9103
spec 9082 5 9104
spec 9074 1 9105
spec 9067 17 9106
mp 2406 9107 3314
mp 2407 9108 3314
mp 8584 9109 3314
mp 8607 9110 3314
mp 3607 9111 3314
mp 201 9112 3314
mp 8592 3314 9113
intro 9114
mp 202 9061 9115
intro 9116
dne 9117
mp 8592 3314 9118
intro 9119
gen 9120
mp 8586 8591 9121
intro 9122
dne 9123
mp 8571 3314 9124
intro 9125
gen 9126
mp 8565 8566 9127
intro 9128
dne 9129
intro 9130
intro 9131
intro 9132
gen 9133
gen 9134
gen 9135
gen 9136
mp 2641 8549 9137
intro 9138
* 2489 17
+ 9140 51
= 9141 381
imp 9142 89
imp 2500 9143
imp 9144 89
= 7 2489
imp 9146 89
all 9147
imp 9148 89
* 2489 122
+ 9150 1
= 9151 739
imp 9152 89
imp 9149 9153
imp 9154 89
imp 2490 2868
+ 2501 5
= 9157 1190
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9149 9162
imp 9163 89
imp 2496 9164
imp 9165 89
imp 9156 9166
imp 9167 89
imp 9155 9168
* 2489 5
+ 9170 1
= 9171 1190
imp 9172 89
imp 9149 9173
imp 9174 89
imp 2490 3920
= 9157 1195
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9149 9181
imp 9182 89
imp 2496 9183
imp 9184 89
imp 9176 9185
imp 9186 89
imp 9175 9187
all 9188
= 276 1195
imp 9190 89
imp 275 9191
imp 9192 89
imp 290 4001
= 336 1671
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 275 9199
imp 9200 89
imp 296 9201
imp 9202 89
imp 9194 9203
imp 9204 89
imp 9193 9205
all 9206
all 9207
spec 351 381 3314
spec 9208 2489 9209
spec 9189 17 9210
spec 9169 51 9211
+ 452 2487
= 9213 2489
spec 2498 2487 3314
= 9213 1
+ 51 7582
+ 51 9217
+ 51 9218
+ 51 9219
+ 51 9220
+ 51 9221
= 1 2489
= 2489 1
+ 9221 51
= 9225 1
+ 9220 51
+ 51 9227
= 9228 226
= 9227 1
+ 9219 51
+ 51 9231
= 9232 226
= 9231 1
+ 9218 51
+ 51 9235
= 9236 226
= 9235 1
+ 9217 51
+ 51 9239
= 9240 226
= 9239 1
+ 7582 51
+ 51 9243
= 9244 226
+ 7582 1
= 9246 6249
spec 6311 51 6312
spec 9247 51 9248
refl 9244
law 9250
subst 9245 9243 9217 9249 9251
+ 9217 1
+ 51 9246
= 9253 9254
spec 6311 7582 6312
spec 9255 51 9256
subst 9242 9244 9218 9252 9257
refl 9240
law 9259
subst 9241 9239 9218 9258 9260
+ 9218 1
+ 51 9253
= 9262 9263
spec 6311 9217 6312
spec 9264 51 9265
subst 9238 9240 9219 9261 9266
refl 9236
law 9268
subst 9237 9235 9219 9267 9269
+ 9219 1
+ 51 9262
= 9271 9272
spec 6311 9218 6312
spec 9273 51 9274
subst 9234 9236 9220 9270 9275
refl 9232
law 9277
subst 9233 9231 9220 9276 9278
+ 9220 1
+ 51 9271
= 9280 9281
spec 6311 9219 6312
spec 9282 51 9283
subst 9230 9232 9221 9279 9284
refl 9228
law 9286
subst 9229 9227 9221 9285 9287
+ 9221 1
+ 51 9280
= 9289 9290
spec 6311 9220 6312
spec 9291 51 9292
subst 9226 9228 9222 9288 9293
s 9221
= 1 9225
+ 9221 0
s 9297
= 9298 203
add0 9221
law 9300
refl 9298
law 9302
subst 9299 9297 9221 9301 9303
addS 9221 0
law 9305
subst 9226 9298 9295 9304 9306
refl 9225
law 9308
subst 9296 9225 9295 9307 9309
= 2489 203
= 2488 1
s 9220
= 1 9227
+ 9220 0
s 9315
= 9316 203
add0 9220
law 9318
refl 9316
law 9320
subst 9317 9315 9220 9319 9321
addS 9220 0
law 9323
subst 9230 9316 9313 9322 9324
refl 9227
law 9326
subst 9314 9227 9313 9325 9327
= 2488 203
= 2487 1
s 9219
= 1 9231
+ 9219 0
s 9333
= 9334 203
add0 9219
law 9336
refl 9334
law 9338
subst 9335 9333 9219 9337 9339
addS 9219 0
law 9341
subst 9234 9334 9331 9340 9342
refl 9231
law 9344
subst 9332 9231 9331 9343 9345
= 2487 203
= 2486 1
s 9218
= 1 9235
+ 9218 0
s 9351
= 9352 203
add0 9218
law 9354
refl 9352
law 9356
subst 9353 9351 9218 9355 9357
addS 9218 0
law 9359
subst 9238 9352 9349 9358 9360
refl 9235
law 9362
subst 9350 9235 9349 9361 9363
= 2486 203
= 2409 1
s 9217
= 1 9239
+ 9217 0
s 9369
= 9370 203
add0 9217
law 9372
refl 9370
law 9374
subst 9371 9369 9217 9373 9375
addS 9217 0
law 9377
subst 9242 9370 9367 9376 9378
refl 9239
law 9380
subst 9368 9239 9367 9379 9381
= 2409 203
= 2408 1
s 7582
= 1 9243
= 9243 1
s 7600
= 9388 203
refl 9388
law 9390
subst 9389 7600 7582 7602 9391
addS 7582 0
law 9393
subst 9387 9388 9385 9392 9394
refl 9243
law 9396
subst 9386 9243 9385 9395 9397
= 2408 203
refl 2408
law 9400
subst 9399 452 7582 7598 9401
subst 9384 9385 9243 9398 9402
subst 9384 9243 9217 9249 9403
refl 2409
law 9405
subst 9383 2408 9217 9404 9406
subst 9366 9367 9239 9382 9407
subst 9366 9239 9218 9258 9408
refl 2486
law 9410
subst 9365 2409 9218 9409 9411
subst 9348 9349 9235 9364 9412
subst 9348 9235 9219 9267 9413
refl 2487
law 9415
subst 9347 2486 9219 9414 9416
subst 9330 9331 9231 9346 9417
subst 9330 9231 9220 9276 9418
refl 2488
law 9420
subst 9329 2487 9220 9419 9421
subst 9312 9313 9227 9328 9422
subst 9312 9227 9221 9285 9423
refl 2489
law 9425
subst 9311 2488 9221 9424 9426
subst 9224 9295 9225 9310 9427
subst 9224 9225 9222 9294 9428
subst 9223 2489 9222 9429 9426
+ 7582 9220
spec 9247 9220 9248
+ 7582 2487
= 9433 9246
refl 9433
law 9435
subst 9434 2487 9220 9419 9436
+ 1 2487
= 9213 9438
refl 9213
law 9440
subst 9439 452 7582 7598 9441
subst 9216 9433 9431 9437 9442
subst 9216 9431 9222 9432 9443
subst 9216 9222 2489 9430 9444
mp 9214 9215 9445
intro 9446
mp 2500 3314 9447
+ 9150 51
= 1149 9449
+ 8595 0
+ 8595 5
+ 2438 0
= 2439 9453
subst 353 5 0 3314 5253
refl 9451
law 9456
subst 9454 0 5 9455 9457
+ 2438 17
= 1 9459
= 8653 381
imp 9461 89
imp 2437 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 2415 9467
imp 9468 89
imp 8651 9469
imp 9470 89
imp 2410 3139
= 8573 381
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 2437 9477
imp 9478 89
imp 2415 9479
imp 9480 89
imp 9472 9481
imp 9482 89
imp 9483 2440
imp 9471 9484
= 8596 739
imp 9486 89
imp 2437 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 2415 9492
imp 9493 89
imp 8594 9494
imp 9495 89
= 1 381
imp 2410 9497
= 8573 739
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 2437 9503
imp 9504 89
imp 2415 9505
imp 9506 89
imp 9498 9507
imp 9508 89
= 8552 381
imp 9509 9510
imp 9496 9511
all 9512
= 302 1190
imp 9514 89
imp 300 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 296 9520
imp 9521 89
imp 292 9522
imp 9523 89
imp 290 2868
= 336 1190
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 275 9530
imp 9531 89
imp 296 9532
imp 9533 89
imp 9525 9534
imp 9535 89
= 276 739
imp 9536 9537
imp 9524 9538
all 9539
all 9540
spec 447 122 3314
spec 9541 2409 9542
spec 9513 17 9543
spec 9485 5 9544
mp 2450 9545 3314
mp 2432 9546 3314
refl 9452
law 9548
subst 9460 9452 122 9547 9549
subst 5322 9452 9451 9458 9550
subst 3139 122 9451 9551 5292
+ 9453 9453
s 9553
= 9554 1
+ 17 2284
+ 17 9556
+ 17 9557
+ 17 9558
+ 17 9559
+ 17 9560
+ 51 9561
= 1 9449
= 9449 1
+ 9561 51
+ 122 2404
+ 122 9566
+ 122 9567
+ 122 9568
+ 122 9569
+ 122 9570
+ 9571 51
= 9572 1
+ 51 9560
+ 17 9574
+ 122 226
+ 51 123
= 9576 9577
spec 6901 51 6902
spec 9578 9560 9579
+ 9560 51
+ 17 9581
+ 9570 51
+ 122 9583
= 9584 123
= 9583 1
+ 51 9559
+ 17 9587
spec 9578 9559 9579
+ 9559 51
+ 17 9590
+ 9569 51
+ 122 9592
= 9593 123
= 9592 1
+ 51 9558
+ 17 9596
spec 9578 9558 9579
+ 9558 51
+ 17 9599
+ 9568 51
+ 122 9601
= 9602 123
= 9601 1
+ 51 9557
+ 17 9605
spec 9578 9557 9579
+ 9557 51
+ 17 9608
+ 9567 51
+ 122 9610
= 9611 123
= 9610 1
+ 51 9556
+ 17 9614
spec 9578 9556 9579
+ 9556 51
+ 17 9617
+ 9566 51
+ 122 9619
= 9620 123
= 9619 1
+ 51 2284
+ 17 9623
spec 9578 2284 9579
+ 2284 51
+ 17 9626
+ 2404 51
+ 122 9628
= 9629 123
= 9628 1
+ 17 3156
spec 9578 17 9579
+ 17 6059
+ 122 6043
= 9635 123
refl 9634
law 9637
subst 9636 6059 3156 6065 9638
+ 2404 1
+ 122 123
= 9640 9641
spec 6923 17 6924
spec 9642 51 9643
subst 9631 9634 9632 9639 9644
subst 9631 9632 9623 9633 9645
refl 9627
law 9647
subst 9630 9626 9623 9646 9648
+ 9566 1
+ 122 9640
= 9650 9651
spec 6923 2284 6924
spec 9652 51 9653
subst 9622 9627 9624 9649 9654
subst 9622 9624 9614 9625 9655
refl 9618
law 9657
subst 9621 9617 9614 9656 9658
+ 9567 1
+ 122 9650
= 9660 9661
spec 6923 9556 6924
spec 9662 51 9663
subst 9613 9618 9615 9659 9664
subst 9613 9615 9605 9616 9665
refl 9609
law 9667
subst 9612 9608 9605 9666 9668
+ 9568 1
+ 122 9660
= 9670 9671
spec 6923 9557 6924
spec 9672 51 9673
subst 9604 9609 9606 9669 9674
subst 9604 9606 9596 9607 9675
refl 9600
law 9677
subst 9603 9599 9596 9676 9678
+ 9569 1
+ 122 9670
= 9680 9681
spec 6923 9558 6924
spec 9682 51 9683
subst 9595 9600 9597 9679 9684
subst 9595 9597 9587 9598 9685
refl 9591
law 9687
subst 9594 9590 9587 9686 9688
+ 9570 1
+ 122 9680
= 9690 9691
spec 6923 9559 6924
spec 9692 51 9693
subst 9586 9591 9588 9689 9694
subst 9586 9588 9574 9589 9695
refl 9582
law 9697
subst 9585 9581 9574 9696 9698
+ 9571 1
+ 122 9690
= 9700 9701
spec 6923 9560 6924
spec 9702 51 9703
subst 9573 9582 9575 9699 9704
subst 9573 9575 9562 9580 9705
= 9449 6299
= 9150 1
* 9222 17
* 9222 122
= 9710 1
* 9221 17
+ 6123 9712
* 9221 122
+ 6110 9714
= 9715 1
+ 17 9712
+ 122 9714
= 9718 123
= 9714 1
* 9220 17
+ 6123 9721
* 9220 122
+ 6110 9723
= 9724 1
+ 17 9721
+ 122 9723
= 9727 123
= 9723 1
* 9219 17
+ 6123 9730
* 9219 122
+ 6110 9732
= 9733 1
+ 17 9730
+ 122 9732
= 9736 123
= 9732 1
* 9218 17
+ 6123 9739
* 9218 122
+ 6110 9741
= 9742 1
+ 17 9739
+ 122 9741
= 9745 123
= 9741 1
* 9217 17
+ 6123 9748
* 9217 122
+ 6110 9750
= 9751 1
+ 17 9748
+ 122 9750
= 9754 123
= 9750 1
* 7582 17
+ 6123 9757
* 7582 122
+ 6110 9759
= 9760 1
+ 17 9757
+ 122 9759
= 9763 123
= 9759 1
+ 6123 6123
+ 6110 6110
= 9767 1
+ 17 6123
+ 122 6110
= 9770 123
spec 56 17 3314
refl 9769
law 9773
subst 9771 6123 17 9772 9774
+ 1 6110
= 9767 9776
refl 9766
law 9778
subst 9777 6123 17 9772 9779
subst 9768 9769 2284 9775 9780
* 7582 1
+ 55 55
= 9782 9783
spec 6275 51 6276
spec 9784 17 9785
subst 9765 9766 2284 9781 9786
refl 9762
law 9788
subst 9764 9757 2284 9787 9789
+ 1 9759
= 9760 9791
refl 9758
law 9793
subst 9792 6123 17 9772 9794
subst 9761 9762 9556 9790 9795
* 9217 1
+ 55 9782
= 9797 9798
spec 6275 7582 6276
spec 9799 17 9800
subst 9756 9758 9556 9796 9801
refl 9753
law 9803
subst 9755 9748 9556 9802 9804
+ 1 9750
= 9751 9806
refl 9749
law 9808
subst 9807 6123 17 9772 9809
subst 9752 9753 9557 9805 9810
* 9218 1
+ 55 9797
= 9812 9813
spec 6275 9217 6276
spec 9814 17 9815
subst 9747 9749 9557 9811 9816
refl 9744
law 9818
subst 9746 9739 9557 9817 9819
+ 1 9741
= 9742 9821
refl 9740
law 9823
subst 9822 6123 17 9772 9824
subst 9743 9744 9558 9820 9825
* 9219 1
+ 55 9812
= 9827 9828
spec 6275 9218 6276
spec 9829 17 9830
subst 9738 9740 9558 9826 9831
refl 9735
law 9833
subst 9737 9730 9558 9832 9834
+ 1 9732
= 9733 9836
refl 9731
law 9838
subst 9837 6123 17 9772 9839
subst 9734 9735 9559 9835 9840
* 9220 1
+ 55 9827
= 9842 9843
spec 6275 9219 6276
spec 9844 17 9845
subst 9729 9731 9559 9841 9846
refl 9726
law 9848
subst 9728 9721 9559 9847 9849
+ 1 9723
= 9724 9851
refl 9722
law 9853
subst 9852 6123 17 9772 9854
subst 9725 9726 9560 9850 9855
* 9221 1
+ 55 9842
= 9857 9858
spec 6275 9220 6276
spec 9859 17 9860
subst 9720 9722 9560 9856 9861
refl 9717
law 9863
subst 9719 9712 9560 9862 9864
+ 1 9714
= 9715 9866
refl 9713
law 9868
subst 9867 6123 17 9772 9869
subst 9716 9717 9561 9865 9870
* 9222 1
+ 55 9857
= 9872 9873
spec 6275 9221 6276
spec 9874 17 9875
subst 9711 9713 9561 9871 9876
= 9150 2716
refl 9140
law 9879
subst 9878 2489 9222 9429 9880
subst 9708 9709 9561 9877 9881
refl 9141
law 9883
subst 9707 9140 9561 9882 9884
subst 9564 9565 9562 9706 9885
subst 9563 9141 9562 9886 9884
s 9561
= 1 9572
+ 9561 0
s 9890
+ 9571 0
s 9892
= 9893 203
add0 9561
law 9895
refl 9891
law 9897
subst 9894 9890 9561 9896 9898
addS 9561 0
law 9900
subst 9573 9891 9888 9899 9901
refl 9565
law 9903
subst 9889 9565 9888 9902 9904
= 9554 203
+ 9451 9451
= 9553 1
+ 9557 9557
+ 9567 9567
= 9910 1
+ 9556 9557
+ 17 9912
+ 9566 9567
+ 122 9914
= 9915 123
= 9914 1
+ 2284 9557
+ 17 9918
+ 2404 9567
+ 122 9920
= 9921 123
spec 9642 9557 9643
refl 9919
law 9924
subst 9922 9918 9559 9923 9925
spec 9652 9557 9653
subst 9917 9919 9560 9926 9927
refl 9913
law 9929
subst 9916 9912 9560 9928 9930
spec 9662 9557 9663
subst 9911 9913 9561 9931 9932
+ 9557 9451
+ 9567 9453
= 9935 9660
= 9453 1
+ 9557 0
add0 9557
law 9939
= 9453 6337
= 2438 1
= 2438 2716
refl 8595
law 9944
subst 9943 2409 9218 9409 9945
subst 9942 9739 9557 9817 9946
subst 9941 8595 9557 9947 9457
subst 9937 9938 9557 9940 9948
refl 9934
law 9950
subst 9936 9451 9557 9949 9951
+ 1 9453
= 9553 9953
refl 9907
law 9955
subst 9954 9451 9557 9949 9956
subst 9908 9934 9909 9952 9957
subst 9908 9909 9561 9933 9958
s 9907
refl 9960
law 9961
subst 9906 9907 9561 9959 9962
subst 9555 9888 9565 9905 9963
subst 9555 9565 9562 9706 9964
subst 9555 9562 9141 9887 9965
subst 9450 9451 122 9552 9966
subst 5289 2405 9141 9967 3314
subst 2868 381 9141 9968 5625
mp 9142 9448 9969
intro 9970
mp 9145 9212 9971
mp 2513 3314 9972
intro 9973
dne 9974
intro 9975
intro 9976
mp 2535 3314 9977
+ 2288 0
* 452 122
+ 9980 0
* 452 9981
s 9982
= 138 9983
imp 9984 89
all 9985
imp 9986 89
+ 9982 1
= 9988 137
imp 9989 89
all 9990
imp 9991 89
+ 4899 0
* 452 9993
+ 9994 1
= 9995 381
imp 9996 89
all 9997
imp 9998 89
s 9994
= 6999 10000
imp 10001 89
all 10002
imp 10003 89
= 1 9981
imp 3679 10005
imp 10004 10006
imp 9999 10007
imp 3611 10008
imp 3610 10009
= 2289 739
imp 10011 89
all 10012
imp 10013 89
+ 739 1
= 10015 2294
imp 10016 89
all 10017
imp 10018 89
imp 8675 454
imp 10019 10020
imp 10014 10021
imp 3718 10022
imp 4012 10023
all 10024
= 1195 2285
imp 4627 1735
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 1247
imp 10031 89
imp 10033 1261
imp 10034 89
imp 10032 10035
imp 10036 89
imp 1189 10037
imp 2072 10038
all 10039
all 10040
imp 10041 2137
imp 10042 89
imp 10043 89
imp 1170 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 454
imp 2298 10053
imp 2293 10054
imp 8683 10055
imp 10026 10056
all 10057
all 10058
= 1671 2285
= 1671 940
imp 4740 1704
= 4754 1717
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 4752 10067
imp 10068 89
imp 4748 10069
imp 10070 89
imp 10062 10071
imp 10072 89
imp 10073 1735
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 1247
imp 10078 89
imp 10080 1261
imp 10081 89
imp 10079 10082
imp 10083 89
imp 1189 10084
imp 2072 10085
all 10086
all 10087
imp 10088 2137
imp 10089 89
imp 10090 89
imp 1170 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 454
imp 2298 10100
imp 2293 10101
imp 10061 10102
imp 10060 10103
all 10104
all 10105
all 10106
spec 2402 381 3314
spec 10107 137 10108
spec 10059 122 10109
spec 10025 9979 10110
spec 10010 1 10111
mp 2406 10112 3314
mp 2407 10113 3314
= 9988 9982
imp 10115 89
all 10116
imp 10117 89
= 9995 9994
imp 10119 89
all 10120
imp 10121 89
= 9995 5
imp 10123 89
all 10124
imp 10125 89
imp 10126 10126
imp 10122 10127
+ 4933 0
* 452 10129
+ 10130 1
= 10131 17
imp 10132 89
all 10133
imp 10134 89
= 10131 5
imp 10136 89
all 10137
imp 10138 89
imp 118 10139
imp 10135 10140
all 10141
* 452 9979
spec 135 10143 3314
spec 10142 10143 10144
spec 10128 122 10145
= 10143 10143
= 9982 1
imp 10148 10126
spec 120 10143 3314
spec 10149 10143 10150
refl 10143
law 10152
mp 10147 10151 10153
mp 10118 10146 10154
+ 9453 1
= 10156 137
imp 10157 89
all 10158
imp 10159 89
= 9988 9453
imp 10161 89
all 10162
imp 10163 89
+ 8652 0
= 9995 10165
imp 10166 89
all 10167
imp 10168 89
+ 10165 1
= 10170 5
imp 10171 89
all 10172
imp 10173 89
imp 10174 10126
imp 10169 10175
spec 10142 9451 10144
spec 10176 122 10177
+ 10143 0
= 10179 9451
spec 10162 0 3314
+ 9982 0
= 10182 1
= 1 9453
subst 10184 9451 9557 9949 9457
= 10182 6337
* 7582 2284
* 7582 2404
= 10188 1
+ 2284 2284
spec 9642 2284 9643
* 51 2284
+ 10192 10192
* 51 2404
+ 10194 10194
= 10195 1
+ 2284 10192
+ 2404 10194
= 10198 9640
= 10194 1
* 51 123
+ 6110 55
= 10201 10202
spec 6451 17 6452
spec 10203 17 10204
subst 10200 9766 2284 9781 10205
refl 10197
law 10207
subst 10199 10192 2284 10206 10208
+ 1 10194
= 10195 10210
refl 10193
law 10212
subst 10211 10192 2284 10206 10213
subst 10196 10197 10190 10209 10214
spec 9784 2284 9785
subst 10189 10193 10190 10215 10216
subst 10189 10190 9557 10191 10217
* 7582 9979
* 7582 9981
= 10220 9782
= 9981 1
+ 2284 0
add0 2284
law 10224
= 9981 6337
= 9980 1
= 9980 2716
refl 2288
law 10229
subst 10228 452 7582 7598 10230
subst 10227 9757 2284 9787 10231
refl 9979
law 10233
subst 10226 2288 2284 10232 10234
subst 10222 10223 2284 10225 10235
refl 10219
law 10237
subst 10221 9979 2284 10236 10238
* 1 9981
= 9982 10240
subst 10241 452 7582 7598 10153
subst 10148 10219 10187 10239 10242
subst 10148 10187 9557 10218 10243
refl 10179
law 10245
subst 10186 10143 9557 10244 10246
subst 10183 9938 9557 9940 10247
subst 10183 9557 9451 10185 10248
mp 10180 10181 10249
intro 10250
mp 10164 10178 10251
= 9451 122
imp 9937 10174
spec 120 9451 3314
spec 10254 122 10255
mp 10253 10256 9552
mp 10160 10252 10257
mp 9992 10155 10258
mp 9992 10114 10259
= 10156 9983
imp 10261 89
all 10262
imp 10263 89
= 138 9453
imp 10265 89
all 10266
imp 10267 89
= 6999 10165
imp 10269 89
all 10270
imp 10271 89
= 6999 5
imp 10273 89
all 10274
imp 10275 89
imp 10174 10276
imp 10272 10277
s 10143
= 10015 17
imp 10280 89
all 10281
imp 10282 89
= 10015 5
imp 10284 89
all 10285
imp 10286 89
imp 118 10287
imp 10283 10288
all 10289
spec 135 122 3314
spec 10290 9451 10291
spec 10278 10279 10292
= 122 9451
imp 5322 10276
spec 120 122 3314
spec 10295 9451 10296
mp 10294 10297 9551
mp 10268 10293 10298
+ 9983 1
= 10300 9983
imp 10301 89
all 10302
imp 10303 89
= 10170 10000
imp 10305 89
all 10306
imp 10307 89
+ 10000 1
= 10309 5
imp 10310 89
all 10311
imp 10312 89
imp 10313 10174
imp 10308 10314
* 2409 381
+ 10316 0
+ 10317 1
= 10318 17
imp 10319 89
all 10320
imp 10321 89
= 10318 5
imp 10323 89
all 10324
imp 10325 89
imp 118 10326
imp 10322 10327
all 10328
spec 135 9451 3314
spec 10329 10279 10330
spec 10315 10279 10331
+ 9451 51
= 10333 10279
spec 10262 51 3314
+ 9453 51
= 10336 1
= 1 9983
= 9983 1
s 9557
= 1 9610
s 9938
+ 9567 0
s 10343
= 10344 203
refl 10342
law 10346
subst 10345 9938 9557 9940 10347
addS 9557 0
law 10349
subst 9613 10342 10340 10348 10350
refl 9608
law 10352
subst 10341 9608 10340 10351 10353
= 9983 203
refl 10279
law 10356
subst 10355 10143 9557 10244 10357
subst 10339 10340 9608 10354 10358
subst 10339 9608 9605 9666 10359
subst 10338 10279 9605 10360 10357
= 10336 6299
refl 10333
law 10363
subst 10362 9451 9557 9949 10364
subst 10337 9608 9605 9666 10365
subst 10337 9605 10279 10361 10366
mp 10334 10335 10367
intro 10368
mp 10264 10332 10369
= 10279 10279
imp 10339 10313
spec 120 10279 3314
spec 10372 10279 10373
mp 10371 10374 10357
mp 10304 10370 10375
mp 10264 10299 10376
mp 9987 10260 10377
mp 2484 10378 3314
subst 454 1 9979 10379 5266
= 9979 2284
= 9981 482
imp 10382 89
spec 10383 17 3314
mp 10381 10384 10236
intro 10385
subst 486 9979 1 10380 10386
intro 10387
mp 2536 9978 10388
intro 10389
intro 10390
intro 10391
intro 10392
intro 10393
intro 10394
intro 10395
gen 10396
gen 10397
gen 10398
gen 10399
gen 10400
gen 10401
mp 2587 9139 10402
intro 10403
+ 9140 2408
= 10405 381
imp 10406 89
imp 2521 10407
imp 10408 89
spec 9169 2408 9211
+ 2409 2409
= 10411 2489
spec 2519 2409 3314
= 10411 1
+ 9218 9218
= 10415 1
+ 9217 9218
+ 51 10417
= 10418 226
= 10417 1
+ 7582 9218
+ 51 10421
= 10422 226
spec 9247 9218 9248
refl 10422
law 10425
subst 10423 10421 9220 10424 10426
spec 9255 9218 9256
subst 10420 10422 9221 10427 10428
refl 10418
law 10430
subst 10419 10417 9221 10429 10431
spec 9264 9218 9265
subst 10416 10418 9222 10432 10433
+ 9218 2409
= 10435 9262
refl 10435
law 10437
subst 10436 2409 9218 9409 10438
+ 1 2409
= 10411 10440
refl 10411
law 10442
subst 10441 2409 9218 9409 10443
subst 10414 10435 10415 10439 10444
subst 10414 10415 9222 10434 10445
subst 10414 9222 2489 9430 10446
mp 10412 10413 10447
intro 10448
mp 2521 3314 10449
+ 9150 2408
= 1149 10451
+ 8595 51
+ 2438 51
= 2439 10454
subst 353 5 51 3314 5253
refl 10453
law 10457
subst 10455 51 5 10456 10458
subst 5322 9452 10453 10459 9550
subst 3139 122 10453 10460 5292
+ 10454 10454
s 10462
= 10463 1
+ 51 9562
+ 51 10465
= 1 10451
= 10451 1
+ 9561 9217
+ 9571 9217
= 10470 1
+ 51 9574
+ 51 10472
+ 17 10473
+ 51 9570
+ 51 10475
+ 51 10476
+ 122 10477
= 10478 1
+ 17 10472
+ 51 10480
+ 122 10476
+ 51 10482
= 10483 226
= 10482 1
+ 51 9575
+ 122 10475
+ 51 10487
= 10488 226
refl 10486
law 10490
subst 10489 9575 9562 9580 10491
spec 9578 9574 9579
subst 10485 10486 10465 10492 10493
refl 10481
law 10495
subst 10484 10480 10465 10494 10496
spec 9578 10472 9579
subst 10479 10481 10466 10497 10498
+ 9560 9217
+ 17 10500
+ 9570 9217
+ 122 10502
= 10503 123
= 10502 1
+ 51 9587
+ 51 10506
+ 17 10507
+ 51 9569
+ 51 10509
+ 51 10510
+ 122 10511
= 10512 1
+ 17 10506
+ 51 10514
+ 122 10510
+ 51 10516
= 10517 226
= 10516 1
+ 51 9588
+ 122 10509
+ 51 10521
= 10522 226
refl 10520
law 10524
subst 10523 9588 9574 9589 10525
spec 9578 9587 9579
subst 10519 10520 10472 10526 10527
refl 10515
law 10529
subst 10518 10514 10472 10528 10530
spec 9578 10506 9579
subst 10513 10515 10473 10531 10532
+ 9559 9217
+ 17 10534
+ 9569 9217
+ 122 10536
= 10537 123
= 10536 1
+ 51 9596
+ 51 10540
+ 17 10541
+ 51 9568
+ 51 10543
+ 51 10544
+ 122 10545
= 10546 1
+ 17 10540
+ 51 10548
+ 122 10544
+ 51 10550
= 10551 226
= 10550 1
+ 51 9597
+ 122 10543
+ 51 10555
= 10556 226
refl 10554
law 10558
subst 10557 9597 9587 9598 10559
spec 9578 9596 9579
subst 10553 10554 10506 10560 10561
refl 10549
law 10563
subst 10552 10548 10506 10562 10564
spec 9578 10540 9579
subst 10547 10549 10507 10565 10566
+ 9558 9217
+ 17 10568
+ 9568 9217
+ 122 10570
= 10571 123
= 10570 1
+ 51 9605
+ 51 10574
+ 17 10575
+ 51 9567
+ 51 10577
+ 51 10578
+ 122 10579
= 10580 1
+ 17 10574
+ 51 10582
+ 122 10578
+ 51 10584
= 10585 226
= 10584 1
+ 51 9606
+ 122 10577
+ 51 10589
= 10590 226
refl 10588
law 10592
subst 10591 9606 9596 9607 10593
spec 9578 9605 9579
subst 10587 10588 10540 10594 10595
refl 10583
law 10597
subst 10586 10582 10540 10596 10598
spec 9578 10574 9579
subst 10581 10583 10541 10599 10600
+ 9557 9217
+ 17 10602
+ 9567 9217
+ 122 10604
= 10605 123
= 10604 1
+ 51 9614
+ 51 10608
+ 17 10609
+ 51 9566
+ 51 10611
+ 51 10612
+ 122 10613
= 10614 1
+ 17 10608
+ 51 10616
+ 122 10612
+ 51 10618
= 10619 226
= 10618 1
+ 51 9615
+ 122 10611
+ 51 10623
= 10624 226
refl 10622
law 10626
subst 10625 9615 9605 9616 10627
spec 9578 9614 9579
subst 10621 10622 10574 10628 10629
refl 10617
law 10631
subst 10620 10616 10574 10630 10632
spec 9578 10608 9579
subst 10615 10617 10575 10633 10634
+ 9556 9217
+ 17 10636
+ 9566 9217
+ 122 10638
= 10639 123
= 10638 1
+ 51 9623
+ 51 10642
+ 17 10643
+ 51 2404
+ 51 10645
+ 51 10646
+ 122 10647
= 10648 1
+ 17 10642
+ 51 10650
+ 122 10646
+ 51 10652
= 10653 226
= 10652 1
+ 51 9624
+ 122 10645
+ 51 10657
= 10658 226
refl 10656
law 10660
subst 10659 9624 9614 9625 10661
spec 9578 9623 9579
subst 10655 10656 10608 10662 10663
refl 10651
law 10665
subst 10654 10650 10608 10664 10666
spec 9578 10642 9579
subst 10649 10651 10609 10667 10668
+ 2284 9217
+ 17 10670
+ 2404 9217
+ 122 10672
= 10673 123
= 10672 1
+ 51 3156
+ 51 10676
+ 17 10677
+ 51 122
+ 51 10679
+ 51 10680
+ 122 10681
= 10682 1
+ 17 10676
+ 51 10684
+ 122 10680
+ 51 10686
= 10687 226
= 10686 1
+ 51 9632
+ 122 10679
+ 51 10691
= 10692 226
refl 10690
law 10694
subst 10693 9632 9623 9633 10695
spec 9578 3156 9579
subst 10689 10690 10642 10696 10697
refl 10685
law 10699
subst 10688 10684 10642 10698 10700
spec 9578 10676 9579
subst 10683 10685 10643 10701 10702
+ 17 9217
+ 17 10704
+ 122 9217
+ 122 10706
= 10707 123
= 10706 1
+ 17 7582
+ 51 10710
+ 122 7582
+ 51 10712
= 10713 226
= 10712 1
+ 51 6059
+ 51 6043
= 10717 226
refl 10716
law 10719
subst 10718 6059 3156 6065 10720
spec 9578 51 9579
subst 10715 10716 10676 10721 10722
refl 10711
law 10724
subst 10714 10710 10676 10723 10725
spec 9578 7582 9579
subst 10709 10711 10677 10726 10727
refl 10705
law 10729
subst 10708 10704 10677 10728 10730
spec 9642 9217 9643
subst 10675 10705 10678 10731 10732
subst 10675 10678 10643 10703 10733
refl 10671
law 10735
subst 10674 10670 10643 10734 10736
spec 9652 9217 9653
subst 10641 10671 10644 10737 10738
subst 10641 10644 10609 10669 10739
refl 10637
law 10741
subst 10640 10636 10609 10740 10742
spec 9662 9217 9663
subst 10607 10637 10610 10743 10744
subst 10607 10610 10575 10635 10745
refl 10603
law 10747
subst 10606 10602 10575 10746 10748
spec 9672 9217 9673
subst 10573 10603 10576 10749 10750
subst 10573 10576 10541 10601 10751
refl 10569
law 10753
subst 10572 10568 10541 10752 10754
spec 9682 9217 9683
subst 10539 10569 10542 10755 10756
subst 10539 10542 10507 10567 10757
refl 10535
law 10759
subst 10538 10534 10507 10758 10760
spec 9692 9217 9693
subst 10505 10535 10508 10761 10762
subst 10505 10508 10473 10533 10763
refl 10501
law 10765
subst 10504 10500 10473 10764 10766
spec 9702 9217 9703
subst 10471 10501 10474 10767 10768
subst 10471 10474 10466 10499 10769
+ 9561 2408
+ 9571 2408
= 10772 9700
refl 10771
law 10774
subst 10773 2408 9217 9404 10775
+ 1 2408
= 10451 10777
refl 10405
law 10779
subst 10778 9140 9561 9882 10780
subst 10468 10771 10469 10776 10781
subst 10468 10469 10466 10770 10782
subst 10467 10405 10466 10783 10780
+ 10465 51
+ 51 9571
+ 51 10786
+ 10787 51
= 10788 1
+ 9562 51
+ 51 10790
+ 10786 51
+ 51 10792
= 10793 226
= 10792 1
+ 51 9565
+ 51 9572
= 10797 226
refl 10796
law 10799
subst 10798 9565 9562 9706 10800
+ 10786 1
+ 51 9700
= 10802 10803
spec 6311 9561 6312
spec 10804 51 10805
subst 10795 10796 10465 10801 10806
refl 10791
law 10808
subst 10794 10790 10465 10807 10809
+ 10787 1
+ 51 10802
= 10811 10812
spec 6311 9562 6312
spec 10813 51 10814
subst 10789 10791 10466 10810 10815
s 10465
= 1 10788
+ 10465 0
s 10819
+ 10787 0
s 10821
= 10822 203
add0 10465
law 10824
refl 10820
law 10826
subst 10823 10819 10465 10825 10827
addS 10465 0
law 10829
subst 10789 10820 10817 10828 10830
refl 10785
law 10832
subst 10818 10785 10817 10831 10833
= 10463 203
+ 10453 10453
= 10462 1
+ 9605 9605
+ 10577 10577
= 10839 1
+ 9557 9605
+ 51 10841
+ 9567 10577
+ 51 10843
= 10844 226
= 10843 1
+ 9556 9605
+ 17 10847
+ 9566 10577
+ 122 10849
= 10850 123
= 10849 1
+ 2284 9605
+ 17 10853
+ 2404 10577
+ 122 10855
= 10856 123
= 10855 1
+ 17 9606
+ 122 10589
= 10860 123
refl 10859
law 10862
subst 10861 9606 9596 9607 10863
spec 9642 9605 9643
subst 10858 10859 9597 10864 10865
subst 10858 9597 9587 9598 10866
refl 10854
law 10868
subst 10857 10853 9587 10867 10869
spec 9652 9605 9653
subst 10852 10854 9588 10870 10871
subst 10852 9588 9574 9589 10872
refl 10848
law 10874
subst 10851 10847 9574 10873 10875
spec 9662 9605 9663
subst 10846 10848 9575 10876 10877
subst 10846 9575 9562 9580 10878
refl 10842
law 10880
subst 10845 10841 9562 10879 10881
+ 10577 1
+ 51 9660
= 10883 10884
spec 6311 9557 6312
spec 10885 9605 10886
subst 10840 10842 10465 10882 10887
+ 9605 10453
+ 10577 10454
= 10890 10883
= 10454 1
= 10454 6299
subst 10893 8595 9557 9947 10458
subst 10892 9608 9605 9666 10894
refl 10889
law 10896
subst 10891 10453 9605 10895 10897
+ 1 10454
= 10462 10899
refl 10836
law 10901
subst 10900 10453 9605 10895 10902
subst 10837 10889 10838 10898 10903
subst 10837 10838 10465 10888 10904
s 10836
refl 10906
law 10907
subst 10835 10836 10465 10905 10908
subst 10464 10817 10785 10834 10909
subst 10464 10785 10466 10816 10910
subst 10464 10466 10405 10784 10911
subst 10452 10453 122 10461 10912
subst 5289 2405 10405 10913 3314
subst 2868 381 10405 10914 5625
mp 10406 10450 10915
intro 10916
mp 10409 10410 10917
intro 10918
intro 10919
mp 2535 3314 10920
+ 10454 1
= 10922 137
imp 10923 89
all 10924
imp 10925 89
= 9988 10454
imp 10927 89
all 10928
imp 10929 89
+ 8652 51
= 9995 10931
imp 10932 89
all 10933
imp 10934 89
+ 10931 1
= 10936 5
imp 10937 89
all 10938
imp 10939 89
imp 10940 10126
imp 10935 10941
spec 10142 10453 10144
spec 10942 122 10943
+ 10143 51
= 10945 10453
spec 10928 51 3314
+ 9982 51
= 10948 1
= 1 10454
subst 10950 10453 9605 10895 10458
= 10948 6299
refl 10945
law 10953
subst 10952 10143 9557 10244 10954
subst 10949 9608 9605 9666 10955
subst 10949 9605 10453 10951 10956
mp 10946 10947 10957
intro 10958
mp 10930 10944 10959
= 10453 122
imp 10892 10940
spec 120 10453 3314
spec 10962 122 10963
mp 10961 10964 10461
mp 10926 10960 10965
mp 9992 10155 10966
mp 9992 10114 10967
= 10922 9983
imp 10969 89
all 10970
imp 10971 89
= 138 10454
imp 10973 89
all 10974
imp 10975 89
= 6999 10931
imp 10977 89
all 10978
imp 10979 89
imp 10940 10276
imp 10980 10981
spec 10290 10453 10291
spec 10982 10279 10983
= 122 10453
spec 10295 10453 10296
mp 10985 10986 10460
mp 10976 10984 10987
= 10936 10000
imp 10989 89
all 10990
imp 10991 89
imp 10313 10940
imp 10992 10993
+ 10316 51
+ 10995 1
= 10996 17
imp 10997 89
all 10998
imp 10999 89
= 10996 5
imp 11001 89
all 11002
imp 11003 89
imp 118 11004
imp 11000 11005
all 11006
spec 135 10453 3314
spec 11007 10279 11008
spec 10994 10279 11009
+ 10453 0
= 11011 10279
spec 10970 0 3314
+ 10454 0
= 11014 1
+ 9605 0
add0 9605
law 11017
= 11014 6337
refl 11011
law 11020
subst 11019 10453 9605 10895 11021
subst 11015 11016 9605 11018 11022
subst 11015 9605 10279 10361 11023
mp 11012 11013 11024
intro 11025
mp 10972 11010 11026
mp 10304 11027 10375
mp 10972 10988 11028
mp 9987 10968 11029
mp 2484 11030 3314
subst 454 1 9979 11031 5266
subst 486 9979 1 11032 10386
intro 11033
mp 2536 10921 11034
intro 11035
intro 11036
intro 11037
intro 11038
intro 11039
intro 11040
intro 11041
gen 11042
gen 11043
gen 11044
gen 11045
gen 11046
gen 11047
mp 2575 10404 11048
intro 11049
+ 9980 51
= 11051 482
imp 11052 89
all 11053
imp 11054 89
= 464 11051
imp 11056 89
all 11057
imp 11058 89
spec 861 17 3314
imp 11055 11059
imp 11059 11055
imp 11062 89
imp 11061 11063
+ 2288 51
spec 495 11065 3314
mp 11061 3314 3314
intro 11067
intro 11068
mp 11064 11066 11069
intro 11070
dne 11071
mp 11055 11072 3314
mp 11059 11060 11073
intro 11074
* 452 11051
s 11076
= 138 11077
imp 11078 89
all 11079
imp 11080 89
+ 11076 1
= 11082 137
imp 11083 89
all 11084
imp 11085 89
+ 4899 51
* 452 11087
+ 11088 1
= 11089 381
imp 11090 89
all 11091
imp 11092 89
s 11088
= 6999 11094
imp 11095 89
all 11096
imp 11097 89
= 1 11051
imp 3679 11099
imp 11098 11100
imp 11093 11101
imp 3611 11102
imp 3610 11103
spec 10025 11065 10110
spec 11104 1 11105
mp 2406 11106 3314
mp 2407 11107 3314
= 11082 11076
imp 11109 89
all 11110
imp 11111 89
= 11089 11088
imp 11113 89
all 11114
imp 11115 89
= 11089 5
imp 11117 89
all 11118
imp 11119 89
imp 11120 11120
imp 11116 11121
+ 4933 51
* 452 11123
+ 11124 1
= 11125 17
imp 11126 89
all 11127
imp 11128 89
= 11125 5
imp 11130 89
all 11131
imp 11132 89
imp 118 11133
imp 11129 11134
all 11135
* 452 11065
spec 135 11137 3314
spec 11136 11137 11138
spec 11122 122 11139
= 11137 11137
= 11076 1
imp 11142 11120
spec 120 11137 3314
spec 11143 11137 11144
refl 11137
law 11146
mp 11141 11145 11147
mp 11112 11140 11148
+ 2438 452
+ 11150 1
= 11151 137
imp 11152 89
all 11153
imp 11154 89
= 11082 11150
imp 11156 89
all 11157
imp 11158 89
+ 8652 452
= 11089 11160
imp 11161 89
all 11162
imp 11163 89
+ 11160 1
= 11165 5
imp 11166 89
all 11167
imp 11168 89
imp 11169 11120
imp 11164 11170
+ 8595 452
spec 11136 11172 11138
spec 11171 122 11173
+ 11137 0
= 11175 11172
spec 11157 0 3314
+ 11076 0
= 11178 1
= 1 11150
= 11150 1
+ 9557 7582
+ 9567 7582
= 11183 1
+ 9556 7582
+ 17 11185
+ 9566 7582
+ 122 11187
= 11188 123
= 11187 1
+ 2284 7582
+ 17 11191
+ 2404 7582
+ 122 11193
= 11194 123
= 11193 1
+ 17 10710
+ 122 10712
= 11198 123
refl 11197
law 11200
subst 11199 10710 10676 10723 11201
spec 9642 7582 9643
subst 11196 11197 10684 11202 11203
subst 11196 10684 10642 10698 11204
refl 11192
law 11206
subst 11195 11191 10642 11205 11207
spec 9652 7582 9653
subst 11190 11192 10650 11208 11209
subst 11190 10650 10608 10664 11210
refl 11186
law 11212
subst 11189 11185 10608 11211 11213
spec 9662 7582 9663
subst 11184 11186 10616 11214 11215
subst 11184 10616 10574 10630 11216
+ 9557 452
+ 9567 452
= 11219 9660
refl 11218
law 11221
subst 11220 452 7582 7598 11222
+ 1 452
= 11150 11224
refl 11172
law 11226
subst 11225 8595 9557 9947 11227
subst 11181 11218 11182 11223 11228
subst 11181 11182 10574 11217 11229
subst 11180 11172 10574 11230 11227
+ 10574 0
add0 10574
law 11233
= 11178 6337
* 7582 9623
* 7582 10645
= 11237 1
+ 9623 9623
+ 10645 10645
= 11240 1
+ 2284 9623
+ 51 11242
+ 2404 10645
+ 51 11244
= 11245 226
= 11244 1
+ 17 9624
+ 122 10657
= 11249 123
refl 11248
law 11251
subst 11250 9624 9614 9625 11252
spec 9642 9623 9643
subst 11247 11248 9615 11253 11254
subst 11247 9615 9605 9616 11255
refl 11243
law 11257
subst 11246 11242 9605 11256 11258
+ 10645 1
+ 51 9640
= 11260 11261
spec 6311 2284 6312
spec 11262 9623 11263
subst 11241 11243 10574 11259 11264
* 51 9623
+ 11266 11266
* 51 10645
+ 11268 11268
= 11269 1
+ 9623 11266
+ 10645 11268
= 11272 11260
= 11268 1
+ 895 10192
+ 895 10194
= 11276 1
+ 51 10192
+ 51 10194
= 11279 226
refl 11278
law 11281
subst 11280 10192 2284 10206 11282
= 11276 10210
refl 11275
law 11285
subst 11284 895 51 6442 11286
subst 11277 11278 9623 11283 11287
spec 6447 2284 6453
subst 11274 11275 9623 11288 11289
refl 11271
law 11291
subst 11273 11266 9623 11290 11292
+ 1 11268
= 11269 11294
refl 11267
law 11296
subst 11295 11266 9623 11290 11297
subst 11270 11271 11239 11293 11298
spec 9784 9623 9785
subst 11238 11267 11239 11299 11300
subst 11238 11239 10574 11265 11301
* 7582 11065
* 7582 11051
= 11304 9782
= 11051 1
= 11051 6299
refl 11065
law 11308
subst 11307 2288 2284 10232 11309
subst 11306 9626 9623 9646 11310
refl 11303
law 11312
subst 11305 11065 9623 11311 11313
* 1 11051
= 11076 11315
subst 11316 452 7582 7598 11147
subst 11142 11303 11236 11314 11317
subst 11142 11236 10574 11302 11318
refl 11175
law 11320
subst 11235 11137 10574 11319 11321
subst 11179 11232 10574 11234 11322
subst 11179 10574 11172 11231 11323
mp 11176 11177 11324
intro 11325
mp 11159 11174 11326
= 11172 122
imp 11181 11169
spec 120 11172 3314
spec 11329 122 11330
= 2439 11150
subst 353 5 452 3314 5253
subst 11332 452 5 11333 11227
subst 5322 9452 11172 11334 9550
subst 3139 122 11172 11335 5292
mp 11328 11331 11336
mp 11155 11327 11337
mp 11086 11149 11338
mp 11086 11108 11339
= 11151 11077
imp 11341 89
all 11342
imp 11343 89
= 138 11150
imp 11345 89
all 11346
imp 11347 89
= 6999 11160
imp 11349 89
all 11350
imp 11351 89
imp 11169 10276
imp 11352 11353
s 11137
spec 10290 11172 10291
spec 11354 11355 11356
= 122 11172
spec 10295 11172 10296
mp 11358 11359 11335
mp 11348 11357 11360
+ 11077 1
= 11362 11077
imp 11363 89
all 11364
imp 11365 89
= 11165 11094
imp 11367 89
all 11368
imp 11369 89
+ 11094 1
= 11371 5
imp 11372 89
all 11373
imp 11374 89
imp 11375 11169
imp 11370 11376
+ 10316 452
+ 11378 1
= 11379 17
imp 11380 89
all 11381
imp 11382 89
= 11379 5
imp 11384 89
all 11385
imp 11386 89
imp 118 11387
imp 11383 11388
all 11389
spec 135 11172 3314
spec 11390 11355 11391
spec 11377 11355 11392
+ 11172 51
= 11394 11355
spec 11342 51 3314
+ 11150 51
= 11397 1
= 1 11077
= 11077 1
+ 10574 51
+ 10578 51
= 11402 1
+ 9605 51
+ 51 11404
+ 10577 51
+ 51 11406
= 11407 226
= 11406 1
+ 51 9608
+ 51 9610
= 11411 226
refl 11410
law 11413
subst 11412 9608 9605 9666 11414
spec 10885 51 10886
subst 11409 11410 10574 11415 11416
refl 11405
law 11418
subst 11408 11404 10574 11417 11419
+ 10578 1
+ 51 10883
= 11421 11422
spec 6311 9605 6312
spec 11423 51 11424
subst 11403 11405 10575 11420 11425
s 10574
= 1 11402
s 11232
+ 10578 0
s 11430
= 11431 203
refl 11429
law 11433
subst 11432 11232 10574 11234 11434
addS 10574 0
law 11436
subst 11403 11429 11427 11435 11437
refl 11401
law 11439
subst 11428 11401 11427 11438 11440
= 11077 203
refl 11355
law 11443
subst 11442 11137 10574 11319 11444
subst 11400 11427 11401 11441 11445
subst 11400 11401 10575 11426 11446
subst 11399 11355 10575 11447 11444
= 11397 6299
refl 11394
law 11450
subst 11449 11172 10574 11230 11451
subst 11398 11401 10575 11426 11452
subst 11398 10575 11355 11448 11453
mp 11395 11396 11454
intro 11455
mp 11344 11393 11456
= 11355 11355
imp 11400 11375
spec 120 11355 3314
spec 11459 11355 11460
mp 11458 11461 11444
mp 11366 11457 11462
mp 11344 11361 11463
mp 11081 11340 11464
mp 2484 11465 3314
subst 486 1 11065 11466 3314
mp 11055 11075 11467
intro 11468
mp 486 11469 3314
intro 11470
dne 11471
intro 11472
mp 2535 3314 11473
= 2486 2408
= 2408 2486
= 2517 2486
imp 11477 89
all 11478
imp 11479 89
= 2517 5
imp 11481 89
all 11482
imp 11483 89
imp 9384 89
imp 11484 11485
spec 199 2408 3314
spec 11486 2486 11487
+ 2409 51
= 11489 2486
spec 11478 51 3314
= 11489 1
= 1 2486
subst 11493 2486 9219 9414 9411
= 11489 6299
refl 11489
law 11496
subst 11495 2409 9218 9409 11497
subst 11492 9235 9219 9267 11498
subst 11492 9219 2486 11494 11499
mp 11490 11491 11500
intro 11501
mp 11480 11488 11502
subst 11493 2486 2408 3314 9411
mp 11476 11503 11504
intro 11505
= 2486 381
imp 2490 11507
+ 2487 1
= 11509 2489
imp 11510 89
all 11511
imp 11512 89
+ 2501 2486
= 11514 739
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11513 11519
imp 11520 89
imp 2496 11521
imp 11522 89
imp 11508 11523
imp 11524 89
= 2486 739
imp 2490 11526
= 11514 1190
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11513 11532
imp 11533 89
imp 2496 11534
imp 11535 89
imp 11527 11536
imp 11537 89
imp 9168 9348
imp 11538 11539
= 5 1190
imp 2490 11541
= 179 2489
imp 11543 89
all 11544
imp 11545 89
+ 2501 17
= 11547 1195
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11546 11552
imp 11553 89
imp 2496 11554
imp 11555 89
imp 11542 11556
imp 11557 89
imp 9187 114
imp 11558 11559
all 11560
= 5 1195
imp 290 11562
= 764 1671
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 647 11568
imp 11569 89
imp 296 11570
imp 11571 89
imp 11563 11572
imp 11573 89
imp 9205 114
imp 11574 11575
all 11576
all 11577
spec 780 381 3314
spec 11578 2489 11579
spec 11561 2486 11580
spec 11540 2408 11581
+ 9140 2486
= 11583 381
imp 11584 89
imp 11513 11585
imp 11586 89
spec 9169 2486 9211
+ 2487 452
= 11589 2489
spec 11511 452 3314
= 11589 1
+ 9220 7582
= 11593 1
+ 9219 7582
+ 51 11595
= 11596 226
= 11595 1
+ 9218 7582
+ 51 11599
= 11600 226
= 11599 1
+ 9217 7582
+ 51 11603
= 11604 226
= 11603 1
+ 7582 7582
+ 51 11607
= 11608 226
spec 9247 7582 9248
refl 11608
law 11611
subst 11609 11607 9218 11610 11612
spec 9255 7582 9256
subst 11606 11608 9219 11613 11614
refl 11604
law 11616
subst 11605 11603 9219 11615 11617
spec 9264 7582 9265
subst 11602 11604 9220 11618 11619
refl 11600
law 11621
subst 11601 11599 9220 11620 11622
spec 9273 7582 9274
subst 11598 11600 9221 11623 11624
refl 11596
law 11626
subst 11597 11595 9221 11625 11627
spec 9282 7582 9283
subst 11594 11596 9222 11628 11629
+ 9220 452
= 11631 9280
refl 11631
law 11633
subst 11632 452 7582 7598 11634
= 11589 11224
refl 11589
law 11637
subst 11636 2487 9220 9419 11638
subst 11592 11631 11593 11635 11639
subst 11592 11593 9222 11630 11640
subst 11592 9222 2489 9430 11641
mp 11590 11591 11642
intro 11643
mp 11513 3314 11644
+ 9150 2486
= 1149 11646
+ 11150 11150
s 11648
= 11649 1
+ 51 10466
+ 51 11651
= 1 11646
= 11646 1
+ 9561 9219
+ 9571 9219
= 11656 1
+ 51 10473
+ 51 11658
+ 17 11659
+ 51 10477
+ 51 11661
+ 122 11662
= 11663 1
+ 17 11658
+ 51 11665
+ 122 11661
+ 51 11667
= 11668 226
= 11667 1
+ 51 10474
+ 51 10478
= 11672 226
refl 11671
law 11674
subst 11673 10474 10466 10499 11675
spec 9578 10473 9579
subst 11670 11671 11651 11676 11677
refl 11666
law 11679
subst 11669 11665 11651 11678 11680
spec 9578 11658 9579
subst 11664 11666 11652 11681 11682
+ 9560 9219
+ 17 11684
+ 9570 9219
+ 122 11686
= 11687 123
= 11686 1
+ 51 10507
+ 51 11690
+ 17 11691
+ 51 10511
+ 51 11693
+ 122 11694
= 11695 1
+ 17 11690
+ 51 11697
+ 122 11693
+ 51 11699
= 11700 226
= 11699 1
+ 51 10508
+ 51 10512
= 11704 226
refl 11703
law 11706
subst 11705 10508 10473 10533 11707
spec 9578 10507 9579
subst 11702 11703 11658 11708 11709
refl 11698
law 11711
subst 11701 11697 11658 11710 11712
spec 9578 11690 9579
subst 11696 11698 11659 11713 11714
+ 9559 9219
+ 17 11716
+ 9569 9219
+ 122 11718
= 11719 123
= 11718 1
+ 51 10541
+ 51 11722
+ 17 11723
+ 51 10545
+ 51 11725
+ 122 11726
= 11727 1
+ 17 11722
+ 51 11729
+ 122 11725
+ 51 11731
= 11732 226
= 11731 1
+ 51 10542
+ 51 10546
= 11736 226
refl 11735
law 11738
subst 11737 10542 10507 10567 11739
spec 9578 10541 9579
subst 11734 11735 11690 11740 11741
refl 11730
law 11743
subst 11733 11729 11690 11742 11744
spec 9578 11722 9579
subst 11728 11730 11691 11745 11746
+ 9558 9219
+ 17 11748
+ 9568 9219
+ 122 11750
= 11751 123
= 11750 1
+ 51 10575
+ 51 11754
+ 17 11755
+ 51 10579
+ 51 11757
+ 122 11758
= 11759 1
+ 17 11754
+ 51 11761
+ 122 11757
+ 51 11763
= 11764 226
= 11763 1
+ 51 10576
+ 51 10580
= 11768 226
refl 11767
law 11770
subst 11769 10576 10541 10601 11771
spec 9578 10575 9579
subst 11766 11767 11722 11772 11773
refl 11762
law 11775
subst 11765 11761 11722 11774 11776
spec 9578 11754 9579
subst 11760 11762 11723 11777 11778
+ 9557 9219
+ 17 11780
+ 9567 9219
+ 122 11782
= 11783 123
= 11782 1
+ 51 10609
+ 51 11786
+ 17 11787
+ 51 10613
+ 51 11789
+ 122 11790
= 11791 1
+ 17 11786
+ 51 11793
+ 122 11789
+ 51 11795
= 11796 226
= 11795 1
+ 51 10610
+ 51 10614
= 11800 226
refl 11799
law 11802
subst 11801 10610 10575 10635 11803
spec 9578 10609 9579
subst 11798 11799 11754 11804 11805
refl 11794
law 11807
subst 11797 11793 11754 11806 11808
spec 9578 11786 9579
subst 11792 11794 11755 11809 11810
+ 9556 9219
+ 17 11812
+ 9566 9219
+ 122 11814
= 11815 123
= 11814 1
+ 51 10643
+ 51 11818
+ 17 11819
+ 51 10647
+ 51 11821
+ 122 11822
= 11823 1
+ 17 11818
+ 51 11825
+ 122 11821
+ 51 11827
= 11828 226
= 11827 1
+ 51 10644
+ 51 10648
= 11832 226
refl 11831
law 11834
subst 11833 10644 10609 10669 11835
spec 9578 10643 9579
subst 11830 11831 11786 11836 11837
refl 11826
law 11839
subst 11829 11825 11786 11838 11840
spec 9578 11818 9579
subst 11824 11826 11787 11841 11842
+ 2284 9219
+ 17 11844
+ 2404 9219
+ 122 11846
= 11847 123
= 11846 1
+ 51 10677
+ 51 11850
+ 17 11851
+ 51 10681
+ 51 11853
+ 122 11854
= 11855 1
+ 17 11850
+ 51 11857
+ 122 11853
+ 51 11859
= 11860 226
= 11859 1
+ 51 10678
+ 51 10682
= 11864 226
refl 11863
law 11866
subst 11865 10678 10643 10703 11867
spec 9578 10677 9579
subst 11862 11863 11818 11868 11869
refl 11858
law 11871
subst 11861 11857 11818 11870 11872
spec 9578 11850 9579
subst 11856 11858 11819 11873 11874
+ 17 9219
+ 17 11876
+ 122 9219
+ 122 11878
= 11879 123
= 11878 1
+ 17 9218
+ 51 11882
+ 122 9218
+ 51 11884
= 11885 226
= 11884 1
+ 51 10704
+ 51 10706
= 11889 226
refl 11888
law 11891
subst 11890 10704 10677 10728 11892
spec 9578 9217 9579
subst 11887 11888 11850 11893 11894
refl 11883
law 11896
subst 11886 11882 11850 11895 11897
spec 9578 9218 9579
subst 11881 11883 11851 11898 11899
refl 11877
law 11901
subst 11880 11876 11851 11900 11902
spec 9642 9219 9643
subst 11849 11877 11852 11903 11904
subst 11849 11852 11819 11875 11905
refl 11845
law 11907
subst 11848 11844 11819 11906 11908
spec 9652 9219 9653
subst 11817 11845 11820 11909 11910
subst 11817 11820 11787 11843 11911
refl 11813
law 11913
subst 11816 11812 11787 11912 11914
spec 9662 9219 9663
subst 11785 11813 11788 11915 11916
subst 11785 11788 11755 11811 11917
refl 11781
law 11919
subst 11784 11780 11755 11918 11920
spec 9672 9219 9673
subst 11753 11781 11756 11921 11922
subst 11753 11756 11723 11779 11923
refl 11749
law 11925
subst 11752 11748 11723 11924 11926
spec 9682 9219 9683
subst 11721 11749 11724 11927 11928
subst 11721 11724 11691 11747 11929
refl 11717
law 11931
subst 11720 11716 11691 11930 11932
spec 9692 9219 9693
subst 11689 11717 11692 11933 11934
subst 11689 11692 11659 11715 11935
refl 11685
law 11937
subst 11688 11684 11659 11936 11938
spec 9702 9219 9703
subst 11657 11685 11660 11939 11940
subst 11657 11660 11652 11683 11941
+ 9561 2486
+ 9571 2486
= 11944 9700
refl 11943
law 11946
subst 11945 2486 9219 9414 11947
+ 1 2486
= 11646 11949
refl 11583
law 11951
subst 11950 9140 9561 9882 11952
subst 11654 11943 11655 11948 11953
subst 11654 11655 11652 11942 11954
subst 11653 11583 11652 11955 11952
+ 11651 51
+ 51 10787
+ 51 11958
+ 11959 51
= 11960 1
+ 10466 51
+ 51 11962
+ 11958 51
+ 51 11964
= 11965 226
= 11964 1
+ 51 10785
+ 51 10788
= 11969 226
refl 11968
law 11971
subst 11970 10785 10466 10816 11972
+ 11958 1
+ 51 10811
= 11974 11975
spec 6311 10465 6312
spec 11976 51 11977
subst 11967 11968 11651 11973 11978
refl 11963
law 11980
subst 11966 11962 11651 11979 11981
+ 11959 1
+ 51 11974
= 11983 11984
spec 6311 10466 6312
spec 11985 51 11986
subst 11961 11963 11652 11982 11987
s 11651
= 1 11960
+ 11651 0
s 11991
+ 11959 0
s 11993
= 11994 203
add0 11651
law 11996
refl 11992
law 11998
subst 11995 11991 11651 11997 11999
addS 11651 0
law 12001
subst 11961 11992 11989 12000 12002
refl 11957
law 12004
subst 11990 11957 11989 12003 12005
= 11649 203
+ 11172 11172
= 11648 1
+ 10574 10574
+ 10578 10578
= 12011 1
+ 9605 10574
+ 51 12013
+ 10577 10578
+ 51 12015
= 12016 226
= 12015 1
+ 9557 10574
+ 51 12019
+ 9567 10578
+ 51 12021
= 12022 226
= 12021 1
+ 9556 10574
+ 17 12025
+ 9566 10578
+ 122 12027
= 12028 123
= 12027 1
+ 2284 10574
+ 17 12031
+ 2404 10578
+ 122 12033
= 12034 123
= 12033 1
+ 17 10582
+ 122 10584
= 12038 123
refl 12037
law 12040
subst 12039 10582 10540 10596 12041
spec 9642 10574 9643
subst 12036 12037 10548 12042 12043
subst 12036 10548 10506 10562 12044
refl 12032
law 12046
subst 12035 12031 10506 12045 12047
spec 9652 10574 9653
subst 12030 12032 10514 12048 12049
subst 12030 10514 10472 10528 12050
refl 12026
law 12052
subst 12029 12025 10472 12051 12053
spec 9662 10574 9663
subst 12024 12026 10480 12054 12055
subst 12024 10480 10465 10494 12056
refl 12020
law 12058
subst 12023 12019 10465 12057 12059
spec 10885 10574 10886
subst 12018 12020 10466 12060 12061
refl 12014
law 12063
subst 12017 12013 10466 12062 12064
spec 11423 10574 11424
subst 12012 12014 11651 12065 12066
+ 10574 11172
+ 10578 11150
= 12069 11421
refl 12068
law 12071
subst 12070 11172 10574 11230 12072
+ 1 11150
= 11648 12074
refl 12008
law 12076
subst 12075 11172 10574 11230 12077
subst 12009 12068 12010 12073 12078
subst 12009 12010 11651 12067 12079
s 12008
refl 12081
law 12082
subst 12007 12008 11651 12080 12083
subst 11650 11989 11957 12006 12084
subst 11650 11957 11652 11988 12085
subst 11650 11652 11583 11956 12086
subst 11647 11172 122 11336 12087
subst 5289 2405 11583 12088 3314
subst 2868 381 11583 12089 5625
mp 11584 11645 12090
intro 12091
mp 11587 11588 12092
mp 11525 11582 12093
mp 2533 12094 3314
mp 11475 11506 12095
intro 12096
= 2486 51
= 51 2486
= 961 2486
imp 12100 89
all 12101
imp 12102 89
spec 5705 2486 5706
+ 452 2408
= 12105 2486
spec 12101 2408 3314
= 12105 1
+ 7582 9217
spec 9247 9217 9248
+ 7582 2408
= 12111 9246
refl 12111
law 12113
subst 12112 2408 9217 9404 12114
= 12105 10777
refl 12105
law 12117
subst 12116 452 7582 7598 12118
subst 12108 12111 12109 12115 12119
subst 12108 12109 9219 12110 12120
subst 12108 9219 2486 11494 12121
mp 12106 12107 12122
intro 12123
mp 12103 12104 12124
subst 11493 2486 51 3314 9411
mp 12099 12125 12126
intro 12127
spec 11540 51 11581
mp 11525 12129 12093
mp 2513 12130 3314
mp 12098 12128 12131
intro 12132
mp 2514 3314 12133
mp 2533 12097 12134
intro 12135
mp 2534 12136 3314
intro 12137
dne 12138
intro 12139
mp 2536 11474 12140
intro 12141
intro 12142
intro 12143
intro 12144
intro 12145
intro 12146
intro 12147
gen 12148
gen 12149
gen 12150
gen 12151
gen 12152
gen 12153
mp 2563 11050 12154
intro 12155
+ 2438 2408
+ 12157 1
= 12158 137
imp 12159 89
all 12160
imp 12161 89
= 11082 12157
imp 12163 89
all 12164
imp 12165 89
+ 8652 2408
= 11089 12167
imp 12168 89
all 12169
imp 12170 89
+ 12167 1
= 12172 5
imp 12173 89
all 12174
imp 12175 89
imp 12176 11120
imp 12171 12177
+ 8595 2408
spec 11136 12179 11138
spec 12178 122 12180
+ 11137 51
= 12182 12179
spec 12164 51 3314
+ 11076 51
= 12185 1
= 1 12157
= 12157 1
+ 9557 2408
+ 9567 2408
= 12190 9660
refl 12189
law 12192
subst 12191 2408 9217 9404 12193
= 12157 10777
refl 12179
law 12196
subst 12195 8595 9557 9947 12197
subst 12188 12189 10602 12194 12198
subst 12188 10602 10575 10746 12199
subst 12187 12179 10575 12200 12197
= 12185 6299
refl 12182
law 12203
subst 12202 11137 10574 11319 12204
subst 12186 11401 10575 11426 12205
subst 12186 10575 12179 12201 12206
mp 12183 12184 12207
intro 12208
mp 12166 12181 12209
= 12179 122
imp 12188 12176
spec 120 12179 3314
spec 12212 122 12213
= 2439 12157
subst 353 5 2408 3314 5253
subst 12215 2408 5 12216 12197
subst 5322 9452 12179 12217 9550
subst 3139 122 12179 12218 5292
mp 12211 12214 12219
mp 12162 12210 12220
mp 11086 11149 12221
mp 11086 11108 12222
= 12158 11077
imp 12224 89
all 12225
imp 12226 89
= 138 12157
imp 12228 89
all 12229
imp 12230 89
= 6999 12167
imp 12232 89
all 12233
imp 12234 89
imp 12176 10276
imp 12235 12236
spec 10290 12179 10291
spec 12237 11355 12238
= 122 12179
spec 10295 12179 10296
mp 12240 12241 12218
mp 12231 12239 12242
= 12172 11094
imp 12244 89
all 12245
imp 12246 89
imp 11375 12176
imp 12247 12248
+ 10316 2408
+ 12250 1
= 12251 17
imp 12252 89
all 12253
imp 12254 89
= 12251 5
imp 12256 89
all 12257
imp 12258 89
imp 118 12259
imp 12255 12260
all 12261
spec 135 12179 3314
spec 12262 11355 12263
spec 12249 11355 12264
+ 12179 0
= 12266 11355
spec 12225 0 3314
+ 12157 0
= 12269 1
+ 10575 0
add0 10575
law 12272
= 12269 6337
refl 12266
law 12275
subst 12274 12179 10575 12200 12276
subst 12270 12271 10575 12273 12277
subst 12270 10575 11355 11448 12278
mp 12267 12268 12279
intro 12280
mp 12227 12265 12281
mp 11366 12282 11462
mp 12227 12243 12283
mp 11081 12223 12284
mp 2484 12285 3314
subst 486 1 11065 12286 3314
mp 11055 11075 12287
intro 12288
mp 486 12289 3314
intro 12290
dne 12291
intro 12292
mp 2535 3314 12293
= 2488 2408
= 2408 2488
= 2517 2488
imp 12297 89
all 12298
imp 12299 89
spec 11486 2488 11487
+ 2409 2408
= 12302 2488
spec 12298 2408 3314
= 12302 1
= 1 2488
subst 12306 2488 9221 9424 9421
+ 9218 9217
= 12308 1
+ 9217 9217
+ 51 12310
= 12311 226
= 12310 1
+ 51 12109
= 12314 226
refl 12314
law 12316
subst 12315 12109 9219 12110 12317
spec 9255 9217 9256
subst 12313 12314 9220 12318 12319
refl 12311
law 12321
subst 12312 12310 9220 12320 12322
spec 9264 9217 9265
subst 12309 12311 9221 12323 12324
+ 9218 2408
= 12326 9262
refl 12326
law 12328
subst 12327 2408 9217 9404 12329
= 12302 10777
refl 12302
law 12332
subst 12331 2409 9218 9409 12333
subst 12305 12326 12308 12330 12334
subst 12305 12308 9221 12325 12335
subst 12305 9221 2488 12307 12336
mp 12303 12304 12337
intro 12338
mp 12300 12301 12339
subst 12306 2488 2408 3314 9421
mp 12296 12340 12341
intro 12342
= 2488 381
imp 2490 12344
+ 2489 1
= 12346 2489
imp 12347 89
all 12348
imp 12349 89
+ 2501 2488
= 12351 739
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12350 12356
imp 12357 89
imp 2496 12358
imp 12359 89
imp 12345 12360
imp 12361 89
= 2488 739
imp 2490 12363
= 12351 1190
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12350 12369
imp 12370 89
imp 2496 12371
imp 12372 89
imp 12364 12373
imp 12374 89
imp 9168 9312
imp 12375 12376
spec 11561 2488 11580
spec 12377 2408 12378
+ 9140 2488
= 12380 381
imp 12381 89
imp 12350 12382
imp 12383 89
spec 9169 2488 9211
+ 2489 0
= 12386 2489
spec 12348 0 3314
= 12386 1
+ 9222 0
add0 9222
law 12391
= 12386 6337
refl 12386
law 12394
subst 12393 2489 9222 9429 12395
subst 12389 12390 9222 12392 12396
subst 12389 9222 2489 9430 12397
mp 12387 12388 12398
intro 12399
mp 12350 3314 12400
+ 9150 2488
= 1149 12402
+ 12157 12157
s 12404
= 12405 1
+ 51 11652
+ 51 12407
= 1 12402
= 12402 1
+ 9561 9221
+ 9571 9221
= 12412 1
+ 51 11659
+ 51 12414
+ 17 12415
+ 51 11662
+ 51 12417
+ 122 12418
= 12419 1
+ 17 12414
+ 51 12421
+ 122 12417
+ 51 12423
= 12424 226
= 12423 1
+ 51 11660
+ 51 11663
= 12428 226
refl 12427
law 12430
subst 12429 11660 11652 11683 12431
spec 9578 11659 9579
subst 12426 12427 12407 12432 12433
refl 12422
law 12435
subst 12425 12421 12407 12434 12436
spec 9578 12414 9579
subst 12420 12422 12408 12437 12438
+ 9560 9221
+ 17 12440
+ 9570 9221
+ 122 12442
= 12443 123
= 12442 1
+ 51 11691
+ 51 12446
+ 17 12447
+ 51 11694
+ 51 12449
+ 122 12450
= 12451 1
+ 17 12446
+ 51 12453
+ 122 12449
+ 51 12455
= 12456 226
= 12455 1
+ 51 11692
+ 51 11695
= 12460 226
refl 12459
law 12462
subst 12461 11692 11659 11715 12463
spec 9578 11691 9579
subst 12458 12459 12414 12464 12465
refl 12454
law 12467
subst 12457 12453 12414 12466 12468
spec 9578 12446 9579
subst 12452 12454 12415 12469 12470
+ 9559 9221
+ 17 12472
+ 9569 9221
+ 122 12474
= 12475 123
= 12474 1
+ 51 11723
+ 51 12478
+ 17 12479
+ 51 11726
+ 51 12481
+ 122 12482
= 12483 1
+ 17 12478
+ 51 12485
+ 122 12481
+ 51 12487
= 12488 226
= 12487 1
+ 51 11724
+ 51 11727
= 12492 226
refl 12491
law 12494
subst 12493 11724 11691 11747 12495
spec 9578 11723 9579
subst 12490 12491 12446 12496 12497
refl 12486
law 12499
subst 12489 12485 12446 12498 12500
spec 9578 12478 9579
subst 12484 12486 12447 12501 12502
+ 9558 9221
+ 17 12504
+ 9568 9221
+ 122 12506
= 12507 123
= 12506 1
+ 51 11755
+ 51 12510
+ 17 12511
+ 51 11758
+ 51 12513
+ 122 12514
= 12515 1
+ 17 12510
+ 51 12517
+ 122 12513
+ 51 12519
= 12520 226
= 12519 1
+ 51 11756
+ 51 11759
= 12524 226
refl 12523
law 12526
subst 12525 11756 11723 11779 12527
spec 9578 11755 9579
subst 12522 12523 12478 12528 12529
refl 12518
law 12531
subst 12521 12517 12478 12530 12532
spec 9578 12510 9579
subst 12516 12518 12479 12533 12534
+ 9557 9221
+ 17 12536
+ 9567 9221
+ 122 12538
= 12539 123
= 12538 1
+ 51 11787
+ 51 12542
+ 17 12543
+ 51 11790
+ 51 12545
+ 122 12546
= 12547 1
+ 17 12542
+ 51 12549
+ 122 12545
+ 51 12551
= 12552 226
= 12551 1
+ 51 11788
+ 51 11791
= 12556 226
refl 12555
law 12558
subst 12557 11788 11755 11811 12559
spec 9578 11787 9579
subst 12554 12555 12510 12560 12561
refl 12550
law 12563
subst 12553 12549 12510 12562 12564
spec 9578 12542 9579
subst 12548 12550 12511 12565 12566
+ 9556 9221
+ 17 12568
+ 9566 9221
+ 122 12570
= 12571 123
= 12570 1
+ 51 11819
+ 51 12574
+ 17 12575
+ 51 11822
+ 51 12577
+ 122 12578
= 12579 1
+ 17 12574
+ 51 12581
+ 122 12577
+ 51 12583
= 12584 226
= 12583 1
+ 51 11820
+ 51 11823
= 12588 226
refl 12587
law 12590
subst 12589 11820 11787 11843 12591
spec 9578 11819 9579
subst 12586 12587 12542 12592 12593
refl 12582
law 12595
subst 12585 12581 12542 12594 12596
spec 9578 12574 9579
subst 12580 12582 12543 12597 12598
+ 2284 9221
+ 17 12600
+ 2404 9221
+ 122 12602
= 12603 123
= 12602 1
+ 51 11851
+ 51 12606
+ 17 12607
+ 51 11854
+ 51 12609
+ 122 12610
= 12611 1
+ 17 12606
+ 51 12613
+ 122 12609
+ 51 12615
= 12616 226
= 12615 1
+ 51 11852
+ 51 11855
= 12620 226
refl 12619
law 12622
subst 12621 11852 11819 11875 12623
spec 9578 11851 9579
subst 12618 12619 12574 12624 12625
refl 12614
law 12627
subst 12617 12613 12574 12626 12628
spec 9578 12606 9579
subst 12612 12614 12575 12629 12630
+ 17 9221
+ 17 12632
+ 122 9221
+ 122 12634
= 12635 123
= 12634 1
+ 17 9220
+ 51 12638
+ 122 9220
+ 51 12640
= 12641 226
= 12640 1
+ 51 11876
+ 51 11878
= 12645 226
refl 12644
law 12647
subst 12646 11876 11851 11900 12648
spec 9578 9219 9579
subst 12643 12644 12606 12649 12650
refl 12639
law 12652
subst 12642 12638 12606 12651 12653
spec 9578 9220 9579
subst 12637 12639 12607 12654 12655
refl 12633
law 12657
subst 12636 12632 12607 12656 12658
spec 9642 9221 9643
subst 12605 12633 12608 12659 12660
subst 12605 12608 12575 12631 12661
refl 12601
law 12663
subst 12604 12600 12575 12662 12664
spec 9652 9221 9653
subst 12573 12601 12576 12665 12666
subst 12573 12576 12543 12599 12667
refl 12569
law 12669
subst 12572 12568 12543 12668 12670
spec 9662 9221 9663
subst 12541 12569 12544 12671 12672
subst 12541 12544 12511 12567 12673
refl 12537
law 12675
subst 12540 12536 12511 12674 12676
spec 9672 9221 9673
subst 12509 12537 12512 12677 12678
subst 12509 12512 12479 12535 12679
refl 12505
law 12681
subst 12508 12504 12479 12680 12682
spec 9682 9221 9683
subst 12477 12505 12480 12683 12684
subst 12477 12480 12447 12503 12685
refl 12473
law 12687
subst 12476 12472 12447 12686 12688
spec 9692 9221 9693
subst 12445 12473 12448 12689 12690
subst 12445 12448 12415 12471 12691
refl 12441
law 12693
subst 12444 12440 12415 12692 12694
spec 9702 9221 9703
subst 12413 12441 12416 12695 12696
subst 12413 12416 12408 12439 12697
+ 9561 2488
+ 9571 2488
= 12700 9700
refl 12699
law 12702
subst 12701 2488 9221 9424 12703
+ 1 2488
= 12402 12705
refl 12380
law 12707
subst 12706 9140 9561 9882 12708
subst 12410 12699 12411 12704 12709
subst 12410 12411 12408 12698 12710
subst 12409 12380 12408 12711 12708
+ 12407 51
+ 51 11959
+ 51 12714
+ 12715 51
= 12716 1
+ 11652 51
+ 51 12718
+ 12714 51
+ 51 12720
= 12721 226
= 12720 1
+ 51 11957
+ 51 11960
= 12725 226
refl 12724
law 12727
subst 12726 11957 11652 11988 12728
+ 12714 1
+ 51 11983
= 12730 12731
spec 6311 11651 6312
spec 12732 51 12733
subst 12723 12724 12407 12729 12734
refl 12719
law 12736
subst 12722 12718 12407 12735 12737
+ 12715 1
+ 51 12730
= 12739 12740
spec 6311 11652 6312
spec 12741 51 12742
subst 12717 12719 12408 12738 12743
s 12407
= 1 12716
+ 12407 0
s 12747
+ 12715 0
s 12749
= 12750 203
add0 12407
law 12752
refl 12748
law 12754
subst 12751 12747 12407 12753 12755
addS 12407 0
law 12757
subst 12717 12748 12745 12756 12758
refl 12713
law 12760
subst 12746 12713 12745 12759 12761
= 12405 203
+ 12179 12179
= 12404 1
+ 10575 10575
+ 10579 10579
= 12767 1
+ 10574 10575
+ 51 12769
+ 10578 10579
+ 51 12771
= 12772 226
= 12771 1
+ 9605 10575
+ 51 12775
+ 10577 10579
+ 51 12777
= 12778 226
= 12777 1
+ 9557 10575
+ 51 12781
+ 9567 10579
+ 51 12783
= 12784 226
= 12783 1
+ 9556 10575
+ 17 12787
+ 9566 10579
+ 122 12789
= 12790 123
= 12789 1
+ 2284 10575
+ 17 12793
+ 2404 10579
+ 122 12795
= 12796 123
= 12795 1
+ 17 10576
+ 122 10580
= 12800 123
refl 12799
law 12802
subst 12801 10576 10541 10601 12803
spec 9642 10575 9643
subst 12798 12799 10542 12804 12805
subst 12798 10542 10507 10567 12806
refl 12794
law 12808
subst 12797 12793 10507 12807 12809
spec 9652 10575 9653
subst 12792 12794 10508 12810 12811
subst 12792 10508 10473 10533 12812
refl 12788
law 12814
subst 12791 12787 10473 12813 12815
spec 9662 10575 9663
subst 12786 12788 10474 12816 12817
subst 12786 10474 10466 10499 12818
refl 12782
law 12820
subst 12785 12781 10466 12819 12821
spec 10885 10575 10886
subst 12780 12782 11651 12822 12823
refl 12776
law 12825
subst 12779 12775 11651 12824 12826
spec 11423 10575 11424
subst 12774 12776 11652 12827 12828
refl 12770
law 12830
subst 12773 12769 11652 12829 12831
+ 10579 1
+ 51 11421
= 12833 12834
spec 6311 10574 6312
spec 12835 10575 12836
subst 12768 12770 12407 12832 12837
+ 10575 12179
+ 10579 12157
= 12840 12833
refl 12839
law 12842
subst 12841 12179 10575 12200 12843
+ 1 12157
= 12404 12845
refl 12764
law 12847
subst 12846 12179 10575 12200 12848
subst 12765 12839 12766 12844 12849
subst 12765 12766 12407 12838 12850
s 12764
refl 12852
law 12853
subst 12763 12764 12407 12851 12854
subst 12406 12745 12713 12762 12855
subst 12406 12713 12408 12744 12856
subst 12406 12408 12380 12712 12857
subst 12403 12179 122 12219 12858
subst 5289 2405 12380 12859 3314
subst 2868 381 12380 12860 5625
mp 12381 12401 12861
intro 12862
mp 12384 12385 12863
mp 12362 12379 12864
mp 2533 12865 3314
mp 12295 12343 12866
intro 12867
= 2488 51
= 51 2488
= 961 2488
imp 12871 89
all 12872
imp 12873 89
spec 5705 2488 5706
+ 452 2486
= 12876 2488
spec 12872 2486 3314
= 12876 1
+ 7582 9219
spec 9247 9219 9248
+ 7582 2486
= 12882 9246
refl 12882
law 12884
subst 12883 2486 9219 9414 12885
= 12876 11949
refl 12876
law 12888
subst 12887 452 7582 7598 12889
subst 12879 12882 12880 12886 12890
subst 12879 12880 9221 12881 12891
subst 12879 9221 2488 12307 12892
mp 12877 12878 12893
intro 12894
mp 12874 12875 12895
subst 12306 2488 51 3314 9421
mp 12870 12896 12897
intro 12898
spec 12377 51 12378
mp 12362 12900 12864
mp 2513 12901 3314
mp 12869 12899 12902
intro 12903
mp 2514 3314 12904
mp 2533 12868 12905
intro 12906
mp 2534 12907 3314
intro 12908
dne 12909
intro 12910
mp 2536 12294 12911
intro 12912
intro 12913
intro 12914
intro 12915
intro 12916
intro 12917
intro 12918
gen 12919
gen 12920
gen 12921
gen 12922
gen 12923
gen 12924
mp 2551 12156 12925
intro 12926
imp 2363 89
imp 2364 12928
= 123 122
imp 12930 89
all 12931
imp 12932 89
= 138 137
imp 12934 89
all 12935
imp 12936 89
imp 142 333
= 123 137
imp 12939 89
all 12940
imp 12941 89
imp 12942 353
imp 12943 89
imp 12938 12944
imp 12945 89
imp 2484 12946
imp 12937 12947
= 25 381
imp 12949 89
all 12950
imp 12951 89
imp 1632 3649
all 12953
all 12954
imp 12955 1751
imp 12956 89
imp 12957 89
imp 1170 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 2348 454
= 138 17
imp 12968 89
all 12969
imp 12970 89
imp 12971 333
imp 12972 89
imp 12967 12973
imp 12974 89
imp 12966 12975
imp 12952 12976
all 12977
all 5159
imp 12979 89
= 138 2340
imp 12981 89
all 12982
imp 12983 89
= 25 739
imp 12985 89
all 12986
imp 12987 89
imp 1632 4501
all 12989
all 12990
imp 12991 1751
imp 12992 89
imp 12993 89
imp 1170 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 2367
imp 12988 13003
all 13004
all 13005
imp 12984 13006
imp 12980 13007
imp 2407 13008
imp 2406 13009
= 739 2335
imp 4627 2106
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 1247
imp 13016 89
imp 13018 1261
imp 13019 89
imp 13017 13020
imp 13021 89
imp 1189 13022
imp 1632 13023
all 13024
all 13025
imp 13026 1751
imp 13027 89
imp 13028 89
imp 1170 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 2367
imp 2348 13038
all 13039
all 13040
imp 2344 13041
imp 2339 13042
imp 3611 13043
imp 13011 13044
all 13045
= 1190 1232
imp 4740 2075
= 4754 2088
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 4752 13053
imp 13054 89
imp 4748 13055
imp 13056 89
imp 13048 13057
imp 13058 89
imp 13059 2106
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 1247
imp 13064 89
imp 13066 1261
imp 13067 89
imp 13065 13068
imp 13069 89
imp 1189 13070
imp 1632 13071
all 13072
all 13073
imp 13074 1751
imp 13075 89
imp 13076 89
imp 1170 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 2367
imp 2348 13086
all 13087
all 13088
imp 2344 13089
imp 2339 13090
imp 13047 13091
imp 3716 13092
all 13093
all 13094
spec 2378 137 3314
spec 13095 122 13096
spec 13046 17 13097
spec 13010 5 13098
mp 2286 13099 3314
mp 2287 13100 3314
mp 2293 13101 3314
mp 2298 13102 3314
spec 12978 17 13103
spec 12948 1 13104
spec 102 17 3314
mp 12933 13105 13106
mp 2393 13107 3314
mp 2363 3314 3314
intro 13109
intro 13110
mp 12929 13108 13111
intro 13112
dne 13113
= 25 2288
imp 13115 89
all 13116
imp 13117 89
= 123 9980
imp 13119 89
all 13120
imp 13121 89
+ 9980 1
= 13123 5
imp 13124 89
all 13125
imp 13126 89
imp 13127 131
imp 13122 13128
imp 118 1585
imp 12971 13130
all 13131
spec 135 5 3314
spec 13132 854 13133
spec 13129 17 13134
= 25 17
imp 13136 89
all 13137
imp 13138 89
imp 131 131
imp 12933 13140
spec 13132 5 13133
spec 13141 854 13142
= 5 5
imp 424 131
spec 120 5 3314
spec 13145 5 13146
mp 13144 13147 5253
mp 13139 13143 13148
+ 2284 1
= 13150 2288
imp 13151 89
all 13152
imp 13153 89
= 25 2284
imp 13155 89
all 13156
imp 13157 89
= 123 2404
imp 13159 89
all 13160
imp 13161 89
= 9640 5
imp 13163 89
all 13164
imp 13165 89
imp 13166 131
imp 13162 13167
spec 13132 2334 13133
spec 13168 854 13169
= 2334 2334
spec 13156 5 3314
refl 2334
law 13173
mp 13171 13172 13174
intro 13175
mp 13158 13170 13176
= 2334 854
= 2284 1
imp 13179 13166
spec 120 2334 3314
spec 13180 854 13181
= 1 2288
= 2288 1
* 7582 5
= 9757 1
+ 1156 1156
= 9766 1
+ 5 1156
= 9769 25
spec 56 5 3314
refl 13189
law 13192
subst 13190 1156 5 13191 13193
+ 1 6123
= 9766 13195
refl 13187
law 13197
subst 13196 1156 5 13191 13198
subst 13188 13189 2334 13194 13199
spec 9784 5 9785
subst 13186 13187 2334 13200 13201
= 2288 7674
refl 854
law 13204
subst 13203 452 7582 7598 13205
subst 13184 13185 2334 13202 13206
subst 13183 854 2334 13207 13205
mp 13178 13182 13208
mp 13154 13177 13209
mp 13118 13149 13210
mp 13118 13135 13211
mp 2293 13212 3314
mp 1372 13114 13213
intro 13214
intro 13215
intro 13216
intro 13217
intro 13218
gen 13219
gen 13220
gen 13221
gen 13222
gen 13223
mp 2403 12927 13224
intro 13225
= 179 137
imp 13227 89
all 13228
imp 13229 89
imp 1802 2118
all 13231
all 13232
imp 13233 1822
imp 13234 89
imp 13235 89
imp 1170 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 647 2270
= 123 178
imp 13246 89
all 13247
imp 13248 89
imp 13249 353
imp 13250 89
imp 13245 13251
imp 13252 89
imp 13244 13253
imp 13230 13254
all 13255
imp 2370 13256
all 13257
= 2 122
imp 13259 89
all 13260
imp 13261 89
imp 1174 1747
all 13263
all 13264
imp 13265 2052
imp 13266 89
imp 13267 89
imp 1170 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
= 2 17
imp 13277 89
all 13278
imp 13279 89
imp 13280 201
= 25 0
imp 13282 89
all 13283
imp 13284 89
imp 13285 454
imp 13286 89
imp 13281 13287
imp 13288 89
imp 13276 13289
imp 13262 13290
all 13291
ind 2370
imp 1174 2118
all 13294
all 13295
imp 13296 2052
imp 13297 89
imp 13298 89
imp 1170 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 201
imp 3630 2024
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 1247
imp 13313 89
imp 13315 1261
imp 13316 89
imp 13314 13317
imp 13318 89
imp 1189 13319
imp 1174 13320
all 13321
all 13322
imp 13323 2052
imp 13324 89
imp 13325 89
imp 1170 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 201
all 13335
imp 3719 1994
= 3733 2006
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 3731 13342
imp 13343 89
imp 3727 13344
imp 13345 89
imp 13337 13346
imp 13347 89
imp 13348 2024
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 1247
imp 13353 89
imp 13355 1261
imp 13356 89
imp 13354 13357
imp 13358 89
imp 1189 13359
imp 1174 13360
all 13361
all 13362
imp 13363 2052
imp 13364 89
imp 13365 89
imp 1170 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 201
all 13375
all 13376
spec 2067 137 3314
spec 13377 122 13378
spec 13336 17 13379
spec 13308 1 13380
mp 13276 13381 3314
intro 13382
mp 13281 3314 13383
imp 1304 424
imp 131 13385
spec 224 5 3314
spec 13386 0 13387
mp 13285 13388 3314
spec 107 5 3314
mp 13280 13389 13390
subst 353 5 0 13391 5253
subst 114 0 5 13392 13382
intro 13393
mp 13286 13384 13394
intro 13395
intro 13396
intro 13397
gen 13398
mp 13292 13293 13399
imp 2072 3649
all 13401
all 13402
imp 13403 2137
imp 13404 89
imp 13405 89
imp 1170 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13002 89
all 13417
imp 13418 89
imp 1632 10038
all 13420
all 13421
imp 13422 1751
imp 13423 89
imp 13424 89
imp 1170 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
all 13436
imp 1632 10085
all 13438
all 13439
imp 13440 1751
imp 13441 89
imp 13442 89
imp 1170 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
all 13454
all 13455
spec 1877 381 3314
spec 13456 137 13457
spec 13437 122 13458
spec 13419 5 13459
= 402 137
imp 13461 89
all 13462
imp 13463 89
= 5 178
imp 13464 13465
= 138 253
imp 13467 89
all 13468
imp 13469 89
imp 13470 704
imp 13471 89
imp 13466 13472
imp 13473 89
imp 13464 89
= 402 122
imp 13476 89
all 13477
imp 13478 89
spec 191 17 3314
= 380 381
imp 13481 89
all 13482
imp 13483 89
imp 10276 1791
imp 13484 13485
= 2174 17
imp 13487 89
all 13488
imp 13489 89
imp 118 2178
imp 13490 13491
all 13492
spec 135 178 3314
spec 13493 122 13494
spec 13486 17 13495
mp 13464 13496 3314
imp 1792 1361
spec 905 17 3314
spec 13498 122 13499
mp 13475 13500 3314
mp 142 13497 13501
mp 13479 13480 13502
intro 13503
dne 13504
intro 13505
mp 13466 3314 13506
imp 12938 89
imp 12943 13508
= 123 381
imp 13510 89
all 13511
imp 13512 89
= 138 739
imp 13514 89
all 13515
imp 13516 89
imp 2454 4501
all 13518
all 13519
imp 13520 2473
imp 13521 89
imp 13522 89
imp 1170 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
= 138 381
imp 13532 89
all 13533
imp 13534 89
imp 13535 333
= 6999 137
imp 13537 89
all 13538
imp 13539 89
imp 13540 3139
imp 13541 89
imp 13536 13542
imp 13543 89
imp 13531 13544
imp 13517 13545
spec 13546 1 3314
= 123 253
imp 13548 89
all 13549
imp 13550 89
= 138 379
imp 13552 89
all 13553
imp 13554 89
imp 1791 1585
imp 13555 13556
= 6999 17
imp 13558 89
all 13559
imp 13560 89
imp 118 10276
imp 13561 13562
all 13563
spec 135 17 3314
spec 13564 178 13565
spec 13557 137 13566
spec 112 17 3314
mp 13551 13567 13568
mp 406 13569 3314
mp 13513 13547 13570
mp 13414 13571 3314
mp 12938 3314 3314
intro 13573
intro 13574
mp 13509 13572 13575
intro 13576
dne 13577
mp 142 13578 13501
* 739 253
= 1 13580
imp 1191 13581
* 1190 379
= 1205 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 1203 13588
imp 13589 89
imp 1199 13590
imp 13591 89
imp 13582 13592
imp 13593 89
imp 13594 1224
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13599 204
imp 13600 114
imp 13602 89
imp 13601 13603
imp 2238 3649
all 13605
all 13606
= 380 2244
imp 13608 89
all 13609
imp 13610 89
+ 2249 137
= 17 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
imp 13619 89
imp 13607 13620
imp 13621 89
imp 13622 89
imp 1170 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13520 2995
imp 13632 89
imp 13633 89
imp 1170 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
= 179 1729
imp 13643 89
all 13644
imp 13645 89
imp 13646 4501
all 13647
all 13648
* 3717 5
s 13650
= 402 13651
imp 13652 89
all 13653
imp 13654 89
* 1 13651
+ 13656 122
= 17 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13655 13662
imp 13663 89
imp 13664 89
imp 13649 13665
imp 13666 89
imp 13667 89
imp 1170 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
= 1 13583
imp 1992 13677
* 1195 382
= 2005 13679
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 2003 13684
imp 13685 89
imp 1999 13686
imp 13687 89
imp 13678 13688
imp 13689 89
imp 13690 2024
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 2270
imp 13695 89
imp 13697 454
imp 13698 89
imp 13696 13699
imp 13700 89
imp 13676 13701
imp 13642 13702
imp 3615 4646
all 13704
all 13705
= 380 3654
imp 13707 89
all 13708
imp 13709 89
+ 3659 137
= 17 13711
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 13710 13716
imp 13717 89
imp 13718 89
imp 13706 13719
imp 13720 89
imp 13721 89
imp 1170 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 8118 4646
all 13731
all 13732
* 8240 5
s 13734
= 402 13735
imp 13736 89
all 13737
imp 13738 89
* 1 13735
+ 13740 122
= 17 13741
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 13739 13746
imp 13747 89
imp 13748 89
imp 13733 13749
imp 13750 89
imp 13751 89
imp 1170 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
= 1 13679
imp 1702 13761
* 1671 1218
= 1716 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 1714 13768
imp 13769 89
imp 1710 13770
imp 13771 89
imp 13762 13772
imp 13773 89
imp 13774 1735
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 13779 2270
imp 13779 89
imp 13781 454
imp 13782 89
imp 13780 13783
imp 13784 89
imp 13760 13785
imp 13730 13786
all 13787
s 3723
+ 13789 1
= 13790 5
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 4766 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 1247
imp 13800 89
imp 13802 1261
imp 13803 89
imp 13801 13804
imp 13805 89
imp 1189 13806
imp 2072 13807
all 13808
all 13809
imp 13810 2215
imp 13811 89
imp 13812 89
imp 1170 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 2238 13807
all 13822
all 13823
imp 13824 2258
imp 13825 89
imp 13826 89
imp 1170 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
= 1 1717
imp 2073 13836
* 1706 379
= 2087 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 2085 13843
imp 13844 89
imp 2081 13845
imp 13846 89
imp 13837 13847
imp 13848 89
imp 13849 2106
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 13854 2270
imp 13854 89
imp 13856 454
imp 13857 89
imp 13855 13858
imp 13859 89
imp 13835 13860
imp 13821 13861
all 13862
all 13863
* 3813 178
= 1 13865
imp 4816 13866
* 4744 253
= 4828 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 4826 13873
imp 13874 89
imp 4822 13875
imp 13876 89
imp 13867 13877
imp 13878 89
imp 13879 2106
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 1247
imp 13884 89
imp 13886 1261
imp 13887 89
imp 13885 13888
imp 13889 89
imp 1189 13890
imp 2072 13891
all 13892
all 13893
imp 13894 2215
imp 13895 89
imp 13896 89
imp 1170 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 2238 13891
all 13906
all 13907
imp 13908 2258
imp 13909 89
imp 13910 89
imp 1170 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
= 1 2088
imp 3408 13920
* 2077 379
= 3420 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 3418 13927
imp 13928 89
imp 3414 13929
imp 13930 89
imp 13921 13931
imp 13932 89
imp 13933 2179
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 2270
imp 13938 89
imp 13940 454
imp 13941 89
imp 13939 13942
imp 13943 89
imp 13919 13944
imp 13905 13945
all 13946
all 13947
all 13948
= 4818 0
imp 13950 2075
v n17
= 226 13952
imp 13953 89
all 13954
imp 13955 89
= 7 13952
imp 13957 89
all 13958
imp 13959 89
* 13952 1
+ 13961 5
= 13962 2088
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
imp 13956 13969
imp 13970 89
imp 13951 13971
imp 13972 89
imp 13973 2106
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 1247
imp 13978 89
imp 13980 1261
imp 13981 89
imp 13979 13982
imp 13983 89
imp 1189 13984
imp 2072 13985
all 13986
all 13987
imp 13988 2215
imp 13989 89
imp 13990 89
imp 1170 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 2238 13985
all 14000
all 14001
imp 14002 2258
imp 14003 89
imp 14004 89
imp 1170 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 3719 2150
= 3733 2162
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 3731 14019
imp 14020 89
imp 3727 14021
imp 14022 89
imp 14014 14023
imp 14024 89
imp 14025 2179
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 2270
imp 14030 89
imp 14032 454
imp 14033 89
imp 14031 14034
imp 14035 89
imp 14013 14036
imp 13999 14037
all 14038
all 14039
all 14040
all 14041
spec 2282 739 3314
spec 14042 381 14043
spec 13949 137 14044
spec 13864 17 14045
spec 13788 1 14046
spec 13703 5 14047
mp 13414 14048 3314
mp 13631 14049 3314
mp 13602 3314 3314
intro 14051
intro 14052
mp 13604 14050 14053
intro 14054
dne 14055
imp 13599 13464
imp 13464 13599
imp 14058 89
imp 14057 14059
s 4899
= 6999 14061
imp 14062 89
all 14063
imp 14064 89
= 4900 381
imp 14066 89
all 14067
imp 14068 89
= 4934 739
imp 14070 89
all 14071
imp 14072 89
s 4933
= 10015 14074
imp 14075 89
all 14076
imp 14077 89
* 1190 6
= 1 14079
imp 1992 14080
= 2005 1703
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 2003 14086
imp 14087 89
imp 1999 14088
imp 14089 89
imp 14081 14090
imp 14091 89
imp 14092 2024
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 416
imp 416 14097
imp 14099 89
imp 14098 14100
imp 14101 89
imp 1774 14102
imp 14078 14103
imp 14073 14104
imp 3718 14105
imp 4012 14106
= 2289 1190
imp 14108 89
all 14109
imp 14110 89
= 8139 2294
imp 14112 89
all 14113
imp 14114 89
* 1195 6
= 1 14116
imp 1702 14117
= 1716 2074
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 1714 14123
imp 14124 89
imp 1710 14125
imp 14126 89
imp 14118 14127
imp 14128 89
imp 14129 1735
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 358
imp 358 14134
imp 14136 89
imp 14135 14137
imp 14138 89
imp 2159 14139
imp 14115 14140
imp 14111 14141
imp 8683 14142
imp 4114 14143
all 14144
* 1671 6
= 1 14146
imp 2073 14147
= 2087 3616
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 2085 14153
imp 14154 89
imp 2081 14155
imp 14156 89
imp 14148 14157
imp 14158 89
imp 14159 1792
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 358
imp 358 14164
imp 14166 89
imp 14165 14167
imp 14168 89
imp 275 14169
imp 2298 14170
imp 2293 14171
imp 8741 14172
imp 10060 14173
all 14174
all 14175
= 1706 2285
= 1706 940
imp 3408 2300
= 3420 2302
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 3418 14184
imp 14185 89
imp 3414 14186
imp 14187 89
imp 14179 14188
imp 14189 89
imp 14190 1792
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 358
imp 358 14195
imp 14197 89
imp 14196 14198
imp 14199 89
imp 275 14200
imp 2298 14201
imp 2293 14202
imp 14178 14203
imp 14177 14204
all 14205
all 14206
all 14207
spec 2332 739 3314
spec 14208 381 14209
spec 14176 137 14210
spec 14145 122 14211
spec 14107 17 14212
mp 3610 14213 3314
mp 3611 14214 3314
mp 14069 14215 3314
mp 14065 14216 3314
mp 406 14217 3314
mp 14057 3314 3314
intro 14219
intro 14220
mp 14060 14218 14221
intro 14222
dne 14223
mp 13599 14224 3314
mp 13464 3314 14225
intro 14226
mp 13600 14056 14227
subst 424 1 122 13579 14228
intro 14229
mp 13471 13507 14230
intro 14231
mp 13474 3314 14232
intro 14233
= 6 203
mp 12943 3314 3314
intro 14236
intro 14237
mp 13509 13572 14238
intro 14239
dne 14240
spec 13557 122 13566
mp 13551 14242 13568
mp 13464 14243 3314
mp 12942 14241 14244
subst 14235 1 17 14245 5221
mp 13601 3314 3314
intro 14247
intro 14248
mp 13604 14050 14249
intro 14250
dne 14251
mp 14058 3314 3314
intro 14253
intro 14254
mp 14060 14218 14255
intro 14256
dne 14257
mp 13464 14258 3314
mp 13599 14252 14259
subst 424 203 178 14246 14260
intro 14261
mp 13466 3314 14262
= 8 379
imp 14264 89
all 14265
imp 14266 89
imp 14267 6060
imp 1791 14268
spec 224 178 3314
spec 14269 122 14270
mp 13464 14271 3314
mp 13470 14272 3314
subst 5216 178 122 14273 14246
subst 424 203 122 14274 14260
intro 14275
mp 13471 14263 14276
intro 14277
mp 13474 3314 14278
intro 14279
mp 13475 14234 14280
intro 14281
dne 14282
mp 13474 3314 14283
intro 14284
gen 14285
mp 13416 13460 14286
intro 14287
dne 14288
intro 14289
intro 14290
gen 14291
intro 14292
gen 14293
mp 13258 13400 14294
intro 14295
intro 14296
intro 14297
intro 14298
gen 14299
gen 14300
gen 14301
gen 14302
mp 2379 13226 14303
intro 14304
* 452 6
+ 14306 1
= 14307 381
imp 14308 89
all 14309
s 14306
+ 14311 1
= 14312 381
imp 14313 89
all 14314
imp 14315 89
= 14307 14311
imp 14317 89
all 14318
imp 14319 89
* 452 178
+ 14321 1
s 14321
= 14322 14323
imp 14324 89
all 14325
imp 14326 89
+ 14323 1
= 14328 5
imp 14329 89
all 14330
imp 14331 89
= 14322 5
imp 14333 89
all 14334
imp 14335 89
imp 14332 14336
imp 14327 14337
* 452 253
+ 14339 1
= 14340 17
imp 14341 89
all 14342
imp 14343 89
= 14340 5
imp 14345 89
all 14346
imp 14347 89
imp 118 14348
imp 14344 14349
all 14350
* 452 203
s 14352
spec 135 14352 3314
spec 14351 14353 14354
spec 14338 137 14355
spec 112 14352 3314
mp 14320 14356 14357
s 9980
+ 14359 1
= 14360 381
imp 14361 89
all 14362
imp 14363 89
= 14312 14359
imp 14365 89
all 14366
imp 14367 89
= 14328 14061
imp 14369 89
all 14370
imp 14371 89
+ 14061 1
= 14373 5
imp 14374 89
all 14375
imp 14376 89
imp 14377 14332
imp 14372 14378
s 14339
+ 14380 1
= 14381 17
imp 14382 89
all 14383
imp 14384 89
= 14381 5
imp 14386 89
all 14387
imp 14388 89
imp 118 14389
imp 14385 14390
all 14391
spec 135 14353 3314
spec 14392 2294 14393
spec 14379 137 14394
= 14307 9980
imp 14396 89
all 14397
imp 14398 89
= 14328 6
imp 14400 89
all 14401
imp 14402 89
imp 14336 14403
spec 185 14352 3314
spec 14404 2288 14405
= 14322 854
imp 14407 89
all 14408
imp 14409 89
imp 196 14410
imp 1116 14411
= 2289 854
imp 14413 89
all 14414
imp 14415 89
imp 118 14416
imp 1116 14417
all 14418
= 2289 158
imp 14420 89
all 14421
imp 14422 89
imp 118 14423
imp 3061 14424
all 14425
all 14426
spec 167 452 3314
spec 14427 452 14428
spec 14419 203 14429
spec 14412 17 14430
spec 102 452 3314
mp 1116 14431 14432
mp 275 14433 3314
mp 14399 14406 14434
mp 14368 14395 14435
= 2294 137
= 14359 1
imp 14438 14377
spec 120 2294 3314
spec 14439 137 14440
refl 137
law 14442
subst 9497 137 2285 3314 14443
= 1 2405
= 2405 1
= 1 9628
s 10223
+ 2404 0
s 14449
= 14450 203
refl 14448
law 14452
subst 14451 10223 2284 10225 14453
addS 2284 0
law 14455
subst 9631 14448 2285 14454 14456
refl 9626
law 14458
subst 14447 9626 2285 14457 14459
subst 14446 9626 9623 9646 14460
refl 2285
law 14462
subst 14445 2285 9623 14461 14463
= 14359 203
refl 2294
law 14466
subst 14465 2288 2284 10232 14467
subst 14438 2285 9626 14460 14468
subst 14438 9626 9623 9646 14469
subst 14438 9623 2285 14464 14470
subst 14438 2285 137 14444 14471
mp 14437 14441 14472
mp 14364 14436 14473
mp 14316 14358 14474
= 1 2302
imp 2149 14476
= 2161 13580
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 2159 14482
imp 14483 89
imp 2155 14484
imp 14485 89
imp 14477 14486
imp 14487 89
imp 14488 2179
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
imp 14493 647
imp 647 14493
imp 14495 89
imp 14494 14496
imp 14497 89
= 14340 381
imp 14499 89
all 14500
imp 14501 89
s 14061
+ 14503 1
= 14504 14061
imp 14505 89
all 14506
imp 14507 89
spec 191 14359 3314
= 14340 14061
imp 14510 89
all 14511
imp 14512 89
= 14504 14339
imp 14514 89
all 14515
imp 14516 89
s 14074
+ 14518 1
* 452 379
= 14519 14520
imp 14521 89
all 14522
imp 14523 89
+ 14520 1
= 14525 5
imp 14526 89
all 14527
imp 14528 89
= 14519 5
imp 14530 89
all 14531
imp 14532 89
imp 14529 14533
imp 14524 14534
* 452 739
s 14536
s 14537
+ 14538 1
= 14539 17
imp 14540 89
all 14541
imp 14542 89
= 14539 5
imp 14544 89
all 14545
imp 14546 89
imp 118 14547
imp 14543 14548
all 14549
s 14359
spec 135 14551 3314
spec 14550 14321 14552
spec 14535 14359 14553
= 14504 14503
imp 14555 89
all 14556
imp 14557 89
= 14519 14518
imp 14559 89
all 14560
imp 14561 89
imp 14533 14533
imp 14562 14563
spec 14550 14551 14552
spec 14564 14321 14565
= 14551 14551
= 14503 1
imp 14568 14533
spec 120 14551 3314
spec 14569 14551 14570
refl 14551
law 14572
mp 14567 14571 14573
mp 14558 14566 14574
+ 14551 1
= 14576 14339
imp 14577 89
all 14578
imp 14579 89
= 14504 14551
imp 14581 89
all 14582
imp 14583 89
= 14519 14503
imp 14585 89
all 14586
imp 14587 89
= 14504 5
imp 14589 89
all 14590
imp 14591 89
imp 14592 14533
imp 14588 14593
s 2294
spec 14550 14595 14552
spec 14594 14321 14596
= 14373 14359
imp 14598 89
all 14599
imp 14600 89
+ 14074 1
= 14602 5
imp 14603 89
all 14604
imp 14605 89
= 14519 6
imp 14607 89
all 14608
imp 14609 89
imp 14606 14610
spec 185 14359 3314
spec 14611 2294 14612
= 4900 9980
imp 14614 89
all 14615
imp 14616 89
= 4934 5
imp 14618 89
all 14619
imp 14620 89
= 14602 6
imp 14622 89
all 14623
imp 14624 89
imp 14621 14625
spec 185 9980 3314
spec 14626 2288 14627
= 4934 854
imp 14629 89
all 14630
imp 14631 89
imp 10276 14632
imp 1116 14633
spec 14419 122 14429
spec 14634 17 14635
mp 1116 14636 14432
mp 142 14637 13501
mp 14617 14628 14638
mp 14601 14613 14639
mp 14584 14597 14640
= 14595 14321
= 14551 1
imp 14643 14592
spec 120 14595 3314
spec 14644 14321 14645
= 1 14339
= 14339 1
* 7582 3156
* 7582 10679
= 14650 1
+ 3156 3156
+ 10679 10679
= 14653 1
+ 10679 1
= 14655 9577
spec 6311 17 6312
spec 14656 3156 14657
subst 14654 10690 10642 10696 14658
* 51 3156
+ 14660 14660
* 51 10679
+ 14662 14662
= 14663 1
+ 3156 14660
+ 10679 14662
= 14666 14655
= 14662 1
+ 895 6123
+ 895 6110
= 14670 1
+ 51 6123
+ 51 6110
= 14673 226
refl 14672
law 14675
subst 14674 6123 17 9772 14676
= 14670 9776
refl 14669
law 14679
subst 14678 895 51 6442 14680
subst 14671 14672 3156 14677 14681
spec 6447 17 6453
subst 14668 14669 3156 14682 14683
refl 14665
law 14685
subst 14667 14660 3156 14684 14686
+ 1 14662
= 14663 14688
refl 14661
law 14690
subst 14689 14660 3156 14684 14691
subst 14664 14665 14652 14687 14692
spec 9784 3156 9785
subst 14651 14661 14652 14693 14694
subst 14651 14652 10642 14659 14695
* 7582 178
* 7582 253
= 14698 9782
refl 14697
law 14700
subst 14699 178 3156 6084 14701
* 1 253
= 14339 14703
refl 14321
law 14705
subst 14704 452 7582 7598 14706
subst 14648 14697 14649 14702 14707
subst 14648 14649 10642 14696 14708
subst 14647 14321 10642 14709 14706
+ 9623 51
+ 10645 51
= 14712 1
+ 51 9626
+ 51 9628
= 14715 226
refl 14714
law 14717
subst 14716 9626 9623 9646 14718
spec 11262 51 11263
subst 14713 14714 10642 14719 14720
s 9623
= 1 14712
+ 9623 0
s 14724
+ 10645 0
s 14726
= 14727 203
add0 9623
law 14729
refl 14725
law 14731
subst 14728 14724 9623 14730 14732
addS 9623 0
law 14734
subst 14713 14725 14722 14733 14735
refl 14711
law 14737
subst 14723 14711 14722 14736 14738
= 14551 203
refl 14595
law 14741
subst 14740 2294 9623 14470 14742
subst 14643 14722 14711 14739 14743
subst 14643 14711 10642 14721 14744
subst 14643 10642 14321 14710 14745
mp 14642 14646 14746
mp 14580 14641 14747
mp 14517 14575 14748
mp 14517 14554 14749
= 14525 739
imp 14751 89
all 14752
imp 14753 89
imp 10287 14529
imp 14754 14755
* 452 382
+ 14757 1
= 14758 17
imp 14759 89
all 14760
imp 14761 89
= 14758 5
imp 14763 89
all 14764
imp 14765 89
imp 118 14766
imp 14762 14767
all 14768
spec 135 14321 3314
spec 14769 137 14770
spec 14756 14359 14771
mp 14502 14772 3314
mp 14065 14773 3314
mp 14513 14750 14774
mp 14508 14509 14775
intro 14776
dne 14777
intro 14778
= 2019 1190
imp 14780 89
all 14781
imp 14782 89
spec 191 739 3314
+ 382 382
+ 14785 1
= 14786 1190
imp 14787 89
all 14788
imp 14789 89
= 2019 14785
imp 14791 89
all 14792
imp 14793 89
+ 1218 1218
= 1730 14795
imp 14796 89
all 14797
imp 14798 89
+ 14795 1
= 14800 5
imp 14801 89
all 14802
imp 14803 89
imp 14804 1734
imp 14799 14805
= 2101 17
imp 14807 89
all 14808
imp 14809 89
imp 118 2105
imp 14810 14811
all 14812
+ 379 379
spec 135 1218 3314
spec 14813 14814 14815
spec 14806 739 14816
= 1218 14814
= 2018 1
imp 14819 1734
spec 120 1218 3314
spec 14820 14814 14821
= 203 14785
refl 739
law 14824
subst 3920 739 3609 3314 14825
s 4011
= 14827 1
+ 51 3608
+ 51 14829
= 1 14785
= 14785 1
+ 51 137
+ 14833 14833
+ 51 381
+ 14835 14835
= 14836 1
+ 137 14833
+ 51 14838
+ 381 14835
+ 51 14840
= 14841 226
+ 381 226
+ 51 6999
= 14843 14844
+ 739 8
+ 5 10015
= 14846 14847
all 14848
spec 34 137 3314
spec 14849 51 14850
spec 14845 137 14851
refl 14839
law 14853
subst 14842 14838 14829 14852 14854
+ 14835 1
= 14856 14844
spec 6311 137 6312
spec 14857 14833 14858
subst 14837 14839 14830 14855 14859
+ 14833 379
+ 14835 382
= 14862 14856
= 382 1
+ 137 51
spec 7001 51 7002
+ 381 51
= 1 14867
= 14867 1
+ 137 0
s 14870
+ 381 0
s 14872
= 14873 203
add0 137
law 14875
refl 14871
law 14877
subst 14874 14870 137 14876 14878
addS 137 0
law 14880
subst 14869 14871 379 14879 14881
refl 14865
law 14883
subst 14868 14865 379 14882 14884
subst 14864 14865 14833 14866 14885
refl 14861
law 14887
subst 14863 379 14833 14886 14888
+ 1 382
= 14785 14890
refl 14814
law 14892
subst 14891 379 14833 14886 14893
subst 14832 14861 14834 14889 14894
subst 14832 14834 14830 14860 14895
subst 14831 14814 14830 14896 14893
+ 14829 51
+ 51 4010
+ 14899 51
= 14900 1
+ 3608 51
+ 51 14902
+ 4010 51
+ 51 14904
= 14905 226
= 14904 1
+ 137 14865
+ 381 14867
= 14909 6999
refl 14908
law 14911
subst 14910 14865 14833 14866 14912
+ 4010 1
+ 381 6999
= 14914 14915
+ 739 5
+ 14917 1
= 14918 14846
all 14919
spec 23 137 3314
spec 14920 137 14921
spec 14916 51 14922
subst 14907 14908 14838 14913 14923
subst 14907 14838 14829 14852 14924
refl 14903
law 14926
subst 14906 14902 14829 14925 14927
+ 14899 1
+ 51 14914
= 14929 14930
spec 6311 3608 6312
spec 14931 51 14932
subst 14901 14903 14830 14928 14933
s 14829
= 1 14900
+ 14829 0
s 14937
+ 14899 0
s 14939
= 14940 203
add0 14829
law 14942
refl 14938
law 14944
subst 14941 14937 14829 14943 14945
addS 14829 0
law 14947
subst 14901 14938 14935 14946 14948
refl 14898
law 14950
subst 14936 14898 14935 14949 14951
= 14827 203
= 4011 1
= 1 14904
+ 3608 0
s 14956
+ 4010 0
s 14958
= 14959 203
add0 3608
law 14961
refl 14957
law 14963
subst 14960 14956 3608 14962 14964
addS 3608 0
law 14966
subst 14907 14957 3609 14965 14967
refl 14902
law 14969
subst 14955 14902 3609 14968 14970
subst 14954 14902 14829 14925 14971
s 3609
refl 14973
law 14974
subst 14953 3609 14829 14972 14975
subst 14828 14935 14898 14952 14976
subst 14828 14898 14830 14934 14977
subst 14828 14830 14814 14897 14978
subst 14823 3609 739 14826 14979
mp 14818 14822 14980
mp 14794 14817 14981
+ 14339 17
+ 14983 1
= 14984 1190
imp 14985 89
all 14986
imp 14987 89
= 14786 14983
imp 14989 89
all 14990
imp 14991 89
+ 14520 122
= 14800 14993
imp 14994 89
all 14995
imp 14996 89
+ 14993 1
= 14998 5
imp 14999 89
all 15000
imp 15001 89
imp 15002 14804
imp 14997 15003
+ 2018 2018
+ 15005 1
= 15006 17
imp 15007 89
all 15008
imp 15009 89
= 15006 5
imp 15011 89
all 15012
imp 15013 89
imp 118 15014
imp 15010 15015
all 15016
+ 14321 5
spec 135 14814 3314
spec 15017 15018 15019
spec 15004 739 15020
= 2174 14339
imp 15022 89
all 15023
imp 15024 89
= 1219 14520
imp 15026 89
all 15027
imp 15028 89
+ 14520 5
= 14800 15030
imp 15031 89
all 15032
imp 15033 89
imp 1223 15034
imp 15029 15035
= 2019 14757
imp 15037 89
all 15038
imp 15039 89
+ 2018 17
+ 15041 1
+ 14757 5
= 15042 15043
imp 15044 89
all 15045
imp 15046 89
imp 118 15047
imp 15040 15048
all 15049
= 1730 122
imp 15051 89
all 15052
imp 15053 89
+ 1729 17
+ 15055 1
= 15056 145
imp 15057 89
all 15058
imp 15059 89
imp 118 15060
imp 15054 15061
all 15062
all 15063
spec 154 379 3314
spec 15064 14321 15065
spec 15050 379 15066
spec 15036 5 15067
imp 14502 89
imp 14529 89
= 7 14520
imp 15071 89
all 15072
imp 15073 89
imp 15070 15074
spec 377 14321 3314
spec 15075 137 15076
mp 15069 15077 3314
mp 15025 15068 15078
mp 13490 15079 3314
mp 14992 15021 15080
= 15018 739
= 14983 1
imp 15083 15002
spec 120 15018 3314
spec 15084 739 15085
mp 15082 15086 3314
mp 14988 15081 15087
mp 14790 14982 15088
mp 14783 14784 15089
intro 15090
dne 15091
intro 15092
= 5 2302
imp 2149 15094
+ 2160 17
= 15096 13580
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 2072 15101
imp 15102 89
imp 2155 15103
imp 15104 89
imp 15095 15105
imp 15106 89
= 5 13580
imp 1191 15108
+ 1204 17
= 15110 13583
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 2454 15115
imp 15116 89
imp 1199 15117
imp 15118 89
imp 15109 15119
imp 15120 89
imp 13594 114
imp 15121 15122
= 5 13583
imp 1992 15124
+ 2004 17
= 15126 13679
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 3615 15131
imp 15132 89
imp 1999 15133
imp 15134 89
imp 15125 15135
imp 15136 89
imp 13690 114
imp 15137 15138
all 15139
= 5 13679
imp 290 15141
= 764 13763
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 647 15147
imp 15148 89
imp 296 15149
imp 15150 89
imp 15142 15151
imp 15152 89
imp 290 13761
= 336 13763
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 275 15159
imp 15160 89
imp 296 15161
imp 15162 89
imp 15154 15163
imp 15164 89
imp 15165 114
imp 15153 15166
all 15167
all 15168
spec 780 2302 3314
spec 15169 739 15170
spec 15140 1 15171
spec 15123 5 15172
mp 14488 15173 3314
+ 5974 5
= 15175 2302
imp 15176 89
imp 2072 15177
imp 15178 89
+ 7114 1
= 15180 13580
imp 15181 89
imp 1203 15182
imp 15183 89
imp 15184 13594
+ 2888 1
= 15186 13583
imp 15187 89
imp 2003 15188
imp 15189 89
imp 15190 13690
all 15191
= 276 13679
imp 15193 89
imp 275 15194
imp 15195 89
imp 15196 15165
all 15197
all 15198
spec 351 2302 3314
spec 15199 739 15200
spec 15192 17 15201
spec 15185 5 15202
+ 6 2294
= 15204 739
spec 2070 2294 3314
+ 178 14359
= 15207 1
+ 5 2284
+ 51 15209
+ 51 15210
= 1 14983
+ 10642 5
+ 10646 17
= 15214 1
+ 9623 5
+ 51 15216
+ 10645 17
+ 51 15218
= 15219 226
= 15218 1
+ 2284 5
+ 51 15222
+ 2404 17
+ 51 15224
= 15225 226
= 15224 1
+ 5 17
+ 17 15228
+ 122 25
+ 17 123
= 15230 15231
spec 6901 5 6902
spec 15232 17 15233
+ 17 18
+ 122 607
= 15236 123
spec 6063 5 6064
refl 15235
law 15239
subst 15237 18 15228 15238 15240
spec 9642 5 9643
subst 15227 15235 15229 15241 15242
subst 15227 15229 15209 15234 15243
refl 15223
law 15245
subst 15226 15222 15209 15244 15246
spec 11262 5 11263
subst 15221 15223 15210 15247 15248
refl 15217
law 15250
subst 15220 15216 15210 15249 15251
+ 10646 1
+ 51 11260
= 15253 15254
spec 6311 9623 6312
spec 15255 5 15256
subst 15215 15217 15211 15252 15257
= 14983 42
refl 15018
law 15260
subst 15259 14321 10642 14709 15261
subst 15083 15213 15211 15258 15262
subst 15212 15018 15211 15263 15261
+ 6251 9623
+ 3156 10645
= 15266 1
+ 5 9623
+ 51 15268
+ 17 10645
+ 51 15270
= 15271 226
+ 17 226
+ 51 25
= 15273 15274
+ 122 8
+ 5 123
= 15276 15277
all 15278
spec 34 5 3314
spec 15279 51 15280
spec 15275 2284 15281
refl 15269
law 15283
subst 15272 15268 15210 15282 15284
+ 3156 1
= 15286 15274
spec 6311 5 6312
spec 15287 9623 15288
subst 15267 15269 15211 15285 15289
+ 6251 2294
+ 3156 14359
= 15292 15286
refl 15291
law 15294
subst 15293 2294 9623 14470 15295
+ 1 14359
= 15207 15297
= 178 1
= 25 42
spec 15 5 3314
spec 15300 51 15301
= 1 6059
= 6059 1
= 6071 203
add0 5
law 15306
refl 6340
law 15308
subst 15305 6339 5 15307 15309
addS 5 0
law 15311
subst 15304 6340 6 15310 15312
refl 2802
law 15314
subst 15303 2802 6 15313 15315
subst 15299 2802 6251 15302 15316
refl 15204
law 15318
subst 15298 6 6251 15317 15319
subst 15208 15291 15265 15296 15320
subst 15208 15265 15211 15290 15321
subst 15208 15211 15018 15264 15322
subst 15208 15018 739 3314 15323
mp 15205 15206 15324
intro 15325
mp 2072 3314 15326
+ 2302 14321
+ 15175 14321
= 15328 15329
+ 13580 1
+ 7114 17
+ 15332 1
= 15331 15333
= 13580 15332
imp 15334 15335
+ 13583 1
= 15337 8
= 13583 5
imp 15338 15339
all 15340
spec 40 2302 3314
spec 15341 15175 15342
spec 15336 14321 15343
+ 13580 14339
= 15345 1
+ 381 452
* 15347 178
+ 739 452
* 15349 253
= 15350 1
= 1206 1
+ 5974 739
+ 2716 1
+ 2716 17
+ 15355 14339
= 15354 15356
subst 15212 15018 739 3314 15261
subst 3920 739 15018 15358 14825
* 14983 122
+ 15360 14983
= 15361 1
+ 1058 1058
+ 17 15363
+ 17 15364
+ 17 15365
+ 17 15366
+ 7856 15367
+ 5 15368
+ 51 15369
+ 51 15370
* 15018 17
+ 15372 5
+ 15373 14321
+ 15360 17
+ 15375 14339
= 1 15376
= 15376 1
+ 7856 15365
+ 5 15379
+ 15380 10642
+ 5952 5952
+ 122 15382
+ 122 15383
+ 7657 15384
+ 17 15385
+ 15386 10646
= 15387 1
+ 51 15368
+ 51 15389
+ 5 15390
+ 122 15384
+ 122 15392
+ 7657 15393
+ 51 15394
+ 51 15395
+ 17 15396
= 15397 1
+ 5 15389
+ 51 15399
+ 17 15395
+ 51 15401
= 15402 226
spec 15275 15368 15281
refl 15400
law 15405
subst 15403 15399 15370 15404 15406
spec 15275 15389 15281
subst 15398 15400 15371 15407 15408
+ 15379 10642
+ 5 15410
+ 15385 10646
+ 17 15412
= 15413 25
= 15412 1
+ 51 15367
+ 51 15416
+ 7856 15417
+ 51 15393
+ 51 15419
+ 7657 15420
= 15421 1
+ 7856 15416
+ 51 15423
+ 7657 15419
+ 51 15425
= 15426 226
+ 7657 226
+ 7657 1
+ 51 15429
= 15428 15430
+ 7664 8
+ 5 7665
= 15432 15433
all 15434
spec 34 7856 3314
spec 15435 51 15436
spec 15431 15367 15437
refl 15424
law 15439
subst 15427 15423 15389 15438 15440
spec 15431 15416 15437
subst 15422 15424 15390 15441 15442
+ 15365 10642
+ 7856 15444
+ 15384 10646
+ 7657 15446
= 15447 15429
= 15446 1
+ 51 15366
+ 51 15450
+ 17 15451
+ 51 15392
+ 51 15453
+ 122 15454
= 15455 1
+ 17 15450
+ 51 15457
+ 122 15453
+ 51 15459
= 15460 226
spec 9578 15366 9579
refl 15458
law 15463
subst 15461 15457 15416 15462 15464
spec 9578 15450 9579
subst 15456 15458 15417 15465 15466
+ 15364 10642
+ 17 15468
+ 15383 10646
+ 122 15470
= 15471 123
= 15470 1
+ 51 15365
+ 51 15474
+ 17 15475
+ 51 15384
+ 51 15477
+ 122 15478
= 15479 1
+ 17 15474
+ 51 15481
+ 122 15477
+ 51 15483
= 15484 226
spec 9578 15365 9579
refl 15482
law 15487
subst 15485 15481 15450 15486 15488
spec 9578 15474 9579
subst 15480 15482 15451 15489 15490
+ 15363 10642
+ 17 15492
+ 15382 10646
+ 122 15494
= 15495 123
= 15494 1
+ 17 1058
+ 17 15498
+ 51 15499
+ 51 15500
+ 1058 15501
+ 122 5952
+ 122 15503
+ 51 15504
+ 51 15505
+ 5952 15506
= 15507 1
+ 1058 15500
+ 51 15509
+ 5952 15505
+ 51 15511
= 15512 226
= 15511 1
+ 1058 15499
+ 51 15515
+ 5952 15504
+ 51 15517
= 15518 226
= 15517 1
+ 1058 15498
+ 17 15521
+ 5952 15503
+ 122 15523
= 15524 123
+ 5952 123
+ 5952 1
+ 122 15527
= 15526 15528
* 137 137
+ 15530 8
+ 15530 1
+ 5 15532
= 15531 15533
all 15534
spec 34 1058 3314
spec 15535 17 15536
spec 15529 1058 15537
refl 15522
law 15539
subst 15525 15521 15364 15538 15540
spec 15529 15498 15537
subst 15520 15522 15365 15541 15542
refl 15516
law 15544
subst 15519 15515 15365 15543 15545
+ 5952 226
+ 51 15527
= 15547 15548
spec 15535 51 15536
spec 15549 15499 15550
subst 15514 15516 15474 15546 15551
refl 15510
law 15553
subst 15513 15509 15474 15552 15554
spec 15549 15500 15550
subst 15508 15510 15475 15555 15556
+ 1058 10642
+ 1058 15558
+ 5952 10646
+ 5952 15560
= 15561 15527
= 15560 1
+ 1058 9623
+ 51 15564
+ 5952 10645
+ 51 15566
= 15567 226
= 15566 1
+ 1058 2284
+ 51 15570
+ 5952 2404
+ 51 15572
= 15573 226
= 15572 1
+ 1058 17
+ 17 15576
+ 5952 122
+ 122 15578
= 15579 123
+ 1 5952
= 15527 15581
spec 15 1058 3314
spec 15582 17 15583
refl 15577
law 15585
subst 15580 15576 15498 15584 15586
spec 15529 17 15537
subst 15575 15577 15499 15587 15588
refl 15571
law 15590
subst 15574 15570 15499 15589 15591
spec 15549 2284 15550
subst 15569 15571 15500 15592 15593
refl 15565
law 15595
subst 15568 15564 15500 15594 15596
spec 15549 9623 15550
subst 15563 15565 15501 15597 15598
refl 15559
law 15600
subst 15562 15558 15501 15599 15601
+ 15382 1
+ 5952 15527
= 15603 15604
+ 15530 5
+ 15606 1
= 15607 15531
all 15608
spec 23 1058 3314
spec 15609 1058 15610
spec 15605 10642 15611
subst 15497 15559 15502 15602 15612
subst 15497 15502 15475 15557 15613
refl 15493
law 15615
subst 15496 15492 15475 15614 15616
+ 15383 1
+ 122 15603
= 15618 15619
spec 6923 15363 6924
spec 15620 10642 15621
subst 15473 15493 15476 15617 15622
subst 15473 15476 15451 15491 15623
refl 15469
law 15625
subst 15472 15468 15451 15624 15626
+ 15384 1
+ 122 15618
= 15628 15629
spec 6923 15364 6924
spec 15630 10642 15631
subst 15449 15469 15452 15627 15632
subst 15449 15452 15417 15467 15633
refl 15445
law 15635
subst 15448 15444 15417 15634 15636
+ 15385 1
+ 7657 15628
= 15638 15639
+ 7664 5
+ 15641 1
= 15642 15432
all 15643
spec 23 7856 3314
spec 15644 15365 15645
spec 15640 10642 15646
subst 15415 15445 15418 15637 15647
subst 15415 15418 15390 15443 15648
refl 15411
law 15650
subst 15414 15410 15390 15649 15651
+ 15386 1
+ 17 15638
= 15653 15654
= 169 15276
all 15656
spec 23 5 3314
spec 15657 15379 15658
spec 15655 10642 15659
subst 15388 15411 15391 15652 15660
subst 15388 15391 15371 15409 15661
+ 15380 14321
+ 15386 14339
= 15664 15653
refl 15663
law 15666
subst 15665 14321 10642 14709 15667
+ 1 14339
= 15376 15669
= 15375 1
+ 15379 5
+ 15385 17
= 15673 1
+ 5 15365
+ 7856 15675
+ 7657 25
+ 17 15429
= 15677 15678
spec 15435 5 15436
spec 15679 15365 15680
+ 15365 5
+ 7856 15682
+ 15384 17
+ 7657 15684
= 15685 15429
= 15684 1
+ 5 15364
+ 17 15688
spec 15232 15364 15233
+ 15364 5
+ 17 15691
+ 15383 17
+ 122 15693
= 15694 123
= 15693 1
+ 5 15363
+ 17 15697
spec 15232 15363 15233
+ 15363 5
+ 17 15700
+ 15382 17
+ 122 15702
= 15703 123
= 15702 1
+ 5 1058
+ 1058 15706
+ 5952 25
+ 17 15527
= 15708 15709
spec 15535 5 15536
spec 15710 1058 15711
+ 1058 5
+ 1058 15713
+ 5952 17
+ 5952 15715
= 15716 15527
spec 15582 5 15583
refl 15714
law 15719
subst 15717 15713 15706 15718 15720
spec 15605 5 15611
subst 15705 15714 15707 15721 15722
subst 15705 15707 15697 15712 15723
refl 15701
law 15725
subst 15704 15700 15697 15724 15726
spec 15620 5 15621
subst 15696 15701 15698 15727 15728
subst 15696 15698 15688 15699 15729
refl 15692
law 15731
subst 15695 15691 15688 15730 15732
spec 15630 5 15631
subst 15687 15692 15689 15733 15734
subst 15687 15689 15675 15690 15735
refl 15683
law 15737
subst 15686 15682 15675 15736 15738
spec 15640 5 15646
subst 15674 15683 15676 15739 15740
subst 15674 15676 15380 15681 15741
= 15375 42
= 15360 1
* 15211 17
+ 17 2404
+ 51 15746
+ 51 15747
* 15748 122
= 15749 1
+ 7856 15364
+ 17 15751
+ 122 15429
+ 7657 123
= 15753 15754
spec 6901 7856 6902
spec 15755 15364 15756
* 15210 17
+ 6123 15758
* 15747 122
+ 6110 15760
= 15761 1
+ 17 15758
+ 122 15760
= 15764 123
= 15760 1
+ 7856 15363
+ 17 15767
spec 15755 15363 15756
* 15209 17
+ 6123 15770
* 15746 122
+ 6110 15772
= 15773 1
+ 17 15770
+ 122 15772
= 15776 123
= 15772 1
* 2284 17
+ 7856 15779
* 2404 122
+ 7657 15781
= 15782 15429
* 2404 1
+ 335 335
= 15784 15785
* 6920 1
+ 538 59
= 15787 15788
all 15789
spec 80 17 3314
spec 15790 17 15791
spec 15786 17 15792
refl 15780
law 15794
subst 15783 15779 15363 15793 15795
* 15746 1
+ 70 15784
= 15797 15798
* 145 1
+ 335 59
= 15800 15801
all 15802
spec 80 5 3314
spec 15803 2284 15804
spec 15799 17 15805
subst 15778 15780 15767 15796 15806
refl 15775
law 15808
subst 15777 15770 15767 15807 15809
+ 1 15772
= 15773 15811
refl 15771
law 15813
subst 15812 6123 17 9772 15814
subst 15774 15775 15768 15810 15815
* 15747 1
+ 55 15797
= 15817 15818
spec 6275 15209 6276
spec 15819 17 15820
subst 15766 15771 15768 15816 15821
subst 15766 15768 15751 15769 15822
refl 15763
law 15824
subst 15765 15758 15751 15823 15825
+ 1 15760
= 15761 15827
refl 15759
law 15829
subst 15828 6123 17 9772 15830
subst 15762 15763 15752 15826 15831
* 15748 1
+ 55 15817
= 15833 15834
spec 6275 15210 6276
spec 15835 17 15836
subst 15750 15759 15752 15832 15837
subst 15750 15752 15379 15757 15838
= 15360 2716
refl 15372
law 15841
subst 15840 15018 15211 15263 15842
subst 15744 15745 15379 15839 15843
refl 15373
law 15845
subst 15743 15372 15379 15844 15846
subst 15671 15672 15380 15742 15847
refl 15374
law 15849
subst 15670 15373 15380 15848 15850
subst 15378 15663 15381 15668 15851
subst 15378 15381 15371 15662 15852
subst 15377 15374 15371 15853 15850
+ 15379 15211
+ 15385 15748
= 15856 1
+ 5 15367
+ 51 15858
+ 51 15859
+ 7856 15860
+ 17 15393
+ 51 15862
+ 51 15863
+ 7657 15864
= 15865 1
+ 7856 15859
+ 51 15867
+ 7657 15863
+ 51 15869
= 15870 226
= 15869 1
+ 7856 15858
+ 51 15873
+ 7657 15862
+ 51 15875
= 15876 226
spec 15679 15367 15680
refl 15874
law 15879
subst 15877 15873 15369 15878 15880
spec 15431 15858 15437
subst 15872 15874 15370 15881 15882
refl 15868
law 15884
subst 15871 15867 15370 15883 15885
spec 15431 15859 15437
subst 15866 15868 15371 15886 15887
+ 15365 15211
+ 7856 15889
+ 15384 15748
+ 7657 15891
= 15892 15429
= 15891 1
+ 5 15366
+ 51 15895
+ 51 15896
+ 17 15897
+ 17 15392
+ 51 15899
+ 51 15900
+ 122 15901
= 15902 1
+ 17 15896
+ 51 15904
+ 122 15900
+ 51 15906
= 15907 226
= 15906 1
+ 17 15895
+ 51 15910
+ 122 15899
+ 51 15912
= 15913 226
spec 15232 15366 15233
refl 15911
law 15916
subst 15914 15910 15858 15915 15917
spec 9578 15895 9579
subst 15909 15911 15859 15918 15919
refl 15905
law 15921
subst 15908 15904 15859 15920 15922
spec 9578 15896 9579
subst 15903 15905 15860 15923 15924
+ 15364 15211
+ 17 15926
+ 15383 15748
+ 122 15928
= 15929 123
= 15928 1
+ 51 15675
+ 51 15932
+ 17 15933
+ 17 15384
+ 51 15935
+ 51 15936
+ 122 15937
= 15938 1
+ 17 15932
+ 51 15940
+ 122 15936
+ 51 15942
= 15943 226
= 15942 1
+ 17 15675
+ 51 15946
+ 122 15935
+ 51 15948
= 15949 226
spec 15232 15365 15233
refl 15947
law 15952
subst 15950 15946 15895 15951 15953
spec 9578 15675 9579
subst 15945 15947 15896 15954 15955
refl 15941
law 15957
subst 15944 15940 15896 15956 15958
spec 9578 15932 9579
subst 15939 15941 15897 15959 15960
+ 15363 15211
+ 17 15962
+ 15382 15748
+ 122 15964
= 15965 123
= 15964 1
+ 5 15499
+ 51 15968
+ 51 15969
+ 1058 15970
+ 17 15504
+ 51 15972
+ 51 15973
+ 5952 15974
= 15975 1
+ 1058 15969
+ 51 15977
+ 5952 15973
+ 51 15979
= 15980 226
= 15979 1
+ 1058 15968
+ 51 15983
+ 5952 15972
+ 51 15985
= 15986 226
= 15985 1
+ 5 15515
+ 17 15517
= 15990 25
refl 15989
law 15992
subst 15991 15515 15365 15543 15993
spec 15710 15499 15711
subst 15988 15989 15675 15994 15995
refl 15984
law 15997
subst 15987 15983 15675 15996 15998
spec 15549 15968 15550
subst 15982 15984 15932 15999 16000
refl 15978
law 16002
subst 15981 15977 15932 16001 16003
spec 15549 15969 15550
subst 15976 15978 15933 16004 16005
+ 1058 15211
+ 1058 16007
+ 5952 15748
+ 5952 16009
= 16010 15527
= 16009 1
+ 1058 15210
+ 51 16013
+ 5952 15747
+ 51 16015
= 16016 226
= 16015 1
+ 1058 15209
+ 51 16019
+ 5952 15746
+ 51 16021
= 16022 226
= 16021 1
+ 5 15570
+ 17 15572
= 16026 25
refl 16025
law 16028
subst 16027 15570 15499 15589 16029
spec 15710 2284 15711
subst 16024 16025 15968 16030 16031
refl 16020
law 16033
subst 16023 16019 15968 16032 16034
spec 15549 15209 15550
subst 16018 16020 15969 16035 16036
refl 16014
law 16038
subst 16017 16013 15969 16037 16039
spec 15549 15210 15550
subst 16012 16014 15970 16040 16041
refl 16008
law 16043
subst 16011 16007 15970 16042 16044
spec 15605 15211 15611
subst 15967 16008 15971 16045 16046
subst 15967 15971 15933 16006 16047
refl 15963
law 16049
subst 15966 15962 15933 16048 16050
spec 15620 15211 15621
subst 15931 15963 15934 16051 16052
subst 15931 15934 15897 15961 16053
refl 15927
law 16055
subst 15930 15926 15897 16054 16056
spec 15630 15211 15631
subst 15894 15927 15898 16057 16058
subst 15894 15898 15860 15925 16059
refl 15890
law 16061
subst 15893 15889 15860 16060 16062
spec 15640 15211 15646
subst 15857 15890 15861 16063 16064
subst 15857 15861 15371 15888 16065
+ 15379 15018
+ 15385 14983
= 16068 15638
refl 16067
law 16070
subst 16069 15018 15211 15263 16071
+ 1 14983
= 15361 16073
+ 15372 15018
refl 16075
law 16076
subst 16074 15372 15379 15844 16077
subst 15362 16067 15855 16072 16078
subst 15362 15855 15371 16066 16079
subst 15362 15371 15374 15854 16080
subst 15357 15018 739 15359 16081
+ 6991 739
+ 7114 1190
= 1 16084
+ 1 1190
= 16084 16086
* 1 1190
= 2160 16088
spec 66 739 3314
spec 16089 17 16090
refl 15353
law 16092
subst 16087 5974 6991 16091 16093
subst 16085 15353 16083 16094 16093
* 739 3156
* 1190 10679
= 16097 1
+ 739 6991
= 8139 16086
spec 15 739 3314
spec 16100 6991 16101
* 739 51
+ 16103 5974
* 1190 51
+ 16105 7114
= 16106 1
+ 739 5974
+ 1190 7114
= 16109 8139
refl 16108
law 16111
subst 16110 5974 6991 16091 16112
+ 1 7114
= 16106 16114
spec 53 739 3314
refl 16104
law 16117
subst 16115 16103 739 16116 16118
subst 16107 16108 16099 16113 16119
* 1190 226
+ 16105 2160
= 16121 16122
* 1195 8
+ 2888 1204
= 16124 16125
all 16126
spec 74 739 3314
spec 16127 51 16128
spec 16123 17 16129
subst 16098 16104 16099 16120 16130
subst 16098 16099 16083 16102 16131
= 1206 2160
refl 1192
law 16134
subst 16133 178 3156 6084 16135
subst 15352 16096 16083 16132 16136
subst 15352 16083 15353 16095 16137
subst 15352 15353 15329 16082 16138
= 15350 14703
subst 3920 739 2242 3314 14825
+ 5895 381
+ 17 16142
+ 17 16143
+ 51 16144
+ 51 16145
* 2242 178
* 3717 253
= 1 16148
= 16148 1
+ 51 14835
* 16151 3156
+ 51 739
+ 51 16153
* 16154 10679
= 16155 1
+ 51 16143
+ 3156 16157
+ 5905 739
+ 122 16159
+ 51 16160
+ 10679 16161
= 16162 1
+ 17 16157
+ 51 16164
+ 122 16161
+ 51 16166
= 16167 226
spec 9578 16143 9579
refl 16165
law 16170
subst 16168 16164 16145 16169 16171
spec 14656 16157 14657
subst 16163 16165 16146 16172 16173
* 14835 3156
+ 14660 16175
* 16153 10679
+ 14662 16177
= 16178 1
+ 3156 16175
+ 10679 16177
= 16181 14655
= 16177 1
+ 3156 16142
spec 14656 16142 14657
* 381 3156
+ 14660 16186
* 739 10679
+ 14662 16188
= 16189 1
+ 3156 16186
+ 10679 16188
= 16192 14655
= 16188 1
+ 381 5895
+ 1 739
= 10015 16196
spec 15 381 3314
spec 16197 5895 16198
* 381 51
+ 16200 7679
+ 16103 7681
= 16202 1
+ 381 7679
+ 739 7681
= 16205 10015
refl 16204
law 16207
subst 16206 7679 5895 7684 16208
+ 1 7681
= 16202 16210
spec 53 381 3314
refl 16201
law 16213
subst 16211 16200 381 16212 16214
subst 16203 16204 16195 16209 16215
* 739 226
+ 16103 742
= 16217 16218
* 1190 8
+ 2878 2160
= 16220 16221
all 16222
spec 74 381 3314
spec 16223 51 16224
spec 16219 17 16225
subst 16194 16201 16195 16216 16226
subst 16194 16195 16142 16199 16227
refl 16191
law 16229
subst 16193 16186 16142 16228 16230
+ 1 16188
= 16189 16232
refl 16187
law 16234
subst 16233 14660 3156 14684 16235
subst 16190 16191 16184 16231 16236
* 16153 1
+ 55 742
= 16238 16239
spec 6275 381 6276
spec 16240 3156 16241
subst 16183 16187 16184 16237 16242
subst 16183 16184 16157 16185 16243
refl 16180
law 16245
subst 16182 16175 16157 16244 16246
+ 1 16177
= 16178 16248
refl 16176
law 16250
subst 16249 14660 3156 14684 16251
subst 16179 16180 16158 16247 16252
* 16154 1
+ 55 16238
= 16254 16255
spec 6275 14835 6276
spec 16256 3156 16257
subst 16156 16176 16158 16253 16258
subst 16156 16158 16146 16174 16259
* 16151 178
* 16154 253
= 16262 16254
refl 16261
law 16264
subst 16263 178 3156 6084 16265
= 16148 14703
= 3717 1
+ 14835 51
+ 16153 51
= 16270 1
+ 51 14867
+ 739 51
+ 51 16273
= 16274 226
spec 16197 51 16198
refl 16272
law 16277
subst 16275 14867 14835 16276 16278
+ 16153 1
+ 51 10015
= 16280 16281
spec 6311 381 6312
spec 16282 51 16283
subst 16271 16272 16151 16279 16284
s 14835
= 1 16270
+ 14835 0
s 16288
+ 16153 0
s 16290
= 16291 203
add0 14835
law 16293
refl 16289
law 16295
subst 16292 16288 14835 16294 16296
addS 14835 0
law 16298
subst 16271 16289 16286 16297 16299
refl 16269
law 16301
subst 16287 16269 16286 16300 16302
= 3717 203
= 1218 1
= 1 16273
= 16273 1
+ 739 0
s 16308
= 16309 203
add0 381
law 16311
refl 14873
law 16313
subst 16310 14872 381 16312 16314
addS 381 0
law 16316
subst 16307 14873 382 16315 16317
refl 14867
law 16319
subst 16306 14867 382 16318 16320
subst 16305 14867 14835 16276 16321
refl 2242
law 16323
subst 16304 382 14835 16322 16324
subst 16268 16286 16269 16303 16325
subst 16268 16269 16151 16285 16326
refl 16147
law 16328
subst 16267 2242 16151 16327 16329
subst 16150 16261 16152 16266 16330
subst 16150 16152 16146 16260 16331
subst 16149 16147 16146 16332 16329
= 15349 1
+ 381 7582
+ 739 7582
= 16336 1
+ 739 226
= 16338 16281
+ 1190 8
+ 5 8139
= 16340 16341
all 16342
spec 34 381 3314
spec 16343 51 16344
spec 16339 51 16345
subst 16337 16272 16151 16279 16346
= 15349 10015
refl 15347
law 16349
subst 16348 452 7582 7598 16350
subst 16334 16335 16151 16347 16351
refl 15348
law 16353
subst 16140 15347 16151 16352 16354
subst 15351 16261 16152 16266 16355
subst 15351 16152 16146 16260 16356
subst 15351 16146 16147 16333 16357
subst 16140 2242 739 16141 16358
subst 15351 1192 15329 16139 16359
= 1 15350
subst 16361 15348 16146 16357 16354
+ 16142 10642
+ 16159 10646
= 16364 1
+ 17 381
+ 17 16366
+ 51 16367
+ 51 16368
+ 5895 16369
+ 122 739
+ 122 16371
+ 51 16372
+ 51 16373
+ 5905 16374
= 16375 1
+ 5895 16368
+ 51 16377
+ 5905 16373
+ 51 16379
= 16380 226
= 16379 1
+ 5895 16367
+ 51 16383
+ 5905 16372
+ 51 16385
= 16386 226
= 16385 1
+ 5895 16366
+ 17 16389
+ 5905 16371
+ 122 16391
= 16392 123
+ 5905 123
+ 5905 1
+ 122 16395
= 16394 16396
+ 5933 8
+ 5933 1
+ 5 16399
= 16398 16400
all 16401
spec 34 5895 3314
spec 16402 17 16403
spec 16397 381 16404
refl 16390
law 16406
subst 16393 16389 16143 16405 16407
spec 16397 16366 16404
subst 16388 16390 16144 16408 16409
refl 16384
law 16411
subst 16387 16383 16144 16410 16412
+ 5905 226
+ 51 16395
= 16414 16415
spec 16402 51 16403
spec 16416 16367 16417
subst 16382 16384 16145 16413 16418
refl 16378
law 16420
subst 16381 16377 16145 16419 16421
spec 16416 16368 16417
subst 16376 16378 16146 16422 16423
+ 381 10642
+ 5895 16425
+ 739 10646
+ 5905 16427
= 16428 16395
= 16427 1
+ 381 9623
+ 51 16431
+ 739 10645
+ 51 16433
= 16434 226
= 16433 1
+ 381 2284
+ 51 16437
+ 739 2404
+ 51 16439
= 16440 226
= 16439 1
+ 17 6607
+ 739 122
+ 122 16444
= 16445 123
spec 16197 17 16198
refl 16443
law 16448
subst 16446 6607 16366 16447 16449
+ 739 123
+ 122 10015
= 16451 16452
spec 16343 17 16344
spec 16453 17 16454
subst 16442 16443 16367 16450 16455
refl 16438
law 16457
subst 16441 16437 16367 16456 16458
spec 16339 2284 16345
subst 16436 16438 16368 16459 16460
refl 16432
law 16462
subst 16435 16431 16368 16461 16463
spec 16339 9623 16345
subst 16430 16432 16369 16464 16465
refl 16426
law 16467
subst 16429 16425 16369 16466 16468
+ 16159 1
+ 5905 10015
= 16470 16471
+ 5933 5
+ 16473 1
= 16474 16398
all 16475
spec 23 5895 3314
spec 16476 381 16477
spec 16472 10642 16478
subst 16365 16426 16370 16469 16479
subst 16365 16370 16146 16424 16480
+ 16142 14321
+ 16159 14339
= 16483 16470
refl 16482
law 16485
subst 16484 14321 10642 14709 16486
= 15345 15669
= 13580 1
= 13580 742
refl 2302
law 16491
subst 16490 178 3156 6084 16492
subst 16489 16186 16142 16228 16493
refl 15328
law 16495
subst 16488 2302 16142 16494 16496
subst 15346 16482 16363 16487 16497
subst 15346 16363 16146 16481 16498
subst 15346 16146 15348 16362 16499
subst 15346 15348 15329 16360 16500
mp 15330 15344 16501
subst 13581 2302 15175 16502 16492
mp 15176 15327 16503
intro 16504
mp 15179 15203 16505
mp 15107 15174 16506
subst 1223 1 5 16507 3314
mp 13490 15093 16508
mp 14502 14779 16509
intro 16510
mp 2178 3314 3314
intro 16512
intro 16513
mp 14489 3314 16514
intro 16515
dne 16516
mp 2178 16511 16517
intro 16518
mp 14488 3314 3314
intro 16520
intro 16521
mp 14489 3314 16522
intro 16523
dne 16524
mp 14488 16519 16525
intro 16526
mp 14490 16527 3314
mp 13464 3314 16528
intro 16529
gen 16530
mp 14492 3314 16531
intro 16532
dne 16533
intro 16534
mp 14494 3314 16535
spec 14491 1 3314
+ 573 1
= 16538 2299
imp 16539 89
imp 1774 16540
imp 16541 89
+ 5974 1
= 16543 2302
imp 16544 89
imp 2159 16545
imp 16546 89
imp 16547 14488
+ 2878 1
= 16549 13580
imp 16550 89
imp 1203 16551
imp 16552 89
imp 16553 13594
all 16554
= 276 13583
imp 16556 89
imp 275 16557
imp 16558 89
imp 290 13677
= 336 13679
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 275 16565
imp 16566 89
imp 296 16567
imp 16568 89
imp 16560 16569
imp 16570 89
imp 16559 16571
all 16572
all 16573
spec 351 2299 3314
spec 16574 381 16575
spec 16555 5 16576
spec 16548 1 16577
+ 203 2340
= 16579 381
spec 1772 2340 3314
= 15204 1
+ 1 2334
+ 51 16583
+ 51 16584
= 1 15018
= 15018 1
+ 51 2334
+ 51 16588
+ 16589 1
= 15213 1
+ 16588 1
+ 51 16592
= 15217 226
= 15216 1
+ 2334 1
+ 51 16596
= 15223 226
= 15222 1
+ 5 13
spec 15279 1 15280
spec 32 5 16601
+ 5 8
= 15235 25
spec 15300 1 15301
refl 16603
law 16606
subst 16604 8 13 16605 16607
+ 17 25
= 13150 16609
spec 15657 5 15658
spec 16610 1 16611
subst 16599 16603 16600 16608 16612
subst 16599 16600 16583 16602 16613
refl 16597
law 16615
subst 16598 16596 16583 16614 16616
+ 9623 1
+ 51 13150
= 16618 16619
spec 6311 2334 6312
spec 16620 1 16621
subst 16595 16597 16584 16617 16622
refl 16593
law 16624
subst 16594 16592 16584 16623 16625
+ 10642 1
+ 51 16618
= 16627 16628
spec 6311 16588 6312
spec 16629 1 16630
subst 16591 16593 16585 16626 16631
= 15018 13
= 14321 1
* 7582 6251
= 14649 1
+ 6251 6251
= 14652 1
+ 5 6251
+ 51 16639
= 10690 226
spec 15275 5 15281
refl 16640
law 16643
subst 16641 16639 16588 16642 16644
spec 15287 6251 15288
subst 16638 16640 16589 16645 16646
+ 6402 6402
= 14661 1
+ 6251 6402
= 14665 15286
= 14660 1
= 14669 1
= 14672 226
refl 6435
law 16655
subst 16654 1156 5 13191 16656
= 14669 13195
refl 6432
law 16659
subst 16658 895 51 6442 16660
subst 16653 6435 6251 16657 16661
spec 6447 5 6453
subst 16652 6432 6251 16662 16663
refl 16650
law 16665
subst 16651 6402 6251 16664 16666
+ 1 14660
= 14661 16668
refl 16648
law 16670
subst 16669 6402 6251 16664 16671
subst 16649 16650 16637 16667 16672
spec 9784 6251 9785
subst 16636 16648 16637 16673 16674
subst 16636 16637 16589 16647 16675
* 7582 6
= 14697 9782
refl 16677
law 16679
subst 16678 6 6251 15317 16680
* 1 178
= 14321 16682
refl 14306
law 16684
subst 16683 452 7582 7598 16685
subst 16634 16677 16635 16681 16686
subst 16634 16635 16589 16676 16687
refl 14307
law 16689
subst 16633 14306 16589 16688 16690
subst 16587 16590 16585 16632 16691
subst 16586 14307 16585 16692 16690
+ 226 16588
= 15265 1
+ 1 16588
+ 51 16696
= 15269 226
+ 5 226
= 16699 6309
spec 34 1 3314
spec 33 51 16701
spec 16700 2334 16702
refl 16697
law 16704
subst 16698 16696 16584 16703 16705
spec 6310 16588 6313
subst 16695 16697 16585 16706 16707
+ 226 2340
= 15291 6308
= 2294 1
+ 2334 51
= 9626 1
+ 5 2802
= 9634 25
refl 16714
law 16716
subst 16715 2802 6251 15302 16717
spec 16610 51 16611
subst 16713 16714 16639 16718 16719
subst 16713 16639 16588 16642 16720
= 1 9626
+ 2334 0
s 16723
= 14448 203
add0 2334
law 16726
refl 16724
law 16728
subst 16725 16723 2334 16727 16729
addS 2334 0
law 16731
subst 16713 16724 2335 16730 16732
refl 16712
law 16734
subst 16722 16712 2335 16733 16735
= 2294 203
refl 2340
law 16738
subst 16737 854 2334 13207 16739
subst 16711 2335 16712 16736 16740
subst 16711 16712 16588 16721 16741
refl 16709
law 16743
subst 16710 2340 16588 16742 16744
+ 1 2294
= 15204 16746
refl 16579
law 16748
subst 16747 203 226 6353 16749
subst 16582 16709 16694 16745 16750
subst 16582 16694 16585 16708 16751
subst 16582 16585 14307 16693 16752
subst 16582 14307 381 3314 16753
mp 16580 16581 16754
intro 16755
mp 1774 3314 16756
+ 2299 14306
+ 16538 14306
= 16758 16759
+ 2302 1
+ 15175 1
= 16761 16762
= 2302 15175
imp 16763 16764
= 15331 8
= 13580 5
imp 16766 16767
all 16768
spec 40 2299 3314
spec 16769 16538 16770
spec 16765 14306 16771
= 15328 1
+ 137 452
* 16774 6
= 15348 1
* 381 6
= 1192 1
+ 573 381
+ 7674 1
+ 7674 5
+ 16781 14321
= 16780 16782
subst 16586 14307 381 3314 16690
subst 2868 381 14307 16784 5625
= 16075 1
+ 907 907
+ 5 16787
+ 5 16788
+ 5 16789
+ 5 16790
+ 64 16791
+ 1 16792
+ 51 16793
+ 51 16794
* 14307 5
+ 16796 1
+ 16797 14306
= 1 15374
= 15374 1
+ 64 16789
+ 1 16801
+ 16802 16589
= 15381 1
+ 51 16792
+ 51 16805
+ 1 16806
= 15391 1
+ 1 16805
+ 51 16809
= 15400 226
spec 16700 16792 16702
refl 16810
law 16813
subst 16811 16809 16794 16812 16814
spec 16700 16805 16702
subst 16808 16810 16795 16815 16816
+ 16801 16589
+ 1 16818
= 15411 8
= 15410 1
+ 51 16791
+ 51 16822
+ 64 16823
= 15418 1
+ 64 16822
+ 51 16826
= 15424 226
+ 7856 226
+ 7856 1
+ 51 16830
= 16829 16831
+ 7657 8
+ 5 15429
= 16833 16834
all 16835
spec 34 64 3314
spec 16836 51 16837
spec 16832 16791 16838
refl 16827
law 16840
subst 16828 16826 16805 16839 16841
spec 16832 16822 16838
subst 16825 16827 16806 16842 16843
+ 16789 16589
+ 64 16845
= 15445 16830
= 15444 1
+ 51 16790
+ 51 16849
+ 5 16850
= 15452 1
+ 5 16849
+ 51 16853
= 15458 226
spec 15275 16790 15281
refl 16854
law 16857
subst 16855 16853 16822 16856 16858
spec 15275 16849 15281
subst 16852 16854 16823 16859 16860
+ 16788 16589
+ 5 16862
= 15469 25
= 15468 1
+ 51 16789
+ 51 16866
+ 5 16867
= 15476 1
+ 5 16866
+ 51 16870
= 15482 226
spec 15275 16789 15281
refl 16871
law 16874
subst 16872 16870 16849 16873 16875
spec 15275 16866 15281
subst 16869 16871 16850 16876 16877
+ 16787 16589
+ 5 16879
= 15493 25
= 15492 1
+ 51 6374
+ 907 16883
= 15502 1
+ 907 6374
+ 51 16886
= 15510 226
= 15509 1
+ 907 6373
+ 51 16890
= 15516 226
= 15515 1
+ 907 6372
+ 5 16894
= 15522 25
+ 1058 25
+ 17 1059
= 16897 16898
+ 5952 8
+ 5 15527
= 16900 16901
all 16902
spec 34 907 3314
spec 16903 5 16904
spec 16899 907 16905
refl 16895
law 16907
subst 16896 16894 16788 16906 16908
spec 16899 6372 16905
subst 16893 16895 16789 16909 16910
refl 16891
law 16912
subst 16892 16890 16789 16911 16913
+ 1058 226
+ 51 1059
= 16915 16916
spec 16903 51 16904
spec 16917 6373 16918
subst 16889 16891 16866 16914 16919
refl 16887
law 16921
subst 16888 16886 16866 16920 16922
spec 16917 6374 16918
subst 16885 16887 16867 16923 16924
+ 907 16589
+ 907 16926
= 15559 1059
= 15558 1
+ 907 16588
+ 51 16930
= 15565 226
= 15564 1
+ 907 2334
+ 51 16934
= 15571 226
= 15570 1
+ 907 5
+ 5 16938
= 15577 25
+ 1 1058
= 1059 16941
spec 15 907 3314
spec 16942 5 16943
refl 16939
law 16945
subst 16940 16938 6372 16944 16946
spec 16899 5 16905
subst 16937 16939 6373 16947 16948
refl 16935
law 16950
subst 16936 16934 6373 16949 16951
spec 16917 2334 16918
subst 16933 16935 6374 16952 16953
refl 16931
law 16955
subst 16932 16930 6374 16954 16956
spec 16917 16588 16918
subst 16929 16931 16883 16957 16958
refl 16927
law 16960
subst 16928 16926 16883 16959 16961
+ 15363 1
+ 1058 1059
= 16963 16964
+ 5952 5
+ 16966 1
= 16967 16900
all 16968
spec 23 907 3314
spec 16969 907 16970
spec 16965 16589 16971
subst 16882 16927 16884 16962 16972
subst 16882 16884 16867 16925 16973
refl 16880
law 16975
subst 16881 16879 16867 16974 16976
+ 15364 1
+ 17 16963
= 16978 16979
spec 15657 16787 15658
spec 16980 16589 16981
subst 16865 16880 16868 16977 16982
subst 16865 16868 16850 16878 16983
refl 16863
law 16985
subst 16864 16862 16850 16984 16986
+ 15365 1
+ 17 16978
= 16988 16989
spec 15657 16788 15658
spec 16990 16589 16991
subst 16848 16863 16851 16987 16992
subst 16848 16851 16823 16861 16993
refl 16846
law 16995
subst 16847 16845 16823 16994 16996
+ 15379 1
+ 7856 16988
= 16998 16999
+ 7657 5
+ 17001 1
= 17002 16833
all 17003
spec 23 64 3314
spec 17004 16789 17005
spec 17000 16589 17006
subst 16821 16846 16824 16997 17007
subst 16821 16824 16806 16844 17008
refl 16819
law 17010
subst 16820 16818 16806 17009 17011
+ 15380 1
+ 5 16998
= 17013 17014
spec 23 1 3314
spec 22 16801 17016
spec 17015 16589 17017
subst 16804 16819 16807 17012 17018
subst 16804 16807 16795 16817 17019
+ 16802 14306
= 15663 17013
refl 17021
law 17023
subst 17022 14306 16589 16688 17024
+ 1 14321
= 15374 17026
= 15373 1
+ 16801 1
= 15672 1
+ 1 16789
+ 64 17031
+ 7856 8
+ 5 16830
= 17033 17034
spec 16836 1 16837
spec 17035 16789 17036
+ 16789 1
+ 64 17038
= 15683 16830
= 15682 1
+ 1 16788
+ 5 17042
spec 32 16788 16601
+ 16788 1
+ 5 17045
= 15692 25
= 15691 1
+ 1 16787
+ 5 17049
spec 32 16787 16601
+ 16787 1
+ 5 17052
= 15701 25
= 15700 1
+ 907 6266
+ 1058 8
+ 5 1059
= 17057 17058
spec 16903 1 16904
spec 17059 907 17060
+ 907 916
= 15714 1059
spec 16942 1 16943
refl 17062
law 17065
subst 17063 916 6266 17064 17066
spec 16965 1 16971
subst 17055 17062 17056 17067 17068
subst 17055 17056 17049 17061 17069
refl 17053
law 17071
subst 17054 17052 17049 17070 17072
spec 16980 1 16981
subst 17048 17053 17050 17073 17074
subst 17048 17050 17042 17051 17075
refl 17046
law 17077
subst 17047 17045 17042 17076 17078
spec 16990 1 16991
subst 17041 17046 17043 17079 17080
subst 17041 17043 17031 17044 17081
refl 17039
law 17083
subst 17040 17038 17031 17082 17084
spec 17000 1 17006
subst 17030 17039 17032 17085 17086
subst 17030 17032 16802 17037 17087
= 15373 13
= 15372 1
* 16585 5
= 15745 1
+ 64 16788
+ 5 17093
+ 17 16830
+ 7856 25
= 17095 17096
spec 15279 64 15280
spec 17097 16788 17098
* 16584 5
+ 1156 17100
= 15759 1
+ 5 17100
= 15763 25
= 15758 1
+ 64 16787
+ 5 17106
spec 17097 16787 17098
* 16583 5
+ 1156 17109
= 15771 1
+ 5 17109
= 15775 25
= 15770 1
* 2334 5
+ 64 17115
= 15780 16830
* 2284 1
+ 70 70
= 17118 17119
spec 15803 5 15804
spec 17120 5 17121
refl 17116
law 17123
subst 17117 17115 16787 17122 17124
* 15209 1
+ 59 17118
= 17126 17127
spec 80 1 3314
spec 79 2334 17129
spec 17128 5 17130
subst 17114 17116 17106 17125 17131
refl 17112
law 17133
subst 17113 17109 17106 17132 17134
+ 1 15770
= 15771 17136
refl 17110
law 17138
subst 17137 1156 5 13191 17139
subst 17111 17112 17107 17135 17140
* 15210 1
+ 55 17126
= 17142 17143
spec 6275 16583 6276
spec 17144 5 17145
subst 17105 17110 17107 17141 17146
subst 17105 17107 17093 17108 17147
refl 17103
law 17149
subst 17104 17100 17093 17148 17150
+ 1 15758
= 15759 17152
refl 17101
law 17154
subst 17153 1156 5 13191 17155
subst 17102 17103 17094 17151 17156
* 15211 1
+ 55 17142
= 17158 17159
spec 6275 16584 6276
spec 17160 5 17161
subst 17092 17101 17094 17157 17162
subst 17092 17094 16801 17099 17163
= 15372 7674
refl 16796
law 17166
subst 17165 14307 16585 16692 17167
subst 17090 17091 16801 17164 17168
refl 16797
law 17170
subst 17089 16796 16801 17169 17171
subst 17028 17029 16802 17088 17172
refl 16798
law 17174
subst 17027 16797 16802 17173 17175
subst 16800 17021 16803 17025 17176
subst 16800 16803 16795 17020 17177
subst 16799 16798 16795 17178 17175
+ 16801 16585
= 15855 1
+ 1 16791
+ 51 17182
+ 51 17183
+ 64 17184
= 15861 1
+ 64 17183
+ 51 17187
= 15868 226
= 15867 1
+ 64 17182
+ 51 17191
= 15874 226
spec 17035 16791 17036
refl 17192
law 17195
subst 17193 17191 16793 17194 17196
spec 16832 17182 16838
subst 17190 17192 16794 17197 17198
refl 17188
law 17200
subst 17189 17187 16794 17199 17201
spec 16832 17183 16838
subst 17186 17188 16795 17202 17203
+ 16789 16585
+ 64 17205
= 15890 16830
= 15889 1
+ 1 16790
+ 51 17209
+ 51 17210
+ 5 17211
= 15898 1
+ 5 17210
+ 51 17214
= 15905 226
= 15904 1
+ 5 17209
+ 51 17218
= 15911 226
spec 32 16790 16601
refl 17219
law 17222
subst 17220 17218 17182 17221 17223
spec 15275 17209 15281
subst 17217 17219 17183 17224 17225
refl 17215
law 17227
subst 17216 17214 17183 17226 17228
spec 15275 17210 15281
subst 17213 17215 17184 17229 17230
+ 16788 16585
+ 5 17232
= 15927 25
= 15926 1
+ 51 17031
+ 51 17236
+ 5 17237
= 15934 1
+ 5 17236
+ 51 17240
= 15941 226
= 15940 1
+ 5 17031
+ 51 17244
= 15947 226
spec 32 16789 16601
refl 17245
law 17248
subst 17246 17244 17209 17247 17249
spec 15275 17031 15281
subst 17243 17245 17210 17250 17251
refl 17241
law 17253
subst 17242 17240 17210 17252 17254
spec 15275 17236 15281
subst 17239 17241 17211 17255 17256
+ 16787 16585
+ 5 17258
= 15963 25
= 15962 1
+ 1 6373
+ 51 17262
+ 51 17263
+ 907 17264
= 15971 1
+ 907 17263
+ 51 17267
= 15978 226
= 15977 1
+ 907 17262
+ 51 17271
= 15984 226
= 15983 1
+ 1 16890
= 15989 8
refl 17275
law 17277
subst 17276 16890 16789 16911 17278
spec 17059 6373 17060
subst 17274 17275 17031 17279 17280
refl 17272
law 17282
subst 17273 17271 17031 17281 17283
spec 16917 17262 16918
subst 17270 17272 17236 17284 17285
refl 17268
law 17287
subst 17269 17267 17236 17286 17288
spec 16917 17263 16918
subst 17266 17268 17237 17289 17290
+ 907 16585
+ 907 17292
= 16008 1059
= 16007 1
+ 907 16584
+ 51 17296
= 16014 226
= 16013 1
+ 907 16583
+ 51 17300
= 16020 226
= 16019 1
+ 1 16934
= 16025 8
refl 17304
law 17306
subst 17305 16934 6373 16949 17307
spec 17059 2334 17060
subst 17303 17304 17262 17308 17309
refl 17301
law 17311
subst 17302 17300 17262 17310 17312
spec 16917 16583 16918
subst 17299 17301 17263 17313 17314
refl 17297
law 17316
subst 17298 17296 17263 17315 17317
spec 16917 16584 16918
subst 17295 17297 17264 17318 17319
refl 17293
law 17321
subst 17294 17292 17264 17320 17322
spec 16965 16585 16971
subst 17261 17293 17265 17323 17324
subst 17261 17265 17237 17291 17325
refl 17259
law 17327
subst 17260 17258 17237 17326 17328
spec 16980 16585 16981
subst 17235 17259 17238 17329 17330
subst 17235 17238 17211 17257 17331
refl 17233
law 17333
subst 17234 17232 17211 17332 17334
spec 16990 16585 16991
subst 17208 17233 17212 17335 17336
subst 17208 17212 17184 17231 17337
refl 17206
law 17339
subst 17207 17205 17184 17338 17340
spec 17000 16585 17006
subst 17181 17206 17185 17341 17342
subst 17181 17185 16795 17204 17343
+ 16801 14307
= 16067 16998
refl 17345
law 17347
subst 17346 14307 16585 16692 17348
+ 1 15018
= 16075 17350
+ 16796 14307
refl 17352
law 17353
subst 17351 16796 16801 17169 17354
subst 16786 17345 17180 17349 17355
subst 16786 17180 16795 17344 17356
subst 16786 16795 16798 17179 17357
subst 16783 14307 381 16785 17358
+ 1891 381
= 1 15353
= 15353 16196
refl 16779
law 17363
subst 17362 573 1891 7024 17364
subst 17361 16779 17360 17365 17364
* 381 6251
= 16096 1
+ 381 1891
spec 16197 1891 16198
+ 16200 573
= 16104 1
+ 381 573
= 16108 10015
refl 17373
law 17375
subst 17374 573 1891 7024 17376
= 16104 7061
refl 17371
law 17379
subst 17378 16200 381 16212 17380
subst 17372 17373 17369 17377 17381
spec 16219 5 16225
subst 17368 17371 17369 17382 17383
subst 17368 17369 17360 17370 17384
= 1192 742
refl 16777
law 17387
subst 17386 6 6251 15317 17388
subst 16778 17367 17360 17385 17389
subst 16778 17360 16779 17366 17390
subst 16778 16779 16759 17359 17391
= 15348 16682
subst 2868 381 1806 3314 5625
* 5 137
+ 17395 137
+ 5 17396
+ 5 17397
+ 51 17398
+ 51 17399
* 1806 6
= 1 16147
= 16147 1
+ 51 14833
* 17404 6251
= 16152 1
+ 51 17397
+ 6251 17407
= 16158 1
+ 5 17407
+ 51 17410
= 16165 226
spec 15275 17397 15281
refl 17411
law 17414
subst 17412 17410 17399 17413 17415
spec 15287 17407 15288
subst 17409 17411 17400 17416 17417
* 14833 6251
+ 6402 17419
= 16176 1
+ 6251 17419
= 16180 15286
= 16175 1
+ 6251 17396
spec 15287 17396 15288
* 137 6251
+ 6402 17427
= 16187 1
+ 6251 17427
= 16191 15286
= 16186 1
+ 137 17395
spec 7001 17395 7002
* 137 51
+ 17435 417
= 16201 1
+ 137 417
= 16204 6999
spec 7801 5 7802
refl 17438
law 17441
subst 17439 417 17395 17440 17442
+ 1 7679
= 16201 17444
spec 53 137 3314
refl 17436
law 17447
subst 17445 17435 137 17446 17448
subst 17437 17438 17433 17443 17449
* 381 226
+ 16200 576
= 17451 17452
* 739 8
+ 740 742
= 17454 17455
all 17456
spec 74 137 3314
spec 17457 51 17458
spec 17453 5 17459
subst 17432 17436 17433 17450 17460
subst 17432 17433 17396 17434 17461
refl 17430
law 17463
subst 17431 17427 17396 17462 17464
+ 1 16186
= 16187 17466
refl 17428
law 17468
subst 17467 6402 6251 16664 17469
subst 17429 17430 17425 17465 17470
* 14835 1
+ 55 576
= 17472 17473
spec 6275 137 6276
spec 17474 6251 17475
subst 17424 17428 17425 17471 17476
subst 17424 17425 17407 17426 17477
refl 17422
law 17479
subst 17423 17419 17407 17478 17480
+ 1 16175
= 16176 17482
refl 17420
law 17484
subst 17483 6402 6251 16664 17485
subst 17421 17422 17408 17481 17486
* 16151 1
+ 55 17472
= 17488 17489
spec 6275 14833 6276
spec 17490 6251 17491
subst 17406 17420 17408 17487 17492
subst 17406 17408 17400 17418 17493
* 17404 6
= 16261 17488
refl 17495
law 17497
subst 17496 6 6251 15317 17498
= 16147 16682
= 2242 1
+ 14833 51
= 16269 1
+ 51 14865
= 16272 226
refl 17504
law 17506
subst 17505 14865 14833 14866 17507
spec 14857 51 14858
subst 17503 17504 17404 17508 17509
s 14833
= 1 16269
+ 14833 0
s 17513
= 16289 203
add0 14833
law 17516
refl 17514
law 17518
subst 17515 17513 14833 17517 17519
addS 14833 0
law 17521
subst 17503 17514 17511 17520 17522
refl 17502
law 17524
subst 17512 17502 17511 17523 17525
= 2242 203
refl 1806
law 17528
subst 17527 379 14833 14886 17529
subst 17501 17511 17502 17526 17530
subst 17501 17502 17404 17510 17531
refl 17401
law 17533
subst 17500 1806 17404 17532 17534
subst 17403 17495 17405 17499 17535
subst 17403 17405 17400 17494 17536
subst 17402 17401 17400 17537 17534
= 15347 1
+ 137 7582
= 16335 1
spec 14845 51 14851
subst 17541 17504 17404 17508 17542
= 15347 6999
refl 16774
law 17545
subst 17544 452 7582 7598 17546
subst 17539 17540 17404 17543 17547
refl 16775
law 17549
subst 17393 16774 17404 17548 17550
subst 16776 17495 17405 17499 17551
subst 16776 17405 17400 17494 17552
subst 16776 17400 17401 17538 17553
subst 17393 1806 381 17394 17554
subst 16776 16777 16759 17392 17555
= 1 15348
subst 17557 16775 17400 17553 17550
+ 17396 16589
= 16363 1
+ 5 137
+ 5 17561
+ 51 17562
+ 51 17563
+ 17395 17564
= 16370 1
+ 17395 17563
+ 51 17567
= 16378 226
= 16377 1
+ 17395 17562
+ 51 17571
= 16384 226
= 16383 1
+ 17395 17561
+ 5 17575
= 16390 25
+ 5895 25
+ 5895 1
+ 17 17579
= 17578 17580
+ 5905 8
+ 5 16395
= 17582 17583
all 17584
spec 34 17395 3314
spec 17585 5 17586
spec 17581 137 17587
refl 17576
law 17589
subst 17577 17575 17397 17588 17590
spec 17581 17561 17587
subst 17574 17576 17398 17591 17592
refl 17572
law 17594
subst 17573 17571 17398 17593 17595
+ 5895 226
+ 51 17579
= 17597 17598
spec 17585 51 17586
spec 17599 17562 17600
subst 17570 17572 17399 17596 17601
refl 17568
law 17603
subst 17569 17567 17399 17602 17604
spec 17599 17563 17600
subst 17566 17568 17400 17605 17606
+ 137 16589
+ 17395 17608
= 16426 17579
= 16425 1
+ 137 16588
+ 51 17612
= 16432 226
= 16431 1
+ 137 2334
+ 51 17616
= 16438 226
= 16437 1
+ 5 6920
= 16443 25
spec 7001 5 7002
refl 17620
law 17623
subst 17621 6920 17561 17622 17624
+ 381 25
+ 17 6999
= 17626 17627
spec 14849 5 14850
spec 17628 5 17629
subst 17619 17620 17562 17625 17630
refl 17617
law 17632
subst 17618 17616 17562 17631 17633
spec 14845 2334 14851
subst 17615 17617 17563 17634 17635
refl 17613
law 17637
subst 17614 17612 17563 17636 17638
spec 14845 16588 14851
subst 17611 17613 17564 17639 17640
refl 17609
law 17642
subst 17610 17608 17564 17641 17643
+ 16142 1
+ 5895 6999
= 17645 17646
+ 5905 5
+ 17648 1
= 17649 17582
all 17650
spec 23 17395 3314
spec 17651 137 17652
spec 17647 16589 17653
subst 17560 17609 17565 17644 17654
subst 17560 17565 17400 17607 17655
+ 17396 14306
= 16482 17645
refl 17657
law 17659
subst 17658 14306 16589 16688 17660
= 15328 17026
= 2302 1
= 2302 576
refl 2299
law 17665
subst 17664 6 6251 15317 17666
subst 17663 17427 17396 17462 17667
refl 16758
law 17669
subst 17662 2299 17396 17668 17670
subst 16773 17657 17559 17661 17671
subst 16773 17559 17400 17656 17672
subst 16773 17400 16775 17558 17673
subst 16773 16775 16759 17556 17674
mp 16760 16772 17675
subst 14476 2299 16538 17676 17666
mp 16539 16757 17677
intro 17678
mp 16542 16578 17679
mp 2313 3314 17680
= 14322 137
imp 17682 89
all 17683
imp 17684 89
+ 3609 1
= 17686 3608
imp 17687 89
all 17688
imp 17689 89
spec 191 2404 3314
= 10015 3608
imp 17692 89
all 17693
imp 17694 89
= 17686 739
imp 17696 89
all 17697
imp 17698 89
+ 4011 1
= 17700 1190
imp 17701 89
all 17702
imp 17703 89
= 8139 5
imp 17705 89
all 17706
imp 17707 89
= 17700 5
imp 17709 89
all 17710
imp 17711 89
imp 17708 17712
imp 17704 17713
+ 4113 1
= 17715 17
imp 17716 89
all 17717
imp 17718 89
= 17715 5
imp 17720 89
all 17721
imp 17722 89
imp 118 17723
imp 17719 17724
all 17725
spec 135 2405 3314
spec 17726 381 17727
spec 17714 2404 17728
= 2405 381
= 3609 1
imp 17731 17712
spec 120 2405 3314
spec 17732 381 17733
subst 2868 381 2405 3314 5625
mp 17730 17734 17735
mp 17699 17729 17736
+ 15018 1
= 17738 3608
imp 17739 89
all 17740
imp 17741 89
= 10015 15018
imp 17743 89
all 17744
imp 17745 89
= 8139 14983
imp 17747 89
all 17748
imp 17749 89
= 14984 5
imp 17751 89
all 17752
imp 17753 89
imp 17754 17708
imp 17750 17755
= 8148 17
imp 17757 89
all 17758
imp 17759 89
imp 118 8152
imp 17760 17761
all 17762
spec 135 381 3314
spec 17763 14307 17764
spec 17756 2404 17765
= 381 14307
imp 5289 17708
spec 120 381 3314
spec 17768 14307 17769
mp 17767 17770 16784
mp 17746 17766 17771
+ 3608 1
= 17773 3608
imp 17774 89
all 17775
imp 17776 89
= 14984 4010
imp 17778 89
all 17779
imp 17780 89
= 14914 5
imp 17782 89
all 17783
imp 17784 89
imp 17785 17754
imp 17781 17786
= 14998 17
imp 17788 89
all 17789
imp 17790 89
imp 118 15002
imp 17791 17792
all 17793
spec 135 14307 3314
spec 17794 2404 17795
spec 17787 2404 17796
= 14984 1460
imp 17798 89
all 17799
imp 17800 89
imp 118 17801
imp 14502 17802
+ 14520 17
+ 17804 1
= 17805 14917
imp 17806 89
all 17807
imp 17808 89
imp 118 17809
imp 14754 17810
all 17811
= 14758 122
imp 17813 89
all 17814
imp 17815 89
+ 14757 17
+ 17817 1
= 17818 145
imp 17819 89
all 17820
imp 17821 89
imp 118 17822
imp 17816 17823
all 17824
all 17825
spec 154 14306 3314
spec 17826 122 17827
spec 17812 1 17828
spec 17803 122 17829
mp 17685 17830 3314
= 8 381
imp 17832 89
all 17833
imp 17834 89
imp 2179 17835
spec 905 122 3314
spec 17836 1 17837
mp 1792 17838 3314
mp 1361 17831 17839
mp 17742 17797 17840
= 2404 2404
= 3608 1
imp 17843 17785
spec 120 2404 3314
spec 17844 2404 17845
refl 2404
law 17847
mp 17842 17846 17848
mp 17777 17841 17849
mp 17742 17772 17850
mp 17695 17737 17851
mp 17690 17691 17852
intro 17853
dne 17854
intro 17855
= 13123 137
imp 17857 89
all 17858
imp 17859 89
= 14322 9980
imp 17861 89
all 17862
imp 17863 89
= 14340 4899
imp 17865 89
all 17866
imp 17867 89
= 4900 5
imp 17869 89
all 17870
imp 17871 89
imp 17872 14348
imp 17868 17873
= 14525 17
imp 17875 89
all 17876
imp 17877 89
imp 118 14529
imp 17878 17879
all 17880
spec 135 14306 3314
spec 17881 2288 17882
spec 17874 122 17883
= 14340 854
imp 17885 89
all 17886
imp 17887 89
imp 5196 17888
imp 1116 17889
spec 14419 6 14429
spec 17890 17 17891
mp 1116 17892 14432
mp 647 17893 3314
mp 17864 17884 17894
mp 17860 17895 3314
intro 17896
mp 647 17897 3314
mp 17685 17856 17898
mp 1791 17681 17899
intro 17900
mp 2315 16537 17901
intro 17902
intro 17903
mp 14495 16536 17904
intro 17905
mp 14498 3314 17906
intro 17907
gen 17908
mp 14310 14475 17909
intro 17910
dne 17911
intro 17912
intro 17913
intro 17914
intro 17915
intro 17916
gen 17917
gen 17918
gen 17919
gen 17920
gen 17921
mp 2333 14305 17922
intro 17923
+ 1806 1
= 17925 2244
imp 17926 89
all 17927
imp 17928 89
+ 2249 379
= 17 17930
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
imp 17929 17935
imp 17936 89
imp 17937 89
imp 2241 17938
imp 17939 89
imp 17940 89
imp 1170 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 13646 3649
all 17950
all 17951
= 380 13651
imp 17953 89
all 17954
imp 17955 89
+ 13656 137
= 17 17957
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 17956 17962
imp 17963 89
imp 17964 89
imp 17952 17965
imp 17966 89
imp 17967 89
imp 1170 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 17952 13665
imp 17977 89
imp 17978 89
imp 1170 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 114
imp 17976 17988
imp 8118 4501
all 17990
all 17991
= 380 13735
imp 17993 89
all 17994
imp 17995 89
+ 13740 137
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 17992 18005
imp 18006 89
imp 18007 89
imp 1170 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 17992 13749
imp 18017 89
imp 18018 89
imp 1170 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 114
imp 18016 18028
all 18029
imp 2072 4646
all 18031
all 18032
imp 18033 2215
imp 18034 89
imp 18035 89
imp 1170 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18033 2137
imp 18045 89
imp 18046 89
imp 1170 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 114
imp 18044 18056
all 18057
all 18058
imp 2072 4778
all 18060
all 18061
imp 18062 2215
imp 18063 89
imp 18064 89
imp 1170 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18062 2137
imp 18074 89
imp 18075 89
imp 1170 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 114
imp 18073 18085
all 18086
all 18087
all 18088
imp 2072 4851
all 18090
all 18091
imp 18092 2215
imp 18093 89
imp 18094 89
imp 1170 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 18092 2137
imp 18104 89
imp 18105 89
imp 1170 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 114
imp 18103 18115
all 18116
all 18117
all 18118
all 18119
spec 2233 381 3314
spec 18120 137 18121
spec 18089 122 18122
spec 18059 178 18123
spec 18030 1 18124
spec 17989 6 18125
mp 2269 18126 3314
imp 2454 3649
all 18128
all 18129
imp 18130 2473
imp 18131 89
imp 18132 89
imp 1170 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
= 1 2162
imp 1191 18142
* 1190 382
= 1205 18144
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 1203 18149
imp 18150 89
imp 1199 18151
imp 18152 89
imp 18143 18153
imp 18154 89
imp 18155 1224
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
= 941 13651
imp 18161 89
all 18162
imp 18163 89
+ 13656 253
= 17 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18164 18170
imp 18171 89
imp 18172 89
imp 17952 18173
imp 18174 89
imp 18175 89
imp 1170 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
all 18182
imp 18183 89
imp 18160 18184
imp 18141 18185
imp 1802 4501
all 18187
all 18188
imp 18189 1853
imp 18190 89
imp 18191 89
imp 1170 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 2029 18200
imp 13002 18201
all 18202
imp 1728 1792
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 1802 10038
all 18209
all 18210
imp 18211 1853
imp 18212 89
imp 18213 89
imp 1170 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18208 18222
imp 13433 18223
all 18224
all 18225
imp 2073 1765
= 2087 1776
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
imp 2085 18232
imp 18233 89
imp 2081 18234
imp 18235 89
imp 18227 18236
imp 18237 89
imp 18238 1792
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 1802 10085
all 18244
all 18245
imp 18246 1853
imp 18247 89
imp 18248 89
imp 1170 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
imp 18243 18257
imp 13451 18258
all 18259
all 18260
all 18261
spec 1870 381 3314
spec 18262 137 18263
spec 18226 122 18264
spec 18203 17 18265
spec 18186 5 18266
mp 2226 18267 3314
mp 2184 18268 3314
mp 17949 18127 18269
intro 18270
mp 2271 3314 18271
imp 2241 13620
imp 18273 89
imp 18274 89
imp 1170 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
spec 17989 5 18125
mp 2269 18284 3314
imp 18160 89
imp 18286 17987
imp 18141 18287
imp 18189 1822
imp 18289 89
imp 18290 89
imp 1170 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 2031 18299
imp 13002 18300
all 18301
imp 18208 89
imp 18211 1822
imp 18304 89
imp 18305 89
imp 1170 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
imp 18303 18314
imp 13433 18315
all 18316
all 18317
imp 18243 89
imp 18246 1822
imp 18320 89
imp 18321 89
imp 1170 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18319 18330
imp 13451 18331
all 18332
all 18333
all 18334
spec 1839 381 3314
spec 18335 137 18336
spec 18318 122 18337
spec 18302 17 18338
spec 18288 5 18339
mp 2226 18340 3314
mp 2186 18341 3314
mp 18283 18285 18342
intro 18343
mp 2272 18272 18344
intro 18345
intro 18346
intro 18347
gen 18348
gen 18349
gen 18350
gen 18351
gen 18352
gen 18353
mp 2283 17924 18354
intro 18355
imp 2269 114
imp 18283 18357
all 18358
all 18359
imp 2230 18360
all 18361
= 380 1157
imp 18363 89
all 18364
imp 18365 89
+ 1162 137
= 17 18367
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
imp 18366 18372
imp 18373 89
imp 18374 89
imp 13265 18375
imp 18376 89
imp 18377 89
imp 1170 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 13276 114
imp 18386 18387
all 18388
all 18389
ind 2230
subst 454 1 0 13382 5266
spec 13308 5 13380
mp 18386 18393 3314
subst 424 0 1 18392 18394
intro 18395
intro 18396
gen 18397
gen 18398
mp 18390 18391 18399
= 17 203
imp 18160 18401
imp 18286 424
imp 18403 89
imp 18402 18404
imp 18405 89
imp 18406 89
imp 18141 18407
imp 18408 89
imp 18409 89
all 18410
imp 3615 4501
all 18412
all 18413
imp 18414 3668
imp 18415 89
imp 18416 89
imp 1170 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
= 1 18144
imp 1992 18426
* 1195 1218
= 2005 18428
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 2003 18433
imp 18434 89
imp 1999 18435
imp 18436 89
imp 18427 18437
imp 18438 89
imp 18439 2024
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 204
imp 18444 89
imp 18446 114
imp 18447 89
imp 18445 18448
imp 18449 89
imp 18450 89
imp 18425 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 17987 18456
= 1 2006
imp 1702 18458
* 1671 379
= 1716 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
imp 1714 18465
imp 18466 89
imp 1710 18467
imp 18468 89
imp 18459 18469
imp 18470 89
imp 18471 1735
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 18476 204
imp 18476 89
imp 18478 114
imp 18479 89
imp 18477 18480
imp 18481 89
imp 18482 89
imp 18055 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18299 18488
all 18489
imp 13849 2179
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 18495 204
imp 18495 89
imp 18497 114
imp 18498 89
imp 18496 18499
imp 18500 89
imp 18501 89
imp 18084 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
imp 18314 18507
all 18508
all 18509
imp 3408 2150
= 3420 2162
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 3418 18516
imp 18517 89
imp 3414 18518
imp 18519 89
imp 18511 18520
imp 18521 89
imp 18522 2179
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 204
imp 18527 89
imp 18529 114
imp 18530 89
imp 18528 18531
imp 18532 89
imp 18533 89
imp 18114 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 18330 18539
all 18540
all 18541
all 18542
spec 2201 381 3314
spec 18543 137 18544
spec 18510 122 18545
spec 18490 17 18546
spec 18457 5 18547
mp 18283 18548 3314
imp 18444 18401
imp 18446 424
imp 18551 89
imp 18550 18552
imp 18553 89
imp 18554 89
imp 18425 18555
imp 18556 89
imp 18557 89
all 18558
imp 4436 4646
all 18560
all 18561
imp 18562 7974
imp 18563 89
imp 18564 89
imp 1170 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
= 1 18428
imp 1702 18574
* 1671 2018
= 1716 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 1714 18581
imp 18582 89
imp 1710 18583
imp 18584 89
imp 18575 18585
imp 18586 89
imp 18587 1735
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 204
imp 18592 89
imp 18594 114
imp 18595 89
imp 18593 18596
imp 18597 89
imp 18598 89
imp 18573 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18027 18604
imp 1802 4646
all 18606
all 18607
imp 18608 1822
imp 18609 89
imp 18610 89
imp 1170 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 13810 2137
imp 18620 89
imp 18621 89
imp 1170 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 13854 204
imp 13856 114
imp 18632 89
imp 18631 18633
imp 18634 89
imp 18635 89
imp 18630 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18619 18641
all 18642
imp 4766 1735
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
imp 18648 1247
imp 18648 89
imp 18650 1261
imp 18651 89
imp 18649 18652
imp 18653 89
imp 1189 18654
imp 1802 18655
all 18656
all 18657
imp 18658 1822
imp 18659 89
imp 18660 89
imp 1170 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 13894 2137
imp 18670 89
imp 18671 89
imp 1170 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 13938 204
imp 13940 114
imp 18682 89
imp 18681 18683
imp 18684 89
imp 18685 89
imp 18680 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18669 18691
all 18692
all 18693
imp 4816 1704
= 4828 1717
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 4826 18700
imp 18701 89
imp 4822 18702
imp 18703 89
imp 18695 18704
imp 18705 89
imp 18706 1735
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 18711 1247
imp 18711 89
imp 18713 1261
imp 18714 89
imp 18712 18715
imp 18716 89
imp 1189 18717
imp 1802 18718
all 18719
all 18720
imp 18721 1822
imp 18722 89
imp 18723 89
imp 1170 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 13988 2137
imp 18733 89
imp 18734 89
imp 1170 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 14030 204
imp 14032 114
imp 18745 89
imp 18744 18746
imp 18747 89
imp 18748 89
imp 18743 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 18732 18754
all 18755
all 18756
all 18757
spec 2201 739 3314
spec 18758 381 18759
spec 18694 137 18760
spec 18643 122 18761
spec 18605 5 18762
mp 17976 18763 3314
= 122 17
mp 18551 3314 3314
intro 18766
intro 18767
mp 18553 3314 18768
intro 18769
dne 18770
mp 18446 18771 3314
subst 333 17 1 18772 6227
imp 18414 13719
imp 18774 89
imp 18775 89
imp 1170 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
= 2174 4457
imp 18785 89
all 18786
imp 18787 89
+ 4462 381
= 17 18789
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 18788 18794
imp 18795 89
imp 18796 89
imp 18562 18797
imp 18798 89
imp 18799 89
imp 1170 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
all 18806
imp 18807 89
imp 18573 424
imp 18808 18809
imp 4566 13807
all 18811
all 18812
imp 18813 4662
imp 18814 89
imp 18815 89
imp 1170 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18813 8720
imp 18825 89
imp 18826 89
imp 1170 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 114
imp 18824 18836
all 18837
spec 18838 5 3314
spec 18810 1 18839
mp 18784 18840 3314
mp 18425 18841 3314
subst 424 1 17 18773 18842
= 122 6
imp 18444 18844
imp 18446 423
imp 18846 89
imp 18845 18847
mp 18846 3314 3314
intro 18849
intro 18850
mp 18848 3314 18851
intro 18852
dne 18853
mp 18446 18854 3314
subst 5322 5 17 18843 18855
mp 18765 3314 18856
intro 18857
mp 18550 3314 3314
intro 18859
intro 18860
mp 18553 3314 18861
intro 18862
dne 18863
mp 18444 18864 3314
subst 333 17 203 18865 6227
= 178 203
refl 6
law 18868
subst 18867 5 1 18842 18869
subst 15299 203 17 18866 18870
mp 18845 3314 3314
intro 18872
intro 18873
mp 18848 3314 18874
intro 18875
dne 18876
mp 18444 18877 3314
subst 5322 6 17 18871 18878
mp 18765 3314 18879
intro 18880
mp 18446 18858 18881
intro 18882
dne 18883
intro 18884
mp 18554 3314 3314
intro 18886
intro 18887
mp 18556 3314 18888
intro 18889
dne 18890
mp 18554 18885 18891
intro 18892
mp 18425 3314 3314
intro 18894
intro 18895
mp 18556 3314 18896
intro 18897
dne 18898
mp 18425 18893 18899
intro 18900
mp 18557 18901 3314
mp 18765 3314 18902
intro 18903
gen 18904
mp 18559 18764 18905
intro 18906
dne 18907
intro 18908
mp 18406 3314 3314
intro 18910
intro 18911
mp 18408 3314 18912
intro 18913
dne 18914
mp 18406 18909 18915
intro 18916
mp 18141 3314 3314
intro 18918
intro 18919
mp 18408 3314 18920
intro 18921
dne 18922
mp 18141 18917 18923
intro 18924
mp 18409 18925 3314
mp 37 3314 18926
intro 18927
gen 18928
mp 18411 18549 18929
intro 18930
dne 18931
intro 18932
intro 18933
gen 18934
gen 18935
intro 18936
gen 18937
mp 18362 18400 18938
gen 18939
gen 18940
gen 18941
mp 2234 18356 18942
intro 18943
imp 18411 89
= 122 203
imp 18444 18946
imp 18446 8444
imp 18948 89
imp 18947 18949
imp 18950 89
imp 18951 89
imp 18425 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
= 137 203
imp 18592 18958
imp 18594 5322
imp 18960 89
imp 18959 18961
imp 18962 89
imp 18963 89
imp 18573 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
spec 18967 1 3314
= 137 1163
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
imp 1161 18975
imp 18976 89
= 739 1240
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 1238 18982
imp 18983 89
imp 3642 18984
= 739 1254
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
imp 1253 18990
imp 18991 89
imp 3644 18992
imp 18993 89
imp 18985 18994
imp 18995 89
imp 8007 18996
imp 2454 18997
all 18998
all 18999
imp 19000 8031
imp 19001 89
imp 19002 89
imp 18977 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
spec 18423 17 3314
= 226 8041
imp 19010 89
all 19011
imp 19012 89
+ 8046 0
= 122 19014
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 19013 19019
imp 19020 89
= 1231 8056
imp 19022 89
all 19023
imp 19024 89
+ 8061 6
= 381 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
imp 19025 19031
imp 19032 89
imp 2111 19033
= 7 8056
imp 19035 89
all 19036
imp 19037 89
+ 8061 5
= 381 19039
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
imp 19038 19044
imp 19045 89
imp 2113 19046
imp 19047 89
imp 19034 19048
imp 19049 89
imp 1691 19050
imp 2072 19051
all 19052
all 19053
imp 19054 7946
imp 19055 89
imp 19056 89
imp 19021 19057
imp 19058 89
spec 19006 5 3314
mp 19021 3314 3314
imp 13933 3637
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
= 1231 8099
imp 19067 89
all 19068
imp 19069 89
+ 8104 6
= 739 19071
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
imp 19070 19076
imp 19077 89
imp 19066 19078
imp 19066 89
= 7 8099
imp 19081 89
all 19082
imp 19083 89
+ 8104 5
= 739 19085
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
imp 19084 19090
imp 19091 89
imp 19080 19092
imp 19093 89
imp 19079 19094
imp 19095 89
imp 8097 19096
imp 8084 19097
= 1231 8120
imp 19099 89
all 19100
imp 19101 89
+ 8125 6
= 1190 19103
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 19102 19108
imp 19109 89
imp 4494 19110
= 7 8120
imp 19112 89
all 19113
imp 19114 89
+ 8125 5
= 1190 19116
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
imp 19115 19121
imp 19122 89
imp 4496 19123
imp 19124 89
imp 19111 19125
imp 19126 89
imp 1503 19127
imp 8118 19128
all 19129
spec 19130 5 3314
spec 19098 1 19131
mp 2238 19132 8167
mp 1691 19133 3314
intro 19134
intro 19135
gen 19136
gen 19137
mp 19054 3314 19138
mp 7945 19139 3314
intro 19140
mp 19056 19061 19141
intro 19142
mp 19059 19060 19143
intro 19144
mp 19008 19009 19145
intro 19146
mp 18425 3314 19147
= 1231 8185
imp 19149 89
all 19150
imp 19151 89
+ 8190 6
= 122 19153
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
imp 19152 19158
imp 19159 89
spec 8239 203 8309
mp 8210 19161 3314
imp 18444 19160
= 7 8185
imp 19164 89
all 19165
imp 19166 89
+ 8190 5
= 122 19168
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
imp 19167 19173
imp 19174 89
imp 18446 19175
imp 19176 89
imp 19163 19177
= 1231 8212
imp 19179 89
all 19180
imp 19181 89
+ 8217 6
= 137 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19182 19188
imp 19189 89
imp 18592 19190
imp 18594 8237
imp 19192 89
imp 19191 19193
imp 19194 89
imp 8334 19195
imp 8319 19196
imp 2238 19051
all 19198
spec 19199 137 3314
spec 19197 1 19200
mp 8315 19201 8353
mp 7945 19202 3314
mp 19163 3314 3314
intro 19204
intro 19205
mp 19178 19203 19206
intro 19207
dne 19208
mp 18444 19209 3314
mp 19160 19162 19210
intro 19211
mp 18947 3314 19212
spec 8239 1 8309
mp 8210 19214 3314
mp 19176 3314 3314
intro 19216
intro 19217
mp 19178 19203 19218
intro 19219
dne 19220
mp 18446 19221 3314
mp 19175 19215 19222
intro 19223
mp 18948 19213 19224
intro 19225
mp 18951 19148 19226
intro 19227
mp 18954 18970 19228
intro 19229
mp 18969 3314 19230
intro 19231
gen 19232
mp 7947 7961 19233
intro 19234
dne 19235
intro 19236
mp 1823 3314 8370
intro 19238
dne 19239
mp 1821 19237 19240
intro 19241
mp 1805 3314 3314
intro 19243
intro 19244
mp 1823 3314 19245
intro 19246
dne 19247
mp 1805 19242 19248
intro 19249
mp 1824 3314 3314
intro 19251
intro 19252
mp 1826 3314 19253
intro 19254
dne 19255
mp 1824 19250 19256
intro 19257
mp 1170 3314 3314
intro 19259
intro 19260
mp 1826 3314 19261
intro 19262
dne 19263
mp 1170 19258 19264
intro 19265
mp 1827 19266 3314
mp 18957 3314 19267
intro 19268
gen 19269
mp 1829 3314 19270
intro 19271
dne 19272
mp 18945 3314 19273
intro 19274
gen 19275
mp 1832 3314 19276
intro 19277
dne 19278
intro 19279
gen 19280
gen 19281
gen 19282
gen 19283
gen 19284
mp 2202 18944 19285
intro 19286
spec 8446 0 8498
mp 2051 19288 3314
mp 1170 19289 3314
intro 19290
mp 2053 3314 8505
intro 19292
dne 19293
mp 2051 19291 19294
intro 19295
mp 2039 3314 3314
intro 19297
intro 19298
mp 2053 3314 19299
intro 19300
dne 19301
mp 2039 19296 19302
intro 19303
mp 2054 3314 3314
intro 19305
intro 19306
mp 2056 3314 19307
intro 19308
dne 19309
mp 2054 19304 19310
intro 19311
mp 2056 3314 19261
intro 19313
dne 19314
mp 1170 19312 19315
intro 19316
mp 2057 19317 3314
mp 290 3314 19318
intro 19319
gen 19320
mp 2059 3314 19321
intro 19322
dne 19323
mp 291 3314 19324
intro 19325
gen 19326
mp 2062 3314 19327
intro 19328
dne 19329
intro 19330
gen 19331
gen 19332
gen 19333
gen 19334
mp 2068 19287 19335
intro 19336
spec 861 1 3314
gen 19338
mp 862 19337 19339
intro 19340
imp 2685 89
all 19342
imp 19343 89
imp 1989 19344
all 19345
imp 2671 89
all 19347
imp 19348 89
ind 1989
spec 19347 51 3314
spec 1921 1 3314
mp 1921 19351 19352
intro 19353
mp 19349 19350 19354
imp 5807 89
all 19356
imp 19357 89
spec 19356 7674 3314
s 5905
+ 19360 1
= 19361 2244
imp 19362 89
all 19363
imp 19364 89
+ 2249 5905
= 17 19366
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
imp 19365 19371
imp 19372 89
imp 19373 89
imp 5796 19374
imp 19375 89
imp 19376 89
imp 1890 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 2715 19385
s 7010
+ 19387 1
= 19388 1808
imp 19389 89
all 19390
imp 19391 89
+ 1813 7010
= 17 19393
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
imp 19392 19398
imp 19399 89
imp 19400 89
imp 5819 19401
imp 19402 89
imp 19403 89
imp 1890 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 3191 19412
all 19413
spec 1985 17 3314
spec 19414 5 19415
spec 19386 1 19416
mp 1952 19417 3314
mp 1982 19359 19418
intro 19419
mp 19358 3314 19420
intro 19421
gen 19422
mp 1988 3314 19423
intro 19424
dne 19425
intro 19426
gen 19427
mp 19346 19355 19428
gen 19429
mp 1991 19341 19430
intro 19431
* 137 739
s 19433
+ 19434 1
= 19435 2244
imp 19436 89
all 19437
imp 19438 89
+ 2249 19433
= 17 19440
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 19439 19445
imp 19446 89
imp 19447 89
imp 5796 19448
imp 19449 89
imp 19450 89
imp 1890 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 13646 2955
all 19460
all 19461
* 381 1190
s 19463
+ 19464 1
= 19465 13651
imp 19466 89
all 19467
imp 19468 89
+ 13656 19463
= 17 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19469 19475
imp 19476 89
imp 19477 89
imp 19462 19478
imp 19479 89
imp 19480 89
imp 1890 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
= 7 1374
imp 19490 89
all 19491
imp 19492 89
* 1 1374
+ 19494 5
= 739 19495
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 19493 19500
imp 19501 89
imp 19502 1189
imp 13646 19503
all 19504
all 19505
imp 19506 89
imp 19477 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 1503 1189
imp 8118 19515
all 19516
all 19517
imp 19518 89
imp 13748 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
= 1671 1640
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 1638 19532
imp 19533 89
imp 19534 1189
imp 1632 19535
all 19536
all 19537
imp 19538 89
imp 1628 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
all 19547
all 19548
spec 1663 5 3314
spec 19549 1 19550
spec 1661 253 19551
spec 19527 7785 19552
imp 8118 4370
all 19554
all 19555
* 739 1195
s 19557
+ 19558 1
= 19559 13735
imp 19560 89
all 19561
imp 19562 89
+ 13740 19557
= 17 19564
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 19563 19569
imp 19570 89
imp 19571 89
imp 19556 19572
imp 19573 89
imp 19574 89
imp 1890 19575
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
= 179 3631
imp 19584 89
all 19585
imp 19586 89
imp 19587 4452
all 19588
all 19589
* 1190 1671
s 19591
+ 19592 1
* 8740 5
s 19594
= 19593 19595
imp 19596 89
all 19597
imp 19598 89
* 1 19595
+ 19600 19591
= 17 19601
imp 19602 89
all 19603
imp 19604 89
imp 19605 89
imp 19599 19606
imp 19607 89
imp 19608 89
imp 19590 19609
imp 19610 89
imp 19611 89
imp 1890 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
= 122 1883
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 1882 19625
imp 19626 89
= 381 4362
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 4361 19632
imp 19633 89
imp 7954 19634
imp 8118 19635
all 19636
all 19637
= 122 19564
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 19563 19643
imp 19644 89
imp 19645 89
imp 19638 19646
imp 19647 89
imp 19648 89
imp 19627 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
spec 19618 5 3314
spec 19652 1 3314
= 961 8447
imp 19657 89
all 19658
imp 19659 89
+ 8452 51
= 137 19661
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 19660 19666
imp 19667 89
= 226 1218
imp 19669 89
all 19670
imp 19671 89
= 226 2018
imp 19673 89
all 19674
imp 19675 89
* 51 137
s 19677
= 7 19678
imp 19679 89
all 19680
imp 19681 89
* 1 19678
+ 19683 5
= 381 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19682 19689
imp 19690 89
imp 19691 8443
imp 19676 19692
spec 19505 0 3314
spec 19693 51 19694
spec 251 381 3314
mp 19672 19695 19696
mp 19668 19697 3314
mp 1890 3314 19698
imp 11541 89
* 1232 381
s 19701
= 2942 19702
imp 19703 89
all 19704
imp 19705 89
* 1 19702
+ 19707 2940
= 739 19708
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
imp 19706 19713
imp 19714 89
= 5236 1729
imp 19716 89
all 19717
imp 19718 89
= 941 2100
imp 19720 89
all 19721
imp 19722 89
* 940 739
s 19724
= 7 19725
imp 19726 89
all 19727
imp 19728 89
* 1 19725
+ 19730 5
= 1190 19731
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
imp 19729 19736
imp 19737 89
* 940 137
s 19739
= 7 19740
imp 19741 89
all 19742
imp 19743 89
* 1 19740
+ 19745 5
= 381 19746
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
imp 19744 19751
imp 19752 89
imp 19738 19753
imp 19723 19754
* 1 1195
imp 1647 19502
imp 19587 19757
all 19758
spec 19759 6 3314
spec 19755 19756 19760
= 941 6
imp 19762 89
all 19763
imp 19764 89
imp 5196 19765
spec 185 6 3314
spec 19766 1190 19767
mp 2454 19768 3314
mp 19719 19761 19769
= 402 1671
imp 19771 89
all 19772
imp 19773 89
* 253 739
s 19775
= 7 19776
imp 19777 89
all 19778
imp 19779 89
* 1 19776
+ 19781 5
= 1190 19782
imp 19783 89
all 19784
imp 19785 89
imp 19786 89
imp 19780 19787
imp 19788 89
= 4357 19725
imp 19790 89
all 19791
imp 19792 89
+ 19730 4355
= 1190 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 19793 19799
imp 19800 89
imp 19789 19801
imp 19774 19802
* 1232 1190
s 19804
= 4439 19805
imp 19806 89
all 19807
imp 19808 89
* 1 19805
+ 19810 4437
= 1195 19811
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
imp 19809 19816
imp 19817 89
imp 1647 19818
imp 4436 19819
all 19820
spec 19821 5 3314
spec 19803 1 19822
mp 2454 19823 3314
all 19759
= 179 4483
imp 19826 89
all 19827
imp 19828 89
imp 19829 1681
all 19830
all 19831
= 402 2100
imp 19833 89
all 19834
imp 19835 89
imp 1574 19789
imp 19836 19837
imp 19832 19838
= 179 4628
imp 19840 89
all 19841
imp 19842 89
* 178 1671
s 19844
= 7 19845
imp 19846 89
all 19847
imp 19848 89
* 1 19845
+ 19850 5
= 1706 19851
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
imp 19849 19856
imp 19857 89
imp 19858 1647
imp 19843 19859
all 19860
all 19861
imp 19502 1647
imp 19587 19863
imp 19862 19864
all 19865
* 178 1706
s 19867
= 7 19868
imp 19869 89
all 19870
imp 19871 89
* 1 19868
+ 19873 5
= 2077 19874
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
imp 19872 19879
imp 19880 89
imp 19881 1680
imp 713 19882
all 19883
all 19884
imp 1503 1680
imp 647 19886
imp 19885 19887
all 19888
all 19889
* 178 2077
s 19891
= 7 19892
imp 19893 89
all 19894
imp 19895 89
* 1 19892
+ 19897 5
= 3410 19898
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
imp 19896 19903
imp 19904 89
= 1706 1496
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 1494 19910
imp 19911 89
imp 19905 19912
imp 713 19913
all 19914
all 19915
= 1195 1593
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
imp 1591 19921
imp 19922 89
imp 19923 19858
imp 647 19924
imp 19916 19925
all 19926
all 19927
all 19928
* 178 3410
s 19930
= 7 19931
imp 19932 89
all 19933
imp 19934 89
* 1 19931
+ 19936 5
= 3723 19937
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
imp 19935 19942
imp 19943 89
imp 19944 1503
imp 713 19945
all 19946
all 19947
imp 1691 19881
imp 647 19949
imp 19948 19950
all 19951
all 19952
all 19953
all 19954
= 3813 1673
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
imp 1670 19960
imp 19961 89
imp 19962 1503
imp 713 19963
all 19964
all 19965
= 3410 1496
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 1494 19971
imp 19972 89
imp 1691 19973
imp 647 19974
imp 19966 19975
all 19976
all 19977
all 19978
all 19979
all 19980
spec 1700 381 3314
spec 19981 137 19982
spec 19955 122 19983
spec 19929 17 19984
spec 19890 2018 19985
spec 19866 5 19986
spec 19839 1 19987
mp 19825 19988 3314
mp 13646 19989 3314
mp 1189 19990 3314
mp 19502 19824 19991
mp 19715 19770 19992
intro 19993
= 25 1195
imp 19995 89
all 19996
imp 19997 89
imp 425 5196
imp 131 19999
spec 220 5 3314
spec 20000 1190 20001
= 402 6
imp 20003 89
all 20004
imp 20005 89
imp 20006 131
spec 450 5 3314
spec 20007 1190 20008
mp 13646 20009 3314
mp 19998 20002 20010
mp 19700 20011 3314
mp 2454 19994 20012
mp 2954 3314 20013
intro 20014
* 17 1706
s 20016
+ 20017 1
* 1230 137
s 20019
= 20018 20020
imp 20021 89
all 20022
imp 20023 89
* 1 20020
+ 20025 20016
= 381 20026
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 20024 20031
imp 20032 89
subst 353 5 1190 3314 5253
s 2100
* 20035 137
s 20036
= 4357 20037
imp 20038 89
all 20039
imp 20040 89
* 1 20037
+ 20042 4355
= 381 20043
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
imp 20041 20048
imp 20049 89
* 1729 122
s 20051
= 7 20052
imp 20053 89
all 20054
imp 20055 89
* 1 20052
+ 20057 5
= 137 20058
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 20056 20063
imp 20064 89
= 2019 20052
imp 20066 89
all 20067
imp 20068 89
+ 20057 1190
= 137 20070
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 20069 20075
imp 20076 89
* 2100 137
s 20078
= 1730 20079
imp 20080 89
all 20081
imp 20082 89
* 1 20079
+ 20084 1195
= 381 20085
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
imp 20083 20090
imp 20091 89
= 7 20079
imp 20093 89
all 20094
imp 20095 89
+ 20084 5
= 381 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20096 20102
imp 20103 89
= 1190 1
imp 20104 20105
imp 20092 20106
* 3631 381
s 20108
= 179 20109
imp 20110 89
all 20111
imp 20112 89
* 1 20109
+ 20114 17
= 739 20115
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 20113 20120
imp 20121 89
= 7 20109
imp 20123 89
all 20124
imp 20125 89
+ 20114 5
= 739 20127
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 20126 20132
imp 20133 89
imp 20134 114
imp 20122 20135
all 20136
= 179 19776
imp 20138 89
all 20139
imp 20140 89
+ 19781 17
= 1190 20142
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 20141 20147
imp 20148 89
imp 19789 114
imp 20149 20150
all 20151
all 20152
= 1195 1447
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 1445 20158
imp 20159 89
= 1195 1567
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 1566 20165
imp 20166 89
imp 20167 114
imp 20160 20168
all 20169
all 20170
all 20171
spec 1580 122 3314
spec 20172 17 20173
spec 20153 1190 20174
spec 20137 739 20175
spec 20107 1 20176
* 1729 381
s 20178
= 2019 20179
imp 20180 89
all 20181
imp 20182 89
* 1 20179
+ 20184 1190
= 739 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20183 20190
imp 20191 89
= 1730 1729
imp 20193 89
all 20194
imp 20195 89
= 2101 2100
imp 20197 89
all 20198
imp 20199 89
* 2100 739
s 20201
= 7 20202
imp 20203 89
all 20204
imp 20205 89
* 1 20202
+ 20207 5
= 1190 20208
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
imp 20206 20213
imp 20214 89
imp 20215 20104
imp 20200 20216
spec 19759 1190 3314
spec 20217 739 20218
spec 102 2018 3314
mp 20196 20219 20220
mp 20192 20221 3314
mp 20077 20177 20222
= 179 1410
imp 20224 89
all 20225
imp 20226 89
* 1 1410
+ 20228 17
= 381 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20227 20234
imp 20235 89
subst 20236 5 1190 3314 3314
mp 20065 20223 20237
subst 20050 739 1 20238 3314
subst 20033 1190 5 20034 20239
mp 2954 3314 20240
intro 20241
mp 19700 20015 20242
intro 20243
dne 20244
intro 20245
intro 20246
gen 20247
gen 20248
mp 19462 3314 20249
mp 19477 20250 3314
intro 20251
mp 19480 19699 20252
intro 20253
mp 19483 19656 20254
intro 20255
mp 19654 19655 20256
intro 20257
intro 20258
mp 19506 3314 3314
intro 20260
intro 20261
mp 19508 3314 20262
intro 20263
dne 20264
mp 19506 20259 20265
intro 20266
mp 19477 3314 3314
intro 20268
intro 20269
mp 19508 3314 20270
intro 20271
dne 20272
mp 19477 20267 20273
intro 20274
mp 19509 20275 3314
mp 19620 3314 20276
intro 20277
gen 20278
mp 19511 3314 20279
intro 20280
dne 20281
mp 19583 3314 20282
intro 20283
gen 20284
mp 19514 19553 20285
intro 20286
dne 20287
intro 20288
mp 1628 3314 3314
intro 20290
intro 20291
mp 1942 3314 20292
intro 20293
dne 20294
mp 1628 20289 20295
intro 20296
mp 1941 3314 3314
intro 20298
intro 20299
mp 1942 3314 20300
intro 20301
dne 20302
mp 1941 20297 20303
intro 20304
mp 1943 3314 3314
intro 20306
intro 20307
mp 1945 3314 20308
intro 20309
dne 20310
mp 1943 20305 20311
intro 20312
mp 1945 3314 8394
intro 20314
dne 20315
mp 1890 20313 20316
intro 20317
mp 1946 20318 3314
mp 19489 3314 20319
intro 20320
gen 20321
mp 1948 3314 20322
intro 20323
dne 20324
mp 19459 3314 20325
intro 20326
gen 20327
mp 1951 3314 20328
intro 20329
dne 20330
intro 20331
gen 20332
gen 20333
gen 20334
mp 1986 19432 20335
intro 20336
= 51 1883
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
imp 1882 20342
imp 20343 89
= 51 1182
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
imp 1180 20349
imp 20350 89
s 17395
+ 20352 1
= 20353 1234
imp 20354 89
all 20355
imp 20356 89
+ 1239 17395
= 51 20358
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 20357 20363
imp 20364 89
imp 20351 20365
imp 1174 20366
all 20367
all 20368
imp 20344 89
imp 20369 20370
imp 20371 89
imp 20372 89
imp 20344 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
spec 1919 51 3314
s 895
= 961 20380
imp 20381 89
all 20382
imp 20383 89
* 1 20380
+ 20385 51
= 51 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 20384 20391
imp 20392 89
* 178 51
s 20394
= 7 20395
imp 20396 89
all 20397
imp 20398 89
* 1 20395
+ 20400 5
= 51 20401
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
imp 20399 20406
imp 20407 89
s 7676
+ 20409 1
* 1232 51
s 20411
= 20410 20412
imp 20413 89
all 20414
imp 20415 89
* 1 20412
+ 20417 7676
= 51 20418
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
imp 20416 20423
imp 20424 89
imp 20408 20425
imp 1174 20426
all 20427
all 20428
imp 20393 89
imp 20429 20430
imp 20431 89
imp 20432 89
imp 20393 20433
imp 20434 89
spec 20376 51 3314
= 7578 20380
spec 20382 0 3314
= 1 20380
= 20380 1
= 20380 203
refl 20380
law 20442
subst 20441 895 51 6442 20443
subst 20440 452 7582 7598 20444
subst 20439 20380 7582 20445 20443
subst 7581 7582 20380 20446 7607
mp 20437 20438 20447
intro 20448
mp 20384 3314 20449
* 0 20380
+ 20451 51
= 51 20452
spec 20388 0 3314
= 1 20452
= 20452 1
+ 0 51
spec 3 51 3314
= 20452 6299
= 20451 1
* 0 7582
spec 49 7582 3314
= 20451 48
refl 20451
law 20464
subst 20463 20380 7582 20445 20465
subst 20460 20461 0 20462 20466
refl 20452
law 20468
subst 20459 20451 0 20467 20469
subst 20456 20457 51 20458 20470
subst 20455 20452 51 20471 20469
mp 20453 20454 20472
intro 20473
mp 20390 20450 20474
intro 20475
mp 20393 3314 20476
= 179 17
imp 20478 89
all 20479
imp 20480 89
spec 191 5 3314
= 402 0
imp 20483 89
all 20484
imp 20485 89
imp 107 5196
imp 20486 20487
spec 8161 0 8162
spec 20488 5 20489
mp 1174 20490 3314
mp 13280 20491 13390
mp 20481 20482 20492
intro 20493
dne 20494
intro 20495
intro 20496
gen 20497
gen 20498
mp 20429 3314 20499
mp 20393 20500 20476
intro 20501
mp 20432 20477 20502
intro 20503
mp 20435 20436 20504
intro 20505
mp 20378 20379 20506
intro 20507
gen 20508
mp 1922 20337 20509
intro 20510
imp 1833 89
all 20512
imp 20513 89
imp 1874 20514
all 20515
imp 2063 89
all 20517
imp 20518 89
ind 1874
spec 20517 0 3314
imp 2017 1224
imp 20522 89
imp 20523 89
all 20524
imp 20525 89
imp 20526 1247
imp 20526 89
imp 20528 1261
imp 20529 89
imp 20527 20530
imp 20531 89
imp 1189 20532
imp 1174 20533
all 20534
all 20535
imp 20536 1270
imp 20537 89
imp 20538 89
imp 1170 20539
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
imp 1702 1193
= 1716 1206
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
imp 1714 20553
imp 20554 89
imp 1710 20555
imp 20556 89
imp 20548 20557
imp 20558 89
imp 20559 1224
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20564 1247
imp 20564 89
imp 20566 1261
imp 20567 89
imp 20565 20568
imp 20569 89
imp 1189 20570
imp 1174 20571
all 20572
all 20573
imp 20574 1270
imp 20575 89
imp 20576 89
imp 1170 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
all 20585
spec 1283 17 3314
spec 20586 5 20587
spec 20547 1 20588
mp 1281 20521 20589
intro 20590
mp 20519 20520 20591
imp 2269 89
all 20593
imp 20594 89
spec 20593 1 3314
imp 2186 2269
imp 2148 20597
imp 1802 3649
all 20599
all 20600
imp 20601 1822
imp 20602 89
imp 20603 89
imp 1170 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 1249 20612
imp 12966 20613
all 20614
imp 3745 1735
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 20620 1247
imp 20620 89
imp 20622 1261
imp 20623 89
imp 20621 20624
imp 20625 89
imp 1189 20626
imp 1632 20627
all 20628
all 20629
imp 20630 1751
imp 20631 89
imp 20632 89
imp 1170 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 2017 1792
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
imp 1802 20627
all 20648
all 20649
imp 20650 1822
imp 20651 89
imp 20652 89
imp 1170 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 20647 20661
imp 20641 20662
all 20663
all 20664
imp 3811 1704
= 3823 1717
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 3821 20671
imp 20672 89
imp 3817 20673
imp 20674 89
imp 20666 20675
imp 20676 89
imp 20677 1735
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 1247
imp 20682 89
imp 20684 1261
imp 20685 89
imp 20683 20686
imp 20687 89
imp 1189 20688
imp 1632 20689
all 20690
all 20691
imp 20692 1751
imp 20693 89
imp 20694 89
imp 1170 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
imp 1702 1765
= 1716 1776
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
imp 1714 20709
imp 20710 89
imp 1710 20711
imp 20712 89
imp 20704 20713
imp 20714 89
imp 20715 1792
imp 20716 89
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
imp 1802 20689
all 20722
all 20723
imp 20724 1822
imp 20725 89
imp 20726 89
imp 1170 20727
imp 20728 89
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20721 20735
imp 20703 20736
all 20737
all 20738
all 20739
spec 1839 137 3314
spec 20740 122 20741
spec 20665 17 20742
spec 20615 5 20743
spec 20598 1 20744
mp 1762 20745 3314
mp 1798 20746 3314
mp 1833 20596 20747
intro 20748
mp 20595 3314 20749
intro 20750
spec 20593 203 3314
= 941 2244
imp 20753 89
all 20754
imp 20755 89
+ 2249 253
= 17 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20756 20762
imp 20763 89
imp 20764 89
imp 2241 20765
imp 20766 89
imp 20767 89
imp 1170 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 2184 20776
imp 2148 20777
imp 20601 1853
imp 20779 89
imp 20780 89
imp 1170 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 1229 20789
imp 12966 20790
all 20791
imp 20650 1853
imp 20793 89
imp 20794 89
imp 1170 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 20646 20803
imp 20641 20804
all 20805
all 20806
imp 20724 1853
imp 20808 89
imp 20809 89
imp 1170 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20720 20818
imp 20703 20819
all 20820
all 20821
all 20822
spec 1870 137 3314
spec 20823 122 20824
spec 20807 17 20825
spec 20792 5 20826
spec 20778 1 20827
mp 1762 20828 3314
mp 1797 20829 3314
mp 1864 20752 20830
intro 20831
mp 20595 3314 20832
intro 20833
mp 1798 20751 20834
intro 20835
dne 20836
mp 20595 3314 20837
intro 20838
gen 20839
mp 1873 3314 20840
intro 20841
dne 20842
intro 20843
gen 20844
mp 20516 20592 20845
gen 20846
gen 20847
gen 20848
mp 1878 20511 20849
intro 20850
+ 2242 1
= 20852 13651
imp 20853 89
all 20854
imp 20855 89
+ 13656 382
= 17 20857
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 20856 20862
imp 20863 89
imp 20864 89
imp 17952 20865
imp 20866 89
imp 20867 89
imp 1170 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20864 19507
imp 20877 89
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
all 20882
spec 19527 178 19552
+ 3717 1
= 20885 13735
imp 20886 89
all 20887
imp 20888 89
+ 13740 1218
= 17 20890
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
imp 20889 20895
imp 20896 89
imp 20897 89
imp 17992 20898
imp 20899 89
imp 20900 89
imp 1170 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 19587 4646
all 20910
all 20911
+ 8240 1
= 20913 19595
imp 20914 89
all 20915
imp 20916 89
+ 19600 2018
= 17 20918
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
imp 20917 20923
imp 20924 89
imp 20925 89
imp 20912 20926
imp 20927 89
imp 20928 89
imp 1170 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
imp 18592 20864
= 2174 13651
imp 20939 89
all 20940
imp 20941 89
+ 13656 381
= 17 20943
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 20942 20948
imp 20949 89
imp 18594 20950
imp 20951 89
imp 20938 20952
imp 20953 89
= 122 1163
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 1161 20959
imp 20960 89
= 381 1240
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
imp 1238 20966
imp 20967 89
imp 4494 20968
= 381 1254
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 1253 20974
imp 20975 89
imp 4496 20976
imp 20977 89
imp 20969 20978
imp 20979 89
imp 7954 20980
imp 8118 20981
all 20982
all 20983
= 122 20890
imp 20985 89
all 20986
imp 20987 89
imp 20988 89
imp 20889 20989
imp 20990 89
imp 20991 89
imp 20984 20992
imp 20993 89
imp 20994 89
imp 20961 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
spec 20935 5 3314
spec 20998 1 3314
= 226 8447
imp 21003 89
all 21004
imp 21005 89
+ 8452 0
= 137 21007
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
imp 21006 21012
imp 21013 89
spec 19693 0 19694
mp 19672 21015 19696
mp 21014 21016 3314
mp 1170 3314 21017
= 1231 19702
imp 21019 89
all 21020
imp 21021 89
+ 19707 6
= 739 21023
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
imp 21022 21028
imp 21029 89
spec 19755 203 19760
mp 19719 21031 19769
imp 3642 21030
= 7 19702
imp 21034 89
all 21035
imp 21036 89
+ 19707 5
= 739 21038
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
imp 21037 21043
imp 21044 89
imp 3644 21045
imp 21046 89
imp 21033 21047
= 1 3619
imp 3719 21049
* 3410 379
= 3733 21051
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
imp 3731 21056
imp 21057 89
imp 3727 21058
imp 21059 89
imp 21050 21060
imp 21061 89
imp 21062 4489
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
= 1231 19725
imp 21068 89
all 21069
imp 21070 89
+ 19730 6
= 1190 21072
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
imp 21071 21077
imp 21078 89
imp 21067 21079
imp 21067 89
imp 21081 19738
imp 21082 89
imp 21080 21083
imp 21084 89
imp 19789 21085
imp 19774 21086
= 1231 19805
imp 21088 89
all 21089
imp 21090 89
+ 19810 6
= 1195 21092
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
imp 21091 21097
imp 21098 89
imp 4639 21099
= 7 19805
imp 21101 89
all 21102
imp 21103 89
+ 19810 5
= 1195 21105
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
imp 21104 21110
imp 21111 89
imp 4641 21112
imp 21113 89
imp 21100 21114
imp 21115 89
imp 1647 21116
imp 4436 21117
all 21118
spec 21119 5 3314
spec 21087 1 21120
mp 2454 21121 3314
mp 19502 21122 19991
mp 21033 3314 3314
intro 21124
intro 21125
mp 21048 21123 21126
intro 21127
dne 21128
mp 3642 21129 3314
mp 21030 21032 21130
intro 21131
mp 3643 3314 21132
spec 19755 1 19760
mp 19719 21134 19769
mp 21046 3314 3314
intro 21136
intro 21137
mp 21048 21123 21138
intro 21139
dne 21140
mp 3644 21141 3314
mp 21045 21135 21142
intro 21143
mp 3645 21133 21144
intro 21145
intro 21146
mp 2454 21147 20012
mp 3648 3314 21148
intro 21149
* 2077 6
= 1 21151
imp 3719 21152
= 3733 4613
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 3731 21158
imp 21159 89
imp 3727 21160
imp 21161 89
imp 21153 21162
imp 21163 89
imp 21164 4489
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
= 5236 20020
imp 21170 89
all 21171
imp 21172 89
+ 20025 178
= 381 21174
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
imp 21173 21179
imp 21180 89
imp 21169 21181
imp 21169 89
= 179 20020
imp 21184 89
all 21185
imp 21186 89
+ 20025 17
= 381 21188
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
imp 21187 21193
imp 21194 89
imp 21183 21195
imp 21196 89
imp 21182 21197
imp 21198 89
* 2077 2100
= 1 21200
imp 3719 21201
* 3410 3631
= 3733 21203
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
imp 3731 21208
imp 21209 89
imp 3727 21210
imp 21211 89
imp 21202 21212
imp 21213 89
imp 21214 4489
imp 21215 89
imp 21216 89
all 21217
imp 21218 89
= 1231 20037
imp 21220 89
all 21221
imp 21222 89
+ 20042 6
= 381 21224
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
imp 21223 21229
imp 21230 89
imp 21219 21231
imp 21219 89
= 7 20037
imp 21234 89
all 21235
imp 21236 89
+ 20042 5
= 381 21238
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 21237 21243
imp 21244 89
imp 21233 21245
imp 21246 89
imp 21232 21247
imp 21248 89
subst 21249 739 1 20238 3314
subst 21199 1190 5 20034 21250
mp 3648 3314 21251
intro 21252
mp 19700 21150 21253
intro 21254
dne 21255
intro 21256
intro 21257
gen 21258
gen 21259
mp 17952 3314 21260
mp 20864 21261 3314
intro 21262
mp 20867 21018 21263
intro 21264
mp 20870 21002 21265
intro 21266
mp 21000 21001 21267
intro 21268
intro 21269
intro 3314
mp 20938 3314 21271
mp 18592 3314 3314
intro 21273
dne 21274
intro 21275
mp 20951 21272 21276
intro 21277
mp 20954 21270 21278
intro 21279
mp 20877 3314 20262
intro 21281
dne 21282
mp 19506 21280 21283
intro 21284
mp 20864 3314 3314
intro 21286
intro 21287
mp 20877 3314 21288
intro 21289
dne 21290
mp 20864 21285 21291
intro 21292
mp 20878 21293 3314
mp 20937 3314 21294
intro 21295
gen 21296
mp 20880 3314 21297
intro 21298
dne 21299
mp 20909 3314 21300
intro 21301
gen 21302
mp 20883 20884 21303
intro 21304
dne 21305
intro 21306
mp 1752 3314 20292
intro 21308
dne 21309
mp 1628 21307 21310
intro 21311
mp 1750 3314 3314
intro 21313
intro 21314
mp 1752 3314 21315
intro 21316
dne 21317
mp 1750 21312 21318
intro 21319
mp 1753 3314 3314
intro 21321
intro 21322
mp 1755 3314 21323
intro 21324
dne 21325
mp 1753 21320 21326
intro 21327
mp 1755 3314 19261
intro 21329
dne 21330
mp 1170 21328 21331
intro 21332
mp 1756 21333 3314
mp 20876 3314 21334
intro 21335
gen 21336
mp 1758 3314 21337
intro 21338
dne 21339
mp 17949 3314 21340
intro 21341
gen 21342
mp 1761 3314 21343
intro 21344
dne 21345
intro 21346
intro 21347
gen 21348
gen 21349
gen 21350
gen 21351
gen 21352
mp 1871 20851 21353
intro 21354
imp 20950 89
imp 17952 21356
imp 21357 89
imp 21358 89
imp 1170 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
all 21365
imp 21366 89
imp 20950 19507
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
all 21373
spec 19527 17 19552
= 1219 13735
imp 21376 89
all 21377
imp 21378 89
+ 13740 739
= 17 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21379 21385
imp 21386 89
imp 21387 89
imp 17992 21388
imp 21389 89
imp 21390 89
imp 1170 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
= 2019 19595
imp 21400 89
all 21401
imp 21402 89
+ 19600 1190
= 17 21404
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
imp 21403 21409
imp 21410 89
imp 21411 89
imp 20912 21412
imp 21413 89
imp 21414 89
imp 1170 21415
imp 21416 89
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
= 122 21380
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
imp 21379 21428
imp 21429 89
imp 21430 89
imp 20984 21431
imp 21432 89
imp 21433 89
imp 20961 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
spec 21421 5 3314
spec 21437 1 3314
mp 20950 21261 3314
intro 21442
mp 21358 21018 21443
intro 21444
mp 21361 21441 21445
intro 21446
mp 21439 21440 21447
intro 21448
intro 21449
mp 20938 3314 21276
mp 20951 21451 21271
intro 21452
mp 20954 21450 21453
intro 21454
mp 21368 3314 20262
intro 21456
dne 21457
mp 19506 21455 21458
intro 21459
mp 20950 3314 3314
intro 21461
intro 21462
mp 21368 3314 21463
intro 21464
dne 21465
mp 20950 21460 21466
intro 21467
mp 21369 21468 3314
mp 21423 3314 21469
intro 21470
gen 21471
mp 21371 3314 21472
intro 21473
dne 21474
mp 21399 3314 21475
intro 21476
gen 21477
mp 21374 21375 21478
intro 21479
dne 21480
intro 21481
mp 1628 21482 21310
intro 21483
mp 1750 21484 21318
intro 21485
mp 1753 21486 21326
intro 21487
mp 1170 21488 21331
intro 21489
mp 1756 21490 3314
mp 21367 3314 21491
intro 21492
gen 21493
mp 1758 3314 21494
intro 21495
dne 21496
mp 18283 3314 21497
intro 21498
gen 21499
mp 1761 3314 21500
intro 21501
dne 21502
intro 21503
intro 21504
gen 21505
gen 21506
gen 21507
gen 21508
gen 21509
mp 1840 21355 21510
intro 21511
* 253 1190
s 21513
= 7 21514
imp 21515 89
all 21516
imp 21517 89
* 1 21514
+ 21519 5
= 1195 21520
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
imp 21518 21525
imp 21526 89
imp 21527 89
all 21528
imp 1680 89
all 21530
imp 21531 89
= 1706 1182
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
imp 1180 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
all 21542
spec 1337 739 3314
spec 21543 381 21544
spec 21532 5 21545
= 179 21514
imp 21547 89
all 21548
imp 21549 89
+ 21519 17
= 1195 21551
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
imp 21550 21556
imp 21557 89
* 379 1195
s 21559
= 7 21560
imp 21561 89
all 21562
imp 21563 89
* 1 21560
+ 21565 5
= 1671 21566
imp 21567 89
all 21568
imp 21569 89
imp 21570 89
imp 21564 21571
imp 21572 89
* 379 739
s 21574
= 179 21575
imp 21576 89
all 21577
imp 21578 89
* 1 21575
+ 21580 17
= 1190 21581
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
imp 21579 21586
imp 21587 89
= 7 21575
imp 21589 89
all 21590
imp 21591 89
+ 21580 5
= 1190 21593
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
imp 21592 21598
imp 21599 89
imp 21600 114
imp 21588 21601
* 382 1190
s 21603
= 179 21604
imp 21605 89
all 21606
imp 21607 89
* 1 21604
+ 21609 17
= 1195 21610
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
imp 21608 21615
imp 21616 89
= 7 21604
imp 21618 89
all 21619
imp 21620 89
+ 21609 5
= 1195 21622
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 21621 21627
imp 21628 89
imp 21629 114
imp 21617 21630
all 21631
* 253 1195
s 21633
= 179 21634
imp 21635 89
all 21636
imp 21637 89
* 1 21634
+ 21639 17
= 1671 21640
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
imp 21638 21645
imp 21646 89
= 7 21634
imp 21648 89
all 21649
imp 21650 89
+ 21639 5
= 1671 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21651 21657
imp 21658 89
imp 21659 114
imp 21647 21660
all 21661
all 21662
= 1706 1447
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
imp 1445 21668
imp 21669 89
= 1706 1567
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
imp 1566 21675
imp 21676 89
imp 21677 114
imp 21670 21678
all 21679
all 21680
all 21681
spec 1580 381 3314
spec 21682 137 21683
spec 21663 17 21684
spec 21632 1 21685
spec 21602 5 21686
imp 21573 21600
imp 13484 21688
imp 1632 19859
all 21690
spec 21691 17 3314
spec 21689 1 21692
mp 13464 21693 3314
mp 21527 21694 3314
mp 8097 21687 21695
mp 8282 21696 3314
subst 21573 1 5 21697 3314
mp 21558 3314 21698
intro 21699
gen 21700
mp 21529 21546 21701
intro 21702
dne 21703
intro 21704
intro 21705
intro 21706
gen 21707
gen 21708
gen 21709
gen 21710
gen 21711
gen 21712
gen 21713
mp 1701 21512 21714
intro 21715
imp 1361 969
imp 230 21717
all 21718
+ 6607 1
= 21720 5
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
imp 21719 21725
imp 21726 89
imp 21727 89
imp 230 21728
imp 21729 89
imp 21730 89
all 21731
+ 16444 1
= 21733 5
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
imp 1307 21738
imp 21739 89
imp 21740 89
imp 230 21741
imp 21742 89
imp 21743 89
all 21744
imp 21745 89
spec 1317 123 3314
spec 21746 5 21747
imp 1680 1189
imp 2072 21749
all 21750
all 21751
imp 21752 89
imp 2214 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 1647 1600
imp 1632 21762
all 21763
all 21764
imp 21765 89
all 21766
imp 17835 969
imp 230 21768
all 21769
imp 1680 1600
imp 2072 21771
all 21772
all 21773
imp 21774 89
all 21775
imp 21776 89
imp 10287 21777
imp 21770 21778
imp 230 21779
imp 19858 1600
imp 713 21781
all 21782
all 21783
imp 21784 89
all 21785
imp 21786 89
imp 17708 21787
imp 1307 21788
imp 230 21789
all 21790
= 2077 1496
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
imp 1494 21796
imp 21797 89
imp 21798 1600
imp 713 21799
all 21800
all 21801
imp 21802 89
all 21803
imp 21804 89
imp 8152 21805
imp 1307 21806
imp 230 21807
all 21808
all 21809
spec 1613 137 3314
spec 21810 122 21811
spec 21791 17 21812
spec 21780 1 21813
mp 230 21814 3314
mp 21719 21815 3314
= 6999 6607
imp 21817 89
all 21818
imp 21819 89
= 10015 16444
imp 21821 89
all 21822
imp 21823 89
imp 21737 10287
imp 21824 21825
= 8139 17
imp 21827 89
all 21828
imp 21829 89
imp 118 17708
imp 21830 21831
all 21832
spec 135 137 3314
spec 21833 6920 21834
spec 21826 1 21835
= 6920 6920
spec 21818 5 3314
refl 6920
law 21839
mp 21837 21838 21840
intro 21841
mp 21820 21836 21842
mp 21724 21843 3314
mp 10276 21816 21844
imp 19858 1189
imp 2454 21846
all 21847
all 21848
imp 21849 89
imp 2970 21850
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
* 382 122
s 21859
= 380 21860
imp 21861 89
all 21862
imp 21863 89
* 1 21860
+ 21865 137
= 5 21866
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
imp 21864 21871
imp 21872 89
= 137 19495
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
imp 19493 21878
imp 21879 89
= 122 19495
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 19493 21885
imp 21886 89
imp 21880 21887
imp 2072 21888
all 21889
all 21890
imp 21891 89
imp 21873 21892
imp 21893 89
imp 21894 89
all 21895
imp 17835 1097
imp 230 21897
all 21898
= 8 739
imp 21900 89
all 21901
imp 21902 89
imp 21903 1478
imp 230 21904
all 21905
* 1218 137
s 21907
= 179 21908
imp 21909 89
all 21910
imp 21911 89
* 1 21908
+ 21913 17
= 5 21914
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
imp 21912 21919
imp 21920 89
= 381 1496
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 1494 21926
imp 21927 89
imp 21928 1510
imp 2454 21929
all 21930
all 21931
imp 21932 89
imp 21921 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 1304 21938
imp 21906 21939
imp 296 21940
imp 1304 1365
imp 230 21942
all 21943
= 5 8275
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 8274 21949
imp 21950 89
= 739 1640
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
imp 1638 21956
imp 21957 89
= 122 1640
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 1638 21963
imp 21964 89
imp 21958 21965
imp 713 21966
all 21967
all 21968
imp 21969 89
imp 21951 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 1361 21975
imp 21944 21976
imp 1357 21977
all 21978
spec 1526 1 3314
spec 1525 5 21980
spec 21979 122 21981
spec 21941 17 21982
mp 323 21983 3314
mp 21899 21984 3314
= 21733 17
imp 21986 89
all 21987
imp 21988 89
= 123 16444
imp 21990 89
all 21991
imp 21992 89
+ 1190 137
= 138 21994
imp 21995 89
all 21996
imp 21997 89
+ 21994 1
= 21999 5
imp 22000 89
all 22001
imp 22002 89
imp 22003 1585
imp 21998 22004
spec 13564 6607 13565
spec 22005 5 22006
= 16366 6607
spec 21991 381 3314
spec 6063 381 6064
mp 22008 22009 22010
intro 22011
mp 21993 22007 22012
mp 21989 22013 3314
mp 127 21985 22014
imp 19881 1189
imp 3615 22016
all 22017
all 22018
imp 22019 89
imp 4409 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 22025 89
all 22026
imp 22027 89
spec 22026 1 3314
imp 1680 21887
imp 2072 22030
all 22031
all 22032
imp 22033 89
imp 21873 22034
imp 22035 89
spec 21853 17 3314
mp 21873 3314 3314
= 381 19782
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
imp 19780 22043
imp 22044 89
= 137 19782
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 19780 22050
imp 22051 89
imp 22045 22052
imp 8147 22053
= 381 1640
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 1638 22059
imp 22060 89
imp 21958 22061
imp 3615 22062
all 22063
spec 22064 5 3314
spec 22054 1 22065
mp 2072 22066 3314
* 253 1671
s 22068
= 7 22069
imp 22070 89
all 22071
imp 22072 89
* 1 22069
+ 22074 5
= 1706 22075
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
imp 22073 22080
imp 22081 89
imp 22082 22045
imp 8147 22083
imp 19881 21958
imp 3615 22085
all 22086
spec 22087 5 3314
spec 22084 1 22088
mp 2072 22089 3314
mp 1680 22090 3314
mp 21880 22067 22091
intro 22092
intro 22093
gen 22094
gen 22095
mp 22033 22038 22096
intro 22097
mp 22036 22037 22098
intro 22099
mp 21855 22029 22100
intro 22101
intro 22102
mp 21891 3314 3314
intro 22104
intro 22105
mp 21893 3314 22106
intro 22107
dne 22108
mp 21891 22103 22109
intro 22110
intro 22038
intro 22112
mp 21893 3314 22113
intro 22114
dne 22115
mp 21873 22111 22116
intro 22117
mp 21894 22118 3314
mp 22028 3314 22119
intro 22120
gen 22121
mp 21896 22015 22122
intro 22123
dne 22124
mp 21858 3314 22125
intro 22126
gen 22127
mp 21767 21845 22128
intro 22129
dne 22130
intro 22131
mp 21724 3314 3314
intro 22133
intro 22134
mp 21726 3314 22135
intro 22136
dne 22137
mp 21724 22132 22138
intro 22139
mp 21719 3314 3314
intro 22141
intro 22142
mp 21726 3314 22143
intro 22144
dne 22145
mp 21719 22140 22146
intro 22147
mp 21727 3314 3314
intro 22149
intro 22150
mp 21729 3314 22151
intro 22152
dne 22153
mp 21727 22148 22154
intro 22155
mp 230 3314 3314
intro 22157
intro 22158
mp 21729 3314 22159
intro 22160
dne 22161
mp 230 22156 22162
intro 22163
mp 21730 22164 3314
mp 21761 3314 22165
intro 22166
gen 22167
mp 21732 21748 22168
intro 22169
dne 22170
gen 22171
gen 22172
gen 22173
gen 22174
mp 1664 21716 22175
intro 22176
imp 1647 21887
imp 13230 22178
all 22179
all 22180
imp 22181 89
all 22182
imp 22183 89
imp 1304 22184
all 22185
spec 22185 5 3314
spec 102 5 3314
mp 13139 22187 22188
intro 22189
= 179 379
imp 22191 89
all 22192
imp 22193 89
imp 22194 22178
all 22195
all 22196
imp 22197 89
all 22198
imp 22199 89
imp 275 22200
imp 22185 22201
all 22202
imp 1174 1601
all 22204
all 22205
imp 22206 89
all 22207
imp 22208 89
imp 13280 22209
ind 22185
= 0 1182
imp 22212 89
all 22213
imp 22214 89
imp 22215 89
imp 1180 22216
imp 22217 89
imp 19502 22218
imp 1174 22219
all 22220
all 22221
spec 22207 0 3314
mp 22222 22223 20499
intro 22224
intro 22225
mp 22210 22211 22226
mp 1304 3314 3314
= 179 382
imp 22229 89
all 22230
imp 22231 89
imp 1680 1510
imp 22232 22233
all 22234
all 22235
imp 22236 89
all 22237
imp 22238 89
imp 19789 89
all 22240
imp 1647 89
all 22242
imp 22243 89
= 1671 1182
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
imp 1180 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
all 22254
spec 1337 381 3314
spec 22255 137 22256
spec 22244 5 22257
imp 19858 21965
imp 1802 22259
all 22260
all 22261
imp 22262 89
all 22263
imp 22264 89
* 379 381
s 22266
= 179 22267
imp 22268 89
all 22269
imp 22270 89
* 1 22267
+ 22272 17
= 5 22273
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 22271 22278
imp 22279 89
imp 22061 21965
imp 1632 22281
all 22282
all 22283
imp 22284 89
imp 22280 22285
imp 22286 89
imp 22287 89
all 22288
= 59 739
imp 22290 89
all 22291
imp 22292 89
imp 17835 22293
imp 230 22294
all 22295
* 382 739
s 22297
= 179 22298
imp 22299 89
all 22300
imp 22301 89
* 1 22298
+ 22303 17
= 5 22304
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
imp 22302 22309
imp 22310 89
= 739 1673
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 1670 22316
imp 22317 89
= 122 1673
imp 22319 89
all 22320
imp 22321 89
imp 22322 89
imp 1670 22323
imp 22324 89
imp 22318 22325
imp 2072 22326
all 22327
all 22328
imp 22329 89
imp 22311 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 17835 22335
imp 22296 22336
imp 709 22337
imp 1304 2867
imp 230 22339
all 22340
= 5 21551
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 21550 22346
imp 22347 89
= 1190 19851
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 19849 22353
imp 22354 89
= 122 19851
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
imp 19849 22360
imp 22361 89
imp 22355 22362
imp 713 22363
all 22364
all 22365
imp 22366 89
imp 22348 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 21903 22372
imp 22341 22373
imp 1770 22374
all 22375
= 1195 1496
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
imp 1494 22381
imp 22382 89
imp 22383 1510
imp 713 22384
all 22385
all 22386
imp 22387 89
imp 1488 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 1304 22393
imp 1481 22394
imp 296 22395
all 22396
all 22397
spec 1526 5 3314
spec 22398 122 22399
spec 22376 17 22400
spec 22338 1 22401
mp 1357 22402 3314
= 8 1190
imp 22404 89
all 22405
imp 22406 89
imp 22407 22293
imp 230 22408
spec 22409 1 3314
mp 230 22410 3314
imp 10276 118
imp 12952 22412
spec 135 1 3314
spec 134 122 22414
spec 22413 381 22415
mp 1361 22416 3314
mp 13517 22417 3314
mp 21903 22411 22418
intro 22419
intro 22420
gen 22421
mp 1368 22403 22422
= 8139 137
imp 22424 89
all 22425
imp 22426 89
imp 8152 118
imp 19998 22428
spec 134 739 22414
spec 22429 122 22430
* 379 1190
s 22432
= 7 22433
imp 22434 89
all 22435
imp 22436 89
* 1 22433
+ 22438 5
= 1195 22439
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 22437 22444
imp 22445 89
= 8 1195
imp 22447 89
all 22448
imp 22449 89
imp 22446 22450
= 8 1671
imp 22452 89
all 22453
imp 22454 89
imp 1680 22455
all 22456
= 8 1706
imp 22458 89
all 22459
imp 22460 89
imp 21539 22461
all 22462
all 22463
spec 1531 739 3314
spec 22464 381 22465
spec 22457 17 22466
spec 22451 1 22467
mp 19789 22468 3314
mp 22407 22431 22469
mp 22427 22470 3314
mp 1361 22423 22471
imp 19881 22325
imp 2238 22473
all 22474
all 22475
imp 22476 89
all 22477
imp 22478 89
spec 22477 1 3314
imp 8638 89
= 402 1190
imp 22482 89
all 22483
imp 22484 89
= 739 21652
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
imp 21651 22490
imp 22491 89
= 137 21652
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 21651 22497
imp 22498 89
imp 22492 22499
imp 22485 22500
= 381 19851
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 19849 22506
imp 22507 89
imp 22355 22508
imp 2454 22509
all 22510
spec 22511 5 3314
spec 22501 1 22512
mp 1632 22513 3314
* 253 1706
s 22515
= 7 22516
imp 22517 89
all 22518
imp 22519 89
* 1 22516
+ 22521 5
= 2077 22522
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 22520 22527
imp 22528 89
imp 22529 22492
imp 22485 22530
imp 19905 22355
imp 2454 22532
all 22533
spec 22534 5 3314
spec 22531 1 22535
mp 1632 22536 3314
mp 19858 22537 3314
mp 22061 22514 22538
intro 22539
spec 20000 381 20001
spec 20007 381 20008
mp 1802 22542 3314
mp 12988 22541 22543
mp 22481 22544 3314
mp 1632 22540 22545
mp 21965 3314 22546
intro 22547
* 6 1195
s 22549
= 179 22550
imp 22551 89
all 22552
imp 22553 89
* 1 22550
+ 22555 17
= 137 22556
imp 22557 89
all 22558
imp 22559 89
imp 22560 89
imp 22554 22561
imp 22562 89
subst 353 5 381 3314 5253
* 1218 1671
s 22565
= 7 22566
imp 22567 89
all 22568
imp 22569 89
* 1 22566
+ 22571 5
= 1706 22572
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 22570 22577
imp 22578 89
* 2018 1195
s 22580
= 7 22581
imp 22582 89
all 22583
imp 22584 89
* 1 22581
+ 22586 5
= 137 22587
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
imp 22585 22592
imp 22593 89
= 380 22566
imp 22595 89
all 22596
imp 22597 89
+ 22571 137
= 1706 22599
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
imp 22598 22604
imp 22605 89
* 2018 1706
s 22607
= 2174 22608
imp 22609 89
all 22610
imp 22611 89
* 1 22608
+ 22613 381
= 2077 22614
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
imp 22612 22619
imp 22620 89
= 7 22608
imp 22622 89
all 22623
imp 22624 89
+ 22613 5
= 2077 22626
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
imp 22625 22631
imp 22632 89
imp 22633 5322
imp 22621 22634
* 1729 2077
s 22636
= 179 22637
imp 22638 89
all 22639
imp 22640 89
* 1 22637
+ 22642 17
= 3410 22643
imp 22644 89
all 22645
imp 22646 89
imp 22647 89
imp 22641 22648
imp 22649 89
= 7 22637
imp 22651 89
all 22652
imp 22653 89
+ 22642 5
= 3410 22655
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 22654 22660
imp 22661 89
imp 22662 114
imp 22650 22663
all 22664
* 253 3410
s 22666
= 179 22667
imp 22668 89
all 22669
imp 22670 89
* 1 22667
+ 22672 17
= 3723 22673
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
imp 22671 22678
imp 22679 89
= 7 22667
imp 22681 89
all 22682
imp 22683 89
+ 22672 5
= 3723 22685
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
imp 22684 22690
imp 22691 89
imp 22692 114
imp 22680 22693
all 22694
all 22695
= 3813 1447
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 1445 22701
imp 22702 89
= 3813 1567
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
imp 1566 22708
imp 22709 89
imp 22710 114
imp 22703 22711
all 22712
all 22713
all 22714
spec 1580 1671 3314
spec 22715 1195 22716
spec 22696 381 22717
spec 22665 122 22718
spec 22635 1 22719
mp 22606 22720 3314
mp 22579 22721 3314
subst 22594 122 1 22722 3314
intro 22723
* 6 1706
s 22725
= 179 22726
imp 22727 89
all 22728
imp 22729 89
* 1 22726
+ 22731 17
= 2077 22732
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
imp 22730 22737
imp 22738 89
subst 2868 381 5 22564 5625
subst 22739 5 381 22740 3314
mp 22579 22724 22741
subst 22563 381 5 22564 22742
mp 21965 3314 22743
intro 22744
mp 22481 22548 22745
intro 22746
dne 22747
intro 22748
intro 22749
gen 22750
gen 22751
mp 22262 22480 22752
intro 22753
intro 22754
mp 22284 3314 3314
intro 22756
intro 22757
mp 22286 3314 22758
intro 22759
dne 22760
mp 22284 22755 22761
intro 22762
mp 22280 3314 3314
intro 22764
intro 22765
mp 22286 3314 22766
intro 22767
dne 22768
mp 22280 22763 22769
intro 22770
mp 22287 22771 3314
mp 22479 3314 22772
intro 22773
gen 22774
mp 22289 22472 22775
intro 22776
dne 22777
mp 22265 3314 22778
intro 22779
gen 22780
mp 22241 22258 22781
intro 22782
dne 22783
mp 22239 3314 22784
intro 22785
gen 22786
mp 22183 22228 22787
intro 22788
dne 22789
intro 22790
= 25 178
imp 22792 89
all 22793
imp 22794 89
imp 196 118
imp 22795 22796
spec 134 203 22414
spec 22797 17 22798
spec 112 1 3314
mp 112 22799 22800
mp 275 22801 3314
mp 1304 22791 22802
intro 22803
intro 22804
gen 22805
mp 22203 22227 22806
mp 22186 22190 22807
intro 22808
intro 22809
intro 22810
gen 22811
gen 22812
gen 22813
gen 22814
mp 1614 22177 22815
intro 22816
+ 1455 5
= 22818 381
imp 22819 89
all 22820
imp 22821 89
imp 22822 89
imp 1566 22823
imp 22824 89
+ 1455 17
= 22826 381
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
imp 1445 22831
imp 22832 89
= 402 22267
imp 22834 89
all 22835
imp 22836 89
* 22267 1
+ 22838 122
= 22839 739
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
imp 22837 22844
imp 22845 89
= 7 22267
imp 22847 89
all 22848
imp 22849 89
+ 22838 5
= 22851 739
imp 22852 89
all 22853
imp 22854 89
imp 22855 89
imp 22850 22856
imp 22857 89
imp 22858 424
imp 22846 22859
* 22298 1
+ 22861 17
= 22862 1190
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
imp 22302 22867
imp 22868 89
= 7 22298
imp 22870 89
all 22871
imp 22872 89
+ 22861 5
= 22874 1190
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
imp 22873 22879
imp 22880 89
imp 22881 114
imp 22869 22882
all 22883
= 1537 1195
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
imp 1536 22889
imp 22890 89
= 259 1195
imp 22892 89
all 22893
imp 22894 89
imp 22895 89
imp 257 22896
imp 22897 89
imp 22898 114
imp 22891 22899
all 22900
all 22901
spec 1556 137 3314
spec 22902 1175 22903
spec 22884 5 22904
spec 22860 1 22905
+ 22272 5
= 739 22907
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
imp 22850 22912
imp 22913 89
imp 22914 22858
* 1490 1
+ 22916 5
= 22917 1190
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
imp 1494 22922
imp 22923 89
imp 1503 22924
all 22925
= 1195 1182
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
imp 1180 22931
imp 22932 89
= 1320 1195
imp 22934 89
all 22935
imp 22936 89
imp 22937 89
imp 1180 22938
imp 22939 89
imp 22933 22940
all 22941
all 22942
spec 1561 137 3314
spec 22943 122 22944
spec 22926 17 22945
spec 22915 5 22946
mp 1454 22947 3314
mp 22833 22906 22948
spec 22915 1 22946
mp 1574 22950 3314
mp 22825 22949 22951
intro 22952
intro 22953
gen 22954
gen 22955
gen 22956
gen 22957
gen 22958
mp 1581 22817 22959
intro 22960
mp 1180 3314 3314
intro 22962
intro 22963
mp 1188 3314 22964
intro 22965
dne 22966
mp 1180 3314 22967
mp 1186 3314 3314
intro 22969
intro 22970
mp 1188 3314 22971
intro 22972
dne 22973
spec 22828 1 3314
* 1413 5
+ 22976 17
= 22977 1
subst 9497 137 1182 3314 14443
= 22977 42
= 1455 1446
spec 66 1176 3314
spec 22981 1 22982
refl 1320
law 22984
subst 22980 1319 1181 22983 22985
subst 22978 1182 137 22979 22986
mp 1321 22975 22987
intro 22988
mp 22830 3314 22989
intro 22990
gen 22991
mp 1185 22974 22992
intro 22993
dne 22994
mp 1324 22968 22995
intro 22996
intro 22997
gen 22998
gen 22999
gen 23000
gen 23001
mp 1562 22961 23002
intro 23003
imp 392 89
all 23005
+ 387 17
= 388 23007
= 6910 6062
= 137 122
imp 23009 23010
= 7000 13
= 381 5
imp 23012 23013
all 23014
spec 46 122 3314
spec 23015 17 23016
spec 23011 387 23017
+ 7931 137
= 23019 1
* 382 1
+ 23021 122
+ 7931 122
= 23022 23023
spec 13386 1 13387
= 402 382
imp 23026 89
all 23027
imp 23028 89
= 380 1218
imp 23030 89
all 23031
imp 23032 89
+ 2122 122
= 23034 739
+ 23021 137
= 23036 739
imp 23037 214
imp 23035 23038
imp 23033 23039
= 2174 2018
imp 23041 89
all 23042
imp 23043 89
+ 2458 137
= 23045 1190
* 1218 1
+ 23047 381
= 23048 1190
imp 23049 214
imp 23046 23050
imp 23044 23051
all 23052
= 1219 1729
imp 23054 89
all 23055
imp 23056 89
+ 3653 381
= 23058 1195
* 2018 1
+ 23060 17
= 23061 1195
imp 23062 214
imp 23059 23063
imp 23057 23064
all 23065
all 23066
= 380 2100
imp 23068 89
all 23069
imp 23070 89
+ 4456 122
= 23072 1671
* 1729 1
+ 23074 17
= 23075 1671
imp 23076 214
imp 23073 23077
imp 23071 23078
all 23079
all 23080
all 23081
= 388 1706
= 391 1706
imp 23084 214
imp 23083 23085
imp 386 23086
all 23087
all 23088
all 23089
all 23090
spec 400 381 3314
spec 23091 137 23092
spec 23082 17 23093
spec 23067 122 23094
spec 23053 1 23095
spec 23040 5 23096
mp 23029 23097 3314
mp 392 23098 3314
mp 389 23099 3314
mp 118 23025 23100
= 2174 1218
imp 23102 89
all 23103
imp 23104 89
= 23019 739
= 23022 739
imp 23107 1304
imp 23106 23108
imp 23105 23109
= 1219 2018
imp 23111 89
all 23112
imp 23113 89
+ 2458 381
= 23115 1190
+ 23047 137
= 23117 1190
imp 23118 214
imp 23116 23119
imp 23114 23120
all 23121
= 2019 1729
imp 23123 89
all 23124
imp 23125 89
+ 3653 739
= 23127 1195
imp 23128 23063
imp 23126 23129
all 23130
all 23131
spec 23082 122 23093
spec 23132 17 23133
spec 23122 5 23134
spec 23110 1 23135
mp 386 23136 3314
mp 389 23137 3314
mp 392 23138 3314
mp 214 23101 23139
subst 353 5 1 23140 5253
subst 454 1 5 23141 5266
refl 23007
law 23143
subst 23024 5 1 23142 23144
= 1 23034
refl 391
law 23147
subst 23146 391 381 3314 23148
subst 5289 391 23007 23145 23149
subst 23020 381 23007 23150 3314
mp 23008 23018 23151
mp 18765 3314 23152
intro 23153
gen 23154
mp 23006 3314 23155
intro 23156
dne 23157
mp 37 3314 23158
intro 23159
gen 23160
mp 1540 3314 23161
intro 23162
dne 23163
intro 23164
mp 1548 3314 3314
intro 23166
intro 23167
mp 1550 3314 23168
intro 23169
dne 23170
mp 1548 23165 23171
intro 23172
mp 257 3314 3314
intro 23174
intro 23175
mp 1550 3314 23176
intro 23177
dne 23178
mp 257 23173 23179
intro 23180
mp 1551 23181 3314
intro 23182
mp 1541 3314 3314
intro 23184
intro 23185
mp 1543 3314 23186
intro 23187
dne 23188
mp 1541 23183 23189
intro 23190
mp 1536 3314 3314
intro 23192
intro 23193
mp 1543 3314 23194
intro 23195
dne 23196
mp 1536 23191 23197
intro 23198
mp 1544 23199 3314
intro 23200
intro 23201
gen 23202
gen 23203
gen 23204
gen 23205
mp 1557 23004 23206
intro 23207
+ 5 1181
= 23209 137
spec 12950 1181 3314
* 5 1413
+ 17 23212
= 23213 1
spec 15300 1181 15301
subst 23214 1182 137 22979 23215
mp 23210 23211 23216
intro 23217
mp 12952 3314 23218
intro 23219
gen 23220
mp 1185 22974 23221
intro 23222
dne 23223
intro 23224
gen 23225
gen 23226
gen 23227
gen 23228
mp 1532 23208 23229
intro 23230
* 6 381
s 23232
* 23233 1
* 22267 17
s 23235
= 23234 23236
imp 23237 89
all 23238
imp 23239 89
imp 300 23240
all 23241
imp 23242 89
all 23243
imp 214 1365
imp 230 23245
all 23246
* 6 739
s 23248
* 23249 1
* 19776 17
s 23251
= 23250 23252
imp 23253 89
all 23254
imp 23255 89
imp 275 23256
all 23257
imp 23258 89
all 23259
imp 23260 89
imp 23247 23261
imp 1357 23262
spec 1427 17 3314
spec 23263 5 23264
mp 296 23265 3314
mp 1481 23266 3314
+ 22272 122
= 5 23268
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
imp 22837 23273
imp 23274 89
imp 1647 21965
imp 1632 23276
all 23277
all 23278
imp 23279 89
imp 23275 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
s 22976
* 1412 381
+ 23287 17
* 23286 23288
+ 381 23289
= 23290 1447
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
imp 1445 23295
imp 23296 89
* 22298 122
s 23298
* 22297 1190
+ 23300 137
* 23299 23301
+ 1190 23302
= 23303 1496
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
imp 1494 23308
imp 23309 89
imp 1503 23310
imp 713 23311
all 23312
all 23313
imp 23314 89
imp 23297 23315
imp 23316 89
s 1319
* 1175 137
+ 23319 5
* 23318 23320
+ 137 23321
spec 23283 23322 3314
= 25 1412
imp 23324 89
all 23325
imp 23326 89
imp 131 20006
spec 185 5 3314
spec 23328 1175 23329
= 138 1412
imp 23331 89
all 23332
imp 23333 89
imp 10276 131
imp 13513 23335
spec 13132 122 13133
spec 23336 1175 23337
mp 2348 23338 3314
+ 19677 1
= 23340 1412
imp 23341 89
all 23342
imp 23343 89
= 138 19677
imp 23345 89
all 23346
imp 23347 89
* 51 381
= 6999 23349
imp 23350 89
all 23351
imp 23352 89
+ 23349 1
= 23354 5
imp 23355 89
all 23356
imp 23357 89
imp 23358 10276
imp 23353 23359
spec 10290 6110 10291
spec 23360 1175 23361
= 122 6110
spec 10295 6110 10296
= 1 19677
refl 6110
law 23366
subst 23365 6110 122 6111 23367
mp 23363 23364 23368
mp 23348 23362 23369
= 226 253
imp 23371 89
all 23372
imp 23373 89
= 226 379
imp 23375 89
all 23376
imp 23377 89
= 23354 387
imp 23379 89
all 23380
imp 23381 89
imp 10276 23382
imp 23378 23383
= 226 382
imp 23385 89
all 23386
imp 23387 89
+ 6123 1
= 23389 2122
imp 23390 89
all 23391
imp 23392 89
imp 118 23393
imp 23388 23394
all 23395
= 23389 158
imp 23397 89
all 23398
imp 23399 89
imp 118 23400
imp 296 23401
all 23402
all 23403
spec 167 51 3314
spec 23404 178 23405
spec 23396 122 23406
spec 23384 122 23407
spec 251 17 3314
mp 23374 23408 23409
spec 102 122 3314
mp 12937 23410 23411
mp 23344 23370 23412
mp 23334 23339 23413
mp 23327 23330 23414
mp 1445 3314 23415
* 1 23320
+ 23417 137
* 23418 1176
+ 23419 5
= 23322 23420
spec 23292 23418 3314
s 1455
* 23423 23288
+ 381 23424
* 1 23288
+ 23426 381
* 23427 1413
+ 23428 17
= 23425 23429
s 22838
* 22266 739
+ 23432 5
* 23431 23433
+ 739 23434
* 1 23433
+ 23436 739
* 23437 22267
+ 23438 5
= 23435 23439
all 23440
s 22861
* 22297 17
+ 23443 5
* 23442 23444
+ 17 23445
* 1 23444
+ 23447 17
* 23448 22298
+ 23449 5
= 23446 23450
all 23451
all 23452
spec 1440 1175 3314
spec 23453 137 23454
spec 23441 5 23455
spec 23430 1 23456
mp 23421 23422 23457
intro 23458
mp 23294 23416 23459
intro 23460
mp 23297 3314 23461
= 22916 23302
imp 23463 89
all 23464
imp 23465 89
* 21514 1
= 23467 5
imp 23468 89
all 23469
imp 23470 89
+ 1195 5
= 23472 21551
imp 23473 89
all 23474
imp 23475 89
imp 23476 89
imp 21550 23477
imp 23478 89
imp 23471 23479
imp 21558 23480
+ 23432 122
* 23236 23482
= 179 21560
imp 23484 89
all 23485
imp 23486 89
+ 21565 17
= 1671 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23487 23493
imp 23494 89
* 21560 1
= 23496 5
imp 23497 89
all 23498
imp 23499 89
+ 1671 5
= 23501 23488
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
imp 23487 23506
imp 23507 89
imp 23500 23508
imp 23495 23509
all 23510
= 179 22069
imp 23512 89
all 23513
imp 23514 89
+ 22074 17
= 1706 23516
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
imp 23515 23521
imp 23522 89
* 22069 1
= 23524 5
imp 23525 89
all 23526
imp 23527 89
+ 1706 5
= 23529 23516
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
imp 23515 23534
imp 23535 89
imp 23528 23536
imp 23523 23537
all 23538
all 23539
= 2077 1447
imp 23541 89
all 23542
imp 23543 89
imp 23544 89
imp 1445 23545
imp 23546 89
+ 2077 5
= 23548 1447
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
imp 1445 23553
imp 23554 89
imp 1459 23555
imp 23547 23556
all 23557
all 23558
all 23559
spec 1473 739 3314
spec 23560 381 23561
spec 23540 5 23562
spec 23511 1 23563
spec 23481 23483 23564
mp 1503 23565 3314
= 22916 23299
imp 23567 89
all 23568
imp 23569 89
* 1218 1190
s 23571
* 23572 137
s 23573
= 23467 23574
imp 23575 89
all 23576
imp 23577 89
* 23574 5
= 23467 23579
imp 23580 89
all 23581
imp 23582 89
imp 23578 23583
= 23496 17
imp 23585 89
all 23586
imp 23587 89
= 23496 69
imp 23589 89
all 23590
imp 23591 89
imp 23588 23592
all 23593
spec 1299 23233 3314
spec 23594 23236 23595
spec 23584 23482 23596
* 6 1190
s 23598
* 23599 1
= 23600 23574
imp 23601 89
all 23602
imp 23603 89
imp 1774 23604
spec 23605 5 3314
mp 713 23606 3314
mp 23570 23597 23607
mp 23466 23566 23608
intro 23609
intro 23610
gen 23611
gen 23612
mp 23314 23462 23613
intro 23614
mp 23317 23323 23615
intro 23616
mp 23285 3314 23617
intro 23618
gen 23619
mp 23244 23267 23620
intro 23621
dne 23622
intro 23623
intro 23624
intro 23625
gen 23626
gen 23627
gen 23628
gen 23629
mp 1527 23231 23630
intro 23631
mp 1445 3314 3314
intro 23633
intro 23634
mp 1453 3314 23635
intro 23636
dne 23637
mp 1445 3314 23638
mp 1451 3314 3314
intro 23640
intro 23641
mp 1453 3314 23642
intro 23643
dne 23644
+ 739 17
= 23646 23268
imp 23647 89
all 23648
imp 23649 89
= 22838 17
imp 23651 89
all 23652
+ 1190 122
+ 22303 137
= 23654 23655
imp 23656 89
all 23657
imp 23658 89
* 8 22267
+ 23660 122
= 23646 23661
spec 23657 8 3314
* 18 22298
+ 23664 137
= 6062 23665
* 5 22267
+ 23667 122
subst 3920 739 23668 3314 14825
* 17 22298
+ 23670 137
+ 23671 1
= 23672 23665
* 22298 5
= 1 23674
refl 22838
law 23676
subst 23675 22838 17 3314 23677
subst 333 17 22838 23678 6227
+ 23671 23674
= 23680 1
* 137 381
* 1 23682
* 5 23682
+ 1891 122
+ 23684 23685
+ 5 23686
+ 5845 23687
+ 23683 23688
+ 1 23689
= 1 23665
= 23665 1
+ 23684 1891
+ 5 23693
+ 5845 23694
+ 23683 23695
+ 1 23696
+ 23697 122
* 381 739
* 5 23699
* 17 23699
+ 23701 6991
+ 17 23702
+ 2642 23703
+ 23700 23704
+ 5 23705
+ 23706 137
= 23707 1
+ 23696 122
+ 1 23709
+ 23705 137
+ 5 23711
= 23712 8
= 23711 1
+ 23695 122
+ 23683 23715
+ 23704 137
+ 23700 23717
+ 23700 1
= 23718 23719
= 23717 1
+ 23694 122
+ 5845 23722
+ 23703 137
+ 2642 23724
= 23725 6894
= 23724 1
+ 23693 122
+ 5 23728
+ 23702 137
+ 17 23730
= 23731 25
+ 23702 1
+ 23701 6997
= 23733 23734
* 739 1190
* 122 23736
+ 23737 5
+ 23738 1
+ 23737 8
= 23739 23740
all 23741
spec 23 23684 3314
spec 23742 1891 23743
spec 23735 122 23744
refl 23729
law 23746
subst 23732 23728 23686 23745 23747
+ 23703 1
+ 17 23733
= 23749 23750
spec 15657 23693 15658
spec 23751 122 23752
subst 23727 23729 23687 23748 23753
refl 23723
law 23755
subst 23726 23722 23687 23754 23756
+ 23704 1
+ 2642 23749
= 23758 23759
spec 6965 23694 6966
spec 23760 122 23761
subst 23721 23723 23688 23757 23762
refl 23716
law 23764
subst 23720 23715 23688 23763 23765
+ 23705 1
+ 23700 23758
= 23767 23768
* 17 23736
+ 23770 5
+ 23771 1
+ 23770 8
= 23772 23773
all 23774
spec 23 23683 3314
spec 23775 23695 23776
spec 23769 122 23777
subst 23714 23716 23689 23766 23778
refl 23710
law 23780
subst 23713 23709 23689 23779 23781
+ 23706 1
+ 5 23767
= 23783 23784
spec 22 23696 17016
spec 23785 122 23786
subst 23708 23710 23690 23782 23787
= 23665 6910
= 23664 1
+ 23682 381
+ 51 23791
* 13 23792
+ 23699 739
+ 51 23794
* 15228 23795
= 23796 1
+ 23683 5845
+ 1 23798
+ 23799 23694
+ 23700 2642
+ 5 23801
+ 23802 23703
= 23803 1
+ 23798 23694
+ 1 23805
+ 23801 23703
+ 5 23807
= 23808 8
+ 23801 1
+ 23700 6894
= 23810 23811
spec 23775 5845 23776
spec 23812 23694 23813
refl 23806
law 23815
subst 23809 23805 23696 23814 23816
+ 23802 1
+ 5 23810
= 23818 23819
spec 22 23798 17016
spec 23820 23694 23821
subst 23804 23806 23697 23817 23822
* 1 23792
* 5 23792
+ 23824 23825
* 5 23795
* 17 23795
+ 23827 23828
= 23829 1
+ 23799 23825
+ 23802 23828
= 23832 23818
= 23828 1
* 5 23791
+ 6411 23835
* 17 51
* 17 23794
+ 23837 23838
= 23839 1
+ 5 23835
+ 17 23838
= 23842 25
+ 23699 1
* 17 23844
+ 23701 70
= 23845 23846
* 122 8
+ 158 335
= 23848 23849
all 23850
spec 74 5 3314
spec 23851 23682 23852
spec 23847 381 23853
refl 23841
law 23855
subst 23843 23835 23693 23854 23856
+ 1 23838
= 23839 23858
spec 53 5 3314
refl 23836
law 23861
subst 23859 6411 5 23860 23862
subst 23840 23841 23694 23857 23863
* 17 226
+ 23837 70
= 23865 23866
spec 23851 51 23852
spec 23867 23791 23868
subst 23834 23836 23694 23864 23869
refl 23831
law 23871
subst 23833 23825 23694 23870 23872
+ 1 23828
= 23829 23874
= 23827 1
* 1 23791
+ 52 23877
* 5 23794
+ 6411 23879
= 23880 1
+ 1 23877
+ 5 23879
= 23883 8
* 5 23844
+ 23700 59
= 23885 23886
spec 73 23682 6421
spec 23887 381 23888
refl 23882
law 23890
subst 23884 23877 23798 23889 23891
+ 1 23879
= 23880 23893
refl 23878
law 23895
subst 23894 52 1 6414 23896
subst 23881 23882 23799 23892 23897
spec 6420 23791 6422
subst 23876 23878 23799 23898 23899
refl 23826
law 23901
subst 23875 23824 23799 23900 23902
subst 23830 23831 23800 23873 23903
* 15228 1
+ 59 70
= 23905 23906
spec 79 5 17129
spec 23907 23792 23908
subst 23797 23826 23800 23904 23909
subst 23797 23800 23697 23823 23910
* 13 22267
* 15228 22298
= 23913 23905
= 22298 1
+ 23791 51
+ 23794 51
= 23917 1
+ 23682 14835
+ 23699 226
+ 51 23844
= 23920 23921
+ 23736 8
+ 23736 1
+ 5 23924
= 23923 23925
all 23926
spec 34 23682 3314
spec 23927 51 23928
spec 23922 381 23929
+ 23682 14867
+ 23699 16273
= 23932 23844
refl 23931
law 23934
subst 23933 14867 14835 16276 23935
+ 23794 1
+ 23699 10015
= 23937 23938
+ 23736 5
+ 23940 1
= 23941 23923
all 23942
spec 23 23682 3314
spec 23943 381 23944
spec 23939 51 23945
subst 23918 23931 23919 23936 23946
subst 23918 23919 23792 23930 23947
s 23791
= 1 23917
+ 23791 0
s 23951
+ 23794 0
s 23953
= 23954 203
add0 23791
law 23956
refl 23952
law 23958
subst 23955 23951 23791 23957 23959
addS 23791 0
law 23961
subst 23918 23952 23949 23960 23962
refl 23916
law 23964
subst 23950 23916 23949 23963 23965
= 22298 203
= 22297 1
* 14833 381
* 14835 739
= 23970 1
+ 381 23682
spec 16197 23682 16198
+ 23349 23682
+ 6112 23699
+ 1 23699
= 23975 23976
spec 56 381 3314
refl 23974
law 23979
subst 23977 23349 381 23978 23980
spec 17474 381 17475
subst 23971 23974 23972 23981 23982
subst 23971 23972 23791 23973 23983
= 22297 6931
refl 22266
law 23986
subst 23985 379 14833 14886 23987
subst 23968 23969 23791 23984 23988
refl 22267
law 23990
subst 23967 22266 23791 23989 23991
subst 23915 23949 23916 23966 23992
subst 23915 23916 23792 23948 23993
refl 23912
law 23995
subst 23914 22267 23792 23994 23996
= 23664 22303
refl 23660
law 23999
subst 23998 8 13 16605 24000
subst 23790 23912 23793 23997 24001
subst 23790 23793 23697 23911 24002
refl 23661
law 24004
subst 23789 23660 23697 24003 24005
subst 23692 23698 23690 23788 24006
subst 23691 23661 23690 24007 24005
+ 23687 23799
+ 6991 137
+ 23701 24010
+ 17 24011
+ 24012 23802
= 24013 1
+ 5845 23686
+ 23683 24015
+ 1 24016
+ 5 24017
+ 2642 24011
+ 23700 24019
+ 5 24020
+ 17 24021
= 24022 1
+ 5 24016
+ 1 24024
+ 17 24020
+ 5 24026
= 24027 8
= 24026 1
+ 5 24015
+ 23683 24030
+ 17 24019
+ 23700 24032
= 24033 23719
+ 17 6894
+ 2642 25
= 24035 24036
spec 15279 5845 15280
spec 24037 23686 24038
refl 24031
law 24040
subst 24034 24030 23688 24039 24041
+ 17 23719
+ 23700 25
= 24043 24044
spec 15279 23683 15280
spec 24045 24015 24046
subst 24029 24031 23689 24042 24047
refl 24025
law 24049
subst 24028 24024 23689 24048 24050
spec 32 24016 16601
subst 24023 24025 23690 24051 24052
+ 23686 23799
+ 5 24054
+ 24011 23802
+ 17 24056
= 24057 25
= 24056 1
+ 5845 23685
+ 23683 24060
+ 1 24061
+ 23684 24062
+ 2642 24010
+ 23700 24064
+ 5 24065
+ 23701 24066
= 24067 1
+ 23684 24061
+ 1 24069
+ 23701 24065
+ 5 24071
= 24072 8
= 24071 1
+ 23684 24060
+ 23683 24075
+ 23701 24064
+ 23700 24077
= 24078 23719
+ 23701 6894
+ 23701 1
+ 2642 24081
= 24080 24082
+ 23737 1
+ 5 24084
= 23740 24085
all 24086
spec 34 23684 3314
spec 24087 5845 24088
spec 24083 23685 24089
refl 24076
law 24091
subst 24079 24075 24015 24090 24092
+ 23701 23719
+ 23700 24081
= 24094 24095
spec 24087 23683 24088
spec 24096 24060 24097
subst 24074 24076 24016 24093 24098
refl 24070
law 24100
subst 24073 24069 24016 24099 24101
+ 23701 8
+ 5 24081
= 24103 24104
spec 24087 1 24088
spec 24105 24061 24106
subst 24068 24070 24017 24102 24107
+ 23685 23799
+ 23684 24109
+ 24010 23802
+ 23701 24111
= 24112 24081
= 24111 1
+ 23683 6892
+ 1 24115
+ 1891 24116
+ 23700 6948
+ 5 24118
+ 6991 24119
= 24120 1
+ 1891 24115
+ 1 24122
+ 6991 24118
+ 5 24124
= 24125 8
= 24124 1
+ 1891 6892
+ 23683 24128
+ 6991 6948
+ 23700 24130
= 24131 23719
+ 6991 6894
+ 2642 6997
= 24133 24134
+ 7010 1
+ 5 24136
= 7013 24137
all 24138
spec 34 1891 3314
spec 24139 5845 24140
spec 24135 122 24141
refl 24129
law 24143
subst 24132 24128 24060 24142 24144
+ 6991 23719
+ 23700 6997
= 24146 24147
spec 24139 23683 24140
spec 24148 6892 24149
subst 24127 24129 24061 24145 24150
refl 24123
law 24152
subst 24126 24122 24061 24151 24153
+ 6991 8
+ 5 6997
= 24155 24156
spec 24139 1 24140
spec 24157 24115 24158
subst 24121 24123 24062 24154 24159
+ 122 23799
+ 1891 24161
+ 137 23802
+ 6991 24163
= 24164 6997
= 24163 1
+ 122 23798
+ 1 24167
+ 137 23801
+ 5 24169
= 24170 8
= 24169 1
+ 23683 6905
+ 23700 6907
= 24174 23719
refl 24173
law 24176
subst 24175 6905 6892 6913 24177
+ 137 23719
+ 23700 138
= 24179 24180
+ 381 8
+ 5 6999
= 24182 24183
all 24184
spec 34 122 3314
spec 24185 23683 24186
spec 24181 5845 24187
subst 24172 24173 24115 24178 24188
refl 24168
law 24190
subst 24171 24167 24115 24189 24191
spec 24185 1 24186
spec 6900 23798 24193
subst 24166 24168 24116 24192 24194
refl 24162
law 24196
subst 24165 24161 24116 24195 24197
+ 24010 1
+ 6991 138
= 24199 24200
spec 7015 122 7016
spec 24201 23799 24202
subst 24114 24162 24117 24198 24203
subst 24114 24117 24062 24160 24204
refl 24110
law 24206
subst 24113 24109 24062 24205 24207
+ 24011 1
+ 23701 24199
= 24209 24210
spec 23742 23685 23743
spec 24211 23799 24212
subst 24059 24110 24063 24208 24213
subst 24059 24063 24017 24108 24214
refl 24055
law 24216
subst 24058 24054 24017 24215 24217
+ 24012 1
+ 17 24209
= 24219 24220
spec 15657 23686 15658
spec 24221 23799 24222
subst 24014 24055 24018 24218 24223
subst 24014 24018 23690 24053 24224
+ 23687 22838
+ 24012 23674
= 24227 24219
= 23674 1
* 23792 1
* 23795 5
= 24231 1
* 23791 1
+ 55 24233
* 23794 5
+ 1156 24235
= 24236 1
+ 1 24233
+ 5 24235
= 24239 8
= 24235 1
* 23682 1
+ 24242 576
* 23699 5
+ 24244 740
= 24245 1
+ 23683 576
+ 23700 740
= 24248 23719
refl 24247
law 24250
subst 24249 576 5845 6934 24251
= 24245 6938
= 24244 1
* 137 5845
* 381 2642
= 24256 1
* 5808 381
* 1891 1
* 5 576
= 24259 24260
spec 85 137 7692
spec 24261 381 24262
* 538 381
* 573 739
= 24265 6931
spec 7801 1 7802
refl 24264
law 24268
subst 24266 538 5808 24267 24269
= 1 24265
* 573 1
* 381 59
= 24272 24273
all 7704
spec 86 137 3314
spec 24275 1 24276
spec 24274 381 24277
subst 24271 24264 24255 24278 24269
subst 24257 24264 24258 24270 24279
subst 24257 24258 23683 24263 24280
* 137 576
* 381 740
= 24283 576
refl 24282
law 24285
subst 24284 576 5845 6934 24286
* 23699 1
* 381 742
= 24288 24289
spec 24275 381 24276
spec 24290 1 24291
subst 24254 24282 24255 24287 24292
subst 24254 24255 23683 24281 24293
refl 24243
law 24295
subst 24253 24242 23683 24294 24296
subst 24246 24247 23798 24252 24297
* 23794 1
+ 24288 742
= 24299 24300
* 23940 1
* 23736 1
+ 24303 59
= 24302 24304
all 24305
spec 80 23682 3314
spec 24306 381 24307
spec 24301 1 24308
subst 24241 24243 23798 24298 24309
refl 24238
law 24311
subst 24240 24233 23798 24310 24312
+ 1 24235
= 24236 24314
refl 24234
law 24316
subst 24315 55 1 6268 24317
subst 24237 24238 23799 24313 24318
* 23795 1
+ 55 24299
= 24320 24321
spec 6275 23791 6276
spec 24322 1 24323
subst 24232 24234 23799 24319 24324
= 23674 64
subst 24326 22267 23792 23994 23677
subst 24229 24230 23799 24325 24327
refl 24226
law 24329
subst 24228 22838 23799 24328 24330
+ 1 23674
= 23680 24332
= 23671 1
= 23671 6910
= 23670 1
= 23670 70
refl 23667
law 24338
subst 24337 22267 23792 23994 24339
subst 24336 23825 23694 23870 24340
refl 23668
law 24342
subst 24335 23667 23694 24341 24343
subst 24334 23722 23687 23754 24344
+ 23668 22838
refl 24346
law 24347
subst 24333 23668 23687 24345 24348
subst 23681 24226 24009 24331 24349
subst 23681 24009 23690 24225 24350
subst 23681 23690 23661 24008 24351
subst 23673 22838 17 23679 24352
subst 23666 23668 739 23669 24353
mp 23662 23663 24354
intro 24355
mp 23659 3314 24356
intro 24357
gen 24358
mp 23653 3314 24359
intro 24360
dne 24361
mp 23650 3314 24362
intro 24363
gen 24364
mp 1450 23645 24365
intro 24366
dne 24367
mp 1464 23639 24368
intro 24369
intro 24370
intro 24371
gen 24372
gen 24373
gen 24374
gen 24375
gen 24376
mp 1474 23632 24377
intro 24378
* 1615 408
+ 122 24380
= 24381 1
* 1 7676
* 1 7657
* 17 5952
* 1 24385
+ 17 7657
+ 5 24387
+ 24386 24388
+ 24384 24389
+ 24383 24390
+ 64 24391
* 5 408
+ 24393 122
* 24394 379
+ 24395 17
= 1 24396
= 24396 1
+ 24386 24387
+ 24384 24399
+ 24383 24400
+ 64 24401
+ 24402 5
* 5 7785
* 5 7664
* 122 15530
* 5 24406
+ 122 7664
+ 24407 24408
+ 24405 24409
+ 24404 24410
+ 7856 24411
+ 24412 17
= 24413 1
+ 24401 5
+ 64 24415
+ 24411 17
+ 7856 24417
= 24418 16830
= 24417 1
+ 24400 5
+ 24383 24421
+ 24410 17
+ 24404 24423
+ 24404 1
= 24424 24425
= 24423 1
+ 24399 5
+ 24384 24428
+ 24409 17
+ 24405 24430
+ 24405 1
= 24431 24432
= 24430 1
+ 24387 5
+ 24386 24435
+ 24408 17
+ 24407 24437
+ 24407 1
= 24438 24439
= 24437 1
+ 5 7657
+ 17 24442
spec 15232 7657 15233
+ 17 17001
+ 7664 17
+ 122 24446
= 24447 123
spec 7667 5 7668
refl 24445
law 24450
subst 24448 17001 24442 24449 24451
+ 24408 1
+ 122 7665
= 24453 24454
spec 6923 7657 6924
spec 24455 5 24456
subst 24441 24445 24443 24452 24457
subst 24441 24443 24388 24444 24458
refl 24436
law 24460
subst 24440 24435 24388 24459 24461
+ 24409 1
+ 24407 24453
= 24463 24464
* 137 5886
* 17 24466
+ 24467 5
+ 24468 1
+ 24467 8
= 24469 24470
all 24471
spec 23 24386 3314
spec 24472 24387 24473
spec 24465 5 24474
subst 24434 24436 24389 24462 24475
refl 24429
law 24477
subst 24433 24428 24389 24476 24478
+ 24410 1
+ 24405 24463
= 24480 24481
* 17 23682
+ 24483 5
+ 24484 1
+ 24483 8
= 24485 24486
all 24487
spec 23 24384 3314
spec 24488 24399 24489
spec 24482 5 24490
subst 24427 24429 24390 24479 24491
refl 24422
law 24493
subst 24426 24421 24390 24492 24494
+ 24411 1
+ 24404 24480
= 24496 24497
* 17 1956
+ 24499 5
+ 24500 1
+ 24499 8
= 24501 24502
all 24503
spec 23 24383 3314
spec 24504 24400 24505
spec 24498 5 24506
subst 24420 24422 24391 24495 24507
refl 24416
law 24509
subst 24419 24415 24391 24508 24510
+ 24412 1
+ 7856 24496
= 24512 24513
spec 17004 24401 17005
spec 24514 5 24515
subst 24414 24416 24392 24511 24516
= 24396 42
= 24395 1
+ 24384 17
+ 64 24520
* 24521 10679
+ 24405 122
+ 7856 24523
* 24524 14833
= 24525 1
+ 64 24383
+ 24527 24400
+ 7856 24404
+ 24529 1
+ 7856 24425
= 24530 24531
spec 17004 24383 17005
spec 24532 24400 24533
* 64 10679
* 24520 10679
+ 24535 24536
* 7856 14833
* 24523 14833
+ 24538 24539
= 24540 1
+ 24527 24536
+ 24529 24539
= 24543 24530
= 24539 1
+ 24384 24386
+ 24546 24387
+ 24405 24407
+ 24548 1
+ 24405 24439
= 24549 24550
spec 24488 24386 24489
spec 24551 24387 24552
* 24384 10679
* 17 10679
+ 24554 24555
* 24405 14833
* 122 14833
+ 24557 24558
= 24559 1
+ 24546 24555
+ 24548 24558
= 24562 24549
= 24558 1
+ 23837 7657
* 122 51
+ 24566 7664
= 24567 7666
spec 53 17 3314
refl 24565
law 24570
subst 24568 23837 17 24569 24571
* 122 226
+ 24566 335
= 24573 24574
* 137 8
+ 417 538
= 24576 24577
all 24578
spec 74 17 3314
spec 24579 51 24580
spec 24575 122 24581
subst 24564 24565 24387 24572 24582
refl 24561
law 24584
subst 24563 24555 24387 24583 24585
+ 1 24558
= 24559 24587
= 24557 1
* 24384 51
* 24384 122
+ 24590 24591
* 24405 51
* 24405 137
+ 24593 24594
= 24595 1
+ 24384 24591
+ 24405 24594
= 24598 24432
= 24594 1
* 7657 122
* 1 24601
* 7664 137
* 5 24603
= 24604 59
* 7664 1
* 122 538
= 24606 24607
* 417 1
* 137 59
= 24609 24610
all 24611
spec 86 17 3314
spec 24612 122 24613
spec 24608 122 24614
refl 24602
law 24616
subst 24605 24601 24385 24615 24617
* 24405 1
* 5 24606
= 24619 24620
spec 85 7657 7692
spec 24621 122 24622
subst 24600 24602 24386 24618 24623
refl 24597
law 24625
subst 24599 24591 24386 24624 24626
+ 1 24594
= 24595 24628
spec 53 24384 3314
refl 24592
law 24631
subst 24629 24590 24384 24630 24632
subst 24596 24597 24546 24627 24633
* 24405 226
+ 24593 24619
= 24635 24636
* 24483 8
* 24483 5
* 24483 1
+ 24639 24640
= 24638 24641
all 24642
spec 74 24384 3314
spec 24643 51 24644
spec 24637 122 24645
subst 24589 24592 24546 24634 24646
refl 24556
law 24648
subst 24588 24554 24546 24647 24649
subst 24560 24561 24547 24586 24650
* 24523 1
+ 24619 335
= 24652 24653
* 24484 1
+ 24640 59
= 24655 24656
all 24657
spec 80 24384 3314
spec 24658 17 24659
spec 24654 10679 24660
subst 24545 24556 24547 24651 24661
subst 24545 24547 24400 24553 24662
refl 24542
law 24664
subst 24544 24536 24400 24663 24665
+ 1 24539
= 24540 24667
= 24538 1
* 64 51
* 64 122
+ 24670 24671
* 7856 51
* 7856 137
+ 24673 24674
= 24675 1
+ 64 24671
+ 7856 24674
= 24678 16830
* 7856 1
* 5 70
= 24680 24681
spec 85 5 7692
spec 24682 122 24683
refl 24677
law 24685
subst 24679 24671 24383 24684 24686
+ 1 24674
= 24675 24688
spec 53 64 3314
refl 24672
law 24691
subst 24689 24670 64 24690 24692
subst 24676 24677 24527 24687 24693
* 7856 226
+ 24673 24680
= 24695 24696
* 7657 8
* 7657 5
* 7657 1
+ 24699 24700
= 24698 24701
all 24702
spec 74 64 3314
spec 24703 51 24704
spec 24697 122 24705
subst 24669 24672 24527 24694 24706
refl 24537
law 24708
subst 24668 24535 24527 24707 24709
subst 24541 24542 24528 24666 24710
* 24524 1
+ 24680 24652
= 24712 24713
* 17001 1
+ 24700 59
= 24715 24716
all 24717
spec 80 64 3314
spec 24718 24520 24719
spec 24714 10679 24720
subst 24526 24537 24528 24711 24721
subst 24526 24528 24402 24534 24722
* 24521 253
* 24524 379
= 24725 24712
= 379 1
spec 6911 51 6912
= 1 14865
= 14865 1
= 14871 203
add0 122
law 24732
refl 6073
law 24734
subst 24731 6072 122 24733 24735
addS 122 0
law 24737
subst 24730 6073 253 24736 24738
refl 6043
law 24740
subst 24729 6043 253 24739 24741
subst 24727 6043 10679 24728 24742
refl 24724
law 24744
subst 24726 253 10679 24743 24745
* 1 379
= 24395 24747
= 24394 1
+ 64 24384
+ 24750 17
+ 7856 24405
+ 24752 1
+ 7856 24432
= 24753 24754
spec 17004 24384 17005
spec 24755 17 24756
= 24394 6062
= 24393 1
* 1 24442
* 5 25
+ 7856 59
= 24761 24762
spec 73 5 6421
spec 24763 7657 24764
= 24393 59
= 408 1
= 408 42
refl 1430
law 24769
subst 24768 301 7657 7731 24770
subst 24767 17001 24442 24449 24771
refl 1433
law 24773
subst 24766 1430 24442 24772 24774
subst 24759 24760 24750 24765 24775
refl 1434
law 24777
subst 24758 1433 24750 24776 24778
subst 24749 24751 24521 24757 24779
refl 1435
law 24781
subst 24748 1434 24521 24780 24782
subst 24519 24724 24522 24746 24783
subst 24519 24522 24402 24723 24784
refl 1436
law 24786
subst 24518 1435 24402 24785 24787
subst 24398 24403 24392 24517 24788
subst 24397 1436 24392 24789 24787
+ 24386 24442
+ 24384 24791
+ 24383 24792
+ 64 24793
+ 17 24794
+ 17 7664
+ 24407 24796
+ 24405 24797
+ 24404 24798
+ 7856 24799
+ 122 24800
= 24801 1
+ 17 24793
+ 64 24803
+ 122 24799
+ 7856 24805
= 24806 16830
= 24805 1
+ 17 24792
+ 24383 24809
+ 122 24798
+ 24404 24811
= 24812 24425
= 24811 1
+ 17 24791
+ 24384 24815
+ 122 24797
+ 24405 24817
= 24818 24432
= 24817 1
+ 24386 24443
+ 122 24796
+ 24407 24822
= 24823 24439
refl 24821
law 24825
subst 24824 24443 24388 24444 24826
+ 122 24439
+ 24407 123
= 24828 24829
spec 6901 24386 6902
spec 24830 24442 24831
subst 24820 24821 24389 24827 24832
refl 24816
law 24834
subst 24819 24815 24389 24833 24835
+ 122 24432
+ 24405 123
= 24837 24838
spec 6901 24384 6902
spec 24839 24791 24840
subst 24814 24816 24390 24836 24841
refl 24810
law 24843
subst 24813 24809 24390 24842 24844
+ 122 24425
+ 24404 123
= 24846 24847
spec 6901 24383 6902
spec 24848 24792 24849
subst 24808 24810 24391 24845 24850
refl 24804
law 24852
subst 24807 24803 24391 24851 24853
+ 122 16830
+ 7856 123
= 24855 24856
spec 6901 64 6902
spec 24857 24793 24858
subst 24802 24804 24392 24854 24859
= 24381 123
= 24380 1
+ 1 2716
+ 51 24863
* 24864 24442
+ 5 17395
+ 51 24866
* 24867 24796
= 24868 1
+ 24383 24546
+ 64 24870
+ 24442 24871
+ 24404 24548
+ 7856 24873
+ 24796 24874
= 24875 1
+ 24386 7657
+ 24384 24877
+ 24383 24878
+ 64 24879
+ 5 24880
+ 24407 7664
+ 24405 24882
+ 24404 24883
+ 7856 24884
+ 17 24885
= 24886 1
+ 5 24879
+ 64 24888
+ 17 24884
+ 7856 24890
= 24891 16830
= 24890 1
+ 5 24878
+ 24383 24894
+ 17 24883
+ 24404 24896
= 24897 24425
= 24896 1
+ 5 24877
+ 24384 24900
+ 17 24882
+ 24405 24902
= 24903 24432
+ 17 24439
+ 24407 25
= 24905 24906
spec 15279 24386 15280
spec 24907 7657 24908
refl 24901
law 24910
subst 24904 24900 24791 24909 24911
+ 17 24432
+ 24405 25
= 24913 24914
spec 15279 24384 15280
spec 24915 24877 24916
subst 24899 24901 24792 24912 24917
refl 24895
law 24919
subst 24898 24894 24792 24918 24920
+ 17 24425
+ 24404 25
= 24922 24923
spec 15279 24383 15280
spec 24924 24878 24925
subst 24893 24895 24793 24921 24926
refl 24889
law 24928
subst 24892 24888 24793 24927 24929
spec 17097 24879 17098
subst 24887 24889 24794 24930 24931
+ 7657 24871
+ 5 24933
+ 7664 24874
+ 17 24935
= 24936 25
= 24935 1
+ 7657 24870
+ 64 24939
+ 7664 24873
+ 7856 24941
= 24942 16830
= 24941 1
+ 7657 24546
+ 24383 24945
+ 7664 24548
+ 24404 24947
= 24948 24425
= 24947 1
+ 7657 24386
+ 24384 24951
+ 7664 24407
+ 24405 24953
= 24954 24432
spec 7667 24386 7668
refl 24952
law 24957
subst 24955 24951 24877 24956 24958
+ 7664 24432
+ 24405 7665
= 24960 24961
+ 23682 8
+ 23682 1
+ 5 24964
= 24963 24965
all 24966
spec 34 7657 3314
spec 24967 24384 24968
spec 24962 24386 24969
subst 24950 24952 24878 24959 24970
refl 24946
law 24972
subst 24949 24945 24878 24971 24973
+ 7664 24425
+ 24404 7665
= 24975 24976
spec 24967 24383 24968
spec 24977 24546 24978
subst 24944 24946 24879 24974 24979
refl 24940
law 24981
subst 24943 24939 24879 24980 24982
+ 7664 16830
+ 7856 7665
= 24984 24985
spec 24967 64 24968
spec 24986 24870 24987
subst 24938 24940 24880 24983 24988
refl 24934
law 24990
subst 24937 24933 24880 24989 24991
+ 24796 1
+ 17 7665
= 24993 24994
spec 15657 7657 15658
spec 24995 24871 24996
subst 24876 24934 24881 24992 24997
subst 24876 24881 24794 24932 24998
* 51 24442
* 24863 24442
+ 25000 25001
* 51 24796
* 24866 24796
+ 25003 25004
= 25005 1
+ 24442 25001
+ 24796 25004
= 25008 24993
= 25004 1
+ 24383 24386
+ 24750 25011
+ 24404 24407
+ 24752 25013
= 25014 1
+ 24384 25011
+ 64 25016
+ 24405 25013
+ 7856 25018
= 25019 16830
+ 24405 24425
+ 24404 24432
= 25021 25022
+ 24483 1
+ 5 25024
= 24486 25025
all 25026
spec 34 24384 3314
spec 25027 24383 25028
spec 25023 24386 25029
refl 25017
law 25031
subst 25020 25016 24870 25030 25032
spec 24755 25011 24756
subst 25015 25017 24871 25033 25034
* 2716 24442
+ 24760 25036
* 5 24796
* 17395 24796
+ 25038 25039
= 25040 1
+ 24750 25036
+ 24752 25039
= 25043 24753
= 25039 1
* 2716 5
* 2716 7657
+ 25046 25047
* 17395 17
* 17395 7664
+ 25049 25050
= 25051 1
+ 24383 25047
+ 24404 25050
= 25054 24425
= 25050 1
* 122 7657
* 1 25057
* 137 7664
* 5 25059
= 25060 59
= 25059 1
* 301 122
* 407 137
= 25064 5808
refl 25063
law 25066
subst 25065 301 7657 7731 25067
= 1 25064
* 407 1
* 137 335
= 25070 25071
all 24274
spec 86 122 3314
spec 25073 17 25074
spec 25072 122 25075
subst 25069 25063 25057 25076 25067
subst 25062 25063 24601 25068 25077
subst 25062 24601 24385 24615 25078
refl 25058
law 25080
subst 25061 25057 24385 25079 25081
* 17395 1
* 5 538
= 25083 25084
spec 85 122 7692
spec 25085 7657 25086
subst 25056 25058 24386 25082 25087
refl 25053
law 25089
subst 25055 25047 24386 25088 25090
+ 1 25050
= 25051 25092
= 25049 1
* 1 158
* 5 156
= 25096 59
spec 7729 5 7730
refl 25095
law 25099
subst 25097 158 7676 25098 25100
spec 25085 5 25086
subst 25094 25095 24383 25101 25102
refl 25048
law 25104
subst 25093 25046 24383 25103 25105
subst 25052 25053 25011 25091 25106
* 17395 25
+ 25049 25083
= 25108 25109
* 5895 8
* 5895 5
* 5895 1
+ 25112 25113
= 25111 25114
all 25115
spec 74 2716 3314
spec 25116 5 25117
spec 25110 7657 25118
subst 25045 25048 25011 25107 25119
refl 25042
law 25121
subst 25044 25036 25011 25120 25122
+ 1 25039
= 25040 25124
refl 25037
law 25126
subst 25125 24760 24750 24765 25127
subst 25041 25042 25012 25123 25128
* 24866 1
+ 59 25083
= 25130 25131
spec 79 2716 17129
spec 25132 24442 25133
subst 25010 25037 25012 25129 25134
subst 25010 25012 24871 25035 25135
refl 25007
law 25137
subst 25009 25001 24871 25136 25138
+ 1 25004
= 25005 25140
= 25003 1
* 51 7657
+ 1156 25143
* 51 7664
+ 6123 25145
= 25146 1
+ 5 25143
+ 17 25145
= 25149 25
spec 56 7657 3314
refl 25148
law 25152
subst 25150 25143 7657 25151 25153
+ 1 25145
= 25146 25155
refl 25144
law 25157
subst 25156 1156 5 13191 25158
subst 25147 25148 24442 25154 25159
* 51 25
+ 6123 55
= 25161 25162
spec 6451 5 6452
spec 25163 7657 25164
subst 25142 25144 24442 25160 25165
refl 25002
law 25167
subst 25141 25000 24442 25166 25168
subst 25006 25007 24872 25139 25169
* 24867 1
+ 55 25130
= 25171 25172
spec 6275 24863 6276
spec 25173 24442 25174
subst 24869 25002 24872 25170 25175
subst 24869 24872 24794 24999 25176
* 24864 1430
* 24867 408
= 25179 25171
refl 25178
law 25181
subst 25180 1430 24442 24772 25182
* 1 408
= 24380 25184
= 1615 1
+ 24863 51
+ 24866 51
= 25188 1
+ 51 2716
+ 1 25190
spec 16700 2716 16702
+ 2716 51
+ 1 25193
+ 17395 51
+ 5 25195
= 25196 8
+ 17395 1
+ 1 17395
= 25198 25199
spec 15 2716 3314
spec 25200 51 25201
refl 25194
law 25203
subst 25197 25193 25190 25202 25204
+ 24866 1
+ 5 25198
= 25206 25207
spec 22 2716 17016
spec 25208 51 25209
subst 25189 25194 25191 25205 25210
subst 25189 25191 24864 25192 25211
s 24863
= 1 25188
+ 24863 0
s 25215
+ 24866 0
s 25217
= 25218 203
add0 24863
law 25220
refl 25216
law 25222
subst 25219 25215 24863 25221 25223
addS 24863 0
law 25225
subst 25189 25216 25213 25224 25226
refl 25187
law 25228
subst 25214 25187 25213 25227 25229
= 1615 203
= 387 1
* 10679 1
* 14833 5
= 25234 1
+ 55 335
+ 1156 417
= 25237 1
+ 1 335
+ 5 417
= 25240 8
spec 7729 1 7730
refl 25239
law 25243
subst 25241 335 2716 25242 25244
+ 1 417
= 25237 25246
refl 25236
law 25248
subst 25247 55 1 6268 25249
subst 25238 25239 24863 25245 25250
* 14833 1
+ 55 538
= 25252 25253
spec 6275 122 6276
spec 25254 1 25255
subst 25235 25236 24863 25251 25256
= 387 64
refl 258
law 25259
subst 25258 253 10679 24743 25260
subst 25232 25233 24863 25257 25261
refl 1429
law 25263
subst 25231 258 24863 25262 25264
subst 25186 25213 25187 25230 25265
subst 25186 25187 24864 25212 25266
refl 1431
law 25268
subst 25185 1429 24864 25267 25269
subst 24862 25178 24865 25183 25270
subst 24862 24865 24794 25177 25271
refl 1432
law 25273
subst 24861 1431 24794 25272 25274
subst 24382 24795 24392 24860 25275
subst 24382 24392 1436 24790 25276
gen 25277
gen 25278
gen 25279
gen 25280
mp 1441 24379 25281
intro 25282
imp 275 23240
all 25284
imp 25285 89
all 25286
imp 25287 89
imp 214 25288
all 25289
spec 25289 1 3314
spec 102 1 3314
mp 102 25291 25292
intro 25293
imp 257 23240
all 25295
imp 25296 89
all 25297
imp 25298 89
imp 358 25299
imp 25289 25300
all 25301
= 7 0
imp 25303 89
all 25304
imp 25305 89
imp 25306 1419
all 25307
imp 25308 89
all 25309
imp 25310 89
imp 107 25311
ind 25289
* 6 122
s 25314
* 25315 1
* 1176 0
s 25317
= 25316 25318
imp 25319 89
all 25320
imp 25321 89
imp 25306 25322
all 25323
spec 25309 0 3314
imp 107 196
imp 1174 25326
spec 5199 0 5200
spec 25327 1 25328
mp 25306 25329 3314
mp 107 25330 8927
mp 190 5186 25331
intro 25332
dne 25333
intro 25334
gen 25335
mp 25324 25325 25336
intro 25337
intro 25338
mp 25312 25313 25339
spec 22797 5 22798
mp 112 25341 22800
mp 358 25342 3314
mp 214 3314 25343
= 7 379
imp 25345 89
all 25346
imp 25347 89
* 22298 17
s 25349
= 23250 25350
imp 25351 89
all 25352
imp 25353 89
imp 25348 25354
all 25355
imp 25356 89
all 25357
imp 25358 89
* 1377 5
= 25360 23431
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
all 25365
* 1490 5
= 25367 23442
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
all 25372
imp 25373 89
imp 300 25374
imp 12937 25375
imp 22296 25376
imp 709 25377
imp 21903 2867
imp 230 25379
all 25380
* 1634 5
s 23467
= 25382 25383
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
imp 358 25390
imp 12952 25391
imp 25381 25392
imp 1770 25393
all 25394
imp 1361 3919
imp 230 25396
all 25397
* 1666 5
* 21634 1
s 25400
= 25399 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 358 25408
imp 1372 25409
imp 25398 25410
imp 2155 25411
all 25412
all 25413
spec 1393 122 3314
spec 25414 17 25415
spec 25395 17 25416
spec 25378 5 25417
mp 1357 25418 3314
mp 1368 25419 3314
mp 12933 25420 13106
mp 647 25421 3314
= 7 382
imp 25423 89
all 25424
imp 25425 89
* 23572 17
s 25427
= 23600 25428
imp 25429 89
all 25430
imp 25431 89
imp 25426 25432
all 25433
imp 25434 89
all 25435
imp 25436 89
= 7 1218
imp 25438 89
all 25439
imp 25440 89
* 22550 1
* 22581 17
s 25443
= 25442 25444
imp 25445 89
all 25446
imp 25447 89
imp 25441 25448
all 25449
imp 25450 89
all 25451
imp 25452 89
* 137 25428
+ 25454 17
* 23572 25455
s 25456
= 23600 25457
imp 25458 89
all 25459
imp 25460 89
imp 25426 25461
all 25462
* 17 23431
+ 25464 1
spec 25451 25465 3314
* 1666 1
= 25467 5
imp 25468 89
all 25469
imp 25470 89
s 23674
* 23299 25472
* 122 25472
+ 25474 5
* 22298 25475
s 25476
= 1 25457
* 23572 1
s 25479
* 137 25480
+ 25481 1
* 23572 25482
s 25483
* 23574 25480
= 25484 25485
* 22581 1
s 25487
* 5 25488
+ 25489 1
* 22581 25490
s 25491
* 22581 5
s 25493
* 25494 25488
= 25492 25495
all 25496
spec 1404 22298 3314
spec 25497 122 25498
spec 25486 5 25499
refl 25477
law 25501
subst 25478 25477 25473 25500 25502
imp 3139 89
* 23574 25428
= 23600 25505
imp 25506 89
all 25507
imp 25508 89
* 22581 381
s 25510
= 25467 25511
imp 25512 89
all 25513
imp 25514 89
* 25511 5
= 25467 25516
imp 25517 89
all 25518
imp 25519 89
imp 25515 25520
= 23524 17
imp 25522 89
all 25523
imp 25524 89
= 23524 69
imp 25526 89
all 25527
imp 25528 89
imp 25525 25529
all 25530
* 203 739
s 25532
spec 1299 25533 3314
spec 25531 23299 25534
spec 25521 25472 25535
= 25442 25511
imp 25537 89
all 25538
imp 25539 89
imp 1774 25540
spec 25541 1 3314
spec 220 1 3314
spec 219 137 25543
spec 449 137 8874
mp 25426 25545 3314
mp 17835 25544 25546
mp 25504 25547 3314
mp 416 25542 25548
mp 23604 25536 25549
mp 25509 3314 25550
intro 25551
* 22581 122
s 25553
* 25511 25554
= 25442 25555
imp 25556 89
all 25557
imp 25558 89
subst 454 1 137 3314 5266
* 1218 1195
s 25561
* 25562 1
= 25563 5
imp 25564 89
all 25565
imp 25566 89
* 25472 23299
= 1 25505
* 23574 1
* 1 23574
= 25570 25571
spec 66 23299 3314
spec 25572 25472 25573
refl 25473
law 25575
subst 25569 25473 25568 25574 25576
* 21604 1
= 25578 25428
imp 25579 89
all 25580
imp 25581 89
= 25563 25554
imp 25583 89
all 25584
imp 25585 89
* 25554 5
= 25563 25587
imp 25588 89
all 25589
imp 25590 89
imp 25586 25591
* 2018 1671
s 25593
* 25594 1
= 25595 17
imp 25596 89
all 25597
imp 25598 89
= 25595 69
imp 25600 89
all 25601
imp 25602 89
imp 25599 25603
all 25604
spec 1299 21575 3314
spec 25605 25472 25606
spec 25592 23299 25607
* 21575 17
= 25609 25472
spec 25580 17 3314
mp 25610 25611 3314
intro 25612
mp 25582 25608 25613
subst 25567 25568 25473 25577 25614
subst 25559 137 1 25560 25615
mp 25509 3314 25616
intro 25617
mp 25504 25552 25618
intro 25619
dne 25620
subst 25471 25473 25477 25503 25621
intro 25622
gen 25623
mp 25463 25466 25624
intro 25625
mp 25453 3314 25626
intro 25627
gen 25628
mp 25363 3314 25629
intro 25630
dne 25631
mp 25437 3314 25632
intro 25633
gen 25634
mp 25366 25422 25635
intro 25636
dne 25637
mp 25359 3314 25638
intro 25639
gen 25640
mp 25287 25344 25641
intro 25642
dne 25643
intro 25644
intro 25645
gen 25646
mp 25302 25340 25647
mp 25290 25294 25648
intro 25649
intro 25650
gen 25651
gen 25652
mp 1428 25283 25653
intro 25654
s 158
* 17 25656
+ 25657 5
* 122 25658
s 25659
= 25660 1
* 5 1058
* 1 25662
+ 7674 7856
+ 25663 25664
+ 51 25665
s 301
* 25667 25656
= 1 25668
= 25668 1
+ 51 7856
+ 51 7674
* 25671 25672
+ 51 7657
+ 51 7676
* 25674 25675
= 25676 1
+ 25663 7856
+ 25672 25678
* 5 24385
+ 25680 7657
+ 25675 25681
= 25682 1
+ 7674 25678
+ 51 25684
+ 7676 25681
+ 51 25686
= 25687 226
+ 25680 1
+ 7676 25689
+ 7676 1
+ 25680 25691
= 25690 25692
+ 7785 8
+ 7785 1
+ 5 25695
= 25694 25696
all 25697
spec 34 7674 3314
spec 25698 25663 25699
spec 25693 7856 25700
refl 25685
law 25702
subst 25688 25684 25665 25701 25703
+ 25675 1
+ 51 25691
= 25705 25706
spec 6311 7674 6312
spec 25707 25678 25708
subst 25683 25685 25666 25704 25709
* 51 25672
* 7856 25672
+ 25711 25712
* 51 25675
* 7657 25675
+ 25714 25715
= 25716 1
+ 25672 25712
+ 25675 25715
= 25719 25705
= 25715 1
+ 7856 25663
+ 1 7657
= 15429 25723
spec 15 7856 3314
spec 25724 25663 25725
* 7856 7674
+ 24673 25727
* 7657 51
* 7657 7676
+ 25729 25730
= 25731 1
+ 7856 25727
+ 7657 25730
= 25734 15429
= 25730 1
* 1 1058
* 5 25737
* 5 5952
* 17 25739
= 25740 1
* 64 1058
spec 24682 1058 24683
* 59 1058
* 69 5952
* 1 5952
= 25745 25746
= 70 7674
spec 66 5 3314
spec 25748 1 25749
refl 25744
law 25751
subst 25747 59 64 25750 25752
= 1 25745
spec 7822 1 7823
spec 84 1058 25755
subst 25754 25744 25738 25756 25752
subst 25741 25744 25742 25753 25757
subst 25741 25742 25663 25743 25758
* 17 7674
* 5 25760
* 122 7676
* 17 25762
= 25763 70
= 25762 1
* 7674 17
* 7676 1
* 5 335
= 25767 25768
spec 85 17 7692
spec 25769 17 25770
* 70 17
* 158 122
= 25773 2716
refl 25772
law 25775
subst 25774 70 7674 7719 25776
= 1 25773
spec 24612 1 24613
spec 7821 17 25779
subst 25778 25772 25760 25780 25776
subst 25765 25772 25766 25777 25781
subst 25765 25766 25737 25771 25782
refl 25761
law 25784
subst 25764 25760 25737 25783 25785
* 17 335
= 24700 25787
spec 7822 17 7823
spec 25788 7674 25789
subst 25736 25761 25738 25786 25790
subst 25736 25738 25663 25759 25791
refl 25733
law 25793
subst 25735 25727 25663 25792 25794
+ 1 25730
= 25731 25796
spec 53 7856 3314
refl 25728
law 25799
subst 25797 24673 7856 25798 25800
subst 25732 25733 25722 25795 25801
* 7657 226
+ 25729 24700
= 25803 25804
* 7664 8
* 7664 5
+ 25807 24606
= 25806 25808
all 25809
spec 74 7856 3314
spec 25810 51 25811
spec 25805 7674 25812
subst 25721 25728 25722 25802 25813
subst 25721 25722 25678 25726 25814
refl 25718
law 25816
subst 25720 25712 25678 25815 25817
+ 1 25715
= 25716 25819
= 25714 1
* 51 7674
+ 895 25822
* 51 7676
+ 895 25824
= 25825 1
+ 51 25822
+ 51 25824
= 25828 226
spec 56 7674 3314
refl 25827
law 25831
subst 25829 25822 7674 25830 25832
+ 1 25824
= 25825 25834
refl 25823
law 25836
subst 25835 895 51 6442 25837
subst 25826 25827 25672 25833 25838
spec 6447 7674 6453
subst 25821 25823 25672 25839 25840
refl 25713
law 25842
subst 25820 25711 25672 25841 25843
subst 25717 25718 25679 25818 25844
* 25674 1
+ 55 24700
= 25846 25847
spec 6275 7856 6276
spec 25848 25672 25849
subst 25677 25713 25679 25845 25850
subst 25677 25679 25666 25710 25851
* 25671 1395
* 25674 25656
= 25854 25846
= 25656 1
+ 7674 51
+ 1 7676
= 25691 25858
spec 15 7674 3314
spec 25859 51 25860
s 7674
+ 7676 51
= 1 25863
= 25863 1
+ 7674 0
s 25866
+ 7676 0
s 25868
= 25869 203
add0 7674
law 25871
refl 25867
law 25873
subst 25870 25866 7674 25872 25874
addS 7674 0
law 25876
subst 25865 25867 25862 25875 25877
refl 25857
law 25879
subst 25864 25857 25862 25878 25880
= 25656 203
refl 1395
law 25883
subst 25882 70 7674 7719 25884
subst 25856 25862 25857 25881 25885
subst 25856 25857 25672 25861 25886
refl 25853
law 25888
subst 25855 1395 25672 25887 25889
* 1 25656
= 25668 25891
= 25667 1
+ 7856 51
spec 25724 51 25725
s 7856
+ 7657 51
= 1 25897
= 25897 1
+ 7856 0
s 25900
+ 7657 0
s 25902
= 25903 203
add0 7856
law 25905
refl 25901
law 25907
subst 25904 25900 7856 25906 25908
addS 7856 0
law 25910
subst 25899 25901 25896 25909 25911
refl 25894
law 25913
subst 25898 25894 25896 25912 25914
= 25667 203
refl 1400
law 25917
subst 25916 69 7856 7877 25918
subst 25893 25896 25894 25915 25919
subst 25893 25894 25671 25895 25920
refl 1401
law 25922
subst 25892 1400 25671 25921 25923
subst 25670 25853 25673 25890 25924
subst 25670 25673 25666 25852 25925
subst 25669 1401 25666 25926 25923
+ 25665 51
+ 7676 7657
+ 25680 25929
+ 25930 51
= 25931 1
+ 51 25664
+ 25663 25933
+ 25680 226
+ 51 25689
= 25935 25936
* 17 24406
+ 25938 8
+ 25938 1
+ 5 25940
= 25939 25941
all 25942
spec 34 25663 3314
spec 25943 51 25944
spec 25937 25664 25945
+ 25664 51
+ 25663 25947
+ 25929 51
+ 25680 25949
= 25950 25689
= 25949 1
+ 7674 25671
+ 7676 226
= 25954 25706
spec 25698 51 25699
spec 25955 7856 25956
+ 7674 25894
+ 7676 25897
= 25959 25691
refl 25958
law 25961
subst 25960 25894 25671 25895 25962
+ 25929 1
+ 7676 15429
= 25964 25965
+ 7785 5
+ 25967 1
= 25968 25694
all 25969
spec 23 7674 3314
spec 25970 7856 25971
spec 25966 51 25972
subst 25952 25958 25953 25963 25973
subst 25952 25953 25933 25957 25974
refl 25948
law 25976
subst 25951 25947 25933 25975 25977
+ 25930 1
+ 25680 25964
= 25979 25980
+ 25938 5
+ 25982 1
= 25983 25939
all 25984
spec 23 25663 3314
spec 25985 25664 25986
spec 25981 51 25987
subst 25932 25948 25934 25978 25988
subst 25932 25934 25666 25946 25989
s 25665
= 1 25931
+ 25665 0
s 25993
+ 25930 0
s 25995
= 25996 203
add0 25665
law 25998
refl 25994
law 26000
subst 25997 25993 25665 25999 26001
addS 25665 0
law 26003
subst 25932 25994 25991 26002 26004
refl 25928
law 26006
subst 25992 25928 25991 26005 26007
= 25660 203
= 25659 1
* 1 7856
+ 26011 5
+ 1 26012
* 17 26013
* 5 7657
+ 26015 17
+ 5 26016
* 122 26017
= 26018 1
* 17 26012
+ 70 26020
* 122 26016
+ 158 26022
= 26023 1
+ 7674 26020
+ 7676 26022
= 26026 25691
= 26022 1
* 17 26011
+ 26029 69
* 122 26015
+ 26031 301
= 26032 1
+ 25663 69
+ 25680 301
= 26035 25689
refl 26034
law 26037
subst 26036 69 7856 7877 26038
+ 1 301
= 26032 26040
= 26031 1
* 17 7856
* 1 26043
* 5 25057
= 26045 59
= 25057 1
* 7856 17
spec 25788 17 25789
* 69 17
= 25063 2716
refl 26050
law 26052
subst 26051 69 7856 7877 26053
= 1 25063
* 301 1
* 122 70
= 26056 26057
spec 24612 5 24613
spec 26058 17 26059
subst 26055 26050 26043 26060 26053
subst 26047 26050 26048 26054 26061
subst 26047 26048 25662 26049 26062
refl 26044
law 26064
subst 26046 26043 25662 26063 26065
* 7674 7856
spec 25769 7856 25770
* 70 7856
* 158 7657
= 26070 24384
refl 26069
law 26072
subst 26071 70 7674 7719 26073
= 1 26070
spec 7821 7856 25779
subst 26075 26069 26029 26076 26073
subst 26042 26069 26067 26074 26077
subst 26042 26067 26044 26068 26078
subst 26042 26044 25663 26066 26079
refl 26030
law 26081
subst 26041 26029 25663 26080 26082
subst 26033 26034 25678 26039 26083
+ 26015 1
* 122 26085
+ 26031 335
= 26086 26087
spec 24579 26011 24580
spec 26088 5 26089
subst 26028 26030 25678 26084 26090
refl 26025
law 26092
subst 26027 26020 25678 26091 26093
+ 1 26022
= 26023 26095
refl 26021
law 26097
subst 26096 70 7674 7719 26098
subst 26024 26025 25684 26094 26099
spec 24579 1 24580
spec 23850 26012 26101
subst 26019 26021 25684 26100 26102
subst 26019 25684 25665 25701 26103
= 25659 335
= 25658 1
+ 26012 1
+ 26016 5
= 26108 1
+ 26011 13
+ 26015 8
+ 5 26085
= 26111 26112
* 17 7664
+ 26114 8
+ 26114 1
+ 5 26116
= 26115 26117
all 26118
spec 34 26011 3314
spec 26119 1 26120
spec 26113 5 26121
+ 26011 8
+ 26015 18
= 26124 26085
refl 26123
law 26126
subst 26125 8 13 16605 26127
+ 26016 1
+ 26015 25
= 26129 26130
+ 26114 5
+ 26132 1
= 26133 26115
all 26134
spec 23 26011 3314
spec 26135 5 26136
spec 26131 1 26137
subst 26109 26123 26110 26128 26138
subst 26109 26110 26013 26122 26139
= 25658 13
= 25657 1
* 5 25672
* 17 25675
= 26144 1
+ 5 26011
spec 15300 26011 15301
* 5 7674
+ 6411 26148
* 17 7676
+ 23837 26150
= 26151 1
+ 5 26148
+ 17 26150
= 26154 25
= 26150 1
* 64 17
spec 24682 17 24683
* 59 17
* 69 122
= 26160 2716
refl 26159
law 26162
subst 26161 59 64 25750 26163
= 1 26160
spec 84 17 25755
subst 26165 26159 26148 26166 26163
subst 26156 26159 26157 26164 26167
subst 26156 26157 26011 26158 26168
refl 26153
law 26170
subst 26155 26148 26011 26169 26171
+ 1 26150
= 26151 26173
refl 26149
law 26175
subst 26174 6411 5 23860 26176
subst 26152 26153 26146 26172 26177
spec 23867 7674 23868
subst 26145 26149 26146 26178 26179
subst 26145 26146 26012 26147 26180
= 25657 70
refl 1396
law 26183
subst 26182 1395 25672 25887 26184
subst 26142 26143 26012 26181 26185
refl 1397
law 26187
subst 26141 1396 26012 26186 26188
subst 26106 26107 26013 26140 26189
refl 1398
law 26191
subst 26105 1397 26013 26190 26192
subst 26010 26014 25665 26104 26193
refl 1399
law 26195
subst 26009 1398 25665 26194 26196
subst 25661 25991 25928 26008 26197
subst 25661 25928 25666 25990 26198
subst 25661 25666 1401 25927 26199
gen 26200
gen 26201
gen 26202
mp 1405 25655 26203
intro 26204
* 19776 5
* 21575 1
s 26207
= 26206 26208
imp 26209 89
all 26210
imp 26211 89
imp 26212 89
all 26213
imp 26214 89
= 58 381
imp 26216 89
all 26217
spec 22295 203 3314
spec 251 1 3314
mp 251 26219 26220
imp 1585 196
imp 13230 26222
spec 5199 17 5200
spec 26223 122 26224
+ 203 5
= 26226 17
spec 273 5 3314
+ 6 17
= 26229 1
+ 51 13
+ 178 5
= 1 26232
= 26232 1
+ 3156 5
= 26235 1
+ 51 18
= 26237 226
refl 6309
law 26239
subst 26238 8 13 16605 26240
spec 15287 1 15288
subst 26236 6309 26231 26241 26242
= 26232 13
refl 7
law 26245
subst 26244 6 6251 15317 26246
subst 26234 6308 26231 26243 26247
subst 26233 7 26231 26248 26246
+ 226 5
spec 6310 5 6313
= 26229 42
refl 26226
law 26253
subst 26252 203 226 6353 26254
subst 26230 26250 26231 26251 26255
subst 26230 26231 7 26249 26256
subst 26230 7 17 3314 26257
mp 26227 26228 26258
intro 26259
mp 275 26225 26260
mp 12942 26261 3314
mp 300 26221 26262
* 22433 5
s 25578
= 26264 26265
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
all 26270
imp 26271 89
* 19776 1
* 19775 19775
* 19775 26274
s 26275
= 26273 26276
imp 26277 89
all 26278
= 226 19775
imp 26280 89
all 26281
imp 26282 89
spec 1345 1373 3314
= 226 387
imp 26285 89
all 26286
imp 26287 89
imp 230 26288
imp 23378 26289
spec 1291 178 3314
spec 26290 381 26291
mp 23374 26292 23409
mp 1770 26293 3314
mp 26283 26284 26294
* 382 1195
s 26296
* 26297 5
s 25563
= 26298 26299
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
* 379 17
* 379 22432
* 26307 26308
+ 26309 5
* 22433 26310
= 26311 26265
imp 26312 89
all 26313
imp 26314 89
* 253 5
* 253 19775
* 26316 26317
+ 26318 1
spec 26304 26319 3314
* 19776 26319
* 21575 26318
s 26322
= 26321 26323
spec 26313 26318 3314
= 26311 1
* 19776 26318
+ 26327 26273
* 22433 26309
+ 26329 26264
= 26330 1
+ 26327 26276
* 22432 22432
* 22432 26333
s 26334
+ 26329 26335
= 26336 1
* 1489 26318
s 26338
+ 26327 26339
* 21513 26309
s 26341
+ 26329 26342
= 26343 1
+ 19776 1489
* 26345 26318
s 26346
+ 22433 21513
* 26348 26309
s 26349
* 1 26309
s 26351
= 26350 26352
= 1 21604
= 21604 1
+ 253 178
* 26356 739
s 26357
+ 379 253
* 26359 1190
s 26360
= 26361 1
+ 19775 1489
s 26363
= 1 26348
+ 22433 1
+ 22432 1
s 26367
= 26366 26368
spec 11 19775 3314
spec 26369 1489 26370
refl 26345
law 26372
subst 26365 26345 26364 26371 26373
= 26361 203
* 26359 1
+ 390 258
= 26376 26377
+ 382 5
* 26379 1
+ 23021 59
= 26380 26381
all 26382
spec 80 253 3314
spec 26383 178 26384
spec 26378 739 26385
refl 26358
law 26387
subst 26375 26357 26363 26386 26388
subst 26362 26364 26345 26374 26389
s 16088
= 21604 26391
+ 253 17
s 26393
= 1 26359
addS 253 17
law 26396
refl 26356
law 26398
subst 26395 26356 26394 26397 26399
= 382 203
+ 379 122
= 1 26402
refl 26393
law 26404
subst 26403 26393 137 3314 26405
refl 379
law 26407
subst 26401 137 26393 26406 26408
subst 14864 26394 26356 26400 26409
refl 21575
law 26411
subst 26392 379 26356 26410 26412
subst 26355 26358 26345 26390 26413
subst 26354 21575 26345 26414 26412
refl 26347
law 26416
subst 26353 26345 21575 26415 26417
+ 26327 26338
s 26419
+ 26329 26341
s 26421
= 26422 203
= 1 26349
* 26348 1
* 22433 1
* 21513 1
+ 26426 26427
= 26425 26428
+ 26297 5
* 26430 1
* 26297 1
+ 26432 59
= 26431 26433
all 26434
spec 80 19776 3314
spec 26435 1489 26436
spec 26429 26318 26437
refl 26346
law 26439
subst 26424 26346 26419 26438 26440
refl 26420
law 26442
subst 26423 26419 26346 26441 26443
addS 26327 26338
law 26445
subst 26344 26420 26347 26444 26446
subst 26344 26347 26323 26418 26447
+ 26329 203
= 26336 26449
= 1 26341
= 26341 1
* 178 26316
* 739 26317
* 26453 26454
* 1190 26308
* 1 26456
= 26457 26334
* 253 26307
= 1 26459
= 26459 1
* 178 5
* 253 26462
* 253 17
* 379 26464
= 26465 390
refl 26463
law 26467
subst 26466 26462 739 3314 26468
+ 26015 7676
+ 7856 26470
+ 5 26471
= 1 26465
= 26465 1
+ 5 7856
* 10679 26475
* 14833 24387
= 26477 1
+ 26475 26470
+ 24387 1
= 26480 15678
spec 15657 7856 15658
spec 26481 26470 26482
* 51 26475
* 122 26475
+ 26484 26485
* 51 24387
* 137 24387
+ 26487 26488
= 26489 1
+ 26475 26485
+ 24387 26488
= 26492 26480
= 26488 1
+ 7676 26015
+ 1 7785
= 25695 26496
spec 15 7676 3314
spec 26497 26015 26498
* 122 7856
+ 158 26500
* 137 7657
+ 156 26502
= 26503 1
+ 7676 26500
+ 7785 26502
= 26506 25695
= 26502 1
* 5 301
* 17 407
= 26510 70
refl 26509
law 26512
subst 26511 301 7657 7731 26513
* 7676 17
* 7785 1
* 17 538
= 26516 26517
spec 7822 122 7823
spec 26518 17 26519
* 158 17
* 156 122
= 26522 2716
refl 26521
law 26524
subst 26523 158 7676 25098 26525
= 1 26522
* 156 1
* 137 70
= 26528 26529
spec 25073 5 25074
spec 26530 17 26531
subst 26527 26521 26500 26532 26525
subst 26508 26521 26515 26526 26533
subst 26508 26515 26509 26520 26534
subst 26508 26509 26015 26514 26535
refl 26505
law 26537
subst 26507 26500 26015 26536 26538
+ 1 26502
= 26503 26540
refl 26501
law 26542
subst 26541 158 7676 25098 26543
subst 26504 26505 26495 26539 26544
* 137 25
+ 156 538
= 26546 26547
* 381 8
+ 573 576
= 26549 26550
all 26551
spec 74 122 3314
spec 26552 5 26553
spec 26548 7856 26554
subst 26494 26501 26495 26545 26555
subst 26494 26495 26470 26499 26556
refl 26491
law 26558
subst 26493 26485 26470 26557 26559
+ 1 26488
= 26489 26561
= 26487 1
* 51 7856
+ 1156 26564
+ 6123 25143
= 26566 1
+ 5 26564
+ 17 25143
= 26569 25
spec 56 7856 3314
refl 26568
law 26572
subst 26570 26564 7856 26571 26573
+ 1 25143
= 26566 26575
refl 26565
law 26577
subst 26576 1156 5 13191 26578
subst 26567 26568 26475 26574 26579
spec 25163 7856 25164
subst 26563 26565 26475 26580 26581
refl 26486
law 26583
subst 26562 26484 26475 26582 26584
subst 26490 26491 26479 26560 26585
spec 25254 26475 25255
subst 26478 26486 26479 26586 26587
subst 26478 26479 26472 26483 26588
* 10679 26462
* 14833 26464
= 26591 25252
= 26464 1
* 3156 5
* 10679 17
= 26595 1
+ 1156 69
+ 6123 301
= 26598 1
+ 5 69
+ 17 301
= 26601 25
refl 26600
law 26603
subst 26602 69 7856 7877 26604
= 26598 26040
refl 26597
law 26607
subst 26606 1156 5 13191 26608
subst 26599 26600 26475 26605 26609
= 25233 25236
spec 6275 17 6276
spec 26611 5 26612
subst 26596 26597 26475 26610 26613
= 26464 7674
refl 26462
law 26616
subst 26615 178 3156 6084 26617
subst 26593 26594 26475 26614 26618
refl 26590
law 26620
subst 26592 26462 26475 26619 26621
* 1 26464
= 26465 26623
subst 26624 253 10679 24743 26468
subst 26474 26590 26476 26622 26625
subst 26474 26476 26472 26589 26626
subst 26473 26463 26472 26627 26468
+ 5 7676
* 3156 26629
+ 17 7785
* 10679 26631
= 26632 1
+ 7856 26015
+ 26629 26634
+ 7657 26114
+ 26631 26636
= 26637 1
+ 7676 26634
+ 5 26639
+ 7785 26636
+ 17 26641
= 26642 25
= 26641 1
+ 7856 26495
+ 7785 26114
+ 7657 26646
= 26647 15429
refl 26645
law 26649
subst 26648 26495 26470 26499 26650
+ 7785 15429
+ 7657 25695
= 26652 26653
+ 1956 8
+ 5 7847
= 26655 26656
all 26657
spec 34 7676 3314
spec 26658 7856 26659
spec 26654 26015 26660
subst 26644 26645 26471 26651 26661
refl 26640
law 26663
subst 26643 26639 26471 26662 26664
+ 26631 1
+ 17 25695
= 26666 26667
spec 15657 7676 15658
spec 26668 26634 26669
subst 26638 26640 26472 26665 26670
* 51 26629
* 17 26629
+ 26672 26673
* 51 26631
* 122 26631
+ 26675 26676
= 26677 1
+ 26629 26673
+ 26631 26676
= 26680 26666
= 26676 1
+ 69 26150
* 122 7785
+ 301 26684
= 26685 1
+ 7856 26150
+ 7657 26684
= 26688 15429
= 26684 1
* 7856 122
spec 25788 122 25789
* 301 137
= 26693 5808
refl 26160
law 26695
subst 26694 69 7856 7877 26696
= 1 26693
spec 26058 122 26059
subst 26698 26160 26150 26699 26696
subst 26690 26160 26691 26697 26700
subst 26690 26691 26015 26692 26701
refl 26687
law 26703
subst 26689 26150 26015 26702 26704
+ 1 26684
= 26685 26706
refl 26683
law 26708
subst 26707 69 7856 7877 26709
subst 26686 26687 26634 26705 26710
* 122 25
+ 301 335
= 26712 26713
spec 24579 5 24580
spec 26714 7676 26715
subst 26682 26683 26634 26711 26716
refl 26679
law 26718
subst 26681 26673 26634 26717 26719
+ 1 26676
= 26677 26721
= 26675 1
+ 1156 25824
* 51 7785
+ 6123 26725
= 26726 1
+ 5 25824
+ 17 26725
= 26729 25
spec 56 7676 3314
refl 26728
law 26732
subst 26730 25824 7676 26731 26733
+ 1 26725
= 26726 26735
refl 26724
law 26737
subst 26736 1156 5 13191 26738
subst 26727 26728 26629 26734 26739
spec 25163 7676 25164
subst 26723 26724 26629 26740 26741
refl 26674
law 26743
subst 26722 26672 26629 26742 26744
subst 26678 26679 26635 26720 26745
spec 26611 26629 26612
subst 26633 26674 26635 26746 26747
subst 26633 26635 26472 26671 26748
* 3156 26316
* 10679 26307
= 26751 25233
= 26307 1
* 10679 5
* 14833 17
= 26755 1
+ 1156 158
+ 6123 156
= 26758 1
+ 5 158
+ 17 156
= 26761 25
refl 26760
law 26763
subst 26762 158 7676 25098 26764
+ 1 156
= 26758 26766
refl 26757
law 26768
subst 26767 1156 5 13191 26769
subst 26759 26760 26629 26765 26770
spec 25254 5 25255
subst 26756 26757 26629 26771 26772
= 26307 7674
refl 26316
law 26775
subst 26774 253 10679 24743 26776
subst 26753 26754 26629 26773 26777
refl 26750
law 26779
subst 26752 26316 26629 26778 26780
* 1 26307
= 26459 26782
refl 26453
law 26784
subst 26783 178 3156 6084 26785
subst 26461 26750 26630 26781 26786
subst 26461 26630 26472 26749 26787
subst 26461 26472 26463 26628 26788
subst 26461 26463 19775 26469 26789
subst 26460 26453 19775 26790 26785
* 22432 1
= 26792 26334
= 1 26456
= 26456 1
* 13580 19775
* 13583 22432
* 1 22432
= 26797 26798
spec 16089 253 16090
refl 26796
law 26801
subst 26799 13580 19775 26800 26802
= 1 26797
* 13583 1
* 1190 390
= 26805 26806
* 2888 1
* 1195 59
= 26808 26809
all 26810
spec 86 739 3314
spec 26811 253 26812
spec 26807 19775 26813
subst 26804 26796 26454 26814 26802
subst 26795 26796 26274 26803 26815
refl 26454
law 26817
subst 26794 26454 26274 26816 26818
refl 26275
law 26820
subst 26793 26274 26454 26819 26821
subst 26458 19775 26453 26791 26822
* 26307 1
* 21513 26824
* 26459 2160
= 26825 26826
* 21559 59
* 387 1204
= 26828 26829
all 26830
* 7931 59
* 2122 70
= 26832 26833
all 26834
all 26835
spec 1352 178 3314
spec 26836 739 26837
spec 26831 26316 26838
spec 26827 26317 26839
subst 26452 26455 26275 26823 26840
refl 26338
law 26842
subst 26451 26338 26275 26841 26843
refl 26332
law 26845
subst 26450 26275 26338 26844 26846
subst 26337 26340 26323 26448 26847
+ 26329 1
= 26330 26849
refl 26328
law 26851
subst 26850 26273 26276 3314 26852
subst 26331 26332 26323 26848 26853
+ 26309 1
* 22433 26855
+ 26329 26426
= 26856 26857
* 26297 8
+ 26298 26432
= 26859 26860
all 26861
spec 74 19776 3314
spec 26862 26318 26863
spec 26858 1 26864
subst 26326 26328 26323 26854 26865
mp 26324 26325 26866
intro 26867
mp 26315 26320 26868
intro 26869
mp 26306 3314 26870
intro 26871
gen 26872
mp 26279 26295 26873
intro 26874
dne 26875
mp 26272 3314 26876
intro 26877
gen 26878
mp 26218 26263 26879
intro 26880
dne 26881
mp 26215 3314 26882
intro 26883
gen 26884
mp 357 3314 26885
intro 26886
dne 26887
intro 26888
intro 26889
intro 26890
intro 26891
gen 26892
gen 26893
gen 26894
gen 26895
mp 1394 26205 26896
intro 26897
* 407 69
= 26899 1
* 122 83
* 122 69
* 137 26902
= 26903 1
* 122 24681
* 156 158
= 1 26906
spec 26530 70 26531
refl 1348
law 26909
subst 26907 1348 26905 26908 26910
= 26903 538
= 26902 1
* 17 158
= 1 26914
= 26914 1
= 26914 70
refl 24681
law 26918
subst 26917 70 7674 7719 26919
subst 26916 26148 26011 26169 26920
subst 26915 24681 26011 26921 26919
* 17 64
= 26500 1
* 1 69
= 26509 59
refl 26925
law 26927
subst 26926 69 7856 7877 26928
* 7674 5
spec 25769 5 25770
* 70 5
= 26521 7674
refl 26932
law 26934
subst 26933 70 7674 7719 26935
= 1 26521
spec 7821 5 25779
subst 26937 26932 26923 26938 26935
subst 26924 26932 26930 26936 26939
subst 26924 26930 26925 26931 26940
subst 26924 26925 26011 26929 26941
= 26902 335
refl 83
law 26944
subst 26943 59 64 25750 26945
subst 26913 26923 26011 26942 26946
subst 26913 26011 24681 26922 26947
refl 26901
law 26949
subst 26912 83 24681 26948 26950
subst 26904 26905 1348 26911 26951
spec 25072 59 25075
subst 26900 26901 1348 26952 26953
gen 26954
gen 26955
gen 26956
gen 26957
mp 1353 26898 26958
intro 26959
* 178 1
* 17 1058
s 26962
= 26961 26963
imp 26964 89
all 26965
imp 26966 89
s 59
* 6 26968
= 26969 1340
spec 26965 26968 3314
s 64
* 203 26972
* 1 6229
s 26974
= 26973 26975
* 6 5
s 26977
* 1230 26978
= 26979 1
+ 6229 26974
+ 6229 26981
+ 6229 26982
+ 1 26983
+ 1 26984
+ 1 26985
+ 51 26986
+ 51 26987
* 203 6392
s 26989
* 6 910
s 26991
= 1 26992
= 26992 1
+ 26987 51
+ 907 1339
+ 907 26996
+ 907 26997
+ 5 26998
+ 5 26999
+ 5 27000
+ 51 27001
+ 27002 51
= 27003 1
+ 26986 51
+ 51 27005
+ 27001 51
+ 51 27007
= 27008 226
= 27007 1
+ 51 26985
+ 1 27011
spec 16700 26985 16702
+ 26985 51
+ 1 27014
+ 27000 51
+ 5 27016
= 27017 8
= 27016 1
+ 51 26984
+ 1 27020
spec 16700 26984 16702
+ 26984 51
+ 1 27023
+ 26999 51
+ 5 27025
= 27026 8
= 27025 1
+ 51 26983
+ 1 27029
spec 16700 26983 16702
+ 26983 51
+ 1 27032
+ 26998 51
+ 5 27034
= 27035 8
= 27034 1
+ 51 26982
+ 6229 27038
+ 907 226
+ 51 916
= 27040 27041
all 17059
spec 34 6229 3314
spec 27043 51 27044
spec 27042 26982 27045
+ 26982 51
+ 6229 27047
+ 26997 51
+ 907 27049
= 27050 916
= 27049 1
+ 51 26981
+ 6229 27053
spec 27042 26981 27045
+ 26981 51
+ 6229 27056
+ 26996 51
+ 907 27058
= 27059 916
= 27058 1
+ 51 26974
+ 6229 27062
spec 27042 26974 27045
+ 26974 51
+ 6229 27065
+ 1339 51
+ 907 27067
= 27068 916
+ 1339 1
+ 1 1339
= 27070 27071
spec 15 26974 3314
spec 27072 51 27073
refl 27066
law 27075
subst 27069 27065 27062 27074 27076
+ 26996 1
+ 907 27070
= 27078 27079
+ 15713 1
= 27081 17057
all 27082
spec 23 6229 3314
spec 27083 26974 27084
spec 27080 51 27085
subst 27061 27066 27063 27077 27086
subst 27061 27063 27053 27064 27087
refl 27057
law 27089
subst 27060 27056 27053 27088 27090
+ 26997 1
+ 907 27078
= 27092 27093
spec 27083 26981 27084
spec 27094 51 27095
subst 27052 27057 27054 27091 27096
subst 27052 27054 27038 27055 27097
refl 27048
law 27099
subst 27051 27047 27038 27098 27100
+ 26998 1
+ 907 27092
= 27102 27103
spec 27083 26982 27084
spec 27104 51 27105
subst 27037 27048 27039 27101 27106
subst 27037 27039 27029 27046 27107
refl 27033
law 27109
subst 27036 27032 27029 27108 27110
+ 26999 1
+ 5 27102
= 27112 27113
spec 22 26983 17016
spec 27114 51 27115
subst 27028 27033 27030 27111 27116
subst 27028 27030 27020 27031 27117
refl 27024
law 27119
subst 27027 27023 27020 27118 27120
+ 27000 1
+ 5 27112
= 27122 27123
spec 22 26984 17016
spec 27124 51 27125
subst 27019 27024 27021 27121 27126
subst 27019 27021 27011 27022 27127
refl 27015
law 27129
subst 27018 27014 27011 27128 27130
+ 27001 1
+ 5 27122
= 27132 27133
spec 22 26985 17016
spec 27134 51 27135
subst 27010 27015 27012 27131 27136
subst 27010 27012 26987 27013 27137
refl 27006
law 27139
subst 27009 27005 26987 27138 27140
+ 27002 1
+ 51 27132
= 27142 27143
spec 6311 26986 6312
spec 27144 51 27145
subst 27004 27006 26988 27141 27146
s 26987
= 1 27003
+ 26987 0
s 27150
+ 27002 0
s 27152
= 27153 203
add0 26987
law 27155
refl 27151
law 27157
subst 27154 27150 26987 27156 27158
addS 26987 0
law 27160
subst 27004 27151 27148 27159 27161
refl 26995
law 27163
subst 27149 26995 27148 27162 27164
= 26992 203
= 26991 1
* 226 6241
* 6251 6374
= 27169 1
+ 1 26982
+ 6241 27171
+ 5 26997
+ 6374 27173
= 27174 1
+ 6240 27171
+ 51 27176
+ 6373 27173
+ 51 27178
= 27179 226
= 27178 1
+ 6239 27171
+ 1 27182
+ 6372 27173
+ 5 27184
= 27185 8
= 27184 1
+ 6229 27171
+ 1 27188
+ 907 27173
+ 5 27190
= 27191 8
+ 907 8
+ 5 916
= 27193 27194
spec 27043 1 27044
spec 27195 26982 27196
refl 27189
law 27198
subst 27192 27188 26984 27197 27199
+ 6372 1
= 27201 27194
spec 22 6229 17016
spec 27202 27171 27203
subst 27187 27189 26985 27200 27204
refl 27183
law 27206
subst 27186 27182 26985 27205 27207
+ 6373 1
+ 5 27201
= 27209 27210
spec 22 6239 17016
spec 27211 27171 27212
subst 27181 27183 26986 27208 27213
refl 27177
law 27215
subst 27180 27176 26986 27214 27216
+ 51 27209
= 6376 27218
spec 6311 6240 6312
spec 27219 27171 27220
subst 27175 27177 26987 27217 27221
* 51 6241
* 1 6241
+ 27223 27224
* 51 6374
* 5 6374
+ 27226 27227
= 27228 1
+ 6241 27224
+ 6374 27227
= 27231 6376
= 27227 1
* 1 6240
+ 52 27234
* 5 6373
+ 6411 27236
= 27237 1
+ 1 27234
+ 5 27236
= 27240 8
= 27236 1
* 1 6239
+ 6229 27243
* 5 6372
+ 907 27245
= 27246 916
* 5 8
+ 907 59
= 27248 27249
spec 73 1 6421
spec 27250 6229 27251
refl 27244
law 27253
subst 27247 27243 26981 27252 27254
spec 27250 6239 27251
subst 27242 27244 26982 27255 27256
refl 27239
law 27258
subst 27241 27234 26982 27257 27259
+ 1 27236
= 27237 27261
refl 27235
law 27263
subst 27262 52 1 6414 27264
subst 27238 27239 27171 27260 27265
spec 6420 6240 6422
subst 27233 27235 27171 27266 27267
refl 27230
law 27269
subst 27232 27224 27171 27268 27270
+ 1 27227
= 27228 27272
= 27226 1
* 51 6240
+ 895 27275
* 51 6373
+ 895 27277
= 27278 1
+ 51 27275
+ 51 27277
= 27281 226
= 27277 1
* 51 6239
+ 55 27284
* 51 6372
+ 1156 27286
= 27287 1
+ 1 27284
+ 5 27286
= 27290 8
= 27286 1
* 51 6229
+ 55 27293
* 51 907
+ 1156 27295
= 27296 1
+ 1 27293
+ 5 27295
= 27299 8
spec 56 6229 3314
refl 27298
law 27302
subst 27300 27293 6229 27301 27303
+ 1 27295
= 27296 27305
refl 27294
law 27307
subst 27306 55 1 6268 27308
subst 27297 27298 6239 27304 27309
spec 6451 1 6452
spec 6450 6229 27311
subst 27292 27294 6239 27310 27312
refl 27289
law 27314
subst 27291 27284 6239 27313 27315
+ 1 27286
= 27287 27317
refl 27285
law 27319
subst 27318 55 1 6268 27320
subst 27288 27289 6240 27316 27321
spec 6450 6239 27311
subst 27283 27285 6240 27322 27323
refl 27280
law 27325
subst 27282 27275 6240 27324 27326
+ 1 27277
= 27278 27328
refl 27276
law 27330
subst 27329 895 51 6442 27331
subst 27279 27280 6241 27327 27332
spec 6447 6240 6453
subst 27274 27276 6241 27333 27334
refl 27225
law 27336
subst 27273 27223 6241 27335 27337
subst 27229 27230 27172 27271 27338
spec 6274 6241 6277
subst 27170 27225 27172 27339 27340
subst 27170 27172 26987 27222 27341
* 226 6392
* 6251 910
= 27344 6272
refl 27343
law 27346
subst 27345 6392 6241 6475 27347
* 1 910
= 26991 27349
refl 26989
law 27351
subst 27350 203 226 6353 27352
subst 27167 27343 27168 27348 27353
subst 27167 27168 26987 27342 27354
refl 26990
law 27356
subst 27166 26989 26987 27355 27357
subst 26994 27148 26995 27165 27358
subst 26994 26995 26988 27147 27359
subst 26993 26990 26988 27360 27357
+ 51 6239
* 6249 27362
+ 51 6372
* 6252 27364
= 27365 1
+ 1 27171
+ 51 27367
+ 27362 27368
+ 5 27173
+ 51 27370
+ 27364 27371
= 27372 1
+ 6239 27368
+ 51 27374
+ 6372 27371
+ 51 27376
= 27377 226
= 27376 1
+ 6229 27368
+ 1 27380
+ 907 27371
+ 5 27382
= 27383 8
= 27382 1
+ 6229 27367
+ 51 27386
+ 907 27370
+ 51 27388
= 27389 226
= 27388 1
spec 27195 27171 27196
subst 27391 27189 26985 27200 27392
refl 27387
law 27394
subst 27390 27386 26985 27393 27395
spec 27042 27367 27045
subst 27385 27387 27011 27396 27397
refl 27381
law 27399
subst 27384 27380 27011 27398 27400
spec 27202 27368 27203
subst 27379 27381 27012 27401 27402
subst 27379 27012 26987 27013 27403
refl 27375
law 27405
subst 27378 27374 26987 27404 27406
+ 27364 1
+ 51 27201
= 27408 27409
spec 6311 6239 6312
spec 27410 27368 27411
subst 27373 27375 26988 27407 27412
* 51 27362
* 226 27362
+ 27414 27415
* 51 27364
* 6251 27364
+ 27417 27418
= 27419 1
+ 27362 27415
+ 27364 27418
= 27422 27408
= 27418 1
+ 1 26981
+ 27362 27425
+ 5 26996
+ 27364 27427
= 27428 1
+ 6239 27425
+ 51 27430
+ 6372 27427
+ 51 27432
= 27433 226
= 27432 1
+ 6229 27425
+ 1 27436
+ 907 27427
+ 5 27438
= 27439 8
spec 27195 26981 27196
refl 27437
law 27442
subst 27440 27436 27171 27441 27443
spec 27202 27425 27203
subst 27435 27437 27367 27444 27445
refl 27431
law 27447
subst 27434 27430 27367 27446 27448
spec 27410 27425 27411
subst 27429 27431 27368 27449 27450
* 1 27362
+ 27414 27452
* 5 27364
+ 27417 27454
= 27455 1
+ 27362 27452
+ 27364 27454
= 27458 27408
= 27454 1
+ 52 27243
+ 6411 27245
= 27462 1
+ 1 27243
+ 5 27245
= 27465 8
refl 27464
law 27467
subst 27466 27243 26981 27252 27468
+ 1 27245
= 27462 27470
refl 27461
law 27472
subst 27471 52 1 6414 27473
subst 27463 27464 27425 27469 27474
spec 6420 6239 6422
subst 27460 27461 27425 27475 27476
refl 27457
law 27478
subst 27459 27452 27425 27477 27479
+ 1 27454
= 27455 27481
= 27417 1
+ 895 27284
+ 895 27286
= 27485 1
+ 51 27284
+ 51 27286
= 27488 226
refl 27487
law 27490
subst 27489 27284 6239 27313 27491
= 27485 27317
refl 27484
law 27494
subst 27493 895 51 6442 27495
subst 27486 27487 27362 27492 27496
spec 6447 6239 6453
subst 27483 27484 27362 27497 27498
refl 27453
law 27500
subst 27482 27414 27362 27499 27501
subst 27456 27457 27426 27480 27502
spec 6274 27362 6277
subst 27424 27453 27426 27503 27504
subst 27424 27426 27368 27451 27505
refl 27421
law 27507
subst 27423 27415 27368 27506 27508
+ 1 27418
= 27419 27510
refl 27416
law 27512
subst 27511 27414 27362 27499 27513
subst 27420 27421 27369 27509 27514
spec 6291 27362 6292
subst 27366 27416 27369 27515 27516
subst 27366 27369 26988 27413 27517
* 203 1
s 27519
* 6249 27520
* 6252 26978
= 27522 6289
= 26978 1
+ 6239 51
+ 6372 51
= 27526 1
+ 51 6229
+ 1 27528
spec 16700 6229 16702
+ 6229 51
+ 1 27531
+ 907 51
+ 5 27533
= 27534 8
= 916 6266
spec 15 6229 3314
spec 27536 51 27537
refl 27532
law 27539
subst 27535 27531 27528 27538 27540
spec 27202 51 27203
subst 27527 27532 27529 27541 27542
subst 27527 27529 27362 27530 27543
s 6239
= 1 27526
+ 6239 0
s 27547
+ 6372 0
s 27549
= 27550 203
add0 6239
law 27552
refl 27548
law 27554
subst 27551 27547 6239 27553 27555
addS 6239 0
law 27557
subst 27527 27548 27545 27556 27558
refl 27525
law 27560
subst 27546 27525 27545 27559 27561
= 26978 203
= 26977 1
= 26977 64
refl 27519
law 27566
subst 27565 203 226 6353 27567
subst 27564 6255 6239 6279 27568
refl 27520
law 27570
subst 27563 27519 6239 27569 27571
subst 27524 27545 27525 27562 27572
subst 27524 27525 27362 27544 27573
refl 27521
law 27575
subst 27523 27520 27362 27574 27576
* 1 26978
= 26979 27578
* 3210 27520
refl 27580
law 27581
subst 27579 3210 6249 6358 27582
subst 26980 27521 27363 27577 27583
subst 26980 27363 26988 27518 27584
subst 26980 26988 26990 27361 27585
subst 26976 203 5 6235 27586
mp 26970 26971 27587
intro 27588
mp 26967 3314 27589
intro 27590
gen 27591
mp 206 6201 27592
intro 27593
dne 27594
intro 27595
gen 27596
mp 1346 26960 27597
intro 27598
imp 1327 89
all 27600
= 22818 17
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
imp 1566 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
spec 270 6232 3314
spec 27611 17 27612
imp 1574 89
all 27614
imp 27615 89
spec 27614 1 3314
imp 22825 1574
* 1374 1
+ 27619 5
= 27620 739
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
imp 19493 27625
imp 27626 89
imp 27627 19502
all 27628
= 1320 1190
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 1180 27634
imp 27635 89
= 1190 1182
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
imp 1180 27641
imp 27642 89
imp 27636 27643
all 27644
all 27645
spec 1331 122 3314
spec 27646 17 27647
spec 27629 5 27648
spec 27618 1 27649
mp 1327 27650 3314
mp 1189 27617 27651
intro 27652
mp 27616 3314 27653
intro 27654
gen 27655
mp 27601 27613 27656
intro 27657
dne 27658
gen 27659
gen 27660
gen 27661
mp 1338 27599 27662
intro 27663
mp 1326 3314 22964
intro 27665
dne 27666
mp 1180 3314 27667
mp 1324 3314 3314
intro 27669
intro 27670
mp 1326 3314 27671
intro 27672
dne 27673
spec 1449 1 3314
= 381 1
= 1 22977
subst 27677 1320 137 3314 22985
subst 27676 1320 1182 22986 27678
mp 1183 27675 27679
intro 27680
mp 1451 3314 27681
intro 27682
gen 27683
mp 1323 27674 27684
intro 27685
dne 27686
mp 1186 27668 27687
intro 27688
intro 27689
gen 27690
gen 27691
gen 27692
gen 27693
mp 1332 27664 27694
intro 27695
= 8 253
imp 27697 89
all 27698
imp 27699 89
imp 27700 969
imp 230 27701
all 27702
imp 27703 1308
imp 27704 89
imp 27705 89
imp 230 27706
imp 27707 89
imp 27708 89
all 27709
imp 27710 89
imp 1316 27711
all 27712
imp 500 969
imp 230 27714
all 27715
imp 27716 210
imp 27717 89
imp 27718 89
imp 230 27719
imp 27720 89
imp 27721 89
all 27722
imp 27723 89
ind 1316
= 59 178
imp 27726 89
all 27727
imp 27728 89
imp 500 27729
imp 230 27730
all 27731
imp 112 89
imp 27732 27733
imp 27734 89
imp 27735 89
imp 251 27736
imp 27737 89
spec 27722 203 3314
mp 251 3314 26220
= 226 0
imp 27741 89
all 27742
imp 27743 89
spec 191 0 3314
imp 118 230
imp 323 27746
all 27747
spec 135 51 3314
spec 27748 1 27749
spec 27747 0 27750
mp 230 27751 3314
mp 500 27752 3314
mp 27744 27745 27753
intro 27754
dne 27755
intro 27756
intro 27757
gen 27758
mp 27732 3314 27759
mp 112 27760 22800
intro 27761
mp 27735 27740 27762
intro 27763
mp 27738 27739 27764
intro 27765
mp 27724 27725 27766
imp 14267 969
imp 230 27768
all 27769
imp 1585 89
imp 27770 27771
imp 27772 89
imp 27773 89
imp 230 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
* 5 178
= 226 27780
imp 27781 89
all 27782
imp 27783 89
* 17 253
= 59 27785
imp 27786 89
all 27787
imp 27788 89
imp 27700 27789
imp 230 27790
all 27791
= 123 27780
imp 27793 89
all 27794
imp 27795 89
imp 27796 89
imp 27792 27797
imp 27798 89
imp 27799 89
imp 27784 27800
imp 27801 89
spec 27777 6469 3314
= 226 178
imp 27804 89
all 27805
imp 27806 89
spec 1291 1 3314
spec 1290 6 27808
mp 230 27809 3314
spec 251 5 3314
mp 27807 27810 27811
mp 27784 3314 27812
= 1 178
imp 27814 89
= 70 158
imp 27816 89
all 27817
imp 27818 89
imp 799 27819
spec 1299 1 3314
spec 1298 5 27821
spec 27820 178 27822
imp 1361 1097
imp 230 27824
spec 27825 1 3314
mp 230 27826 3314
spec 449 17 8874
spec 219 178 25543
mp 27700 27829 3314
mp 27815 27830 3314
mp 257 27828 27831
mp 1304 27827 27832
mp 969 27823 27833
mp 27789 3314 27834
intro 27835
= 64 27780
spec 27787 5 3314
= 7674 27785
subst 454 1 178 3314 5266
= 258 14703
spec 66 178 3314
spec 27841 5 27842
subst 27839 178 1 27840 27843
mp 27837 27838 27844
intro 27845
mp 27789 3314 27846
intro 27847
mp 27815 27836 27848
intro 27849
dne 27850
intro 27851
intro 27852
gen 27853
mp 27792 3314 27854
= 8 27780
imp 27856 89
all 27857
imp 27858 89
spec 13564 1 13565
spec 13131 6469 27860
mp 131 27861 3314
spec 236 1 3314
spec 235 6 27863
mp 27807 27864 27811
mp 27859 27862 27865
mp 27796 27855 27866
intro 27867
mp 27799 27813 27868
intro 27869
mp 27802 27803 27870
intro 27871
intro 27872
mp 131 3314 3314
intro 27874
intro 27875
mp 1309 3314 27876
intro 27877
dne 27878
mp 131 27873 27879
intro 27880
mp 1307 3314 3314
intro 27882
intro 27883
mp 1309 3314 27884
intro 27885
dne 27886
mp 1307 27881 27887
intro 27888
mp 1310 3314 3314
intro 27890
intro 27891
mp 1312 3314 27892
intro 27893
dne 27894
mp 1310 27889 27895
intro 27896
mp 1312 3314 22159
intro 27898
dne 27899
mp 230 27897 27900
intro 27901
mp 1313 27902 3314
mp 27779 3314 27903
intro 27904
gen 27905
mp 1315 3314 27906
intro 27907
dne 27908
intro 27909
gen 27910
mp 27713 27767 27911
gen 27912
mp 1318 27696 27913
intro 27914
= 538 301
imp 27916 89
all 27917
imp 27918 89
* 122 64
= 27920 69
spec 27917 64 3314
* 137 7856
= 27923 1
* 335 5
* 417 17
= 27926 7674
refl 27925
law 27928
subst 27927 335 17 3314 27929
= 1 27926
spec 25073 1 25074
spec 24611 5 27932
subst 27931 27925 27920 27933 27929
subst 27924 27925 69 27930 27934
mp 27921 27922 27935
intro 27936
mp 27919 3314 27937
intro 27938
gen 27939
mp 505 3314 27940
intro 27941
dne 27942
intro 27943
gen 27944
gen 27945
gen 27946
mp 1300 27915 27947
intro 27948
+ 895 1
= 27950 69
imp 27951 89
all 27952
imp 27953 89
= 27950 5
imp 27955 89
all 27956
imp 27957 89
imp 27958 230
imp 899 27959
spec 27748 895 27749
spec 27960 59 27961
= 51 895
imp 5703 230
spec 120 51 3314
spec 27964 895 27965
= 1 895
refl 895
law 27968
subst 27967 895 51 6442 27969
mp 27963 27966 27970
mp 899 27962 27971
= 27950 158
imp 27973 89
all 27974
imp 27975 89
imp 230 27976
imp 296 27977
= 23389 417
imp 27979 89
all 27980
imp 27981 89
imp 118 27982
imp 1357 27983
all 27984
spec 23404 5 23405
spec 27985 51 27986
spec 27978 1 27987
mp 323 27988 3314
mp 230 27989 3314
mp 27954 27972 27990
intro 27991
intro 27992
gen 27993
gen 27994
mp 1292 27949 27995
intro 27996
= 0 1163
imp 27998 89
all 27999
imp 28000 89
imp 28001 89
imp 1161 28002
imp 28003 89
= 0 1240
imp 28005 89
all 28006
imp 28007 89
imp 28008 89
imp 1238 28009
imp 28010 89
imp 14493 28011
imp 14493 89
= 0 1254
imp 28014 89
all 28015
imp 28016 89
imp 28017 89
imp 1253 28018
imp 28019 89
imp 28013 28020
imp 28021 89
imp 28012 28022
imp 28023 89
imp 22218 28024
imp 1174 28025
all 28026
all 28027
imp 28004 89
imp 28028 28029
imp 28030 89
imp 28031 89
imp 28004 28032
imp 28033 89
imp 28034 89
all 28035
imp 28036 89
spec 1279 0 3314
* 51 0
s 28039
= 226 28040
imp 28041 89
all 28042
imp 28043 89
* 1 28040
+ 28045 0
= 0 28046
imp 28047 89
all 28048
imp 28049 89
imp 28050 89
imp 28044 28051
imp 28052 89
* 178 0
s 28054
= 7 28055
imp 28056 89
all 28057
imp 28058 89
* 1 28055
+ 28060 5
= 0 28061
imp 28062 89
all 28063
imp 28064 89
imp 28065 89
imp 28059 28066
imp 28067 89
* 1232 0
s 28069
= 1231 28070
imp 28071 89
all 28072
imp 28073 89
* 1 28070
+ 28075 6
= 0 28076
imp 28077 89
all 28078
imp 28079 89
imp 28080 89
imp 28074 28081
imp 28082 89
imp 1797 28083
= 7 28070
imp 28085 89
all 28086
imp 28087 89
+ 28075 5
= 0 28089
imp 28090 89
all 28091
imp 28092 89
imp 28093 89
imp 28088 28094
imp 28095 89
imp 1798 28096
imp 28097 89
imp 28084 28098
imp 28099 89
imp 28068 28100
imp 1174 28101
all 28102
all 28103
imp 28053 89
imp 28104 28105
imp 28106 89
imp 28107 89
imp 28053 28108
imp 28109 89
spec 28035 0 3314
= 7585 28040
spec 28042 0 3314
= 7585 1
= 1 28040
= 28040 203
mul0 51
law 28117
refl 28040
law 28119
subst 28116 28039 0 28118 28120
subst 28115 28040 51 28121 28120
subst 28114 51 28040 28122 7589
mp 28112 28113 28123
intro 28124
mp 28044 3314 28125
* 0 28040
+ 28127 0
= 0 28128
spec 28048 0 3314
= 1 28128
= 28128 1
= 28128 6337
= 28127 1
* 0 51
spec 49 51 3314
= 28127 48
refl 28127
law 28138
subst 28137 28040 51 28121 28139
subst 28134 28135 0 28136 28140
refl 28128
law 28142
subst 28133 28127 0 28141 28143
subst 28132 5774 0 5779 28144
subst 28131 28128 0 28145 28143
mp 28129 28130 28146
intro 28147
mp 28050 28126 28148
intro 28149
mp 28053 3314 28150
mp 28104 3314 20499
mp 28053 28152 28150
intro 28153
mp 28107 28151 28154
intro 28155
mp 28110 28111 28156
intro 28157
mp 28037 28038 28158
intro 28159
gen 28160
gen 28161
gen 28162
mp 1284 27997 28163
intro 28164
= 17 2335
= 2289 2285
imp 7333 3264
imp 3264 7333
imp 28169 89
imp 28168 28170
spec 1134 17 3314
mp 3067 28172 3314
mp 28169 3314 3314
intro 28174
intro 28175
mp 28171 28173 28176
intro 28177
dne 28178
mp 3264 28179 3314
spec 7332 1 28180
mp 7312 28181 3314
subst 454 1 51 28182 5266
= 11065 1
= 1 2285
= 2285 1
subst 28186 16712 16588 16721 16736
refl 2335
law 28188
subst 28185 2335 16588 28187 28189
= 11065 6299
refl 855
law 28192
subst 28191 854 2334 13207 28193
subst 28184 16712 16588 16721 28194
subst 28184 16588 2335 28190 28195
subst 28167 51 1 28183 28196
+ 2288 5
= 1 28198
imp 453 290
imp 463 17858
imp 28201 89
imp 28202 89
all 28203
imp 28204 89
imp 459 28205
imp 28206 89
imp 28200 28207
imp 28208 89
imp 7331 2290
imp 28209 28210
= 2289 381
imp 28212 89
imp 463 28213
imp 28214 89
imp 28215 89
all 28216
imp 28217 89
imp 459 28218
imp 28219 89
imp 3078 28220
imp 28221 89
imp 453 3139
= 465 381
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
imp 463 28228
imp 28229 89
imp 459 28230
imp 28231 89
imp 28223 28232
imp 28233 89
imp 28234 5158
imp 28222 28235
all 28236
= 302 739
imp 28238 89
imp 300 28239
imp 28240 89
imp 28241 89
all 28242
imp 28243 89
imp 296 28244
imp 28245 89
imp 292 28246
imp 28247 89
imp 290 9497
= 336 739
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 275 28254
imp 28255 89
imp 296 28256
imp 28257 89
imp 28249 28258
imp 28259 89
= 276 381
imp 28260 28261
imp 28248 28262
all 28263
all 28264
spec 447 17 3314
spec 28265 452 28266
spec 28237 5 28267
spec 28211 1 28268
mp 3087 28269 3314
mp 7312 28270 3314
refl 1137
law 28272
subst 28199 1137 17 28271 28273
subst 8444 1137 2335 28197 28274
mp 28166 3314 28275
intro 28276
gen 28277
mp 7314 7319 28278
intro 28279
dne 28280
intro 28281
intro 28282
intro 28283
gen 28284
gen 28285
mp 1155 28165 28286
intro 28287
spec 887 1 3314
spec 886 1 28289
mp 873 28290 3314
spec 92 1 3314
mp 92 28291 28292
intro 28293
spec 878 1 3314
mp 874 3314 3314
intro 28296
intro 28297
mp 877 28295 28298
intro 28299
dne 28300
spec 852 1 3314
mp 849 3314 3314
intro 28303
intro 28304
mp 851 28302 28305
intro 28306
dne 28307
mp 847 28308 3314
mp 845 28301 28309
mp 873 28294 28310
intro 28311
mp 1129 3314 28312
mp 848 3314 3314
intro 28314
intro 28315
mp 851 28302 28316
intro 28317
dne 28318
mp 875 3314 3314
intro 28320
intro 28321
mp 877 28295 28322
intro 28323
dne 28324
= 452 51
imp 28326 89
mp 973 3314 3314
intro 28328
intro 28329
mp 975 3314 28330
intro 28331
dne 28332
spec 972 452 28333
mp 490 28334 7264
= 51 452
spec 5705 452 5706
mp 1116 3314 3314
intro 28338
intro 28339
mp 1126 3314 28340
intro 28341
dne 28342
mp 1116 28337 28343
subst 1121 452 51 3314 5269
mp 28336 28344 28345
intro 28346
mp 28327 28335 28347
subst 1121 452 1 28348 5269
mp 1121 3314 28349
intro 28350
mp 845 28301 28351
mp 873 28325 28352
mp 845 28319 28353
intro 28354
mp 1130 28313 28355
intro 28356
intro 28357
gen 28358
mp 1135 28288 28359
intro 28360
imp 1120 89
imp 8912 28362
imp 965 28363
all 28364
* 452 452
= 8863 28366
imp 28367 89
all 28368
imp 28369 89
= 8863 910
imp 28371 89
all 28372
imp 28373 89
imp 214 28362
imp 965 28375
all 28376
imp 28377 1127
imp 28374 28378
imp 1116 28379
spec 1111 452 3314
spec 28380 51 28381
mp 1116 28382 7610
+ 2408 51
= 28384 28366
spec 28368 51 3314
= 28384 1
= 1 28366
= 28366 1
* 7582 7582
= 28390 1
* 51 7582
+ 28392 28392
= 28393 1
+ 7582 28392
= 28395 9246
= 28392 1
+ 895 895
= 28398 1
+ 51 895
= 28400 226
refl 28400
law 28402
subst 28401 895 51 6442 28403
+ 1 895
= 28398 28405
refl 28398
law 28407
subst 28406 895 51 6442 28408
subst 28399 28400 7582 28404 28409
spec 6447 51 6453
subst 28397 28398 7582 28410 28411
refl 28395
law 28413
subst 28396 28392 7582 28412 28414
+ 1 28392
= 28393 28416
refl 28393
law 28418
subst 28417 28392 7582 28412 28419
subst 28394 28395 11607 28415 28420
spec 9784 7582 9785
subst 28391 28393 11607 28421 28422
subst 28391 11607 9218 11610 28423
* 7582 452
= 28425 9782
refl 28425
law 28427
subst 28426 452 7582 7598 28428
* 1 452
= 28366 28430
refl 28366
law 28432
subst 28431 452 7582 7598 28433
subst 28389 28425 28390 28429 28434
subst 28389 28390 9218 28424 28435
subst 28388 28366 9218 28436 28433
= 28384 6299
refl 28384
law 28439
subst 28438 2408 9217 9404 28440
subst 28387 9239 9218 9258 28441
subst 28387 9218 28366 28437 28442
mp 28385 28386 28443
intro 28444
mp 28370 28383 28445
= 961 51
imp 28447 89
all 28448
imp 28449 89
spec 191 51 3314
imp 118 965
imp 986 28452
all 28453
spec 135 452 3314
spec 28454 1 28455
spec 28453 51 28456
mp 965 28457 3314
mp 8912 28458 3314
mp 28450 28451 28459
intro 28460
intro 28461
intro 28462
gen 28463
mp 28365 28446 28464
mp 1127 28361 28465
intro 28466
= 916 137
imp 28468 89
all 28469
imp 28470 89
= 380 910
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
imp 28471 28476
imp 28477 89
imp 28478 118
all 28479
imp 28480 1098
imp 965 28481
all 28482
imp 28483 89
imp 986 28484
imp 28485 89
imp 1107 28486
imp 28486 1107
imp 28488 89
imp 28487 28489
spec 1092 5 3314
mp 28488 3314 3314
intro 28492
intro 28493
mp 28490 28491 28494
intro 28495
dne 28496
mp 986 3314 3314
imp 1478 89
imp 1304 28499
imp 965 28500
spec 28501 1 3314
mp 965 28502 3314
imp 5196 89
imp 28504 1304
spec 905 5 3314
spec 28505 1 28506
imp 28478 89
all 28508
spec 957 17 3314
= 380 137
imp 28511 89
all 28512
imp 28513 89
spec 191 122 3314
* 253 253
+ 28516 1
= 28517 137
imp 28518 89
all 28519
imp 28520 89
= 380 28516
imp 28522 89
all 28523
imp 28524 89
* 379 379
= 2174 28526
imp 28527 89
all 28528
imp 28529 89
+ 28526 1
= 28531 5
imp 28532 89
all 28533
imp 28534 89
imp 28535 2178
imp 28530 28536
= 1219 17
imp 28538 89
all 28539
imp 28540 89
imp 118 1223
imp 28541 28542
all 28543
* 178 178
spec 135 253 3314
spec 28544 28545 28546
spec 28537 122 28547
mp 28525 28548 3314
= 28517 907
imp 28550 89
all 28551
imp 28552 89
= 28531 1058
imp 28554 89
all 28555
imp 28556 89
= 1059 5
imp 28558 89
all 28559
imp 28560 89
imp 28561 28535
imp 28557 28562
* 382 382
+ 28564 1
= 28565 17
imp 28566 89
all 28567
imp 28568 89
= 28565 5
imp 28570 89
all 28571
imp 28572 89
imp 118 28573
imp 28569 28574
all 28575
spec 135 28545 3314
spec 28576 6229 28577
spec 28563 122 28578
= 28531 69
imp 28580 89
all 28581
imp 28582 89
imp 1791 28583
imp 8158 28584
= 2174 122
imp 28586 89
all 28587
imp 28588 89
+ 7931 1
= 28590 158
imp 28591 89
all 28592
imp 28593 89
imp 118 28594
imp 28589 28595
all 28596
= 1219 122
imp 28598 89
all 28599
imp 28600 89
* 1218 17
+ 28602 1
= 28603 158
imp 28604 89
all 28605
imp 28606 89
imp 118 28607
imp 28601 28608
all 28609
all 28610
spec 167 178 3314
spec 28611 1 28612
spec 28597 178 28613
spec 28585 1 28614
imp 131 1791
imp 995 28616
spec 13493 5 13494
spec 28617 1 28618
mp 5192 28619 3314
= 916 381
imp 28621 89
all 28622
imp 28623 89
= 2174 910
imp 28625 89
all 28626
imp 28627 89
imp 28628 89
imp 28624 28629
imp 28630 89
imp 28631 131
spec 28632 1 3314
mp 28478 28633 3314
mp 118 28620 28634
mp 5196 28615 28635
mp 5196 28636 28635
mp 28553 28579 28637
mp 28471 3314 3314
intro 28639
intro 28640
mp 28477 3314 28641
intro 28642
dne 28643
mp 28471 28638 28644
mp 28521 28549 28645
mp 28514 28515 28646
mp 89 3314 28647
intro 28648
gen 28649
mp 28509 28510 28650
intro 28651
dne 28652
intro 28653
mp 903 28507 28654
mp 214 28503 28655
mp 1097 28656 3314
intro 28657
intro 28658
intro 28659
gen 28660
mp 28483 28498 28661
intro 28662
mp 28486 28497 28663
intro 28664
intro 28665
intro 28666
gen 28667
gen 28668
mp 1112 28467 28669
intro 28670
mp 965 3314 5698
imp 1074 89
all 28673
spec 957 5 3314
imp 5196 977
imp 3061 28676
imp 514 28677
spec 990 5 3314
spec 28678 17 28679
mp 799 28680 3314
mp 986 28681 3314
= 402 178
imp 28683 89
all 28684
imp 28685 89
imp 196 5196
imp 28686 28687
spec 8161 203 8162
spec 28688 17 28689
spec 23328 1 23329
imp 28478 131
spec 28692 1 3314
mp 1074 28693 3314
mp 118 28691 28694
mp 183 28690 28695
imp 28478 300
spec 1020 17 3314
mp 3061 3314 3314
intro 28699
intro 28700
mp 3066 3314 28701
intro 28702
dne 28703
mp 3061 28698 28704
spec 28697 1 28705
mp 1074 28706 3314
mp 275 28696 28707
mp 647 28682 28708
mp 3067 28709 3314
mp 89 3314 28710
intro 28711
gen 28712
mp 28674 28675 28713
intro 28714
dne 28715
intro 28716
intro 28717
intro 28718
gen 28719
mp 1084 28672 28720
intro 28721
intro 28722
mp 1088 3314 28723
spec 1056 1 3314
mp 965 28725 3314
mp 977 28726 3314
imp 28631 118
all 28728
imp 28729 28499
imp 965 28730
spec 28731 1 3314
imp 5704 965
imp 230 28733
spec 220 51 3314
spec 28734 1 28735
spec 5528 1 5529
mp 107 28737 8927
imp 290 89
spec 1044 1 3314
spec 1043 17 28740
= 64 17
spec 1095 5 3314
= 7856 1
= 1 69
refl 59
law 28746
subst 28745 59 64 25750 28747
subst 28744 59 17 3314 28748
mp 28742 28743 28749
intro 28750
mp 1097 28741 28751
= 0 17
imp 230 5526
spec 199 0 3314
spec 28754 17 28755
imp 965 230
imp 459 28757
spec 27748 452 27749
spec 28758 17 28759
spec 112 51 3314
mp 459 28760 28761
mp 3061 28762 3314
mp 296 28756 28763
subst 333 17 0 3314 6227
mp 28753 28764 28765
intro 28766
mp 28739 28752 28767
subst 201 0 1 3314 5545
mp 201 28768 28769
intro 28770
mp 5526 28738 28771
mp 230 28736 28772
= 5 17
imp 5196 425
spec 199 5 3314
spec 28775 17 28776
mp 647 28777 3314
= 70 17
subst 28779 51 1 5709 23860
subst 28745 59 5 28780 28747
subst 424 59 17 3314 28781
mp 28774 28778 28782
intro 28783
subst 477 51 1 3314 5539
mp 477 28784 28785
intro 28786
mp 5704 28773 28787
mp 965 28732 28788
= 1059 137
imp 28790 89
all 28791
imp 28792 89
= 15527 381
imp 28794 89
all 28795
imp 28796 89
imp 28797 28632
= 1059 739
imp 28799 89
all 28800
imp 28801 89
= 916 739
imp 28803 89
all 28804
imp 28805 89
= 1219 910
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
imp 28806 28811
imp 28812 89
imp 28813 118
imp 28802 28814
all 28815
spec 1078 122 3314
spec 28816 5 28817
spec 28798 1 28818
all 304
imp 28820 89
= 1059 301
imp 28822 89
all 28823
imp 28824 89
= 15527 407
imp 28826 89
all 28827
imp 28828 89
+ 407 1
= 28830 5
imp 28831 89
all 28832
imp 28833 89
= 15527 5
imp 28835 89
all 28836
imp 28837 89
imp 28834 28838
imp 28829 28839
= 15532 17
imp 28841 89
all 28842
imp 28843 89
= 15532 5
imp 28845 89
all 28846
imp 28847 89
imp 118 28848
imp 28844 28849
all 28850
spec 135 907 3314
spec 28851 69 28852
spec 28840 122 28853
= 15527 417
imp 28855 89
all 28856
imp 28857 89
imp 131 28858
imp 12942 28859
= 157 573
imp 28861 89
all 28862
imp 28863 89
imp 118 28864
imp 13535 28865
all 28866
= 6999 122
imp 28868 89
all 28869
imp 28870 89
+ 7679 1
= 28872 158
imp 28873 89
all 28874
imp 28875 89
imp 118 28876
imp 28871 28877
all 28878
all 28879
spec 167 5 3314
spec 28880 17 28881
spec 28867 5 28882
spec 28860 5 28883
imp 127 89
imp 27771 1361
spec 216 17 3314
spec 28886 5 28887
mp 28885 28888 3314
mp 1372 28884 28889
mp 13139 28890 22188
mp 28825 28854 28891
= 69 122
= 301 1
imp 28894 28834
spec 120 69 3314
spec 28895 122 28896
mp 28893 28897 3314
mp 28821 28892 28898
mp 28793 28819 28899
mp 28478 28900 3314
intro 28901
gen 28902
mp 28480 28789 28903
mp 1097 28904 28751
mp 89 3314 28905
intro 28906
all 28692
spec 28731 5 3314
mp 986 28909 3314
= 15527 137
imp 28911 89
all 28912
imp 28913 89
= 15532 381
imp 28915 89
all 28916
imp 28917 89
imp 28631 1585
imp 28918 28919
spec 28816 17 28817
spec 28920 1 28921
= 15527 301
imp 28923 89
all 28924
imp 28925 89
= 15532 407
imp 28927 89
all 28928
imp 28929 89
imp 28834 28848
imp 28930 28931
+ 5886 1
= 28933 17
imp 28934 89
all 28935
imp 28936 89
= 28933 5
imp 28938 89
all 28939
imp 28940 89
imp 118 28941
imp 28937 28942
all 28943
spec 135 1058 3314
spec 28944 69 28945
spec 28932 122 28946
= 15532 417
imp 28948 89
all 28949
imp 28950 89
imp 1585 28951
imp 12937 28952
= 6999 381
imp 28954 89
all 28955
imp 28956 89
= 28872 573
imp 28958 89
all 28959
imp 28960 89
imp 118 28961
imp 28957 28962
all 28963
= 10015 122
imp 28965 89
all 28966
imp 28967 89
= 16543 158
imp 28969 89
all 28970
imp 28971 89
imp 118 28972
imp 28968 28973
all 28974
all 28975
spec 167 17 3314
spec 28976 17 28977
spec 28964 17 28978
spec 28953 5 28979
mp 12933 28980 13106
mp 127 28981 3314
mp 28926 28947 28982
mp 28821 28983 28898
mp 28914 28922 28984
mp 28478 28985 3314
intro 28986
gen 28987
mp 28908 28910 28988
mp 799 28989 3314
mp 89 3314 28990
intro 28991
mp 210 28907 28992
intro 28993
dne 28994
mp 89 3314 28995
intro 28996
gen 28997
mp 968 3314 28998
intro 28999
dne 29000
intro 29001
mp 358 3314 3314
intro 29003
intro 29004
mp 1047 3314 29005
intro 29006
dne 29007
mp 358 29002 29008
intro 29009
mp 1047 3314 5695
intro 29011
dne 29012
mp 965 29010 29013
intro 29014
mp 1048 3314 3314
intro 29016
intro 29017
mp 1050 3314 29018
intro 29019
dne 29020
mp 1048 29015 29021
intro 29022
mp 969 3314 3314
intro 29024
intro 29025
mp 1050 3314 29026
intro 29027
dne 29028
mp 969 29023 29029
intro 29030
mp 1051 29031 3314
mp 89 3314 29032
intro 29033
gen 29034
mp 1053 28727 29035
intro 29036
dne 29037
intro 29038
dne 29039
intro 29040
mp 1084 3314 3314
intro 29042
intro 29043
mp 1086 3314 29044
intro 29045
dne 29046
mp 1084 29041 29047
intro 29048
mp 1086 3314 5695
intro 29050
dne 29051
mp 965 29049 29052
intro 29053
mp 1087 29054 3314
intro 29055
mp 1089 28724 29056
intro 29057
gen 29058
mp 1093 28671 29059
intro 29060
spec 904 5 8897
+ 910 1
= 29063 122
imp 29064 89
all 29065
imp 29066 89
= 380 28545
imp 29068 89
all 29069
imp 29070 89
+ 28545 1
= 29072 5
imp 29073 89
all 29074
imp 29075 89
imp 29076 1791
imp 29071 29077
spec 13493 6392 13494
spec 29078 17 29079
mp 1071 3314 3314
intro 29081
intro 29082
mp 1073 3314 29083
intro 29084
dne 29085
mp 1071 29080 29086
= 29063 1058
imp 29088 89
all 29089
imp 29090 89
= 29072 5952
imp 29092 89
all 29093
imp 29094 89
imp 28838 29076
imp 29095 29096
= 28517 17
imp 29098 89
all 29099
imp 29100 89
= 28517 5
imp 29102 89
all 29103
imp 29104 89
imp 118 29105
imp 29101 29106
all 29107
spec 135 6392 3314
spec 29108 907 29109
spec 29097 17 29110
= 29072 158
imp 29112 89
all 29113
imp 29114 89
imp 196 29115
imp 647 29116
+ 26464 1
= 29118 417
imp 29119 89
all 29120
imp 29121 89
imp 118 29122
imp 13464 29123
all 29124
+ 26307 1
= 29126 158
imp 29127 89
all 29128
imp 29129 89
imp 118 29130
imp 995 29131
all 29132
all 29133
spec 167 203 3314
spec 29134 5 29135
spec 29125 203 29136
spec 29117 5 29137
mp 358 29138 3314
mp 358 29139 3314
mp 29091 29111 29140
mp 1063 29141 3314
mp 29067 29087 29142
mp 13479 13480 29143
intro 29144
mp 1046 29062 29145
intro 29146
intro 29147
gen 29148
gen 29149
gen 29150
mp 1079 29061 29151
intro 29152
spec 1033 1 3314
mp 965 29154 3314
mp 977 29155 3314
imp 275 89
imp 965 29157
imp 29158 89
imp 29159 89
imp 1097 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
spec 29163 1 3314
spec 1043 5 28740
mp 969 29167 3314
= 0 5
spec 28754 5 28755
spec 28758 5 28759
mp 459 29171 28761
mp 986 29172 3314
mp 323 29170 29173
mp 29169 29174 9455
intro 29175
mp 1041 29168 29176
mp 201 29177 28769
intro 29178
mp 5526 28738 29179
mp 230 28736 29180
mp 477 3314 28785
intro 29182
mp 5704 29181 29183
mp 965 3314 29184
spec 219 5 25543
spec 244 1 3314
spec 243 5 29187
mp 969 29188 3314
mp 1041 29189 29176
mp 214 29186 29190
mp 1022 29191 3314
mp 358 29185 29192
intro 29193
mp 1048 29024 29194
intro 29195
mp 1051 29166 29196
intro 29197
intro 29198
mp 1022 3314 3314
intro 29200
intro 29201
mp 1024 3314 29202
intro 29203
dne 29204
mp 1022 29199 29205
intro 29206
mp 970 3314 3314
intro 29208
intro 29209
mp 1024 3314 29210
intro 29211
dne 29212
mp 970 29207 29213
intro 29214
mp 1025 3314 3314
intro 29216
intro 29217
mp 1027 3314 29218
intro 29219
dne 29220
mp 1025 29215 29221
intro 29222
mp 1027 3314 29026
intro 29224
dne 29225
mp 969 29223 29226
intro 29227
mp 1028 29228 3314
mp 29165 3314 29229
intro 29230
gen 29231
mp 1030 29156 29232
intro 29233
dne 29234
intro 29235
intro 29236
gen 29237
mp 1057 29153 29238
intro 29239
spec 1039 1 3314
subst 969 5 0 3314 3314
mp 1038 29241 29242
mp 201 3314 29243
intro 29244
intro 29245
intro 29246
gen 29247
gen 29248
mp 1045 29240 29249
intro 29250
spec 49 1 3314
= 1 686
refl 48
law 29254
subst 29253 48 5 3314 29255
subst 424 48 0 29252 29256
mp 291 3314 29257
intro 29258
gen 29259
mp 1037 3314 29260
intro 29261
dne 29262
intro 29263
gen 29264
mp 1040 29251 29265
intro 29266
imp 353 89
imp 29268 89
imp 970 29269
imp 29270 89
imp 29271 89
imp 1097 29272
imp 29273 89
imp 29274 89
all 29275
imp 29276 89
spec 29275 1 3314
mp 1022 29208 3314
intro 29279
mp 1025 29024 29280
intro 29281
mp 1028 29278 29282
intro 29283
mp 29277 3314 29284
intro 29285
dne 29286
intro 29287
intro 29288
gen 29289
mp 973 5693 29290
intro 29291
mp 976 3314 29292
intro 29293
dne 29294
intro 29295
intro 29296
gen 29297
mp 1034 29267 29298
intro 29299
imp 1074 275
imp 3061 29301
spec 1017 5 3314
spec 29302 1 29303
mp 986 29304 3314
mp 935 29305 3314
intro 29306
gen 29307
intro 29308
gen 29309
mp 1021 29300 29310
intro 29311
imp 1308 275
spec 377 5 3314
spec 29313 1 29314
= 1059 17
imp 29316 89
all 29317
imp 29318 89
= 179 1058
imp 29320 89
all 29321
imp 29322 89
= 402 5952
imp 29324 89
all 29325
imp 29326 89
imp 28838 5196
imp 29327 29328
spec 8161 907 8162
spec 29329 5 29330
spec 1013 5 3314
mp 986 29332 3314
mp 29323 29331 29333
= 1059 907
imp 29335 89
all 29336
imp 29337 89
= 15527 1058
imp 29339 89
all 29340
imp 29341 89
imp 28561 28838
imp 29342 29343
spec 28851 6229 28852
spec 29344 5 29345
= 15527 69
imp 29347 89
all 29348
imp 29349 89
imp 131 29350
imp 127 29351
spec 28880 1 28881
spec 165 5 29353
spec 29352 1 29354
mp 118 29355 3314
mp 118 29356 3314
mp 29338 29346 29357
mp 928 3314 3314
intro 29359
intro 29360
mp 934 3314 29361
intro 29362
dne 29363
mp 928 29358 29364
mp 29319 29334 29365
mp 20481 20482 29366
intro 29367
mp 210 29315 29368
intro 29369
intro 29370
gen 29371
gen 29372
mp 1018 29312 29373
intro 29374
+ 1157 1
= 29376 907
imp 29377 89
all 29378
imp 29379 89
= 7 1157
imp 29381 89
all 29382
imp 29383 89
= 179 8041
imp 29385 89
all 29386
imp 29387 89
+ 8041 1
= 29389 5
imp 29390 89
all 29391
imp 29392 89
imp 29393 196
imp 29388 29394
s 55
spec 5199 29396 5200
spec 29395 6229 29397
= 203 29396
spec 5217 29396 5218
= 1 1157
= 1157 1
= 1157 203
refl 29396
law 29404
subst 29403 55 1 6268 29405
subst 29402 203 6299 6352 29406
subst 29402 6299 226 6304 29407
subst 29401 29396 226 29408 29405
subst 5216 226 29396 29409 6353
mp 29399 29400 29410
mp 29384 29398 29411
= 29389 1058
imp 29413 89
all 29414
imp 29415 89
imp 28561 29393
imp 29416 29417
+ 8447 1
= 29419 17
imp 29420 89
all 29421
imp 29422 89
= 29419 5
imp 29424 89
all 29425
imp 29426 89
imp 118 29427
imp 29423 29428
all 29429
spec 135 29396 3314
spec 29430 6229 29431
spec 29418 6229 29432
= 29389 69
imp 29434 89
all 29435
imp 29436 89
imp 118 29437
imp 323 29438
imp 986 29439
= 29389 158
imp 29441 89
all 29442
imp 29443 89
imp 118 29444
imp 323 29445
imp 3061 29446
all 29447
all 29448
spec 1007 51 3314
spec 29449 1 29450
spec 29448 1 29451
spec 29440 1 29452
mp 965 29453 3314
spec 28758 1 28759
mp 459 29455 28761
mp 965 29456 3314
mp 230 29454 29457
mp 102 29458 25292
mp 29380 29433 29459
= 6229 6229
= 907 1
imp 29462 28561
spec 120 6229 3314
spec 29463 6229 29464
refl 6229
law 29466
mp 29461 29465 29467
mp 920 29460 29468
mp 29380 29412 29469
intro 29470
gen 29471
mp 1014 29375 29472
intro 29473
= 997 26307
imp 29475 89
all 29476
imp 29477 89
s 7615
+ 29479 1
= 29480 21859
imp 29481 89
all 29482
imp 29483 89
+ 21859 1
= 29485 5
imp 29486 89
all 29487
imp 29488 89
= 29480 5
imp 29490 89
all 29491
imp 29492 89
imp 29489 29493
imp 29484 29494
s 7625
+ 29496 1
= 29497 17
imp 29498 89
all 29499
imp 29500 89
= 29497 5
imp 29502 89
all 29503
imp 29504 89
imp 118 29505
imp 29501 29506
all 29507
spec 135 25656 3314
spec 29508 26316 29509
spec 29495 70 29510
+ 156 51
+ 29512 1
= 29513 26307
imp 29514 89
all 29515
imp 29516 89
= 997 29512
imp 29518 89
all 29519
imp 29520 89
+ 7615 51
= 29480 29522
imp 29523 89
all 29524
imp 29525 89
+ 29522 1
= 29527 5
imp 29528 89
all 29529
imp 29530 89
imp 29531 29493
imp 29526 29532
+ 158 51
spec 29508 29534 29509
spec 29533 26316 29535
= 25656 29534
= 996 1
imp 29538 29493
spec 120 25656 3314
spec 29539 29534 29540
= 1 29512
= 29512 1
spec 26497 51 26498
= 29512 6299
refl 29534
law 29546
subst 29545 158 7676 25098 29547
subst 29543 25863 25675 29544 29548
subst 29542 29534 25675 29549 29547
+ 7785 51
= 1 29551
= 29551 1
+ 7785 0
s 29554
= 29555 203
add0 7676
law 29557
refl 25869
law 29559
subst 29556 25868 7676 29558 29560
addS 7676 0
law 29562
subst 29553 25869 20409 29561 29563
refl 25863
law 29565
subst 29552 25863 20409 29564 29566
= 996 203
refl 25656
law 29569
subst 29568 158 7676 25098 29570
subst 29538 20409 25863 29567 29571
subst 29538 25863 25675 29544 29572
subst 29538 25675 29534 29550 29573
mp 29537 29541 29574
mp 29521 29536 29575
+ 156 17
+ 29577 1
= 29578 26307
imp 29579 89
all 29580
imp 29581 89
= 29513 29577
imp 29583 89
all 29584
imp 29585 89
+ 7615 122
= 29527 29587
imp 29588 89
all 29589
imp 29590 89
+ 29587 1
= 29592 5
imp 29593 89
all 29594
imp 29595 89
imp 29596 29531
imp 29591 29597
+ 7625 51
+ 29599 1
= 29600 17
imp 29601 89
all 29602
imp 29603 89
= 29600 5
imp 29605 89
all 29606
imp 29607 89
imp 118 29608
imp 29604 29609
all 29610
+ 158 5
spec 135 29534 3314
spec 29611 29612 29613
spec 29598 26316 29614
= 157 156
imp 29616 89
all 29617
imp 29618 89
+ 7615 1
= 29620 7615
imp 29621 89
all 29622
imp 29623 89
+ 7615 5
= 29527 29625
imp 29626 89
all 29627
imp 29628 89
imp 230 29629
imp 29624 29630
+ 7625 1
= 29632 7625
imp 29633 89
all 29634
imp 29635 89
+ 7625 17
+ 29637 1
+ 7625 5
= 29638 29639
imp 29640 89
all 29641
imp 29642 89
imp 118 29643
imp 29636 29644
all 29645
* 1190 381
+ 29647 1
= 29648 122
imp 29649 89
all 29650
imp 29651 89
+ 29647 17
+ 29653 1
= 29654 145
imp 29655 89
all 29656
imp 29657 89
imp 118 29658
imp 29652 29659
all 29660
all 29661
spec 154 158 3314
spec 29662 158 29663
spec 29646 51 29664
spec 29631 5 29665
spec 102 158 3314
mp 29619 29666 29667
mp 323 29668 3314
mp 29586 29615 29669
= 29612 26316
= 29577 1
imp 29672 29596
spec 120 29612 3314
spec 29673 26316 29674
= 1 26307
subst 29676 26316 26629 26778 26776
+ 7676 5
spec 26497 5 26498
= 29577 42
refl 29612
law 29681
subst 29680 158 7676 25098 29682
subst 29672 29678 26629 29679 29683
subst 29672 26629 26316 29677 29684
mp 29671 29675 29685
mp 29582 29670 29686
mp 29517 29576 29687
mp 29478 29511 29688
= 2174 137
imp 29690 89
all 29691
imp 29692 89
= 29485 417
imp 29694 89
all 29695
imp 29696 89
imp 131 29697
imp 29693 29698
= 1219 381
imp 29700 89
all 29701
imp 29702 89
= 28603 573
imp 29704 89
all 29705
imp 29706 89
imp 118 29707
imp 29703 29708
all 29709
= 2019 122
imp 29711 89
all 29712
imp 29713 89
* 2018 17
+ 29715 1
= 29716 158
imp 29717 89
all 29718
imp 29719 89
imp 118 29720
imp 29714 29721
all 29722
all 29723
spec 167 253 3314
spec 29724 17 29725
spec 29710 5 29726
spec 29699 1 29727
mp 995 29728 3314
mp 118 29729 3314
mp 29130 29689 29730
intro 29731
intro 29732
intro 29733
gen 29734
gen 29735
gen 29736
gen 29737
mp 1008 29474 29738
intro 29739
imp 8419 89
imp 425 977
imp 29741 29742
imp 514 29743
spec 981 5 3314
spec 29744 1 29745
mp 241 29746 3314
spec 5705 5 5706
mp 986 29748 3314
mp 3223 29749 10456
intro 29750
mp 960 29747 29751
spec 28775 1 28776
mp 196 29753 3314
mp 197 29752 29754
intro 29755
intro 29756
intro 29757
gen 29758
gen 29759
mp 991 29740 29760
intro 29761
spec 972 5 28333
mp 241 29763 3314
mp 960 29764 3314
mp 114 3314 29765
intro 29766
intro 29767
intro 29768
intro 29769
gen 29770
gen 29771
mp 982 29762 29772
intro 29773
= 916 178
imp 29775 89
all 29776
imp 29777 89
= 5236 910
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
imp 29778 29783
imp 29784 89
imp 29785 89
all 29786
imp 29787 89
imp 957 29788
all 29789
= 916 0
imp 29791 89
all 29792
imp 29793 89
= 226 910
imp 29795 89
all 29796
imp 29797 89
imp 29798 89
imp 29794 29799
imp 29800 89
imp 29801 89
all 29802
imp 29803 89
ind 957
spec 29802 0 3314
mp 902 29806 3314
intro 29807
mp 29804 29805 29808
= 916 379
imp 29810 89
all 29811
imp 29812 89
= 17925 910
imp 29814 89
all 29815
imp 29816 89
imp 29817 89
imp 29813 29818
imp 29819 89
imp 29820 89
all 29821
imp 29822 89
imp 1074 29823
spec 953 5 3314
spec 29824 1 29825
mp 935 29826 3314
mp 951 3314 29827
intro 29828
gen 29829
mp 956 3314 29830
intro 29831
dne 29832
intro 29833
gen 29834
mp 29790 29809 29835
mp 958 29774 29836
intro 29837
= 29063 178
imp 29839 89
all 29840
imp 29841 89
* 1230 1230
= 5236 29843
imp 29844 89
all 29845
imp 29846 89
imp 29847 89
imp 29842 29848
imp 29849 89
spec 949 203 3314
* 1232 1232
= 7 29852
imp 29853 89
all 29854
imp 29855 89
imp 29856 89
imp 29076 29857
imp 29858 89
= 8 28545
imp 29860 89
all 29861
imp 29862 89
imp 29863 6393
imp 29076 29864
spec 224 6392 3314
spec 29865 6 29866
= 941 5
imp 29868 89
all 29869
imp 29870 89
imp 29871 89
imp 29872 27700
spec 905 6 3314
spec 29873 6392 29874
mp 29783 29875 3314
mp 29842 29867 29876
mp 932 3314 3314
intro 29878
intro 29879
mp 934 3314 29880
intro 29881
dne 29882
mp 932 29877 29883
spec 923 203 3314
subst 29859 6392 6 29884 29885
mp 29850 29851 29886
intro 29887
mp 951 3314 29888
intro 29889
spec 949 1 3314
imp 131 28561
imp 1063 29892
= 15527 17
imp 29894 89
all 29895
imp 29896 89
imp 118 28838
imp 29897 29898
all 29899
spec 135 6229 3314
spec 29900 5 29901
spec 29893 6 29902
mp 928 29903 29364
spec 112 5 3314
mp 22795 29904 29905
mp 29778 3314 29906
mp 29782 29907 3314
intro 29908
mp 29785 29891 29909
intro 29910
mp 951 3314 29911
intro 29912
mp 29783 29890 29913
intro 29914
dne 29915
intro 29916
gen 29917
gen 29918
mp 954 29838 29919
intro 29920
spec 102 6229 3314
mp 920 3314 29922
spec 914 1 3314
mp 914 29923 29924
intro 29925
gen 29926
mp 924 29921 29927
intro 29928
s 6229
+ 29930 482
= 29931 6392
spec 912 482 3314
+ 908 2334
= 29934 1
= 1 910
subst 29936 6392 6241 6475 6472
+ 27528 482
+ 51 907
+ 29939 2334
= 29940 1
+ 6229 482
+ 51 29942
= 16935 226
= 16934 1
+ 6229 1
+ 1 29946
= 16939 8
spec 27536 1 27537
refl 29947
law 29950
subst 29948 29946 6239 29949 29951
spec 27195 1 27196
subst 29945 29947 6240 29952 29953
refl 29943
law 29955
subst 29944 29942 6240 29954 29956
+ 29939 1
= 29958 27041
spec 6311 6229 6312
spec 29959 482 29960
subst 29941 29943 6241 29957 29961
= 29934 16583
= 908 1
= 1 27533
= 27533 1
+ 6229 0
s 29967
+ 907 0
s 29969
= 29970 203
add0 6229
law 29972
refl 29968
law 29974
subst 29971 29967 6229 29973 29975
addS 6229 0
law 29977
subst 29966 29968 29930 29976 29978
refl 27531
law 29980
subst 29965 27531 29930 29979 29981
subst 29964 27531 27528 27538 29982
refl 29931
law 29984
subst 29963 29930 27528 29983 29985
subst 29935 29938 6241 29962 29986
subst 29935 6241 6392 29937 29987
mp 29932 29933 29988
intro 29989
gen 29990
mp 915 29929 29991
intro 29992
imp 214 89
spec 377 1 3314
spec 376 5 29995
mp 29994 29996 3314
mp 196 3314 29997
intro 29998
dne 29999
intro 30000
gen 30001
gen 30002
mp 906 29993 30003
intro 30004
+ 889 0
= 30006 0
spec 892 0 3314
= 30006 1
= 30006 6337
mul0 0
law 30011
refl 30006
law 30013
subst 30010 889 0 30012 30014
subst 30009 5774 0 5779 30015
mp 30007 30008 30016
intro 30017
mp 894 3314 30018
= 7585 895
spec 897 0 3314
subst 28114 51 895 27970 7589
mp 30020 30021 30022
intro 30023
mp 899 30019 30024
intro 30025
mp 902 30005 30026
intro 30027
spec 881 1 3314
mp 873 30029 3314
subst 969 5 452 3314 3314
mp 490 30030 30031
intro 30032
intro 30033
intro 30034
gen 30035
gen 30036
mp 888 30028 30037
intro 30038
mp 873 28325 3314
mp 490 7176 3314
mp 486 30040 30041
intro 30042
intro 30043
gen 30044
mp 882 30039 30045
intro 30046
imp 1148 89
all 30048
spec 331 1 3314
spec 330 452 30050
= 17 869
imp 30052 89
all 30053
imp 30054 89
= 122 869
imp 30056 89
all 30057
imp 30058 89
= 17 855
spec 30057 5 3314
= 1 11065
= 11065 2289
subst 454 1 51 7347 5266
subst 30063 51 1 30064 28193
subst 28184 1137 17 28271 30065
subst 30062 855 17 30066 28193
mp 30060 30061 30067
intro 30068
mp 30059 3314 30069
intro 30070
gen 30071
mp 7314 7319 30072
intro 30073
dne 30074
mp 30055 3314 30075
intro 30076
gen 30077
mp 30049 30051 30078
intro 30079
dne 30080
intro 30081
mp 874 3314 30082
subst 353 5 869 3314 5253
spec 867 1 3314
subst 845 869 5 30084 30085
mp 2836 3314 30086
intro 30087
gen 30088
mp 872 3314 30089
intro 30090
dne 30091
intro 30092
mp 875 30083 30093
intro 30094
gen 30095
mp 879 30047 30096
intro 30097
imp 866 860
imp 860 866
imp 30100 89
imp 30099 30101
spec 495 869 3314
mp 30099 3314 3314
intro 30104
intro 30105
mp 30102 30103 30106
intro 30107
dne 30108
mp 866 30109 3314
mp 860 19338 30110
intro 30111
gen 30112
mp 868 30098 30113
intro 30114
= 464 11065
imp 30116 89
spec 858 5 3314
spec 30117 1 30118
mp 856 30119 3314
mp 89 3314 30120
intro 30121
gen 30122
mp 858 3314 30123
intro 30124
dne 30125
intro 30126
gen 30127
mp 862 30115 30128
intro 30129
s 11065
+ 30131 1
= 30132 11065
imp 30133 89
all 30134
imp 30135 89
spec 191 855 3314
+ 11065 1
= 30138 11065
imp 30139 89
all 30140
imp 30141 89
s 11051
+ 30143 1
= 30144 11051
imp 30145 89
all 30146
imp 30147 89
+ 11051 1
= 30149 5
imp 30150 89
all 30151
imp 30152 89
= 30144 5
imp 30154 89
all 30155
imp 30156 89
imp 30153 30157
imp 30148 30158
s 11087
+ 30160 1
= 30161 17
imp 30162 89
all 30163
imp 30164 89
= 30161 5
imp 30166 89
all 30167
imp 30168 89
imp 118 30169
imp 30165 30170
all 30171
s 855
spec 135 30173 3314
spec 30172 855 30174
spec 30159 855 30175
= 14322 11065
imp 30177 89
all 30178
imp 30179 89
= 30132 14321
imp 30181 89
all 30182
imp 30183 89
= 30144 14339
imp 30185 89
all 30186
imp 30187 89
imp 14348 30157
imp 30188 30189
spec 30172 14306 30174
spec 30190 855 30191
= 30173 14306
= 30131 1
imp 30194 30157
spec 120 30173 3314
spec 30195 14306 30196
= 1 14321
subst 30198 14306 16589 16688 16685
+ 16588 51
= 14711 1
+ 51 16712
= 14714 226
refl 30202
law 30204
subst 30203 16712 16588 16721 30205
spec 16620 51 16621
subst 30201 30202 16589 30206 30207
s 16588
= 1 14711
+ 16588 0
s 30211
= 14725 203
add0 16588
law 30214
refl 30212
law 30216
subst 30213 30211 16588 30215 30217
addS 16588 0
law 30219
subst 30201 30212 30209 30218 30220
refl 30200
law 30222
subst 30210 30200 30209 30221 30223
= 30131 203
refl 30173
law 30226
subst 30225 855 16588 28195 30227
subst 30194 30209 30200 30224 30228
subst 30194 30200 16589 30208 30229
subst 30194 16589 14306 30199 30230
mp 30193 30197 30231
mp 30184 30192 30232
= 1137 11065
imp 30234 89
all 30235
imp 30236 89
= 14340 2288
imp 30238 89
all 30239
imp 30240 89
= 2289 5
imp 30242 89
all 30243
imp 30244 89
imp 30245 14348
imp 30241 30246
spec 17881 464 17882
spec 30247 855 30248
spec 17890 1 17891
mp 1116 30250 14432
mp 196 30251 29997
mp 14410 30249 30252
= 854 1
imp 30254 30245
spec 120 464 3314
spec 30255 855 30256
mp 856 30257 3314
mp 30237 30253 30258
mp 30180 30233 30259
mp 30136 30176 30260
spec 102 855 3314
mp 30142 30261 30262
mp 30136 30137 30263
mp 89 3314 30264
intro 30265
+ 2294 1
= 30267 2288
imp 30268 89
all 30269
imp 30270 89
spec 191 854 3314
= 2289 2288
imp 30273 89
all 30274
imp 30275 89
= 14360 9980
imp 30277 89
all 30278
imp 30279 89
= 14360 5
imp 30281 89
all 30282
imp 30283 89
imp 13127 30284
imp 30280 30285
= 14373 17
imp 30287 89
all 30288
imp 30289 89
imp 118 14377
imp 30290 30291
all 30292
spec 135 2340 3314
spec 30293 854 30294
spec 30286 854 30295
= 1137 2288
imp 30297 89
all 30298
imp 30299 89
= 30267 854
imp 30301 89
all 30302
imp 30303 89
= 14360 2288
imp 30305 89
all 30306
imp 30307 89
imp 30245 30284
imp 30308 30309
spec 30293 464 30294
spec 30310 854 30311
= 2340 464
imp 16711 30284
spec 120 2340 3314
spec 30314 464 30315
= 1 854
refl 464
law 30318
subst 30317 464 855 3314 30319
subst 30062 855 16588 28195 28193
subst 16711 16588 855 30321 16742
subst 16711 855 464 30320 30322
mp 30313 30316 30323
mp 30304 30312 30324
spec 14419 1 14429
spec 14418 5 30326
mp 1116 30327 14432
mp 214 30328 3314
mp 30300 30325 30329
mp 30271 30296 30330
spec 102 854 3314
mp 30276 30331 30332
mp 30271 30272 30333
mp 89 3314 30334
intro 30335
mp 29994 30266 30336
intro 30337
dne 30338
intro 30339
gen 30340
gen 30341
mp 859 30130 30342
intro 30343
imp 7312 478
spec 480 5 3314
spec 30345 1 30346
mp 476 30347 3314
imp 201 7213
imp 7213 201
imp 30350 89
imp 30349 30351
= 464 122
imp 30353 89
all 30354
imp 30355 89
imp 201 30356
imp 30356 201
imp 30358 89
imp 30357 30359
imp 30360 89
imp 7312 30361
= 70 137
imp 30363 89
all 30364
imp 30365 89
imp 201 30366
imp 30366 201
imp 30368 89
imp 30367 30369
imp 30370 89
imp 829 30371
all 30372
spec 807 5 3314
spec 30373 452 30374
spec 30362 1 30375
mp 476 30376 3314
mp 30349 3314 3314
intro 30378
intro 30379
mp 30352 30377 30380
intro 30381
dne 30382
mp 201 30383 3314
mp 7213 7238 30384
mp 2759 3314 30385
intro 30386
mp 202 30348 30387
intro 30388
gen 30389
intro 30390
mp 848 3314 30391
= 0 51
= 226 51
imp 30394 89
all 30395
imp 30396 89
spec 28754 51 28755
spec 251 0 3314
mp 30397 30398 30399
spec 7405 1 3314
mp 476 30401 3314
imp 7312 201
all 30403
imp 2759 30404
imp 30404 2759
imp 30406 89
imp 30405 30407
spec 843 5 3314
mp 30405 3314 3314
intro 30410
intro 30411
mp 30408 30409 30412
intro 30413
dne 30414
mp 2759 30415 3314
spec 30403 1 30416
mp 476 30417 3314
subst 454 1 0 30418 5266
subst 5525 1 51 30402 30419
mp 30393 30400 30420
mp 89 3314 30421
intro 30422
gen 30423
mp 7402 7404 30424
intro 30425
dne 30426
intro 30427
intro 30428
mp 849 30392 30429
intro 30430
gen 30431
mp 853 30344 30432
intro 30433
+ 122 69
+ 0 70
= 30435 30436
imp 30437 89
all 30438
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
imp 370 201
all 30444
imp 230 30445
imp 30443 30446
spec 835 1 3314
spec 834 0 30448
spec 30447 452 30449
mp 6711 30450 7265
= 7582 452
spec 457 51 3314
mp 30452 30453 7599
intro 30454
mp 459 30451 30455
intro 30456
mp 839 3314 30457
spec 30403 1 3314
mp 476 30459 3314
subst 6561 1 0 30460 7449
mp 7184 3314 30461
intro 30462
gen 30463
mp 7402 7404 30464
intro 30465
dne 30466
mp 6711 7177 30467
mp 490 7176 30468
intro 30469
mp 840 30458 30470
intro 30471
gen 30472
mp 844 30434 30473
intro 30474
imp 300 114
imp 13230 30476
imp 662 30477
all 30478
spec 652 5 3314
spec 30479 1 30480
spec 650 17 30481
+ 381 158
= 30483 560
imp 30484 89
all 30485
imp 30486 89
imp 30487 89
all 30488
imp 30489 89
+ 739 538
= 537 30491
imp 30492 89
all 30493
imp 30494 89
imp 30495 89
all 30496
imp 30497 89
+ 739 417
= 30499 539
imp 30500 89
all 30501
imp 30502 89
imp 30503 89
all 30504
imp 30505 89
imp 30506 546
imp 30498 30507
+ 122 742
= 6881 30509
imp 30510 89
all 30511
imp 30512 89
imp 30513 89
all 30514
imp 30515 89
+ 17 742
= 5863 30517
imp 30518 89
all 30519
imp 30520 89
imp 30521 89
all 30522
imp 30523 89
= 6881 30517
imp 30525 89
all 30526
imp 30527 89
imp 30528 89
all 30529
imp 30530 89
imp 30524 30531
imp 30516 30532
all 30533
all 30534
spec 674 5 3314
spec 30535 1 30536
spec 672 122 30537
spec 30508 17 30538
imp 290 3139
= 336 381
imp 30541 89
all 30542
imp 30543 89
imp 30544 89
imp 275 30545
imp 30546 89
imp 296 30547
imp 30548 89
imp 30540 30549
imp 30550 89
= 547 30491
imp 30552 89
all 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
imp 30551 30558
imp 291 9497
= 359 739
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
imp 358 30565
imp 30566 89
imp 323 30567
imp 30568 89
imp 30560 30569
imp 30570 89
+ 1190 335
= 525 30572
imp 30573 89
all 30574
imp 30575 89
imp 30576 89
all 30577
imp 30578 89
imp 30571 30579
all 30580
spec 570 122 3314
spec 30581 5 30582
spec 30559 1 30583
mp 829 30584 3314
mp 7442 30539 30585
mp 30490 30586 3314
mp 567 30482 30587
mp 826 3314 3314
intro 30589
intro 30590
mp 828 3314 30591
intro 30592
dne 30593
imp 1791 230
imp 23378 30595
spec 27748 178 27749
spec 30596 5 30597
imp 107 251
spec 185 0 3314
spec 30599 17 30600
spec 107 17 3314
mp 13262 30601 30602
mp 23374 30598 30603
mp 5192 30604 3314
mp 323 30594 30605
mp 824 30606 29005
intro 30607
dne 30608
mp 358 30588 30609
mp 5192 30610 3314
intro 30611
gen 30612
intro 30613
intro 30614
gen 30615
gen 30616
gen 30617
mp 836 30475 30618
intro 30619
+ 137 158
= 30621 526
imp 30622 89
all 30623
imp 30624 89
imp 30625 89
all 30626
imp 30627 89
= 547 3069
imp 30629 89
all 30630
imp 30631 89
imp 30632 89
all 30633
imp 30634 89
imp 30635 514
spec 535 5 3314
spec 30636 17 30637
= 3068 539
imp 30639 89
all 30640
imp 30641 89
imp 30642 89
all 30643
imp 30644 89
= 2826 586
imp 30646 89
all 30647
imp 30648 89
imp 30649 89
all 30650
imp 30651 89
imp 662 30652
all 30653
spec 558 5 3314
spec 30654 1 30655
spec 556 17 30656
+ 381 538
= 547 30658
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
all 30663
imp 30664 89
imp 347 30665
spec 7379 5 7380
spec 30666 1 30667
mp 370 30668 3314
mp 567 30657 30669
subst 30645 1 0 3314 30670
mp 30628 30638 30671
intro 30672
mp 800 3314 30673
imp 290 201
= 336 0
imp 30676 89
all 30677
imp 30678 89
imp 30679 89
imp 275 30680
imp 30681 89
imp 296 30682
imp 30683 89
imp 30675 30684
imp 30685 89
imp 30686 89
all 30687
imp 792 89
all 30689
imp 30690 89
spec 374 0 3314
spec 30691 5 30692
imp 4897 201
+ 538 5
= 30695 0
imp 30696 89
all 30697
imp 30698 89
imp 30699 89
imp 300 30700
imp 30701 89
imp 1357 30702
imp 30703 89
imp 30694 30704
imp 30705 89
imp 30706 201
spec 794 17 3314
spec 30707 1 30708
mp 30686 30709 3314
imp 3076 114
imp 114 3076
imp 30712 89
imp 30711 30713
= 17 137
imp 4897 30715
+ 538 122
= 30717 381
imp 30718 89
all 30719
imp 30720 89
imp 30721 89
imp 13464 30722
imp 30723 89
imp 1357 30724
imp 30725 89
imp 30716 30726
imp 30727 89
imp 3154 424
imp 424 3154
imp 30730 89
imp 30729 30731
imp 30732 89
imp 30706 30733
imp 30728 30734
imp 703 8638
= 714 739
imp 30737 89
all 30738
imp 30739 89
imp 30740 89
imp 713 30741
imp 30742 89
imp 709 30743
imp 30744 89
imp 30736 30745
imp 30746 89
imp 703 201
= 727 0
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
imp 416 30753
imp 30754 89
imp 709 30755
imp 30756 89
imp 30748 30757
imp 30758 89
+ 1190 740
+ 0 742
= 30760 30761
imp 30762 89
all 30763
imp 30764 89
imp 30765 89
all 30766
imp 30767 89
imp 30768 114
imp 114 30768
imp 30770 89
imp 30769 30771
imp 30772 89
imp 30759 30773
imp 30747 30774
all 30775
imp 1763 8684
+ 742 17
= 30778 1190
imp 30779 89
all 30780
imp 30781 89
imp 30782 89
imp 1632 30783
imp 30784 89
imp 1770 30785
imp 30786 89
imp 30777 30787
imp 30788 89
imp 1763 353
= 1775 122
imp 30791 89
all 30792
imp 30793 89
imp 30794 89
imp 1774 30795
imp 30796 89
imp 1770 30797
imp 30798 89
imp 30790 30799
imp 30800 89
+ 1195 2878
+ 137 2160
= 30802 30803
imp 30804 89
all 30805
imp 30806 89
imp 30807 89
all 30808
imp 30809 89
imp 30810 114
imp 114 30810
imp 30812 89
imp 30811 30813
imp 30814 89
imp 30801 30815
imp 30789 30816
all 30817
all 30818
imp 2149 704
= 15096 137
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
imp 2072 30825
imp 30826 89
imp 2155 30827
imp 30828 89
imp 30820 30829
imp 30830 89
imp 2149 353
= 2161 122
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
imp 2159 30837
imp 30838 89
imp 2155 30839
imp 30840 89
imp 30832 30841
imp 30842 89
+ 381 2888
= 30844 5571
imp 30845 89
all 30846
imp 30847 89
imp 30848 89
all 30849
imp 30850 89
imp 30851 114
imp 114 30851
imp 30853 89
imp 30852 30854
imp 30855 89
imp 30843 30856
imp 30831 30857
all 30858
all 30859
all 30860
spec 761 17 3314
spec 30861 122 30862
spec 30819 0 30863
spec 30776 5 30864
spec 30735 1 30865
mp 775 30866 3314
mp 30686 30867 3314
mp 30711 3314 3314
intro 30869
intro 30870
mp 30714 30868 30871
intro 30872
dne 30873
= 335 137
imp 30875 89
all 30876
imp 30877 89
= 538 5
imp 30879 89
all 30880
imp 30881 89
= 2826 3147
imp 30883 89
all 30884
imp 30885 89
imp 30886 89
all 30887
imp 30888 89
imp 30882 30889
spec 605 17 3314
spec 30890 122 30891
mp 30878 30892 3314
mp 3076 30874 30893
subst 424 1 0 30710 30894
mp 291 3314 30895
intro 30896
gen 30897
mp 30688 30693 30898
intro 30899
dne 30900
intro 30901
mp 801 30674 30902
intro 30903
intro 30904
gen 30905
gen 30906
gen 30907
mp 808 30620 30908
intro 30909
= 0 0
imp 291 30911
+ 70 0
= 30913 0
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
imp 323 30918
imp 30919 89
imp 323 30920
imp 30921 89
imp 30912 30922
imp 30923 89
= 764 0
imp 30925 89
all 30926
imp 30927 89
imp 30928 89
imp 647 30929
imp 30930 89
imp 296 30931
imp 30932 89
imp 292 30933
imp 30934 89
imp 30686 114
imp 30935 30936
imp 4897 291
+ 538 17
= 30939 0
imp 30940 89
all 30941
imp 30942 89
imp 30943 89
imp 13230 30944
imp 30945 89
imp 1357 30946
imp 30947 89
imp 30938 30948
imp 30949 89
imp 30706 114
imp 30950 30951
all 30952
all 30937
all 30954
spec 780 0 3314
spec 30955 5 30956
spec 30953 1 30957
spec 30937 0 30958
mp 792 30959 3314
intro 5545
mp 30912 3314 30961
mp 323 3314 3314
* 5 0
+ 30964 0
= 30965 0
spec 30915 0 3314
+ 6217 0
= 30968 1
= 30968 6337
mul0 5
law 30971
refl 30965
law 30973
subst 30970 30964 0 30972 30974
subst 30969 5774 0 5779 30975
mp 30966 30967 30976
intro 30977
mp 30917 30963 30978
intro 30979
intro 30980
mp 30921 30962 30981
intro 30982
mp 30924 30960 30983
intro 30984
gen 30985
gen 30986
mp 795 30910 30987
intro 30988
imp 13464 766
imp 30990 89
= 30939 381
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
imp 13230 30996
imp 30997 89
imp 406 30993
imp 30999 89
imp 18765 89
imp 114 31001
+ 417 122
= 31003 381
imp 31004 89
imp 13484 31005
imp 31006 89
= 2174 739
imp 31008 89
all 31009
imp 31010 89
+ 7679 137
= 31012 739
imp 31013 89
imp 31011 31014
imp 31015 89
= 16538 739
imp 31017 89
imp 1774 31018
imp 31019 89
imp 5322 89
imp 37 31021
imp 31022 89
imp 31020 31023
imp 31016 31024
= 1219 1190
imp 31026 89
all 31027
imp 31028 89
+ 7681 381
= 31030 1190
imp 31031 89
imp 31029 31032
imp 31033 89
+ 740 1
= 31035 1190
imp 31036 89
imp 2159 31037
imp 31038 89
imp 27676 89
imp 423 31040
imp 31041 89
imp 31039 31042
imp 31034 31043
all 31044
* 1190 137
+ 31046 17
= 31047 1195
imp 31048 89
imp 8147 31049
imp 31050 89
= 16549 1195
imp 31052 89
imp 1203 31053
imp 31054 89
= 137 5
imp 31056 425
imp 31057 89
imp 31055 31058
imp 31051 31059
all 31060
all 31061
* 1195 122
+ 31063 17
= 31064 1671
imp 31065 89
imp 19774 31066
imp 31067 89
= 15186 1671
imp 31069 89
imp 2003 31070
imp 31071 89
imp 31072 427
imp 31068 31073
all 31074
all 31075
all 31076
= 408 1706
imp 31078 89
imp 406 31079
imp 31080 89
= 418 1706
imp 31082 89
imp 416 31083
imp 31084 89
imp 31085 427
imp 31081 31086
all 31087
all 31088
all 31089
all 31090
spec 434 381 3314
spec 31091 137 31092
spec 31077 5 31093
spec 31062 122 31094
spec 31045 1 31095
spec 31025 17 31096
mp 31007 31097 3314
mp 31000 31098 3314
mp 18765 3314 3314
intro 31100
intro 31101
mp 31002 31099 31102
intro 31103
dne 31104
intro 31105
mp 406 3314 3314
mp 30992 31107 3314
intro 31108
mp 31000 31106 31109
mp 18765 3314 31110
intro 31111
gen 31112
mp 30994 3314 31113
intro 31114
dne 31115
intro 31116
mp 30995 3314 3314
intro 31118
intro 31119
mp 30997 3314 31120
intro 31121
dne 31122
mp 30995 31117 31123
intro 31124
mp 13230 3314 3314
intro 31126
intro 31127
mp 30997 3314 31128
intro 31129
dne 31130
mp 13230 31125 31131
intro 31132
imp 4897 8608
imp 1357 30998
imp 31135 89
imp 31134 31136
mp 31135 3314 3314
intro 31138
intro 31139
mp 31137 3314 31140
intro 31141
dne 31142
mp 4897 3314 5546
intro 31144
mp 5520 5532 31145
mp 1357 31143 31146
mp 30998 31133 31147
intro 31148
mp 13464 3314 3314
mp 765 31150 3314
intro 31151
mp 30991 31149 31152
mp 37 3314 31153
intro 31154
gen 31155
mp 767 3314 31156
intro 31157
dne 31158
intro 31159
mp 768 3314 3314
intro 31161
intro 31162
mp 770 3314 31163
intro 31164
dne 31165
mp 768 31160 31166
intro 31167
mp 647 3314 3314
intro 31169
intro 31170
mp 770 3314 31171
intro 31172
dne 31173
mp 647 31168 31174
intro 31175
mp 772 3314 3314
intro 31177
intro 31178
mp 774 3314 31179
intro 31180
dne 31181
imp 28753 89
spec 5528 17 5529
mp 13262 31184 30602
subst 201 0 17 3314 5545
mp 290 3314 31186
intro 31187
mp 31183 31185 31188
mp 296 31182 31189
mp 771 31176 31190
mp 114 3314 31191
intro 31192
mp 334 3314 3314
intro 31194
intro 31195
mp 346 3314 31196
intro 31197
dne 31198
mp 290 31199 3314
subst 454 1 122 31200 5266
mp 763 3314 3314
intro 31202
intro 31203
mp 774 3314 31204
intro 31205
dne 31206
mp 290 31207 3314
subst 424 122 1 31201 31208
mp 114 3314 31209
intro 31210
mp 28739 31193 31211
intro 31212
dne 31213
intro 31214
intro 31215
gen 31216
gen 31217
gen 31218
gen 31219
mp 781 30989 31220
intro 31221
imp 703 89
= 402 739
imp 31224 89
all 31225
imp 31226 89
imp 1774 424
imp 31227 31228
imp 3045 31229
imp 2159 114
imp 2072 31231
imp 5363 31232
all 31233
spec 652 137 3314
spec 31234 5 31235
spec 31230 1 31236
= 741 30517
imp 31238 89
all 31239
imp 31240 89
imp 31241 89
all 31242
imp 31243 89
= 3038 3492
imp 31245 89
all 31246
imp 31247 89
imp 31248 89
all 31249
imp 31250 89
= 4912 2880
imp 31252 89
all 31253
imp 31254 89
imp 31255 89
all 31256
imp 31257 89
imp 31258 3045
imp 31251 31259
= 30844 5348
imp 31261 89
all 31262
imp 31263 89
imp 31264 89
all 31265
imp 31266 89
= 30844 3944
imp 31268 89
all 31269
imp 31270 89
imp 31271 89
all 31272
imp 31273 89
imp 5363 31274
imp 31267 31275
all 31276
spec 5953 5 5954
spec 31277 122 31278
spec 31260 1 31279
imp 1763 3139
= 1775 381
imp 31282 89
all 31283
imp 31284 89
imp 31285 89
imp 1774 31286
imp 31287 89
imp 1770 31288
imp 31289 89
imp 31281 31290
imp 31291 89
imp 31292 6029
spec 30581 137 30582
spec 31293 5 31294
mp 725 31295 3314
mp 5880 31280 31296
imp 5347 31258
imp 7099 31298
= 4922 5348
imp 31300 89
all 31301
imp 31302 89
imp 31303 89
all 31304
imp 31305 89
= 4922 3944
imp 31307 89
all 31308
imp 31309 89
imp 31310 89
all 31311
imp 31312 89
imp 5363 31313
imp 31306 31314
all 31315
spec 5953 122 5954
spec 31316 17 31317
spec 31299 1 31318
mp 750 31319 3314
= 5958 743
imp 31321 89
all 31322
imp 31323 89
imp 31324 89
all 31325
imp 31326 89
imp 2887 5570
all 5416
spec 558 137 3314
spec 31329 1 31330
spec 31328 17 31331
imp 1763 333
= 1775 137
imp 31334 89
all 31335
imp 31336 89
imp 31337 89
imp 1774 31338
imp 31339 89
imp 1770 31340
imp 31341 89
imp 31333 31342
imp 31343 89
imp 31344 5408
spec 7379 137 7380
spec 31345 1 31346
mp 738 31347 3314
mp 31327 31332 31348
mp 30531 31320 31349
mp 31244 31297 31350
mp 30524 31237 31351
mp 722 3314 3314
intro 31353
intro 31354
mp 724 3314 31355
intro 31356
dne 31357
= 0 137
imp 31359 89
= 2 381
imp 31361 89
all 31362
imp 31363 89
spec 5528 137 5529
spec 107 137 3314
mp 31364 31365 31366
subst 201 0 137 3314 5545
mp 703 3314 31368
intro 31369
mp 31360 31367 31370
mp 709 31358 31371
mp 713 3314 3314
intro 31373
intro 31374
mp 720 31372 31375
intro 31376
dne 31377
mp 713 31352 31378
mp 735 3314 3314
intro 31380
intro 31381
mp 737 3314 31382
intro 31383
dne 31384
mp 709 31385 31371
mp 416 3314 3314
intro 31387
intro 31388
mp 733 31386 31389
intro 31390
dne 31391
mp 416 31379 31392
mp 114 3314 31393
intro 31394
mp 726 3314 3314
intro 31396
intro 31397
mp 737 3314 31398
intro 31399
dne 31400
mp 703 31401 3314
subst 454 1 17 31402 5266
+ 381 686
+ 137 48
= 31404 31405
imp 31406 89
all 31407
imp 31408 89
imp 31409 89
all 31410
imp 31411 89
imp 31412 18765
imp 18765 31412
imp 31414 89
imp 31413 31415
+ 739 686
= 31417 688
imp 31418 89
all 31419
imp 31420 89
imp 31421 89
all 31422
imp 31423 89
imp 31424 5322
imp 5322 31424
imp 31426 89
imp 31425 31427
imp 31428 89
spec 701 122 3314
spec 31429 17 31430
mp 31413 3314 3314
intro 31432
intro 31433
mp 31416 31431 31434
intro 31435
dne 31436
+ 739 69
+ 381 70
= 31438 31439
imp 31440 89
all 31441
imp 31442 89
imp 31443 89
all 31444
imp 31445 89
subst 31446 137 0 3314 3314
mp 31412 31437 31447
subst 5322 17 1 31403 31448
mp 705 3314 3314
intro 31450
intro 31451
mp 724 3314 31452
intro 31453
dne 31454
mp 703 31455 3314
subst 424 122 1 31449 31456
mp 114 3314 31457
intro 31458
mp 31223 31395 31459
intro 31460
dne 31461
intro 31462
mp 751 3314 31463
= 5863 743
imp 31465 89
all 31466
imp 31467 89
imp 31468 89
all 31469
imp 31470 89
= 741 30509
imp 31472 89
all 31473
imp 31474 89
imp 31475 89
all 31476
imp 31477 89
= 4912 30803
imp 31479 89
all 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
imp 3045 31258
imp 31485 31486
spec 31316 5 31317
spec 31487 17 31488
= 5333 30803
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
all 31494
imp 31495 89
imp 3045 31496
spec 31329 5 31330
spec 31497 122 31498
mp 5880 31499 31296
mp 31478 31489 31500
subst 353 5 1 3314 5253
subst 5408 1 5 31502 31348
mp 31471 31501 31503
intro 31504
mp 752 31464 31505
intro 31506
intro 31507
intro 31508
gen 31509
gen 31510
gen 31511
gen 31512
gen 31513
mp 762 31222 31514
intro 31515
* 0 17
+ 137 31517
= 31518 1
= 687 1
= 687 123
refl 688
law 31522
subst 31521 48 0 29252 31523
subst 31520 6070 17 6076 31524
subst 31519 688 17 31525 3314
= 1 31518
= 31518 138
spec 49 5 3314
refl 687
law 31530
subst 31528 686 0 31529 31531
subst 31519 6072 122 24733 31532
subst 31527 687 122 31533 31531
subst 5322 687 17 31526 31534
mp 18765 3314 31535
intro 31536
gen 31537
mp 691 3314 31538
intro 31539
dne 31540
mp 37 3314 31541
intro 31542
gen 31543
mp 694 3314 31544
intro 31545
dne 31546
intro 31547
mp 696 3314 31548
+ 137 686
= 31550 688
imp 31551 89
all 31552
imp 31553 89
imp 31554 89
all 31555
imp 31556 89
+ 17 686
= 31558 688
imp 31559 89
all 31560
imp 31561 89
imp 31562 89
all 31563
imp 31564 89
spec 684 0 3314
spec 31565 5 31566
subst 31557 5 1 3314 31567
intro 31568
mp 697 31549 31569
intro 31570
gen 31571
gen 31572
mp 702 31516 31573
intro 31574
+ 5 6217
+ 5 70
= 31576 31577
imp 31578 89
all 31579
imp 31580 89
spec 681 0 3314
+ 1 30964
= 31583 31583
spec 31579 0 3314
refl 31583
law 31586
mp 31584 31585 31587
intro 31588
mp 31581 31582 31589
intro 31590
gen 31591
gen 31592
mp 685 31575 31593
intro 31594
= 5302 30803
imp 31596 89
all 31597
imp 31598 89
imp 31599 89
all 31600
+ 381 1204
= 4922 31602
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
+ 739 2004
= 4974 31610
imp 31611 89
all 31612
imp 31613 89
imp 31614 89
all 31615
imp 31616 89
* 1195 143
+ 1190 31618
= 31619 31602
imp 31620 89
all 31621
imp 31622 89
spec 31615 145 3314
* 1190 145
+ 739 31625
* 1190 25
+ 137 31627
= 31626 31628
spec 31621 25 3314
= 31619 1
+ 7115 2878
* 1195 137
+ 1190 31633
* 1195 17
+ 31634 31635
= 31636 1
* 1190 17
+ 381 31638
+ 31639 2878
+ 739 31063
+ 31641 31635
= 31642 1
+ 5302 31638
+ 739 31635
+ 31645 31063
= 31646 1
+ 30803 31638
+ 30844 31063
= 31649 1
+ 6960 137
+ 16088 31651
* 1195 145
+ 381 31653
= 1 31654
= 31654 1
+ 16088 6960
+ 137 31657
* 122 1195
+ 2686 31659
+ 381 31660
= 31661 1
+ 137 6960
+ 16088 31663
+ 381 31659
+ 2686 31665
+ 2686 1
= 31666 31667
spec 7001 6960 7002
refl 31664
law 31670
subst 31668 31663 31651 31669 31671
+ 381 31667
+ 2686 6999
= 31673 31674
spec 14849 16088 14850
spec 31675 6960 31676
subst 31662 31664 31652 31672 31677
= 31654 6999
= 31653 1
* 1190 42
* 1195 634
= 31682 1
+ 2160 31638
+ 2888 31063
= 31685 1
+ 16088 31638
+ 2686 31063
= 31688 31667
= 1204 19756
spec 66 1190 3314
spec 31690 17 31691
refl 31687
law 31693
subst 31689 31638 6960 31692 31694
+ 1 31063
= 31685 31696
spec 31690 1 31691
refl 31684
law 31699
subst 31697 2160 16088 31698 31700
subst 31686 31687 31657 31695 31701
* 1671 8
+ 3952 2004
= 31703 31704
all 31705
spec 74 1190 3314
spec 31706 1 31707
spec 16126 17 31708
subst 31683 31684 31657 31702 31709
= 31653 1204
spec 6063 1 6064
refl 31627
law 31713
subst 31711 25 42 31712 31714
subst 31680 31681 31657 31710 31715
refl 31628
law 31717
subst 31679 31627 31657 31716 31718
subst 31656 31658 31652 31678 31719
subst 31655 31628 31652 31720 31718
+ 16088 137
+ 31722 6960
+ 2686 381
+ 31724 31659
= 31725 1
+ 31724 1
= 31727 31674
* 17 1671
+ 31729 5
+ 31730 1
+ 31729 8
= 31731 31732
all 31733
spec 23 16088 3314
spec 31734 137 31735
spec 31728 6960 31736
subst 31726 31664 31652 31672 31737
+ 31722 31638
+ 31724 31063
= 31740 31727
refl 31739
law 31742
subst 31741 31638 6960 31692 31743
= 31649 31696
= 30844 1
+ 137 16088
spec 7001 16088 7002
= 30844 6999
refl 30803
law 31750
subst 31749 2160 16088 31698 31751
subst 31746 31747 31722 31748 31752
refl 31648
law 31754
subst 31745 30803 31722 31753 31755
subst 31650 31739 31723 31744 31756
subst 31650 31723 31652 31738 31757
subst 31650 31652 31628 31721 31758
= 31646 31696
refl 31644
law 31761
subst 31760 5302 30803 3314 31762
subst 31647 31648 31628 31759 31763
+ 6960 381
+ 1923 31765
= 1 31646
+ 1923 381
+ 31768 6960
* 17 1195
+ 31770 739
+ 31771 31659
= 31772 1
+ 381 6960
+ 1923 31774
+ 739 31659
+ 31770 31776
+ 31770 1
= 31777 31778
spec 16197 6960 16198
refl 31775
law 31781
subst 31779 31774 31765 31780 31782
+ 31771 1
+ 31770 10015
= 31784 31785
* 122 1671
+ 31787 5
+ 31788 1
+ 31787 8
= 31789 31790
all 31791
spec 23 1923 3314
spec 31792 381 31793
spec 31786 6960 31794
subst 31773 31775 31766 31783 31795
+ 31768 31638
+ 31771 31063
= 31798 31784
refl 31797
law 31800
subst 31799 31638 6960 31692 31801
= 31645 1
+ 381 1923
spec 16197 1923 16198
= 31645 10015
spec 31690 5 31691
refl 5302
law 31808
subst 31806 2878 1923 31807 31809
subst 31803 31804 31768 31805 31810
subst 31760 5302 31768 31811 31762
subst 31647 31797 31769 31802 31812
subst 31647 31769 31766 31796 31813
subst 31767 31644 31766 31814 31762
+ 31765 1923
+ 31659 739
+ 31817 31770
= 31818 1
+ 6960 31768
+ 31659 31778
+ 31659 1
+ 31770 31822
= 31821 31823
* 137 1671
+ 31825 8
+ 31825 1
+ 5 31827
= 31826 31828
all 31829
spec 34 6960 3314
spec 31830 1923 31831
spec 31824 381 31832
+ 6960 31804
+ 739 31770
+ 31659 31835
= 31836 31822
refl 31834
law 31838
subst 31837 31804 31768 31805 31839
+ 31817 1
+ 31659 10015
= 31841 31842
+ 31825 5
+ 31844 1
= 31845 31826
all 31846
spec 23 6960 3314
spec 31847 381 31848
spec 31843 1923 31849
subst 31819 31834 31820 31840 31850
subst 31819 31820 31766 31833 31851
+ 31765 2878
+ 31817 31635
= 31854 31841
refl 31853
law 31856
subst 31855 2878 1923 31807 31857
+ 1 31635
= 31642 31859
= 31641 1
= 31641 10015
refl 31639
law 31863
subst 31862 31638 6960 31692 31864
subst 31861 31774 31765 31780 31865
refl 31640
law 31867
subst 31860 31639 31765 31866 31868
subst 31643 31853 31816 31858 31869
subst 31643 31816 31766 31852 31870
subst 31643 31766 31644 31815 31871
subst 31643 31644 31628 31764 31872
= 31636 31859
refl 31632
law 31875
subst 31874 7115 31639 3314 31876
subst 31637 31640 31628 31873 31877
+ 7010 739
+ 1923 31879
= 1 31636
+ 31879 1923
* 137 1195
+ 31883 1190
+ 31884 31770
= 31885 1
+ 1923 739
+ 7010 31887
+ 31883 31778
+ 31883 1
+ 31770 31890
= 31889 31891
* 381 1671
+ 31893 8
+ 31893 1
+ 5 31895
= 31894 31896
all 31897
spec 34 7010 3314
spec 31898 1923 31899
spec 31892 739 31900
+ 739 1923
+ 7010 31902
+ 1190 31770
+ 31883 31904
= 31905 31890
spec 16100 1923 16101
refl 31903
law 31908
subst 31906 31902 31887 31907 31909
+ 31884 1
+ 31883 8139
= 31911 31912
+ 31893 5
+ 31914 1
= 31915 31894
all 31916
spec 23 7010 3314
spec 31917 739 31918
spec 31913 1923 31919
subst 31886 31903 31888 31910 31920
subst 31886 31888 31880 31901 31921
+ 31879 2878
+ 31884 31635
= 31924 31911
refl 31923
law 31926
subst 31925 2878 1923 31807 31927
= 31634 1
+ 739 7010
spec 16100 7010 16101
= 31634 8139
spec 31690 122 31691
refl 7115
law 31934
subst 31932 7114 7010 31933 31935
subst 31929 31930 31879 31931 31936
subst 31874 7115 31879 31937 31876
subst 31637 31923 31882 31928 31938
subst 31637 31882 31880 31922 31939
subst 31881 31632 31880 31940 31876
+ 1923 7010
+ 739 31942
+ 31770 31883
+ 1190 31944
= 31945 1
+ 1923 31930
+ 1190 31883
+ 31770 31948
= 31949 31778
refl 31947
law 31951
subst 31950 31930 31879 31931 31952
+ 1190 31778
+ 31770 8139
= 31954 31955
+ 1195 8
+ 5 8148
= 31957 31958
all 31959
spec 34 739 3314
spec 31960 1923 31961
spec 31956 7010 31962
subst 31946 31947 31880 31953 31963
= 31619 8139
= 31618 1
* 1190 634
* 1195 572
= 31968 1
+ 2878 7114
+ 31635 31633
= 31971 1
+ 1923 7114
+ 31770 31633
= 31974 31778
refl 31973
law 31976
subst 31975 7114 7010 31933 31977
+ 1 31633
= 31971 31979
refl 31970
law 31981
subst 31980 2878 1923 31807 31982
subst 31972 31973 31942 31978 31983
* 1195 25
+ 31635 1204
= 31985 31986
spec 31706 5 31707
spec 31987 122 31988
subst 31969 31970 31942 31984 31989
= 31618 1204
spec 6911 5 6912
refl 31625
law 31993
subst 31991 145 634 31992 31994
subst 31966 31967 31942 31990 31995
refl 31626
law 31997
subst 31965 31625 31942 31996 31998
subst 31631 31943 31880 31964 31999
subst 31631 31880 31632 31941 32000
subst 31631 31632 31628 31878 32001
mp 31629 31630 32002
intro 32003
mp 31623 31624 32004
intro 32005
mp 31617 3314 32006
intro 32007
gen 32008
mp 31598 3314 32009
intro 32010
dne 32011
mp 31609 3314 32012
intro 32013
gen 32014
mp 31601 3314 32015
intro 32016
dne 32017
mp 31485 3314 32018
intro 32019
gen 32020
mp 589 3314 32021
intro 32022
dne 32023
mp 31478 3314 32024
intro 32025
gen 32026
mp 592 3314 32027
intro 32028
dne 32029
intro 32030
intro 32031
gen 32032
gen 32033
gen 32034
gen 32035
mp 675 31595 32036
intro 32037
= 402 17561
imp 32039 89
all 32040
imp 32041 89
imp 32042 131
imp 669 32043
+ 5 381
= 179 32045
imp 32046 89
all 32047
imp 32048 89
imp 32049 118
imp 30524 32050
all 32051
spec 642 17 3314
spec 32052 5 32053
spec 32044 1 32054
mp 546 32055 3314
= 123 634
imp 32057 89
all 32058
imp 32059 89
imp 1585 5196
imp 13464 32061
spec 8161 17 8162
spec 32062 42 32063
mp 647 32064 3314
spec 32058 1 3314
mp 15300 32066 31712
intro 32067
mp 32060 32065 32068
mp 638 32056 32069
mp 118 23025 32070
= 7 575
imp 32072 89
all 32073
imp 32074 89
= 179 17561
imp 32076 89
all 32077
imp 32078 89
imp 32079 118
imp 662 32080
spec 32052 1 32053
spec 32081 5 32082
imp 669 2844
= 5958 30509
imp 32085 89
all 32086
imp 32087 89
imp 32088 89
all 32089
imp 32090 89
imp 30524 32091
all 32092
spec 558 17 3314
spec 32093 5 32094
spec 32084 1 32095
mp 546 32096 3314
mp 555 32083 32097
= 123 575
imp 32099 89
all 32100
imp 32101 89
spec 26223 15228 26224
mp 275 32103 3314
= 18 15228
spec 32100 5 3314
mp 32105 32106 15238
intro 32107
mp 32102 32104 32108
mp 32075 32098 32109
mp 214 32071 32110
intro 32111
intro 32112
intro 32113
gen 32114
gen 32115
gen 32116
mp 653 32038 32117
intro 32118
+ 634 1
= 32120 17
imp 32121 89
all 32122
imp 32123 89
= 402 572
imp 32125 89
all 32126
imp 32127 89
+ 572 1
= 32129 5
imp 32130 89
all 32131
imp 32132 89
imp 32133 5196
imp 32128 32134
spec 8161 42 8162
spec 32135 5 32136
mp 638 32137 3314
imp 196 32133
imp 662 32139
+ 16366 1
= 32141 5
imp 32142 89
all 32143
imp 32144 89
imp 196 32145
imp 30524 32146
all 32147
spec 632 17 3314
spec 32148 1 32149
spec 32140 5 32150
mp 555 32151 32097
mp 210 29315 3314
mp 358 32152 32153
mp 32124 32138 32154
mp 20481 20482 32155
intro 32156
dne 32157
intro 32158
intro 32159
gen 32160
gen 32161
gen 32162
mp 643 32119 32163
intro 32164
imp 5196 131
imp 13551 32166
spec 13132 6 13133
spec 32167 1 32168
mp 22795 32169 29905
mp 196 32170 3314
= 6917 17
imp 32172 89
all 32173
imp 32174 89
= 169 17
imp 32176 89
all 32177
imp 32178 89
= 6917 145
imp 32180 89
all 32181
imp 32182 89
+ 137 381
+ 32184 1
= 32185 143
imp 32186 89
all 32187
imp 32188 89
= 144 5
imp 32190 89
all 32191
imp 32192 89
= 32185 5
imp 32194 89
all 32195
imp 32196 89
imp 32193 32197
imp 32189 32198
+ 381 739
+ 32200 1
= 32201 17
imp 32202 89
all 32203
imp 32204 89
= 32201 5
imp 32206 89
all 32207
imp 32208 89
imp 118 32209
imp 32205 32210
all 32211
spec 135 575 3314
spec 32212 25 32213
spec 32199 5 32214
= 32185 6920
imp 32216 89
all 32217
imp 32218 89
imp 10276 32219
imp 12937 32220
= 21720 1460
imp 32222 89
all 32223
imp 32224 89
imp 118 32225
imp 28957 32226
all 32227
+ 23646 1
= 32229 145
imp 32230 89
all 32231
imp 32232 89
imp 118 32233
imp 28968 32234
all 32235
all 32236
spec 154 17 3314
spec 32237 17 32238
spec 32228 122 32239
spec 32221 1 32240
mp 12933 32241 13106
= 576 5
imp 32243 89
all 32244
imp 32245 89
imp 202 10276
imp 32246 32247
spec 244 122 3314
spec 32248 1 32249
+ 143 576
= 585 32251
imp 32252 89
all 32253
imp 32254 89
imp 32255 89
all 32256
imp 32257 89
imp 32258 30882
imp 30882 32258
imp 32260 89
imp 32259 32261
+ 6607 742
= 741 32263
imp 32264 89
all 32265
imp 32266 89
imp 32267 89
all 32268
imp 32269 89
imp 32270 32246
imp 32246 32270
imp 32272 89
imp 32271 32273
imp 32274 89
+ 607 2160
= 2879 32276
imp 32277 89
all 32278
imp 32279 89
imp 32280 89
all 32281
imp 32282 89
= 742 5
imp 32284 89
all 32285
imp 32286 89
imp 32283 32287
imp 32287 32283
imp 32289 89
imp 32288 32290
imp 32291 89
all 32292
spec 622 122 3314
spec 32293 17 32294
spec 32275 1 32295
mp 32259 3314 3314
intro 32297
intro 32298
mp 32262 32296 32299
intro 32300
dne 32301
= 1 145
refl 25
law 32304
subst 32303 25 5 3314 32305
subst 31244 5 25 32306 3314
mp 32258 32302 32307
mp 30882 32250 32308
mp 202 32309 3314
mp 1585 32242 32310
mp 32183 32215 32311
= 145 1
imp 32313 32193
spec 120 25 3314
spec 32314 5 32315
mp 115 32316 3314
mp 32179 32312 32317
intro 32318
imp 8444 89
imp 1791 32320
spec 199 17 3314
spec 32321 5 32322
mp 5192 32323 3314
= 6072 1
= 6072 123
refl 6070
law 32327
subst 32326 0 1 5267 32328
subst 32325 25 5 3314 32329
= 1 6072
subst 32331 6070 17 6076 32328
subst 8444 6070 5 32330 32332
mp 37 32324 32333
intro 32334
mp 202 32319 32335
mp 32175 3314 32336
intro 32337
gen 32338
mp 117 32171 32339
intro 32340
dne 32341
intro 32342
intro 32343
gen 32344
gen 32345
gen 32346
mp 633 32165 32347
intro 32348
imp 30889 30882
spec 535 17 3314
spec 32350 1 32351
+ 607 417
+ 6072 538
= 32353 32354
imp 32355 89
all 32356
imp 32357 89
imp 32358 89
all 32359
imp 32360 89
+ 575 573
+ 6070 576
= 32362 32363
imp 32364 89
all 32365
imp 32366 89
imp 32367 89
all 32368
imp 32369 89
= 654 3147
imp 32371 89
all 32372
imp 32373 89
imp 32374 89
all 32375
imp 32376 89
imp 32370 32377
+ 572 740
+ 575 742
= 32379 32380
imp 32381 89
all 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 32387 30516
all 32388
+ 572 2878
+ 575 2160
= 32390 32391
imp 32392 89
all 32393
imp 32394 89
imp 32395 89
all 32396
imp 32397 89
= 3038 5563
imp 32399 89
all 32400
imp 32401 89
imp 32402 89
all 32403
imp 32404 89
imp 32398 32405
all 32406
all 32407
spec 597 17 3314
spec 32408 1 32409
spec 32389 0 32410
spec 32378 5 32411
+ 6648 573
= 32413 655
imp 32414 89
all 32415
imp 32416 89
imp 32417 89
all 32418
imp 32419 89
= 1 6070
refl 6339
law 32422
subst 32421 6339 5 15307 32423
refl 8
law 32425
spec 32084 8 32095
mp 615 32427 3314
subst 2844 8 8 32426 32428
subst 32420 5 6339 32424 32429
mp 32361 32412 32430
mp 30635 32352 32431
intro 32432
mp 616 3314 32433
= 32353 548
imp 32435 89
all 32436
imp 32437 89
imp 32438 89
all 32439
imp 32440 89
+ 6648 576
= 2826 32442
imp 32443 89
all 32444
imp 32445 89
imp 32446 89
all 32447
imp 32448 89
imp 32420 32449
spec 32093 8 32094
spec 32450 5 32451
+ 14870 576
= 2826 32453
imp 32454 89
all 32455
imp 32456 89
imp 32457 89
all 32458
imp 32459 89
imp 32377 32370
imp 30516 32387
all 32462
imp 32405 32398
all 32464
all 32465
spec 602 17 3314
spec 32466 1 32467
spec 32463 0 32468
spec 32461 5 32469
spec 30890 1 30891
mp 514 32471 3314
mp 30635 32470 32472
subst 32460 8 8 32426 32473
subst 32420 6339 5 15307 32474
mp 32441 32452 32475
intro 32476
mp 617 32434 32477
intro 32478
gen 32479
gen 32480
gen 32481
mp 623 32349 32482
intro 32483
= 537 3069
imp 32485 89
all 32486
imp 32487 89
imp 32488 89
all 32489
imp 32490 89
+ 17 6210
= 32492 526
imp 32493 89
all 32494
imp 32495 89
spec 32489 0 3314
= 31576 30436
spec 32494 1 3314
= 32492 1
= 158 1
+ 0 158
= 1 32502
= 32502 1
+ 0 7674
spec 3 7674 3314
= 32502 2
refl 30436
law 32508
subst 32507 70 7674 7719 32509
subst 32504 32505 7674 32506 32510
subst 32503 30436 7674 32511 32509
subst 32501 7674 30436 32512 7719
= 1 158
refl 70
law 32515
subst 32514 70 5 3314 32516
subst 424 70 30436 32513 32517
= 32492 25
mul0 17
law 32520
refl 31576
law 32522
subst 32519 6217 0 32521 32523
subst 32500 6339 5 15307 32524
subst 32500 5 30436 32518 32525
mp 32498 32499 32526
intro 32527
mp 32496 32497 32528
intro 32529
mp 32491 3314 32530
intro 32531
gen 32532
mp 240 3314 32533
intro 32534
dne 32535
intro 32536
gen 32537
gen 32538
mp 606 32484 32539
intro 32540
+ 7033 740
+ 6889 742
= 32542 32543
imp 32544 89
all 32545
imp 32546 89
imp 32547 89
all 32548
imp 32549 89
+ 137 739
+ 32551 2878
+ 32184 2160
= 32552 32553
imp 32554 89
all 32555
imp 32556 89
imp 32557 89
all 32558
imp 32559 89
= 7056 32543
imp 32561 89
all 32562
imp 32563 89
spec 32558 5 3314
spec 32562 1 3314
= 7056 1
= 1 6929
= 6929 1
subst 32569 6888 6884 6928 6937
subst 32568 577 6884 32570 6936
subst 7128 6884 577 32571 7133
subst 7139 585 586 3314 7141
subst 7125 7107 577 32572 32573
= 1 7124
subst 32575 7106 6987 7143 7141
subst 32567 7032 6987 7055 7060
subst 32567 6987 7106 32576 32577
subst 32567 7106 577 32574 32578
mp 578 32566 32579
intro 32580
mp 32564 32565 32581
intro 32582
mp 32560 3314 32583
intro 32584
gen 32585
mp 589 3314 32586
intro 32587
dne 32588
mp 32550 3314 32589
intro 32590
gen 32591
mp 592 3314 32592
intro 32593
dne 32594
intro 32595
gen 32596
gen 32597
gen 32598
gen 32599
mp 603 32541 32600
intro 32601
subst 32569 6884 7107 7134 32570
subst 32567 577 7107 32603 3314
= 1 7056
subst 32605 574 6987 32577 7059
subst 7125 6987 574 32606 7143
subst 7125 574 7107 32604 32607
mp 7108 7123 32608
mp 587 7105 32609
intro 32610
mp 7103 7104 32611
intro 32612
mp 7099 3314 32613
intro 32614
gen 32615
mp 580 3314 32616
intro 32617
dne 32618
mp 750 3314 32619
intro 32620
gen 32621
mp 583 3314 32622
intro 32623
dne 32624
intro 32625
gen 32626
gen 32627
gen 32628
gen 32629
mp 598 32602 32630
intro 32631
+ 158 1
= 32633 137
imp 32634 89
imp 300 32635
imp 32636 89
imp 32637 89
all 32638
imp 32639 89
imp 296 32640
imp 32641 89
imp 30675 32642
imp 32643 89
imp 32644 89
all 32645
imp 28261 89
imp 275 32647
imp 32648 89
imp 32649 89
all 32650
imp 32651 89
imp 323 32652
imp 32653 89
imp 319 32654
imp 32655 89
imp 32656 89
all 32657
imp 32658 89
spec 331 17 3314
spec 32659 5 32660
= 537 30658
imp 32662 89
all 32663
imp 32664 89
imp 32665 89
all 32666
imp 32667 89
spec 32666 1 3314
+ 122 6217
= 31577 32670
spec 562 0 3314
= 525 1
+ 158 17
= 32674 1
+ 137 6210
= 1 32676
= 32676 1
= 32676 138
refl 32670
law 32680
subst 32679 6217 0 32521 32681
subst 32678 6072 122 24733 32682
subst 32677 32670 122 32683 32681
= 157 381
imp 32685 89
imp 416 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
imp 1357 32691
imp 32692 89
imp 30938 32693
imp 32694 89
imp 4897 3139
= 30695 381
imp 32697 89
all 32698
imp 32699 89
imp 32700 89
imp 300 32701
imp 32702 89
imp 1357 32703
imp 32704 89
imp 32696 32705
imp 32706 89
imp 32707 32634
imp 32695 32708
imp 703 291
= 28872 739
imp 32711 89
imp 1774 32712
imp 32713 89
imp 32714 89
all 32715
imp 32716 89
imp 709 32717
imp 32718 89
imp 32710 32719
imp 32720 89
imp 703 9497
= 727 739
imp 32723 89
all 32724
imp 32725 89
imp 32726 89
imp 416 32727
imp 32728 89
imp 709 32729
imp 32730 89
imp 32722 32731
imp 32732 89
imp 32733 419
imp 32721 32734
all 32735
spec 9541 17 9542
spec 32736 1 32737
spec 32709 5 32738
mp 32644 32739 3314
mp 775 32740 3314
subst 32675 122 32670 32684 32741
= 1 32674
= 32674 42
refl 359
law 32745
subst 32744 70 7674 7719 32746
subst 32743 359 16781 32747 32746
+ 5 7674
spec 15300 7674 15301
= 525 25
refl 31577
law 32752
subst 32751 70 7674 7719 32753
subst 32673 32749 16781 32750 32754
subst 32673 16781 359 32748 32755
subst 32673 359 32670 32742 32756
mp 32671 32672 32757
intro 32758
mp 564 32669 32759
intro 32760
mp 32668 3314 32761
intro 32762
gen 32763
mp 32646 32661 32764
intro 32765
dne 32766
intro 32767
gen 32768
gen 32769
gen 32770
mp 571 32632 32771
intro 32772
= 654 2837
imp 32774 89
all 32775
imp 32776 89
imp 32777 89
all 32778
imp 32779 89
= 6881 3468
imp 32781 89
all 32782
imp 32783 89
imp 32784 89
all 32785
imp 32786 89
spec 32785 1 3314
= 539 537
spec 32775 5 3314
+ 137 7679
= 1 32791
refl 537
law 32793
subst 32792 537 539 3314 32794
mp 32789 32790 32795
intro 32796
mp 32777 32788 32797
intro 32798
mp 32787 3314 32799
intro 32800
gen 32801
mp 542 3314 32802
intro 32803
dne 32804
mp 32780 3314 32805
intro 32806
gen 32807
mp 545 3314 32808
intro 32809
dne 32810
intro 32811
gen 32812
gen 32813
gen 32814
mp 559 32773 32815
intro 32816
= 538 122
imp 32818 89
all 32819
imp 32820 89
+ 122 156
= 538 32822
imp 32823 89
all 32824
imp 32825 89
= 538 156
imp 32827 89
all 32828
imp 32829 89
= 576 6920
imp 32831 89
all 32832
imp 32833 89
= 576 137
imp 32835 89
all 32836
imp 32837 89
imp 32834 32838
imp 32246 32839
= 742 18
imp 32841 89
all 32842
imp 32843 89
= 742 17
imp 32845 89
all 32846
imp 32847 89
imp 32844 32848
imp 32287 32849
all 32850
spec 523 122 3314
spec 32851 17 32852
spec 32840 158 32853
= 158 158
spec 32828 5 3314
refl 158
law 32857
mp 32855 32856 32858
intro 32859
mp 32830 32854 32860
= 335 525
spec 32824 1 3314
= 417 1
= 1 32822
refl 525
law 32866
subst 32865 525 526 3314 32867
+ 0 417
= 1 32869
= 32869 1
+ 0 2716
spec 3 2716 3314
= 32869 2
refl 526
law 32875
subst 32874 335 2716 25242 32876
subst 32871 32872 2716 32873 32877
subst 32870 526 2716 32878 32876
subst 32864 2716 526 32879 25242
subst 32864 526 525 32868 32880
mp 32862 32863 32881
intro 32882
mp 32826 32861 32883
mp 32821 3314 32884
intro 32885
gen 32886
mp 529 3314 32887
intro 32888
dne 32889
mp 506 3314 32890
intro 32891
gen 32892
mp 532 3314 32893
intro 32894
dne 32895
intro 32896
gen 32897
gen 32898
mp 536 32817 32899
intro 32900
= 335 15228
imp 32902 89
all 32903
imp 32904 89
= 538 17
imp 32906 89
all 32907
imp 32908 89
= 538 18
imp 32910 89
all 32911
imp 32912 89
imp 32913 30882
imp 32909 32914
= 576 17
imp 32916 89
all 32917
imp 32918 89
= 576 18
imp 32920 89
all 32921
imp 32922 89
imp 32923 32246
imp 32919 32924
all 32925
spec 518 17 3314
spec 32926 1 32927
spec 32915 5 32928
mp 514 32929 3314
subst 30882 8 13 16605 3314
mp 32905 32930 32931
intro 32932
intro 32933
gen 32934
gen 32935
gen 32936
mp 524 32901 32937
intro 32938
= 538 607
imp 32940 89
all 32941
= 576 122
imp 32943 89
all 32944
imp 32945 89
+ 6648 1
= 32947 137
imp 32948 89
all 32949
imp 32950 89
spec 97 137 3314
subst 32287 0 17 28765 32952
intro 32953
= 123 0
imp 32955 89
all 32956
imp 32957 89
spec 501 17 3314
+ 0 137
= 6917 32960
imp 32961 89
all 32962
imp 32963 89
+ 0 5
= 6921 32965
imp 32966 89
all 32967
imp 32968 89
= 138 0
imp 32970 89
all 32971
imp 32972 89
imp 32969 32973
+ 1460 1
= 32975 18
imp 32976 89
all 32977
imp 32978 89
imp 32979 13561
all 32980
spec 176 17 3314
spec 32981 0 32982
spec 32974 122 32983
= 32947 32960
imp 32985 89
all 32986
imp 32987 89
= 6917 6648
imp 32989 89
all 32990
imp 32991 89
= 32185 6673
imp 32993 89
all 32994
imp 32995 89
+ 6673 1
= 32997 5
imp 32998 89
all 32999
imp 33000 89
imp 33001 32197
imp 32996 33002
+ 0 122
spec 32212 607 32213
spec 33003 33004 33005
= 575 607
= 6889 1
imp 33008 32197
spec 120 575 3314
spec 33009 607 33010
= 1 6648
refl 607
law 33013
subst 33012 607 575 6940 33014
mp 33007 33011 33015
mp 32992 33006 33016
= 138 32960
imp 33018 89
all 33019
imp 33020 89
= 32997 381
imp 33022 89
all 33023
imp 33024 89
imp 10276 33001
imp 33025 33026
+ 739 381
+ 33028 1
= 33029 17
imp 33030 89
all 33031
imp 33032 89
= 33029 5
imp 33034 89
all 33035
imp 33036 89
imp 118 33037
imp 33033 33038
all 33039
spec 135 607 3314
spec 33040 122 33041
spec 33027 33004 33042
mp 32951 33043 3314
= 122 33004
spec 10295 33004 10296
= 1 32960
spec 3 122 3314
refl 33004
law 33049
subst 33047 33004 122 33048 33050
mp 33045 33046 33051
mp 33021 33044 33052
mp 32988 33017 33053
mp 32964 32984 33054
mp 32958 32959 33055
mp 290 32954 33056
intro 33057
= 16538 137
imp 33059 89
all 33060
imp 33061 89
= 32947 573
imp 33063 89
all 33064
imp 33065 89
= 32997 5974
imp 33067 89
all 33068
imp 33069 89
= 16543 5
imp 33071 89
all 33072
imp 33073 89
imp 33074 33001
imp 33070 33075
spec 33040 538 33041
spec 33076 122 33077
= 607 538
= 6648 1
imp 33080 33001
spec 120 607 3314
spec 33081 538 33082
= 1 573
refl 538
law 33085
subst 33084 538 607 3314 33086
mp 33079 33083 33087
mp 33066 33078 33088
= 28872 137
imp 33090 89
all 33091
imp 33092 89
= 16538 7679
imp 33094 89
all 33095
imp 33096 89
= 16543 7681
imp 33098 89
all 33099
imp 33100 89
+ 7681 1
= 33102 5
imp 33103 89
all 33104
imp 33105 89
imp 33106 33074
imp 33101 33107
= 15180 17
imp 33109 89
all 33110
imp 33111 89
= 15180 5
imp 33113 89
all 33114
imp 33115 89
imp 118 33116
imp 33112 33117
all 33118
spec 135 538 3314
spec 33119 417 33120
spec 33108 122 33121
= 10015 739
imp 33123 89
all 33124
imp 33125 89
= 16543 740
imp 33127 89
all 33128
imp 33129 89
imp 118 33130
imp 33126 33131
= 8139 1190
imp 33133 89
all 33134
imp 33135 89
+ 31638 1
= 33137 2878
imp 33138 89
all 33139
imp 33140 89
imp 118 33141
imp 33136 33142
all 33143
= 8148 122
imp 33145 89
all 33146
imp 33147 89
+ 31635 1
= 33149 158
imp 33150 89
all 33151
imp 33152 89
imp 118 33153
imp 33148 33154
all 33155
all 33156
spec 167 137 3314
spec 33157 137 33158
spec 33144 1 33159
spec 33132 5 33160
spec 102 137 3314
mp 28957 33161 33162
imp 1308 1304
spec 216 5 3314
spec 33164 1 33165
mp 210 33166 3314
mp 214 33163 33167
mp 33097 33122 33168
= 417 122
= 7679 1
imp 33171 33106
spec 120 417 3314
spec 33172 122 33173
mp 33170 33174 3314
mp 33093 33169 33175
mp 33062 33089 33176
mp 32951 33058 33177
mp 32946 3314 33178
intro 33179
= 742 137
imp 33181 89
all 33182
imp 33183 89
spec 33182 1 3314
= 2837 6648
= 6938 6910
= 740 137
imp 33187 33188
+ 1 31638
= 33190 13
= 31638 5
imp 33191 33192
all 33193
spec 46 576 3314
spec 33194 122 33195
spec 33189 137 33196
= 741 1
+ 7679 576
+ 7681 740
= 33200 1
* 381 25
* 739 145
= 33203 1
= 33203 742
refl 33202
law 33206
subst 33205 25 5 3314 33207
subst 33204 573 6648 3314 33208
= 1 33203
* 739 123
+ 7681 742
= 33211 33212
spec 16223 17 16224
spec 33213 1 33214
subst 33210 33202 33199 33215 33207
subst 33201 33202 6648 33209 33216
= 741 6938
= 1 7681
refl 7679
law 33220
subst 33219 7679 137 3314 33221
refl 2837
law 33223
subst 33218 137 7679 33222 33224
subst 33198 33199 6648 33217 33225
mp 33186 33197 33226
mp 32943 33185 33227
intro 33228
mp 33184 3314 33229
intro 33230
gen 33231
mp 117 3314 33232
intro 33233
dne 33234
mp 32946 3314 33235
intro 33236
mp 210 33180 33237
intro 33238
dne 33239
mp 32946 3314 33240
intro 33241
gen 33242
mp 32942 3314 33243
intro 33244
dne 33245
mp 32909 3314 33246
intro 33247
gen 33248
mp 505 3314 33249
intro 33250
dne 33251
intro 33252
intro 33253
gen 33254
gen 33255
gen 33256
mp 519 32939 33257
intro 33258
mp 500 8923 3314
mp 107 33260 8927
intro 33261
gen 33262
mp 502 33259 33263
intro 33264
spec 7211 1 3314
subst 353 5 482 3314 5253
= 13185 1
= 13187 1
+ 1 55
= 13189 8
refl 33270
law 33272
subst 33271 55 1 6268 33273
= 13187 6440
refl 9783
law 33276
subst 33275 55 1 6268 33277
subst 33269 33270 482 33274 33278
spec 9784 1 9785
subst 33268 9783 482 33279 33280
= 854 64
subst 33282 452 7582 7598 30319
subst 30254 9782 482 33281 33283
subst 30254 482 5 33267 33284
mp 487 33266 33285
intro 33286
mp 7213 3314 33287
intro 33288
gen 33289
mp 485 3314 33290
intro 33291
dne 33292
intro 33293
mp 491 3314 33294
spec 2757 1 3314
subst 30317 464 5 3314 30319
subst 424 464 482 33284 33297
mp 483 33296 33298
intro 33299
mp 2759 3314 33300
intro 33301
gen 33302
mp 489 3314 33303
intro 33304
dne 33305
intro 33306
mp 492 33295 33307
intro 33308
gen 33309
mp 496 33265 33310
intro 33311
mp 473 3314 3314
intro 33313
intro 33314
mp 475 3314 33315
intro 33316
dne 33317
spec 251 51 3314
mp 459 33318 33319
mp 463 3314 3314
intro 33321
intro 33322
mp 471 33320 33323
intro 33324
dne 33325
mp 463 8914 33326
mp 8912 8913 33327
mp 201 3314 28769
intro 33329
mp 5526 28738 33330
mp 230 33328 33331
intro 33332
intro 33333
gen 33334
gen 33335
mp 481 33312 33336
intro 33337
+ 6059 1
= 33339 2802
imp 33340 89
all 33341
imp 33342 89
= 6921 18
imp 33344 89
all 33345
imp 33346 89
imp 33347 12971
all 33348
spec 176 5 3314
spec 33349 1 33350
spec 174 51 33351
= 179 2802
imp 33353 89
all 33354
imp 33355 89
= 33339 178
imp 33357 89
all 33358
imp 33359 89
+ 6043 1
= 33361 253
imp 33362 89
all 33363
imp 33364 89
= 33361 5
imp 33366 89
all 33367
imp 33368 89
imp 5196 33369
imp 33365 33370
+ 14865 1
= 33372 17
imp 33373 89
all 33374
imp 33375 89
= 33372 5
imp 33377 89
all 33378
imp 33379 89
imp 118 33380
imp 33376 33381
all 33382
spec 135 2802 3314
spec 33383 6 33384
spec 33371 6299 33385
= 2802 6
imp 15304 33369
spec 120 2802 3314
spec 33388 6 33389
subst 27814 6 6251 15317 18869
subst 15304 6251 6 33391 15302
mp 33387 33390 33392
mp 33360 33386 33393
= 7 2802
imp 33395 89
all 33396
imp 33397 89
spec 28688 6299 28689
mp 183 33399 3314
= 203 6299
spec 5217 6299 5218
subst 6335 6299 226 6304 6351
subst 5216 226 6299 33403 6353
mp 33401 33402 33404
mp 33398 33400 33405
mp 33356 33394 33406
mp 33343 33352 33407
intro 33408
gen 33409
gen 33410
mp 451 33338 33411
intro 33412
imp 4897 290
= 28830 381
imp 33415 89
imp 416 33416
imp 33417 89
imp 33418 89
all 33419
imp 33420 89
imp 1357 33421
imp 33422 89
imp 33414 33423
imp 33424 89
imp 32707 306
imp 33425 33426
imp 1357 33427
imp 32733 422
imp 32721 33429
imp 709 33430
all 33431
imp 9537 89
imp 275 33433
imp 33434 89
imp 9536 33435
imp 9524 33436
imp 296 33437
all 33438
all 33439
spec 441 122 3314
spec 33440 17 33441
spec 33432 5 33442
spec 33428 1 33443
mp 296 33444 31189
mp 313 33445 3314
mp 347 33446 3314
mp 277 3314 3314
intro 33448
intro 33449
mp 279 33447 33450
intro 33451
dne 33452
mp 277 3314 33453
intro 33454
= 1430 1
spec 3 1 3314
= 1430 13
= 301 7674
refl 69
law 33460
subst 33459 17 0 3314 33461
subst 28894 686 0 31529 33462
refl 276
law 33464
subst 33458 69 0 33463 33465
subst 33456 2 1 33457 33466
subst 33456 1 122 31200 33467
mp 277 3314 33468
intro 33469
mp 28739 33455 33470
intro 33471
dne 33472
intro 33473
intro 33474
gen 33475
gen 33476
gen 33477
gen 33478
mp 448 33413 33479
intro 33480
mp 310 3314 3314
intro 33482
intro 33483
mp 312 3314 33484
intro 33485
dne 33486
mp 296 33487 3314
= 1430 137
imp 33489 89
imp 13230 33490
imp 33491 89
+ 7627 1
= 33493 739
imp 33494 89
imp 1774 33495
imp 33496 89
imp 28774 89
imp 8444 33498
+ 407 5
= 33500 381
imp 33501 89
imp 713 33502
imp 33503 89
+ 7627 17
= 33505 739
imp 33506 89
imp 31227 33507
imp 33508 89
imp 31020 31058
imp 33509 33510
= 380 1190
imp 33512 89
all 33513
imp 33514 89
* 739 381
+ 33516 122
= 33517 1190
imp 33518 89
imp 33515 33519
imp 33520 89
imp 23013 32320
imp 33522 89
imp 31039 33523
imp 33521 33524
all 33525
* 1190 739
+ 33527 17
= 33528 1195
imp 33529 89
imp 8147 33530
imp 33531 89
= 739 5
imp 33533 425
imp 33534 89
imp 31055 33535
imp 33532 33536
all 33537
all 33538
spec 31077 122 31093
spec 33539 5 33540
spec 33526 1 33541
spec 33511 17 33542
mp 33504 33543 3314
mp 31000 33544 3314
mp 28774 3314 3314
intro 33546
intro 33547
mp 33499 33545 33548
intro 33549
dne 33550
subst 33497 5 17 33551 3314
intro 33552
mp 31000 33553 31109
mp 412 3314 33554
intro 33555
gen 33556
mp 30994 3314 33557
intro 33558
dne 33559
intro 33560
mp 30995 33561 31123
intro 33562
mp 13230 33563 31131
intro 33564
mp 1357 31143 3314
mp 30998 33565 33566
intro 33567
mp 303 3314 3314
intro 33569
intro 33570
mp 305 3314 33571
intro 33572
dne 33573
mp 303 33568 33574
intro 33575
mp 300 3314 3314
intro 33577
intro 33578
mp 305 3314 33579
intro 33580
dne 33581
mp 300 33576 33582
intro 33583
mp 306 33584 3314
mp 33492 3314 33585
intro 33586
gen 33587
mp 308 33488 33588
intro 33589
dne 33590
intro 33591
intro 33592
intro 33593
gen 33594
gen 33595
gen 33596
gen 33597
mp 442 33481 33598
intro 33599
imp 6092 89
all 33601
spec 246 137 3314
spec 30596 137 30597
mp 23374 33604 30603
intro 31107
intro 33606
mp 411 3314 33607
intro 33608
dne 33609
mp 406 33605 33610
mp 709 33603 33611
= 137 17
imp 423 89
imp 33613 33614
imp 33615 89
= 380 6
imp 33617 89
all 33618
imp 33619 89
* 203 137
+ 33621 122
= 33622 739
imp 33623 89
imp 33620 33624
imp 33625 89
* 203 17
+ 33627 5
= 33628 739
imp 33629 89
imp 183 33630
imp 33631 89
imp 21903 27676
imp 10287 33633
spec 224 137 3314
spec 33634 17 33635
+ 25314 17
= 33637 1190
+ 58 137
= 33639 1190
imp 33640 1361
imp 33638 33641
imp 28686 33642
= 380 253
imp 33644 89
all 33645
imp 33646 89
+ 26462 122
= 33648 1195
+ 26961 381
= 33650 1195
imp 33651 214
imp 33649 33652
imp 33647 33653
all 33654
= 2174 379
imp 33656 89
all 33657
imp 33658 89
+ 26316 137
= 33660 1671
= 1537 1671
imp 33662 214
imp 33661 33663
imp 33659 33664
all 33665
all 33666
= 388 2077
= 391 2077
imp 33669 214
imp 33668 33670
imp 386 33671
all 33672
all 33673
all 33674
all 33675
spec 400 739 3314
spec 33676 1 33677
spec 23090 5 33678
spec 33667 122 33679
spec 33655 17 33680
spec 33643 137 33681
mp 183 33682 3314
mp 33629 33683 3314
mp 33623 33684 3314
mp 28871 33636 33685
= 2174 178
imp 33687 89
all 33688
imp 33689 89
+ 23232 137
= 33691 1190
+ 58 17
= 33693 1190
imp 33694 21903
imp 33692 33695
imp 33690 33696
= 1219 253
imp 33698 89
all 33699
imp 33700 89
+ 26462 381
= 33702 1195
+ 26961 122
= 33704 1195
imp 33705 214
imp 33703 33706
imp 33701 33707
all 33708
= 2019 379
imp 33710 89
all 33711
imp 33712 89
+ 26316 739
= 33714 1671
imp 33715 33663
imp 33713 33716
all 33717
all 33718
spec 23090 122 33678
spec 33719 5 33720
spec 33709 137 33721
spec 33697 17 33722
mp 33620 33723 3314
mp 33623 33724 3314
mp 33629 33725 3314
mp 13513 33686 33726
mp 33613 3314 33727
+ 33621 5
= 33622 33729
= 6910 42
imp 33731 33613
spec 23015 5 23016
spec 33732 33621 33733
= 33691 1
= 33637 33693
subst 9497 137 17 33727 14443
refl 33628
law 33738
subst 33736 17 137 33737 33739
= 1 33637
subst 33741 33628 739 3314 33739
subst 20105 33628 33729 33740 33742
subst 33735 739 33729 33743 3314
mp 33730 33734 33744
mp 423 33728 33745
intro 33746
intro 33747
mp 33629 3314 3314
intro 33749
intro 33750
mp 33631 3314 33751
intro 33752
dne 33753
mp 33629 33748 33754
intro 33755
mp 183 3314 3314
intro 33757
intro 33758
mp 33631 3314 33759
intro 33760
dne 33761
mp 183 33756 33762
intro 33763
= 15355 1190
imp 33765 89
imp 5196 33766
imp 33767 89
subst 33768 381 203 3314 3314
mp 33632 33764 33769
intro 33770
mp 33623 3314 3314
intro 33772
intro 33773
mp 33625 3314 33774
intro 33775
dne 33776
mp 33623 33771 33777
intro 33778
mp 33620 3314 3314
intro 33780
intro 33781
mp 33625 3314 33782
intro 33783
dne 33784
mp 33620 33779 33785
intro 33786
+ 5845 137
= 33788 1190
imp 33789 89
imp 2178 33790
imp 33791 89
subst 33792 381 203 3314 3314
mp 33626 33787 33793
mp 33616 3314 33794
intro 33795
gen 33796
mp 33602 33612 33797
intro 33798
dne 33799
intro 33800
intro 33801
gen 33802
gen 33803
gen 33804
gen 33805
gen 33806
gen 33807
mp 435 33600 33808
intro 33809
s 23019
+ 33811 1
= 33812 23019
imp 33813 89
all 33814
imp 33815 89
spec 191 388 3314
+ 23034 1
= 33818 23019
imp 33819 89
all 33820
imp 33821 89
= 33812 23034
imp 33823 89
all 33824
imp 33825 89
+ 8320 381
s 33827
+ 33828 1
+ 28602 137
= 33829 33830
imp 33831 89
all 33832
imp 33833 89
+ 33830 1
= 33835 5
imp 33836 89
all 33837
imp 33838 89
= 33829 5
imp 33840 89
all 33841
imp 33842 89
imp 33839 33843
imp 33834 33844
* 2018 137
+ 33846 739
s 33847
+ 33848 1
= 33849 17
imp 33850 89
all 33851
imp 33852 89
= 33849 5
imp 33854 89
all 33855
imp 33856 89
imp 118 33857
imp 33853 33858
all 33859
s 388
spec 135 33861 3314
spec 33860 391 33862
spec 33845 388 33863
+ 7931 382
+ 33865 1
= 33866 23034
imp 33867 89
all 33868
imp 33869 89
= 33812 33865
imp 33871 89
all 33872
imp 33873 89
+ 8320 1218
= 33829 33875
imp 33876 89
all 33877
imp 33878 89
+ 33875 1
= 33880 5
imp 33881 89
all 33882
imp 33883 89
imp 33884 33843
imp 33879 33885
+ 387 379
spec 33860 33887 33862
spec 33886 391 33888
+ 7931 379
+ 33890 1
= 33891 33865
imp 33892 89
all 33893
imp 33894 89
= 33812 33890
imp 33896 89
all 33897
imp 33898 89
+ 8320 382
= 33829 33900
imp 33901 89
all 33902
imp 33903 89
+ 33900 1
= 33905 5
imp 33906 89
all 33907
imp 33908 89
imp 33909 33843
imp 33904 33910
+ 387 253
spec 33860 33912 33862
spec 33911 33887 33913
= 33861 33912
= 33811 1
imp 33916 33843
spec 120 33861 3314
spec 33917 33912 33918
= 1 33890
addS 387 122
law 33921
refl 33912
law 33923
subst 33920 33912 33861 33922 33924
mp 33915 33919 33925
mp 33899 33914 33926
= 28590 7931
imp 33928 89
all 33929
imp 33930 89
+ 8320 1
= 33932 8320
imp 33933 89
all 33934
imp 33935 89
+ 8320 5
= 33905 33937
imp 33938 89
all 33939
imp 33940 89
imp 2178 33941
imp 33936 33942
+ 33846 1
= 33944 33846
imp 33945 89
all 33946
imp 33947 89
+ 33846 17
+ 33949 1
+ 33846 5
= 33950 33951
imp 33952 89
all 33953
imp 33954 89
imp 118 33955
imp 33948 33956
all 33957
+ 20178 1
= 33959 122
imp 33960 89
all 33961
imp 33962 89
+ 20178 17
+ 33964 1
= 33965 145
imp 33966 89
all 33967
imp 33968 89
imp 118 33969
imp 33963 33970
all 33971
all 33972
spec 154 387 3314
spec 33973 387 33974
spec 33958 253 33975
spec 33943 379 33976
spec 102 387 3314
mp 33931 33977 33978
mp 386 33979 3314
mp 33895 33927 33980
mp 33874 33889 33981
+ 2122 1
= 33983 23034
imp 33984 89
all 33985
imp 33986 89
= 33866 2122
imp 33988 89
all 33989
imp 33990 89
= 33880 28602
imp 33992 89
all 33993
imp 33994 89
= 28603 5
imp 33996 89
all 33997
imp 33998 89
imp 33999 33884
imp 33995 34000
+ 33846 2018
+ 34002 1
= 34003 17
imp 34004 89
all 34005
imp 34006 89
= 34003 5
imp 34008 89
all 34009
imp 34010 89
imp 118 34011
imp 34007 34012
all 34013
spec 135 33887 3314
spec 34014 390 34015
spec 34001 391 34016
* 382 178
+ 34018 1
= 34019 2122
imp 34020 89
all 34021
imp 34022 89
= 33866 34018
imp 34024 89
all 34025
imp 34026 89
* 1218 253
= 33880 34028
imp 34029 89
all 34030
imp 34031 89
+ 34028 1
= 34033 5
imp 34034 89
all 34035
imp 34036 89
imp 34037 33884
imp 34032 34038
* 379 6
spec 34014 34040 34015
spec 34039 390 34041
= 33887 34040
= 33865 1
imp 34044 33884
spec 120 33887 3314
spec 34045 34040 34046
= 1 34018
mulS 379 5
law 34049
refl 34040
law 34051
subst 34048 34040 33887 34050 34052
mp 34043 34047 34053
mp 34027 34042 34054
= 34033 2458
imp 34056 89
all 34057
imp 34058 89
imp 5196 34059
imp 8319 34060
= 2019 2018
imp 34062 89
all 34063
imp 34064 89
= 29716 3653
imp 34066 89
all 34067
imp 34068 89
imp 118 34069
imp 34065 34070
all 34071
* 1729 17
+ 34073 1
= 34074 158
imp 34075 89
all 34076
imp 34077 89
imp 118 34078
imp 15054 34079
all 34080
all 34081
spec 167 379 3314
spec 34082 379 34083
spec 34072 6 34084
spec 34061 1 34085
mp 8315 34086 8353
mp 196 34087 3314
mp 34023 34055 34088
mp 33991 34017 34089
= 391 391
spec 33985 17 3314
mp 34091 34092 23148
intro 34093
mp 33987 34090 34094
mp 33870 33982 34095
mp 33826 33864 34096
= 391 388
= 23034 1
imp 34099 33839
spec 120 391 3314
spec 34100 388 34101
= 1 23019
refl 388
law 34104
subst 34103 388 381 3314 34105
subst 34099 381 388 34106 3314
mp 34098 34102 34107
mp 33822 34097 34108
mp 33816 33817 34109
intro 34110
mp 196 34111 29997
intro 34112
dne 34113
intro 34114
intro 34115
intro 34116
gen 34117
gen 34118
gen 34119
gen 34120
gen 34121
gen 34122
mp 401 33810 34123
intro 34124
mp 214 29186 33167
spec 13145 1 13146
subst 454 1 5 3314 5266
mp 114 34127 34128
mp 118 3314 34129
intro 34130
mp 1022 34126 34131
intro 34132
gen 34133
gen 34134
mp 378 34125 34135
intro 34136
imp 3350 89
all 34138
imp 34139 89
imp 230 34140
spec 288 5 3314
spec 34141 1 34142
mp 230 34143 33331
imp 347 89
all 34145
imp 34146 89
imp 32707 89
all 34148
imp 34149 89
spec 34148 1 3314
imp 306 32707
imp 422 32733
all 34153
imp 33435 9536
all 34155
all 34156
spec 351 122 3314
spec 34157 17 34158
spec 34154 5 34159
spec 34152 1 34160
mp 280 34161 3314
mp 347 34151 34162
intro 34163
mp 34150 3314 34164
intro 34165
gen 34166
mp 282 3314 34167
intro 34168
dne 34169
mp 34147 3314 34170
intro 34171
gen 34172
mp 285 34144 34173
intro 34174
dne 34175
mp 373 3314 34176
intro 34177
imp 201 13144
+ 59 17
= 34180 17
imp 34181 89
all 34182
imp 34183 89
imp 34184 89
imp 196 34185
imp 34186 89
imp 230 34187
imp 34188 89
imp 34179 34189
imp 34190 89
spec 371 5 3314
intro 5253
mp 34179 3314 34193
spec 28754 1 28755
mp 230 34195 3314
mp 5525 34196 5267
intro 34197
dne 34198
intro 34199
mp 34188 34194 34200
intro 34201
mp 34191 34192 34202
intro 34203
mp 373 3314 34204
intro 34205
mp 202 34178 34206
intro 34207
dne 34208
gen 34209
gen 34210
mp 375 34137 34211
intro 34212
imp 196 230
imp 27807 34214
spec 27748 203 27749
spec 34215 17 34216
spec 30599 1 30600
mp 107 34218 8927
mp 251 34217 34219
mp 275 3314 3314
intro 34221
intro 34222
mp 279 3314 34223
intro 34224
dne 34225
mp 275 34220 34226
mp 296 28756 34227
mp 28753 34228 28765
intro 34229
dne 34230
intro 34231
mp 334 3314 34232
mp 275 3314 34226
spec 338 5 3314
mp 279 3314 33450
intro 34236
dne 34237
mp 277 34235 34238
intro 34239
mp 340 34234 34240
intro 34241
intro 34242
mp 344 34233 34243
intro 34244
intro 34245
gen 34246
gen 34247
gen 34248
gen 34249
mp 352 34213 34250
intro 34251
imp 32646 89
imp 422 89
all 34254
imp 34255 89
imp 1357 34256
imp 34257 89
imp 30694 34258
imp 34259 89
imp 34260 89
all 34261
imp 34262 89
spec 34261 5 3314
imp 306 33425
imp 422 32721
all 34266
imp 33435 9524
all 34268
all 34269
spec 317 122 3314
spec 34270 17 34271
spec 34267 5 34272
spec 34265 1 34273
mp 280 34274 3314
mp 313 34264 34275
intro 34276
mp 34263 3314 34277
intro 34278
gen 34279
mp 282 3314 34280
intro 34281
dne 34282
mp 34253 3314 34283
intro 34284
gen 34285
mp 285 34144 34286
intro 34287
dne 34288
mp 330 3314 34289
intro 34290
imp 201 30911
+ 30964 1
= 34293 17
imp 34294 89
imp 358 34295
imp 34296 89
imp 34297 89
all 34298
imp 34299 89
imp 230 34300
imp 34301 89
imp 34292 34302
imp 34303 89
spec 328 0 3314
mp 34292 3314 30961
mp 34301 34306 34200
intro 34307
mp 34304 34305 34308
intro 34309
mp 330 3314 34310
intro 34311
mp 202 34291 34312
intro 34313
dne 34314
gen 34315
gen 34316
mp 332 34252 34317
intro 34318
mp 292 3314 34232
spec 307 1 3314
mp 280 34321 3314
intro 34322
intro 34323
mp 310 34320 34324
intro 34325
intro 34326
gen 34327
gen 34328
gen 34329
gen 34330
mp 318 34319 34331
intro 34332
imp 32640 89
all 34334
imp 34335 89
imp 32652 89
all 34337
imp 34338 89
= 7 178
imp 34340 89
all 34341
imp 34342 89
+ 26961 5
= 34344 137
imp 34345 89
all 34346
imp 34347 89
imp 34348 89
imp 34343 34349
imp 34350 89
imp 34351 89
all 34352
spec 270 1 3314
spec 269 17 34354
+ 26316 1
= 34356 381
imp 34357 89
imp 25348 34358
imp 34359 89
imp 34360 89
all 34361
imp 34362 89
imp 34363 89
all 34364
imp 34365 89
+ 387 1
= 34367 739
imp 34368 89
imp 25426 34369
imp 34370 89
imp 34371 89
all 34372
imp 34373 89
imp 34374 89
all 34375
imp 34376 89
spec 34375 1 3314
imp 1536 34346
imp 34379 89
spec 34361 5 3314
mp 34345 23192 3314
intro 34382
mp 34380 34381 34383
intro 34384
mp 34363 34378 34385
intro 34386
mp 34377 3314 34387
intro 34388
gen 34389
mp 34347 3314 34390
intro 34391
dne 34392
intro 34393
mp 34348 3314 3314
intro 34395
intro 34396
mp 34350 3314 34397
intro 34398
dne 34399
mp 34348 34394 34400
intro 34401
mp 34343 3314 3314
intro 34403
intro 34404
mp 34350 3314 34405
intro 34406
dne 34407
mp 34343 34402 34408
intro 34409
mp 34351 34410 3314
mp 34366 3314 34411
intro 34412
gen 34413
mp 34353 34355 34414
intro 34415
dne 34416
subst 34339 203 5 6235 34417
mp 34336 3314 34418
intro 34419
gen 34420
mp 206 6201 34421
intro 34422
dne 34423
intro 34424
gen 34425
gen 34426
mp 289 34333 34427
intro 34428
= 259 178
imp 34430 89
all 34431
imp 34432 89
imp 34433 89
imp 257 34434
imp 34435 89
imp 34436 89
all 34437
imp 34438 89
imp 269 34439
all 34440
= 34344 0
imp 34442 89
all 34443
imp 34444 89
imp 34445 89
imp 34343 34446
imp 34447 89
imp 34448 89
all 34449
imp 34450 89
ind 269
+ 58 0
= 34453 0
imp 34454 89
all 34455
imp 34456 89
imp 34457 89
imp 251 34458
imp 34459 89
spec 34449 0 3314
+ 6230 0
= 34462 0
spec 34455 0 3314
* 6 0
+ 34465 0
= 34466 1
mul0 203
law 34468
add0 6230
law 34470
subst 34467 6230 0 34469 34471
mp 34463 34464 34472
intro 34473
mp 34457 27740 34474
intro 34475
mp 34460 34461 34476
intro 34477
mp 34451 34452 34478
+ 390 5
= 34480 253
imp 34481 89
all 34482
imp 34483 89
imp 34484 89
imp 25348 34485
imp 34486 89
imp 34487 89
all 34488
imp 34489 89
mp 263 3314 3314
intro 34491
intro 34492
mp 265 3314 34493
intro 34494
dne 34495
+ 23021 5
= 34497 379
imp 34498 89
all 34499
imp 34500 89
imp 34501 89
imp 25426 34502
imp 34503 89
imp 34504 89
all 34505
imp 34506 89
= 6 253
imp 34508 89
= 5236 379
imp 34510 89
all 34511
imp 34512 89
+ 390 178
= 34514 253
imp 34515 89
all 34516
imp 34517 89
imp 34518 89
imp 34513 34519
imp 34520 89
spec 34505 6 3314
imp 15299 89
imp 34523 29871
imp 5196 34524
spec 220 6 3314
spec 34525 253 34526
mp 22194 34527 3314
mp 34509 34528 3314
mp 34513 3314 34529
+ 258 6
= 34531 178
spec 34516 1 3314
+ 387 178
= 34534 1
s 259
s 23007
= 34537 203
refl 34536
law 34539
subst 34538 259 17 3314 34540
addS 258 5
law 34542
subst 34535 34536 178 34541 34543
mp 34532 34533 34544
intro 34545
mp 34518 34530 34546
intro 34547
mp 34521 34522 34548
intro 34549
mp 34507 3314 34550
intro 34551
+ 390 0
= 34553 253
imp 34554 89
all 34555
imp 34556 89
imp 34557 89
imp 23378 34558
imp 34559 89
spec 34505 0 3314
spec 251 122 3314
mp 23378 3314 34562
* 253 203
+ 34564 0
= 34565 178
spec 34555 203 3314
+ 34040 0
= 34568 1
+ 258 253
= 33887 1
+ 64 1
+ 64 178
= 34572 34573
= 1 379
subst 27814 6 253 3314 18869
refl 253
law 34577
subst 34575 253 6 34576 34578
+ 58 6
refl 34580
law 34581
subst 34574 6 253 34579 34582
subst 34571 34531 178 34544 34583
mulS 253 1
law 34585
add0 34564
law 34587
subst 34569 34564 34570 34586 34588
subst 34569 34570 178 34584 34589
mp 34566 34567 34590
intro 34591
mp 34557 34563 34592
intro 34593
mp 34560 34561 34594
intro 34595
mp 34507 3314 34596
intro 34597
mp 34509 34552 34598
intro 34599
dne 34600
mp 34507 3314 34601
intro 34602
gen 34603
mp 262 34496 34604
intro 34605
dne 34606
intro 34607
mp 265 3314 23176
intro 34609
dne 34610
mp 257 34608 34611
mp 34490 3314 34612
intro 34613
gen 34614
mp 268 3314 34615
intro 34616
dne 34617
intro 34618
gen 34619
mp 34441 34479 34620
gen 34621
mp 271 34429 34622
intro 34623
gen 34219
mp 252 34624 34625
intro 34626
spec 208 1 3314
mp 202 34628 34198
intro 34629
gen 34630
mp 247 34627 34631
intro 34632
= 32633 17
imp 34634 89
all 34635
imp 34636 89
= 123 158
imp 34638 89
all 34639
imp 34640 89
= 138 156
imp 34642 89
all 34643
imp 34644 89
= 157 5
imp 34646 89
all 34647
imp 34648 89
imp 34649 1585
imp 34645 34650
spec 13564 70 13565
spec 34651 5 34652
= 138 417
imp 34654 89
all 34655
imp 34656 89
imp 230 34657
spec 236 17 3314
spec 34658 1 34659
mp 230 34660 33331
mp 34641 34653 34661
imp 32501 34649
spec 120 70 3314
spec 34663 5 34664
mp 238 34665 3314
mp 34637 34662 34666
intro 34667
= 158 335
subst 34669 1 0 3314 32516
subst 32501 6217 0 32521 34670
subst 424 70 0 34671 32517
mp 291 3314 34672
intro 34673
mp 202 34668 34674
mp 127 3314 34675
intro 34676
gen 34677
mp 240 3314 34678
intro 34679
dne 34680
intro 34681
intro 34682
gen 34683
gen 34684
mp 245 34633 34685
intro 34686
+ 23837 1
= 34688 69
imp 34689 89
all 34690
imp 34691 89
= 25 23837
imp 34693 89
all 34694
imp 34695 89
= 123 24566
imp 34697 89
all 34698
imp 34699 89
+ 24566 1
= 34701 5
imp 34702 89
all 34703
imp 34704 89
imp 34705 131
imp 34700 34706
spec 13132 6411 13133
spec 34707 59 34708
= 5 6411
spec 13145 6411 13146
= 1 23837
refl 6411
law 34713
subst 34712 6411 5 23860 34714
mp 34710 34711 34715
mp 34696 34709 34716
= 34701 158
imp 34718 89
all 34719
imp 34720 89
imp 230 34721
imp 12933 34722
= 157 417
imp 34724 89
all 34725
imp 34726 89
imp 118 34727
imp 12937 34728
all 34729
spec 28880 5 28881
spec 34730 51 34731
spec 34723 1 34732
mp 13139 34733 22188
mp 230 34734 3314
mp 34692 34717 34735
intro 34736
gen 34737
gen 34738
mp 237 34687 34739
intro 34740
spec 8161 1 8162
spec 5198 5 34742
spec 20000 1 20001
mp 118 34744 3314
mp 197 34745 3314
mp 196 34743 34746
mp 214 34747 3314
mp 20481 20482 34748
intro 34749
dne 34750
intro 34751
intro 34752
gen 34753
gen 34754
mp 225 34741 34755
intro 34756
mp 202 34628 3314
spec 993 1 3314
+ 379 5
= 34760 1
= 1 143
refl 145
law 34763
subst 34762 145 17 3314 34764
subst 333 17 145 34765 6227
= 34760 138
+ 51 6062
+ 122 203
+ 137 6
= 1 34770
= 34770 1
+ 137 6251
= 34773 1
+ 51 6920
= 34775 226
spec 6911 1 6912
refl 9577
law 34778
subst 34776 123 6062 34777 34779
+ 137 226
+ 51 138
= 34781 34782
spec 24185 51 24186
spec 34783 1 34784
subst 34774 9577 34768 34780 34785
= 34770 138
refl 34769
law 34788
subst 34787 203 226 6353 34789
subst 34772 9576 34768 34786 34790
subst 34771 34769 34768 34791 34789
+ 14833 5
= 34793 1
+ 14833 1
= 34795 34782
spec 6311 122 6312
spec 34796 1 34797
subst 34794 9577 34768 34780 34798
= 34760 13
refl 402
law 34801
subst 34800 253 10679 24743 34802
subst 34761 14655 34768 34799 34803
subst 34761 34768 34769 34792 34804
subst 34767 203 5 6235 34805
subst 34761 145 17 34766 34806
mp 5189 34759 34807
intro 34808
mp 995 3314 34809
intro 34810
gen 34811
mp 206 34758 34812
intro 34813
dne 34814
mp 5192 3314 34815
intro 34816
= 122 123
subst 34818 0 1 5267 32332
subst 8444 25 5 3314 34819
mp 37 3314 34820
intro 34821
dne 34822
mp 5192 3314 34823
intro 34824
mp 202 34817 34825
intro 34826
dne 34827
mp 5192 3314 34828
intro 34829
gen 34830
mp 117 3314 34831
intro 34832
dne 34833
intro 34834
intro 34835
gen 34836
gen 34837
mp 221 34757 34838
intro 34839
= 8 178
imp 34841 89
all 34842
imp 34843 89
imp 903 34844
all 34845
imp 216 34846
all 34847
imp 107 89
imp 34849 500
all 34850
ind 216
mp 107 3314 8927
intro 34853
dne 34854
intro 34855
gen 34856
mp 34851 34852 34857
= 25 253
imp 34859 89
all 34860
imp 34861 89
spec 185 1 3314
spec 184 17 34863
spec 28886 1 3314
imp 1585 33620
spec 185 17 3314
spec 34866 1 34867
mp 131 34868 3314
subst 1791 203 5 6235 34869
mp 5192 3314 34870
intro 34871
mp 1308 34865 34872
mp 1304 34864 34873
subst 14267 203 5 6235 34874
mp 34862 3314 34875
intro 34876
gen 34877
mp 206 34758 34878
intro 34879
dne 34880
mp 34844 3314 34881
intro 34882
spec 107 6 3314
subst 27700 0 1 5267 34884
mp 34844 3314 34885
intro 34886
mp 202 34883 34887
intro 34888
dne 34889
intro 34890
gen 34891
intro 34892
gen 34893
mp 34848 34858 34894
mp 217 34840 34895
intro 34896
= 203 0
imp 34898 89
imp 14235 89
all 34900
imp 34901 89
imp 34899 34902
imp 208 34903
all 34904
imp 30911 89
= 0 203
imp 34907 89
all 34908
imp 34909 89
imp 34906 34910
ind 208
mp 30911 3314 5545
intro 34913
dne 34914
intro 34915
mp 34911 34912 34916
spec 34900 1 3314
mp 5215 34918 5221
intro 34919
intro 34920
intro 34921
gen 34922
mp 34905 34917 34923
mp 209 34897 34924
intro 34925
mp 196 34743 3314
spec 120 1 3314
spec 119 5 34928
mp 454 34929 31502
mp 214 34927 34930
mp 20481 20482 34931
intro 34932
intro 34933
gen 34934
gen 34935
mp 200 34926 34936
intro 34937
nz 1
law 34939
+ 5 203
= 34941 6339
+ 1 6
= 34943 6337
= 6 0
imp 34944 34945
+ 1 178
= 34947 13
= 178 5
imp 34948 34949
all 34950
spec 46 203 3314
spec 34951 0 34952
spec 34946 5 34953
+ 17 6
= 34955 1
subst 26234 5 6339 32424 3314
+ 17 6251
= 34958 1
spec 15275 1 15281
subst 34959 6309 26231 26241 34960
= 34955 25
refl 34941
law 34963
subst 34962 203 226 6353 34964
subst 34956 16699 26231 34961 34965
subst 34956 26231 7 26249 34966
subst 34956 7 6339 34957 34967
mp 34942 34954 34968
mp 34898 34940 34969
mp 89 3314 34970
intro 34971
gen 34972
mp 189 3314 34973
intro 34974
dne 34975
intro 34976
gen 34977
mp 192 34938 34978
intro 34979
spec 28684 1 3314
+ 253 5
= 34982 203
subst 353 5 25 32306 5253
= 34982 1
+ 51 42
s 25
s 145
= 1 34988
= 34988 1
+ 42 51
+ 634 51
= 34992 1
+ 1 3156
spec 16700 17 16702
+ 1 6059
+ 5 6043
= 34997 8
refl 34996
law 34999
subst 34998 6059 3156 6065 35000
= 32120 15277
spec 22 17 17016
spec 35002 51 35003
subst 34993 34996 34994 35001 35004
subst 34993 34994 34986 34995 35005
s 42
= 1 34992
+ 42 0
s 35009
+ 634 0
s 35011
= 35012 203
add0 42
law 35014
refl 35010
law 35016
subst 35013 35009 42 35015 35017
addS 42 0
law 35019
subst 34993 35010 35007 35018 35020
refl 34991
law 35022
subst 35008 34991 35007 35021 35023
= 34988 203
refl 34987
law 35026
subst 35025 25 42 31712 35027
subst 34990 35007 34991 35024 35028
subst 34990 34991 34986 35006 35029
subst 34989 34987 34986 35030 35027
+ 10679 5
= 35032 1
+ 51 145
= 35034 226
refl 15274
law 35036
subst 35035 25 42 31712 35037
spec 14656 1 14657
subst 35033 15274 34986 35038 35039
= 34982 13
refl 179
law 35042
subst 35041 178 3156 6084 35043
subst 34985 15286 34986 35040 35044
subst 34985 34986 34987 35031 35045
subst 34983 25 5 34984 35046
mp 180 34981 35047
intro 35048
mp 28686 3314 35049
intro 35050
gen 35051
mp 117 3314 35052
intro 35053
dne 35054
intro 35055
gen 35056
gen 35057
mp 186 34980 35058
intro 35059
spec 140 1 3314
+ 123 5
= 35062 18
= 6921 123
= 6920 122
imp 35064 35065
= 21720 8
= 6607 5
imp 35067 35068
all 35069
spec 40 123 3314
spec 35070 17 35071
spec 35066 5 35072
+ 6920 17
= 35074 1
+ 1 634
+ 143 5
= 1 35077
= 35077 1
+ 572 5
= 35080 1
+ 5 6062
spec 32 122 16601
+ 17 6920
= 35084 25
refl 15277
law 35086
subst 35085 123 6062 34777 35087
+ 17 138
= 32129 35089
spec 15657 122 15658
spec 35090 1 35091
subst 35081 15277 35082 35088 35092
subst 35081 35082 35076 35083 35093
= 35077 13
refl 169
law 35096
subst 35095 145 634 31992 35097
subst 35079 32120 35076 35094 35098
subst 35078 169 35076 35099 35097
+ 6062 5
+ 17561 17
= 35102 1
+ 1 145
+ 5 143
= 35105 8
refl 35104
law 35107
subst 35106 145 634 31992 35108
+ 17561 1
= 35110 6899
spec 22 122 17016
spec 35111 5 35112
subst 35103 35104 35076 35109 35113
= 35074 42
refl 35062
law 35116
subst 35115 123 6062 34777 35117
subst 35075 35101 35076 35114 35118
subst 35075 35076 169 35100 35119
subst 35075 169 18 3314 35120
mp 35063 35073 35121
mp 124 35061 35122
intro 35123
mp 142 3314 35124
intro 35125
gen 35126
mp 172 3314 35127
intro 35128
dne 35129
intro 35130
gen 35131
gen 35132
gen 35133
mp 177 35060 35134
intro 35135
= 29620 156
imp 35137 89
all 35138
imp 35139 89
= 29632 7615
imp 35141 89
all 35142
imp 35143 89
+ 7676 538
+ 7615 35145
= 35146 156
spec 35142 35145 3314
+ 7785 64
+ 7625 35149
= 35150 2716
= 1 23646
refl 1460
law 35153
subst 35152 1460 137 3314 35154
subst 9497 137 1460 35155 14443
* 23646 5
+ 7785 35157
+ 7625 35158
* 23646 1
= 35159 35160
= 1 6920
refl 123
law 35163
subst 35162 123 17 3314 35164
subst 333 17 123 35165 6227
= 35159 1
+ 7676 1956
+ 5845 35168
+ 64 35169
* 1460 123
* 23646 6920
= 1 35172
= 35172 1
* 32045 6062
+ 17 739
* 35176 17561
= 35177 1
+ 64 7676
+ 5845 1956
+ 35179 35180
+ 7856 7785
+ 2642 19433
+ 35182 35183
= 35184 1
+ 7676 35180
+ 64 35186
+ 7785 35183
+ 7856 35188
= 35189 16830
+ 7785 6894
+ 2642 25695
= 35191 35192
spec 26658 5845 26659
spec 35193 1956 35194
refl 35187
law 35196
subst 35190 35186 35169 35195 35197
+ 35182 1
+ 7856 25695
= 35199 35200
spec 17004 7676 17005
spec 35201 35180 35202
subst 35185 35187 35170 35198 35203
* 5 6062
* 381 6062
+ 35205 35206
* 17 17561
* 739 17561
+ 35208 35209
= 35210 1
+ 35179 35206
+ 35182 35209
= 35213 35199
= 35209 1
+ 576 7615
+ 740 7625
= 35217 1
+ 5845 7615
+ 2642 7625
= 35220 6894
spec 6932 122 6933
refl 35219
law 35223
subst 35221 7615 1956 35222 35224
+ 1 7625
= 35217 35226
refl 35216
law 35228
subst 35227 576 5845 6934 35229
subst 35218 35219 35180 35225 35230
spec 16223 1 16224
spec 17456 122 35232
subst 35215 35216 35180 35231 35233
refl 35212
law 35235
subst 35214 35206 35180 35234 35236
+ 1 35209
= 35210 35238
= 35208 1
+ 59 7676
+ 69 7785
= 35242 26496
refl 35241
law 35244
subst 35243 59 64 25750 35245
spec 23851 1 23852
spec 72 122 35247
subst 35240 35241 35179 35246 35248
refl 35207
law 35250
subst 35239 35205 35179 35249 35251
subst 35211 35212 35181 35237 35252
* 35176 1
+ 70 742
= 35254 35255
spec 15803 381 15804
spec 35256 6062 35257
subst 35178 35207 35181 35253 35258
subst 35178 35181 35170 35204 35259
* 32045 123
* 35176 6920
= 35262 35254
refl 35261
law 35264
subst 35263 123 6062 34777 35265
* 1 6920
= 35172 35267
spec 16197 5 16198
refl 35171
law 35270
subst 35268 1460 32045 35269 35271
subst 35174 35261 35175 35266 35272
subst 35174 35175 35170 35260 35273
subst 35173 35171 35170 35274 35271
+ 5845 7676
+ 64 35276
+ 1956 35277
+ 2642 7785
+ 7856 35279
+ 19433 35280
= 35281 1
+ 1956 35276
+ 64 35283
+ 19433 35279
+ 7856 35285
= 35286 16830
= 35285 1
+ 1956 7676
+ 5845 35289
+ 19433 7785
+ 2642 35291
= 35292 6894
+ 19433 1
+ 1 19433
= 35294 35295
spec 15 1956 3314
spec 35296 7676 35297
refl 35290
law 35299
subst 35293 35289 35168 35298 35300
+ 19433 6894
+ 2642 35294
= 35302 35303
+ 19463 8
+ 19463 1
+ 5 35306
= 35305 35307
all 35308
spec 34 1956 3314
spec 35309 5845 35310
spec 35304 7676 35311
subst 35288 35290 35169 35301 35312
refl 35284
law 35314
subst 35287 35283 35169 35313 35315
+ 19433 16830
+ 7856 35294
= 35317 35318
spec 35309 64 35310
spec 35319 35276 35320
subst 35282 35284 35170 35316 35321
* 1460 1
+ 7676 35323
+ 1956 35324
+ 19433 35158
= 35326 35294
= 35158 1
+ 64 5845
+ 7676 35329
+ 7856 2642
+ 7785 35331
= 35332 1
+ 7676 5845
+ 64 35334
+ 7785 2642
+ 7856 35336
= 35337 16830
spec 26497 5845 26498
refl 35335
law 35340
subst 35338 35334 35276 35339 35341
+ 7785 16830
= 35343 35200
spec 26658 64 26659
spec 35344 5845 35345
subst 35333 35335 35277 35342 35346
= 35158 25695
= 35157 1
* 32045 1
* 35176 5
= 35351 1
+ 59 576
+ 69 740
= 35354 1
+ 64 576
+ 7856 740
= 35357 16830
refl 35356
law 35359
subst 35358 576 5845 6934 35360
= 35354 6938
refl 35353
law 35363
subst 35362 59 64 25750 35364
subst 35355 35356 35329 35361 35365
spec 35256 1 35257
subst 35352 35353 35329 35366 35367
= 35157 64
refl 35323
law 35370
subst 35369 1460 32045 35269 35371
subst 35349 35350 35329 35368 35372
refl 35324
law 35374
subst 35348 35323 35329 35373 35375
subst 35328 35330 35277 35347 35376
refl 35325
law 35378
subst 35327 35324 35277 35377 35379
+ 1 35158
= 35159 35381
+ 7615 35324
refl 35383
law 35384
subst 35382 7615 1956 35222 35385
subst 35167 35325 35278 35380 35386
subst 35167 35278 35170 35322 35387
subst 35167 35170 35171 35275 35388
subst 35161 123 17 35166 35389
subst 35151 1460 137 35156 35390
mp 35147 35148 35391
intro 35392
mp 35144 3314 35393
intro 35394
gen 35395
mp 126 3314 35396
intro 35397
dne 35398
mp 35140 3314 35399
intro 35400
gen 35401
mp 141 3314 35402
intro 35403
dne 35404
intro 35405
intro 35406
gen 35407
gen 35408
gen 35409
gen 35410
mp 168 35136 35411
intro 35412
+ 6848 1
= 35414 143
imp 35415 89
all 35416
imp 35417 89
+ 6858 1
= 35419 6848
imp 35420 89
all 35421
imp 35422 89
+ 6848 8
= 35424 143
spec 35421 8 3314
+ 6858 18
= 35427 6062
= 35427 32229
= 35427 1
+ 5 7033
+ 1 35431
+ 1460 123
+ 23646 6920
= 1 35434
= 35434 1
+ 32045 6062
+ 35176 17561
= 35438 1
+ 1 7033
+ 5 35440
spec 32 7033 16601
+ 381 6062
+ 5 35443
+ 739 17561
+ 17 35445
= 35446 25
= 35445 1
+ 1 6848
+ 5 6858
= 35450 8
spec 16197 122 16198
refl 35449
law 35453
subst 35451 6848 7033 35452 35454
spec 16343 1 16344
spec 14848 122 35456
subst 35448 35449 35440 35455 35457
refl 35444
law 35459
subst 35447 35443 35440 35458 35460
+ 35176 1
+ 17 10015
= 35462 35463
spec 15657 381 15658
spec 35464 6062 35465
subst 35439 35444 35441 35461 35466
subst 35439 35441 35432 35442 35467
+ 32045 123
+ 35176 6920
= 35470 35462
refl 35469
law 35472
subst 35471 123 6062 34777 35473
+ 1 6920
= 35434 35475
refl 35433
law 35477
subst 35476 1460 32045 35269 35478
subst 35436 35469 35437 35474 35479
subst 35436 35437 35432 35468 35480
subst 35435 35433 35432 35481 35478
+ 7033 13
+ 32551 15228
= 35484 1
+ 1 32045
+ 122 35486
+ 5 35176
+ 137 35488
= 35489 1
+ 122 32045
+ 1 35491
+ 137 35176
+ 5 35493
= 35494 8
+ 137 25
= 35496 35089
spec 24185 5 24186
spec 35497 381 35498
refl 35492
law 35500
subst 35495 35491 35431 35499 35501
spec 6900 32045 24193
subst 35490 35492 35432 35502 35503
+ 381 13
+ 122 35505
+ 739 15228
+ 137 35507
= 35508 138
= 35507 1
+ 1 1460
+ 5 23646
= 35512 8
refl 35511
law 35514
subst 35513 1460 32045 35269 35515
spec 14848 5 35456
subst 35510 35511 35486 35516 35517
refl 35506
law 35519
subst 35509 35505 35486 35518 35520
+ 32551 1
+ 137 10015
= 35522 35523
= 32975 24182
all 35525
spec 23 122 3314
spec 35526 381 35527
spec 35524 13 35528
subst 35485 35506 35487 35521 35529
subst 35485 35487 35432 35504 35530
+ 7033 8
+ 32551 18
= 35533 35522
refl 35532
law 35535
subst 35534 8 13 16605 35536
+ 1 18
= 35427 35538
refl 35424
law 35540
subst 35539 6848 7033 35452 35541
subst 35430 35532 35483 35537 35542
subst 35430 35483 35432 35531 35543
subst 35430 35432 35433 35482 35544
subst 35429 123 17 35166 35545
subst 35428 1460 137 35156 35546
mp 35425 35426 35547
intro 35548
mp 35423 3314 35549
intro 35550
gen 35551
mp 126 3314 35552
intro 35553
dne 35554
mp 35418 3314 35555
intro 35556
gen 35557
mp 141 3314 35558
intro 35559
dne 35560
intro 35561
intro 35562
gen 35563
gen 35564
gen 35565
gen 35566
mp 155 35413 35567
intro 35568
= 6898 17
spec 28869 8 3314
+ 381 18
= 35572 1
= 35572 13
= 1 6607
subst 35575 6920 122 3314 21840
subst 3139 122 6920 35576 5292
+ 1 17561
+ 6607 5
= 1 35579
= 35579 1
+ 16366 5
= 35582 1
+ 5 6910
spec 32 137 16601
+ 17 1460
= 35586 25
spec 7001 1 7002
refl 6899
law 35589
subst 35587 138 6910 35588 35590
= 32141 17627
spec 15657 137 15658
spec 35592 1 35593
subst 35583 6899 35584 35591 35594
subst 35583 35584 35578 35585 35595
= 35579 13
refl 6921
law 35598
subst 35597 6920 17561 17622 35599
subst 35581 35110 35578 35596 35600
subst 35580 6921 35578 35601 35599
+ 137 13
+ 381 15228
= 35604 1
+ 5 6607
= 35606 8
refl 35475
law 35608
subst 35607 6920 17561 17622 35609
spec 14849 1 14850
spec 24184 5 35611
subst 35605 35475 35578 35610 35612
= 35572 6999
refl 6898
law 35615
subst 35614 8 13 16605 35616
subst 35573 35603 35578 35613 35617
subst 35573 35578 6921 35602 35618
subst 35574 6920 122 35577 35619
subst 35573 123 17 35166 35620
mp 35570 35571 35621
intro 35622
mp 28871 3314 35623
intro 35624
gen 35625
mp 126 3314 35626
intro 35627
dne 35628
mp 12971 3314 35629
intro 35630
gen 35631
mp 126 3314 35632
intro 35633
dne 35634
intro 35635
intro 35636
gen 35637
gen 35638
gen 35639
mp 136 35569 35640
intro 35641
= 6339 1
spec 116 0 3314
= 6070 1
subst 35645 5 1 3314 15307
mp 35643 35644 35646
intro 35647
intro 35648
gen 35649
gen 35650
mp 121 35642 35651
intro 35652
= 6299 203
spec 110 51 3314
subst 2270 203 226 6353 5221
subst 6336 226 203 35656 6304
mp 35654 35655 35657
intro 35658
gen 35659
mp 113 35653 35660
intro 35661
spec 105 1 3314
mp 3 35663 33457
intro 35664
gen 35665
mp 108 35662 35666
intro 35667
= 6337 1
spec 100 0 3314
mp 35669 35670 6343
intro 35671
gen 35672
mp 103 35668 35673
intro 35674
= 6222 0
spec 95 0 3314
mul0 1
law 35678
mp 35676 35677 35679
intro 35680
gen 35681
mp 98 35675 35682
intro 35683
spec 90 51 3314
mp 53 35685 6414
intro 35686
gen 35687
mp 93 35684 35688
intro 35689
* 69 203
* 5 203
* 17 35692
= 35691 35693
imp 84 35694
all 35695
* 59 0
* 5 6222
= 35697 35698
ind 84
* 69 0
= 35701 1
= 6217 70
= 1 30964
refl 6222
law 35705
subst 35704 6222 0 35679 35706
refl 30964
law 35708
subst 35703 0 6222 35707 35709
= 1 6217
subst 35711 30964 0 30972 35709
subst 5525 30964 35698 35710 35712
mul0 59
law 35714
subst 35702 0 35698 35713 35715
mp 35699 35700 35716
* 301 6
= 35718 1
+ 82 69
* 301 5
+ 35721 301
= 35722 1
+ 83 69
+ 26902 301
= 35725 1
+ 59 5
* 17 35727
+ 69 17
* 122 35729
= 35730 335
* 17 6
= 1 35732
mulS 5 1
law 35734
refl 35692
law 35736
subst 35733 35692 35727 35735 35737
refl 35728
law 35739
subst 35731 35727 35692 35738 35740
= 1 35730
* 122 276
+ 26902 335
= 35743 35744
spec 24579 59 24580
spec 35745 5 35746
subst 35742 35728 35724 35747 35740
subst 35726 35728 35693 35741 35748
= 35722 26040
refl 35720
law 35751
subst 35750 82 83 3314 35752
subst 35723 35724 35693 35749 35753
mulS 69 1
law 35755
subst 35719 35720 35693 35754 35756
intro 35757
gen 35758
mp 35696 35717 35759
gen 35760
gen 35761
mp 87 35690 35762
intro 35763
* 607 5
= 35765 1
* 1 18
* 5 607
= 35768 1
+ 7674 64
+ 7676 7856
= 35771 1
+ 70 64
+ 158 7856
= 35774 32633
spec 66 1 3314
spec 65 5 35776
refl 35773
law 35778
subst 35775 64 59 35777 35779
+ 1 7856
= 35771 35781
spec 65 17 35776
refl 35770
law 35784
subst 35782 7674 70 35783 35785
subst 35772 35773 77 35780 35786
* 5 123
+ 7676 59
= 35788 35789
spec 73 17 6421
spec 35790 5 35791
subst 35769 35770 77 35787 35792
* 607 1
* 1 607
= 35794 35795
spec 66 18 3314
spec 35796 1 35797
subst 35766 35767 77 35793 35798
gen 35799
gen 35800
gen 35801
mp 81 35764 35802
intro 35803
* 17 34941
* 17 203
+ 69 35806
= 35805 35807
imp 72 35808
all 35809
* 5 6337
+ 59 30964
= 35811 35812
ind 72
* 17 6339
= 35815 1
= 69 1
+ 59 0
+ 69 0
= 35819 276
refl 35818
law 35821
subst 35820 0 30964 35712 35822
= 1 35819
add0 59
law 35825
subst 35824 35818 59 35826 35822
subst 35817 35818 35812 35823 35827
= 35815 70
refl 35811
law 35830
subst 35829 6337 1 6343 35831
subst 35816 59 35812 35828 35832
mp 35813 35814 35833
* 122 34955
= 35835 1
* 17 9
s 18
* 122 35838
= 35839 1
+ 68 17
* 122 18
+ 35842 122
= 35843 1
+ 71 17
+ 301 158
+ 35846 122
= 35847 1
+ 70 17
+ 69 35849
+ 158 122
+ 301 35851
= 35852 302
* 122 6
= 1 35854
mulS 17 1
law 35856
refl 35806
law 35858
subst 35855 35806 35849 35857 35859
refl 35850
law 35861
subst 35853 35849 35806 35860 35862
+ 35846 1
+ 301 32633
= 35864 35865
+ 33500 1
+ 407 8
= 35867 35868
all 35869
spec 23 69 3314
spec 35870 70 35871
spec 35866 17 35872
subst 35848 35850 35807 35863 35873
= 35843 6062
refl 35841
law 35876
subst 35875 68 71 3314 35877
subst 35844 35845 35807 35874 35878
mulS 17 8
law 35880
subst 35840 35841 35807 35879 35881
= 35835 335
addS 5 1
law 35884
refl 35805
law 35886
subst 35883 34941 9 35885 35887
subst 35836 35837 35807 35882 35888
intro 35889
gen 35890
mp 35810 35834 35891
gen 35892
gen 35893
mp 75 35804 35894
intro 35895
= 35692 6232
imp 65 35897
all 35898
= 6222 48
ind 65
= 30964 1
subst 29253 48 0 29252 29255
subst 35902 0 48 35903 35679
mp 35900 35901 35904
= 35732 1
= 35729 1
+ 64 5
* 6 17
= 1 35909
spec 62 1 3314
spec 61 5 35911
refl 6232
law 35913
subst 35910 6232 35908 35912 35914
= 35729 42
refl 35727
law 35917
subst 35916 59 64 3314 35918
subst 35907 35908 6232 35915 35919
subst 35906 35727 6232 35920 35735
intro 35921
gen 35922
mp 35899 35905 35923
gen 35924
mp 67 35896 35925
intro 35926
* 6 203
+ 35692 203
= 35928 35929
imp 61 35930
all 35931
+ 6222 0
= 6230 35933
ind 61
= 34465 1
= 1 30965
add0 6222
law 35938
refl 35933
law 35940
subst 35937 35933 6222 35939 35941
subst 5525 6222 35933 35942 35707
subst 35936 0 35933 35943 34469
mp 35934 35935 35944
* 178 6
= 35946 1
+ 26462 178
= 35948 1
+ 60 6
+ 69 5
+ 35951 178
= 35952 1
+ 60 5
s 35954
+ 35951 17
s 35956
= 35957 1
+ 35727 1
s 35959
+ 35729 5
s 35961
= 35962 1
+ 35727 203
+ 35729 6
= 35965 34943
refl 35964
law 35967
subst 35966 35727 35692 35738 35968
= 1 35965
addS 35727 1
law 35971
subst 35970 35964 35960 35972 35968
subst 35963 35964 35929 35969 35973
= 35957 203
+ 35951 1
+ 276 5
= 35976 35977
+ 1430 1
+ 302 5
= 35979 35980
all 35981
spec 29 59 3314
spec 35982 1 35983
spec 35978 5 35984
refl 35955
law 35986
subst 35975 35954 35959 35985 35987
subst 35958 35960 35929 35974 35988
addS 60 5
law 35990
subst 35953 35955 35929 35989 35991
= 35948 34947
subst 35993 58 60 3314 34582
subst 35949 35950 35929 35992 35994
mulS 6 1
law 35996
subst 35947 34580 35929 35995 35997
intro 35998
gen 35999
mp 35932 35945 36000
gen 36001
mp 63 35927 36002
intro 36003
* 51 203
= 36005 203
imp 56 36006
all 36007
= 28039 0
ind 56
mp 36009 36010 28118
* 51 6
= 36012 1
+ 55 51
+ 1156 51
= 36015 1
+ 55 0
s 36017
+ 1156 0
s 36019
= 36020 1
subst 29403 55 1 3314 29405
= 36020 203
add0 55
law 36024
refl 36018
law 36026
subst 36023 36017 55 36025 36027
subst 36021 29396 203 36022 36028
addS 55 0
law 36030
subst 36016 36018 203 36029 36031
mulS 51 1
law 36033
subst 36013 36014 203 36032 36034
intro 36035
gen 36036
mp 36008 36011 36037
mp 57 36004 36038
intro 36039
= 6411 1
+ 6222 1
+ 30964 5
= 36043 1
= 36043 13
refl 36042
law 36046
subst 36045 6222 0 35679 36047
subst 36044 2 1 33457 36048
mulS 1 0
law 36050
subst 36041 36042 1 36049 36051
gen 36052
mp 54 36040 36053
intro 36054
* 0 203
= 36056 0
imp 49 36057
all 36058
= 889 0
ind 49
mp 36060 36061 30012
* 0 6
= 36063 1
+ 48 0
+ 686 0
= 36066 1
add0 48
law 36068
subst 36067 48 0 3314 36069
mulS 0 1
law 36071
subst 36064 36065 0 36070 36072
intro 36073
gen 36074
mp 36059 36062 36075
mp 50 36055 36076
intro 36077
= 123 25
imp 36079 18765
= 138 8
imp 36081 31056
all 36082
spec 40 17 3314
spec 36083 5 36084
spec 36080 1 36085
= 634 1
spec 14 5 6303
subst 36087 13 8 36088 3314
subst 32313 42 8 36089 31712
mp 36 36086 36090
intro 36091
gen 36092
gen 36093
gen 36094
mp 47 36078 36095
intro 36096
+ 17 203
= 36098 34941
imp 36099 37
imp 38 36100
all 36101
= 6339 6337
imp 36103 114
ind 38
subst 35645 6337 1 6343 3314
subst 424 6339 1 36106 32424
intro 36107
mp 36104 36105 36108
= 34987 9
inj 25 8
law 36111
+ 122 6
= 36113 1
subst 36114 34941 9 35885 3314
= 1 36113
addS 17 1
law 36117
refl 36098
law 36119
subst 36116 36098 34987 36118 36120
subst 34990 36098 9 36115 36121
mp 36110 36112 36122
mp 36 3314 36123
intro 36124
intro 36125
gen 36126
mp 36102 36109 36127
gen 36128
gen 36129
mp 41 36097 36130
intro 36131
+ 122 18
= 36133 1
+ 607 5
= 36135 1
+ 15228 1
= 624 15231
spec 15657 17 15658
spec 36138 1 36139
= 36135 13
refl 19
law 36142
subst 36141 18 15228 15238 36143
subst 36136 36137 31 36140 36144
= 1 36135
+ 607 1
= 36147 15230
spec 6923 5 6924
spec 36148 1 36149
subst 36146 19 20 36150 36143
subst 36134 19 31 36145 36151
gen 36152
gen 36153
gen 36154
mp 35 36132 36155
intro 36156
+ 17 13
+ 145 17
= 1 36159
spec 6923 1 6924
spec 15656 5 36161
refl 26
law 36163
subst 36160 26 36158 36162 36164
= 36133 123
refl 20
law 36167
subst 36166 8 13 16605 36168
subst 36134 36158 26 36165 36169
subst 36136 20 26 36170 36150
gen 36171
gen 36172
gen 36173
mp 30 36157 36174
intro 36175
+ 18 203
+ 17 34941
= 36177 36178
imp 21 36179
all 36180
+ 8 0
+ 5 6337
= 36182 36183
ind 21
+ 18 0
= 36186 1
= 18 25
= 1 6339
refl 6337
law 36190
subst 36189 6337 1 6343 36191
subst 36188 1 6337 36192 32426
add0 8
law 36194
subst 36187 8 36183 36193 36195
mp 36184 36185 36196
+ 607 6
= 36198 1
s 19
s 36135
= 36201 1
s 20
s 36133
= 36204 1
+ 17 9
+ 122 35838
= 36207 123
= 1 34955
subst 36209 34941 9 35885 34964
refl 36206
law 36211
subst 36208 9 34941 36210 36212
= 1 36207
addS 17 8
law 36215
subst 36214 36206 36203 36216 36212
subst 36205 36206 36178 36213 36217
= 36201 203
refl 36200
law 36220
subst 36219 19 20 3314 36221
subst 36202 36203 36178 36218 36222
addS 18 1
law 36224
subst 36199 36200 36178 36223 36225
intro 36226
gen 36227
mp 36181 36197 36228
gen 36229
gen 36230
mp 24 36176 36231
intro 36232
= 34941 26226
imp 14 36234
all 36235
= 6337 2
ind 14
= 1 32965
refl 2
law 36240
subst 36239 2 1 33457 36241
subst 35643 1 2 36242 6343
mp 36237 36238 36243
= 35838 1
s 13
= 1 26229
spec 11 1 3314
spec 10 5 36248
subst 36247 26226 36246 36249 26254
= 35838 203
refl 9
law 36252
subst 36251 8 13 3314 36253
subst 36245 36246 26226 36250 36254
subst 34956 9 26226 36255 35885
intro 36256
gen 36257
mp 36236 36244 36258
gen 36259
mp 16 36233 36260
intro 36261
+ 6 203
s 34941
= 36263 36264
imp 10 36265
all 36266
+ 203 0
= 36268 6338
ind 10
+ 6 0
= 36271 1
subst 14235 1 6337 36192 5221
add0 203
law 36274
subst 36272 203 6338 36273 36275
mp 36269 36270 36276
+ 178 6
= 36278 1
s 7
s 26232
= 36281 1
s 9
s 35838
= 36284 203
refl 36283
law 36286
subst 36285 9 34941 36210 36287
= 36281 203
refl 36280
law 36290
subst 36289 7 9 3314 36291
subst 36282 36283 36264 36288 36292
addS 6 1
law 36294
subst 36279 36280 36264 36293 36295
intro 36296
gen 36297
mp 36267 36277 36298
gen 36299
mp 12 36262 36300
intro 36301
+ 0 203
= 36303 203
imp 3 36304
all 36305
= 5774 0
ind 3
mp 36307 36308 5779
+ 0 6
= 36310 1
s 2
s 32965
= 36313 203
refl 36312
law 36315
subst 36314 2 1 3314 36316
addS 0 1
law 36318
subst 36311 36312 203 36317 36319
intro 36320
gen 36321
mp 36306 36309 36322
mp 4 36302 36323"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((n0 = (Nat.succ (n2 + n2))) → ((((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((∀ n10 : Nat, (((((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = (n1 * (Nat.succ n8))) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n10) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((n0 = (Nat.succ (Nat.succ n1))) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False))) → (((((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → False) → (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((n0 = (Nat.succ (n2 + n2))) → (((∃ n6 : Nat, ((n0 * n6) = n1)) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ (((∃ n10 : Nat, ((((n0 = 0) → (n10 = (n1 * (Nat.succ n8)))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = (n1 * (Nat.succ n8))))))) ∧ (∃ n11 : Nat, (((Nat.succ n2) + n11) = n10)))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (n2 + n2))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (n2 + n2)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n0 * n6)) = (n5 + (n0 * n7))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((n0 = (Nat.succ (Nat.succ n1))) → (((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4)))))) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0))))))) ∧ (((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ 0)) = n0))))) → False) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ 0))) = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) + (Nat.succ (Nat.succ (Nat.succ 0)))) = n0)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + (n0 * n3)) = (n1 + (n0 * n4))))))))))))))) :=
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
