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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
= 11 0
imp 27 7
= 3 0
imp 29 7
v n7
+ 31 3
= 32 1
imp 33 7
all 34
imp 35 7
= 5 0
imp 36 37
v n5
* 39 13
= 40 0
imp 41 37
* 1 11
s 43
= 4 44
imp 45 7
all 46
imp 47 7
v n2
* 3 44
+ 50 1
= 49 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 48 56
imp 57 7
s 49
+ 59 3
v n9
= 60 61
imp 62 7
all 63
imp 64 7
s 11
+ 66 3
* 59 5
s 68
= 67 69
imp 70 7
all 71
imp 72 7
* 3 69
+ 74 11
= 13 75
imp 76 7
all 77
imp 78 7
imp 79 7
imp 73 80
imp 81 7
v n12
* 11 83
s 84
+ 85 3
s 59
* 87 5
s 88
= 86 89
imp 90 7
all 91
imp 92 7
* 3 89
+ 94 84
= 13 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 93 100
imp 101 7
imp 82 102
imp 65 103
all 104
all 105
s 5
+ 107 3
s 31
* 109 11
s 110
= 108 111
imp 112 7
all 113
imp 114 7
* 3 111
+ 116 5
= 49 117
imp 118 7
all 119
imp 120 7
imp 121 7
imp 115 122
imp 123 7
imp 124 7
imp 106 125
imp 126 7
imp 127 7
imp 58 128
imp 129 7
imp 130 7
all 131
imp 132 7
imp 133 7
all 134
imp 135 7
* 3 11
v n6
* 138 39
= 137 139
imp 140 7
imp 136 141
imp 142 7
imp 143 7
all 144
imp 145 7
= 4 31
imp 147 7
all 148
imp 149 7
imp 41 7
* 31 3
= 152 11
imp 153 7
all 154
imp 155 7
imp 156 7
imp 151 157
imp 150 158
imp 159 7
imp 146 160
imp 161 7
imp 162 7
imp 42 163
imp 164 7
imp 165 7
imp 38 166
imp 167 7
imp 168 7
all 169
imp 170 7
= 49 0
imp 36 172
= 39 0
imp 174 172
v n8
= 60 176
imp 177 7
all 178
imp 179 7
imp 180 103
all 181
all 182
s 138
* 184 11
s 185
= 108 186
imp 187 7
all 188
imp 189 7
* 3 186
+ 191 5
= 49 192
imp 193 7
all 194
imp 195 7
imp 196 7
imp 190 197
imp 198 7
imp 199 7
imp 183 200
imp 201 7
imp 202 7
imp 58 203
imp 204 7
imp 205 7
all 206
imp 207 7
imp 208 7
all 209
imp 210 7
= 137 138
imp 212 7
imp 211 213
imp 214 7
imp 215 7
all 216
imp 217 7
imp 174 7
imp 219 157
imp 150 220
imp 221 7
imp 218 222
imp 223 7
imp 224 7
imp 175 225
imp 226 7
imp 227 7
imp 173 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 36 27
= 13 0
imp 235 27
= 60 31
imp 237 7
all 238
imp 239 7
imp 240 103
all 241
all 242
s 39
* 244 11
s 245
= 108 246
imp 247 7
all 248
imp 249 7
* 3 246
+ 251 5
= 49 252
imp 253 7
all 254
imp 255 7
imp 256 7
imp 250 257
imp 258 7
imp 259 7
imp 243 260
imp 261 7
imp 262 7
imp 58 263
imp 264 7
imp 265 7
all 266
imp 267 7
imp 268 7
all 269
imp 270 7
= 137 39
imp 272 7
imp 271 273
imp 274 7
imp 275 7
all 276
imp 277 7
imp 235 7
imp 279 157
imp 150 280
imp 281 7
imp 278 282
imp 283 7
imp 284 7
imp 236 285
imp 286 7
imp 287 7
imp 234 288
imp 289 7
imp 290 7
all 291
imp 292 7
+ 11 3
= 49 294
imp 293 295
imp 233 296
imp 171 297
all 298
all 299
all 300
imp 30 301
imp 28 302
imp 26 303
all 304
all 305
all 306
+ 39 3
= 308 1
imp 309 7
all 310
imp 311 7
imp 312 172
imp 37 172
v n10
* 11 315
s 316
+ 317 3
= 318 89
imp 319 7
all 320
imp 321 7
+ 94 316
= 13 323
imp 324 7
all 325
imp 326 7
imp 327 7
imp 322 328
imp 329 7
imp 82 330
imp 180 331
all 332
all 333
imp 334 200
imp 335 7
imp 336 7
imp 58 337
imp 338 7
imp 339 7
all 340
imp 341 7
imp 342 7
all 343
imp 344 7
= 137 13
imp 346 7
imp 345 347
imp 348 7
imp 349 7
all 350
imp 351 7
= 4 39
imp 353 7
all 354
imp 355 7
imp 37 7
* 39 3
= 358 11
imp 359 7
all 360
imp 361 7
imp 362 7
imp 357 363
imp 356 364
imp 365 7
imp 352 366
imp 367 7
imp 368 7
imp 314 369
imp 370 7
imp 371 7
imp 313 372
imp 373 7
imp 374 7
all 375
imp 376 7
imp 312 27
imp 37 27
imp 240 331
all 380
all 381
imp 382 260
imp 383 7
imp 384 7
imp 58 385
imp 386 7
imp 387 7
all 388
imp 389 7
imp 390 7
all 391
imp 392 7
imp 393 347
imp 394 7
imp 395 7
all 396
imp 397 7
imp 398 366
imp 399 7
imp 400 7
imp 379 401
imp 402 7
imp 403 7
imp 378 404
imp 405 7
imp 406 7
all 407
imp 408 7
= 11 3
imp 409 410
imp 377 411
all 412
all 413
all 414
all 415
= 60 138
imp 417 7
all 418
imp 419 7
* 11 31
s 421
+ 422 3
= 423 89
imp 424 7
all 425
imp 426 7
+ 94 421
= 13 428
imp 429 7
all 430
imp 431 7
imp 432 7
imp 427 433
imp 434 7
imp 82 435
imp 420 436
all 437
all 438
s 13
* 440 11
s 441
= 108 442
imp 443 7
all 444
imp 445 7
* 3 442
+ 447 5
= 49 448
imp 449 7
all 450
imp 451 7
imp 452 7
imp 446 453
imp 454 7
imp 455 7
imp 439 456
imp 457 7
imp 458 7
imp 58 459
imp 460 7
imp 461 7
all 462
imp 463 7
imp 464 7
all 465
imp 466 7
imp 467 7
all 468
imp 469 7
all 470
all 471
* 11 61
s 473
+ 474 3
= 475 89
imp 476 7
all 477
imp 478 7
+ 94 473
= 13 480
imp 481 7
all 482
imp 483 7
imp 484 7
imp 479 485
imp 486 7
imp 82 487
imp 420 488
all 489
all 490
imp 491 456
imp 492 7
imp 493 7
imp 58 494
imp 495 7
imp 496 7
all 497
imp 498 7
imp 499 7
all 500
imp 501 7
+ 176 138
= 60 503
imp 504 7
all 505
imp 506 7
imp 507 488
all 508
all 509
* 39 5
s 511
+ 512 3
+ 138 13
s 514
* 515 11
s 516
= 513 517
imp 518 7
all 519
imp 520 7
* 3 517
+ 522 511
= 49 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
imp 530 7
imp 510 531
imp 532 7
imp 533 7
imp 58 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 502 542
all 543
all 544
imp 467 545
all 546
all 547
all 548
= 12 39
imp 550 7
all 551
imp 552 7
imp 17 18
imp 553 554
all 555
= 12 5
imp 557 7
all 558
imp 559 7
= 12 49
imp 561 7
all 562
imp 563 7
imp 564 18
imp 560 565
all 566
* 5 3
* 11 49
= 568 569
= 5 11
= 49 3
imp 572 7
imp 571 573
imp 574 7
imp 570 575
imp 567 576
imp 556 577
all 578
all 579
all 580
all 581
imp 582 7
imp 549 583
imp 584 7
imp 585 7
imp 472 586
imp 587 7
imp 588 7
imp 416 589
imp 590 7
imp 591 7
imp 307 592
imp 593 7"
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
imp 1609 89
all 1619
imp 1620 89
= 1 17
imp 1621 1622
all 1623
imp 1444 1624
all 1625
all 1626
all 1627
all 1628
imp 231 89
all 1630
imp 1631 89
imp 1632 206
all 1633
imp 371 371
imp 102 1635
all 1636
imp 1637 89
imp 92 1638
imp 1639 89
imp 1640 89
imp 102 1641
imp 1642 89
all 1643
+ 69 1
= 1645 127
imp 1646 89
imp 510 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 332 1655
all 1656
all 1657
= 1 127
imp 1233 1659
+ 341 5
= 1661 142
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 510 1666
imp 1667 89
imp 580 1668
imp 1669 89
imp 1660 1670
imp 1671 89
imp 1649 1672
all 1673
all 1674
all 1675
all 1676
imp 1415 1622
+ 70 5
= 1679 127
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 466 1684
imp 1685 89
imp 328 1686
imp 1687 89
imp 1678 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
all 1693
all 1694
imp 503 371
imp 584 1696
all 1697
imp 1698 89
imp 371 1699
imp 1700 89
imp 1701 89
imp 503 1702
imp 1703 89
imp 584 371
imp 503 1705
all 1706
imp 1707 89
imp 503 1708
imp 1709 89
imp 1710 89
imp 371 1711
imp 1712 89
imp 1704 1713
all 1714
all 1715
all 1716
= 341 18
imp 1718 89
all 1719
imp 1720 89
imp 1721 931
imp 345 1722
all 1723
all 1724
all 1725
imp 1721 345
imp 931 1727
all 1728
all 1729
all 1730
+ 17 163
+ 0 341
= 1732 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 927
all 1741
all 1742
* 282 5
+ 142 1744
+ 127 1283
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
+ 127 1744
+ 17 1283
= 1754 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1745 1755
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1762 1769
imp 1753 1770
all 1771
all 1772
all 1773
all 1774
* 142 5
+ 127 1776
+ 17 1428
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 17 1776
+ 127 1428
= 1786 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1785 1794
all 1795
all 1796
all 1797
= 1428 127
imp 1799 89
all 1800
imp 1801 89
imp 1785 1762
imp 1802 1803
all 1804
all 1805
all 1806
all 1807
imp 927 1740
all 1809
all 1810
imp 455 371
imp 584 1812
all 1813
imp 1814 89
imp 584 1815
imp 1816 89
imp 1817 89
imp 503 1818
imp 1819 89
imp 503 1812
all 1821
imp 1822 89
imp 584 1823
imp 1824 89
imp 1825 89
imp 371 1826
imp 1827 89
imp 1820 1828
imp 1753 1829
all 1830
all 1831
all 1832
all 1833
= 7 142
imp 1835 89
all 1836
imp 1837 89
+ 436 1
= 1839 142
imp 1840 89
imp 1838 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 580 1846
imp 1847 89
imp 1417 1848
imp 1849 89
imp 1649 1850
all 1851
all 1852
all 1853
all 1854
imp 1415 206
imp 328 1652
imp 1857 89
imp 1856 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
all 1863
all 1864
= 752 282
imp 1866 89
all 1867
imp 1868 89
* 142 127
+ 1870 17
= 1871 282
imp 1872 89
imp 1869 1873
imp 1874 89
= 7 282
imp 1876 89
all 1877
imp 1878 89
+ 1776 1
= 1880 282
imp 1881 89
imp 1879 1882
imp 1883 89
= 17 1
imp 1885 89
imp 1610 1886
imp 1887 89
imp 1884 1888
imp 1875 1889
all 1890
all 1891
all 1892
all 1893
all 1894
all 1895
imp 1672 1649
imp 1850 1897
imp 580 1898
all 1899
all 1900
all 1901
all 1902
imp 1672 1646
imp 1850 1904
all 1905
all 1906
all 1907
all 1908
+ 142 341
= 1732 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1690 1917
all 1918
all 1919
all 1920
= 5 17
imp 1350 1922
= 184 142
imp 1924 89
all 1925
imp 1926 89
+ 1428 17
= 1928 127
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 447 1935
imp 1936 89
imp 1923 1937
imp 1938 89
imp 455 1705
all 1940
imp 1941 89
imp 503 1942
imp 1943 89
imp 1944 89
imp 584 1945
imp 1946 89
imp 1828 1947
imp 1939 1948
all 1949
all 1950
all 1951
all 1952
imp 1704 89
all 1954
imp 1955 89
imp 462 1956
all 1957
all 1958
all 1959
all 1956
all 1961
imp 927 1239
all 1963
all 1964
all 1965
= 341 282
imp 1967 89
all 1968
imp 1969 89
= 341 142
imp 1971 89
all 1972
imp 1973 89
= 59 599
imp 1975 89
all 1976
imp 1977 89
imp 455 584
imp 1978 1979
all 1980
imp 1981 89
imp 1974 1982
imp 1983 89
imp 1984 89
imp 1970 1985
imp 1986 89
* 17 282
= 59 1988
imp 1989 89
all 1990
imp 1991 89
* 17 142
= 59 1993
imp 1994 89
all 1995
imp 1996 89
* 17 127
= 59 1998
imp 1999 89
all 2000
imp 2001 89
imp 1997 2002
imp 1992 2003
imp 1987 2004
all 2005
all 2006
all 2007
all 2008
all 2009
imp 119 927
all 2011
all 2012
imp 371 980
imp 503 2014
all 2015
= 55 17
imp 2017 89
all 2018
imp 2019 89
= 59 51
imp 2021 89
all 2022
imp 2023 89
imp 371 2024
imp 503 2025
all 2026
imp 2027 89
imp 97 2028
imp 2029 89
imp 2030 89
imp 2020 2031
imp 2032 89
imp 2016 2033
all 2034
all 2035
imp 503 980
imp 371 2037
all 2038
= 59 436
imp 2040 89
all 2041
imp 2042 89
imp 2043 503
imp 503 2043
imp 2045 89
imp 2044 2046
imp 2047 89
imp 2039 2048
all 2049
all 2050
all 2051
imp 584 980
imp 371 2053
all 2054
imp 2043 371
imp 371 2043
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2055 2060
all 2061
all 2062
all 2063
imp 980 89
imp 2065 1659
imp 584 2066
all 2067
imp 2068 89
imp 1480 2069
imp 2070 89
imp 345 89
imp 349 89
imp 1482 2073
imp 2072 2074
imp 2071 2075
all 2076
all 2077
all 2078
= 247 606
imp 2080 89
all 2081
imp 2082 89
= 59 777
imp 2084 89
all 2085
imp 2086 89
= 1 606
imp 2065 2088
imp 2087 2089
all 2090
imp 2091 89
imp 2083 2092
imp 2093 89
= 282 0
imp 2095 89
+ 606 1
= 2097 51
imp 2098 89
all 2099
imp 2100 89
imp 2101 1350
imp 2095 1350
v n12
* 5 2104
s 2105
+ 2106 1
= 2107 288
imp 2108 89
all 2109
imp 2110 89
+ 293 2105
= 142 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 281 2119
imp 1292 2120
all 2121
all 2122
imp 2123 1312
imp 2124 89
imp 2125 89
imp 262 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 1379 599
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
* 606 1
= 2142 17
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2096 2147
imp 2083 2148
imp 2149 89
imp 2141 2150
imp 2151 89
imp 2152 89
imp 2103 2153
imp 2154 89
imp 2155 89
imp 2102 2156
imp 2157 89
imp 2101 1233
imp 1509 1233
imp 1180 2120
all 2161
all 2162
imp 2163 1367
imp 2164 89
imp 2165 89
imp 262 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1588
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 2142 5
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 1553 2184
imp 2083 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2160 2190
imp 2191 89
imp 2192 89
imp 2159 2193
imp 2194 89
+ 127 17
= 2196 0
imp 2101 2197
* 282 142
= 2199 0
imp 2200 2197
+ 810 777
= 184 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 2120
all 2207
all 2208
+ 606 599
s 2210
* 2211 5
s 2212
= 752 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 127
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2209 2227
imp 2228 89
imp 2229 89
imp 262 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
* 1 69
* 599 282
= 2239 2240
imp 2241 89
imp 2238 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2200 89
= 2142 69
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2248 2253
imp 2083 2254
imp 2255 89
imp 2247 2256
imp 2257 89
imp 2258 89
imp 2201 2259
imp 2260 89
imp 2261 89
imp 2198 2262
imp 2263 89
imp 2195 2264
imp 2158 2265
imp 1553 2266
imp 2096 2267
imp 2094 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
imp 1415 89
imp 2200 1350
= 64 2240
imp 2279 89
imp 2134 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2248 2184
imp 2083 2286
imp 2287 89
imp 2285 2288
imp 2289 89
imp 2290 89
imp 2278 2291
imp 2292 89
imp 2293 89
imp 2102 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2095 1233
= 64 599
imp 2301 89
imp 2174 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2096 2184
imp 2083 2308
imp 2309 89
imp 2307 2310
imp 2311 89
imp 2312 89
imp 2300 2313
imp 2314 89
imp 2315 89
imp 2159 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2101 1415
imp 1011 2120
all 2323
all 2324
imp 2325 1046
imp 2326 89
imp 2327 89
imp 262 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 1588
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 2187
imp 2342 89
imp 2343 89
imp 1572 2344
imp 2345 89
imp 2346 89
imp 2322 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
= 17 8
imp 2352 2353
imp 2321 2354
imp 2299 2355
all 2356
all 2357
all 2358
imp 207 2359
imp 2277 2360
imp 2071 2361
all 2362
all 2363
all 2364
= 64 142
imp 2366 89
imp 1378 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 1387 1288
imp 1248 2373
imp 2374 89
imp 2372 2375
imp 2376 89
imp 2377 89
imp 1351 2378
imp 2379 89
imp 2380 89
imp 1349 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 1348 1415
imp 1350 1415
imp 1279 2367
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 2375
imp 2394 89
imp 2395 89
imp 2388 2396
imp 2397 89
imp 2398 89
imp 2387 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 119
imp 2386 2405
all 2406
all 2407
all 2408
all 2409
imp 207 123
imp 927 2411
all 2412
all 2413
= 48 5
imp 2415 89
all 2416
imp 2417 89
imp 2418 206
all 2419
imp 371 119
imp 927 2421
all 2422
all 2423
imp 455 2053
all 2425
= 163 70
imp 2427 1432
imp 2426 2428
all 2429
all 2430
all 2431
all 2432
imp 2016 2039
all 2434
all 2435
= 127 1
imp 2427 2437
imp 2016 2438
imp 2426 2439
all 2440
all 2441
all 2442
all 2443
* 5 17
= 341 2445
imp 2446 1888
imp 2016 2447
imp 2426 2448
all 2449
all 2450
all 2451
all 2452
imp 2453 89
imp 1176 2454
imp 2455 89
imp 2456 89
imp 923 2457
imp 2458 89
imp 2459 89
imp 2410 2460
imp 2461 89
hyp
mp 2365 2463 2463
mp 2410 2463 2463
mp 923 2463 2463
mp 1176 2463 2463
mp 2453 2467 2463
intro 2468
mp 2456 2466 2469
intro 2470
mp 2459 2465 2471
intro 2472
mp 2462 2464 2473
intro 2474
intro 2475
imp 455 980
imp 1978 2477
all 2478
= 1776 341
= 142 1
imp 2480 2481
imp 2016 2482
imp 2479 2483
= 59 606
imp 2485 89
all 2486
imp 2487 89
imp 1978 980
imp 2488 2489
all 2490
= 1744 1428
= 282 1
imp 2492 2493
imp 2016 2494
imp 2491 2495
all 2496
imp 2087 2053
all 2498
* 599 5
= 2500 70
= 599 1
imp 2501 2502
imp 2016 2503
imp 2499 2504
all 2505
all 2506
spec 2443 127 2463
spec 2507 17 2508
spec 2497 1 2509
spec 2484 5 2510
mp 2426 2511 2463
imp 584 2014
all 2513
imp 2514 2055
spec 2435 5 2463
spec 2515 1 2516
mp 2016 2517 2463
mp 2039 2512 2518
= 1776 1
= 1 436
= 341 1058
spec 66 17 2463
spec 2522 5 2523
refl 69
law 2525
subst 2521 69 2445 2524 2526
subst 2520 2445 69 2527 2463
mp 346 2519 2528
mp 1610 2463 2529
= 69 341
imp 584 2477
all 2532
imp 455 2489
all 2534
= 436 1428
imp 2536 2437
imp 2514 2537
imp 2535 2538
imp 2488 980
imp 1978 2540
all 2541
= 1776 1283
imp 2543 2481
imp 2016 2544
imp 2542 2545
all 2546
imp 2488 2053
all 2548
= 1744 70
imp 2550 2493
imp 2016 2551
imp 2549 2552
all 2553
all 2554
spec 2443 17 2463
spec 2555 127 2556
spec 2547 5 2557
spec 2539 1 2558
imp 1978 2014
all 2560
imp 371 2489
all 2562
imp 2561 2563
spec 2435 127 2463
spec 2564 17 2565
mp 2426 2566 2463
mp 2533 2559 2567
mp 2016 2568 2463
= 436 1
= 1998 1
refl 341
law 2572
= 1 1776
subst 2574 341 2445 2463 2573
subst 2571 341 341 2573 2575
subst 2570 2445 341 2576 2524
mp 2531 2569 2577
mp 1885 2530 2578
intro 2579
intro 2580
intro 2581
intro 2582
gen 2583
gen 2584
gen 2585
gen 2586
mp 2453 2476 2587
intro 2588
imp 455 2481
imp 1287 2590
spec 2423 127 2463
spec 2591 1 2592
= 161 341
imp 2594 1287
imp 2479 2595
imp 2492 1597
imp 2491 2597
all 2598
imp 2501 2183
imp 2499 2600
all 2601
all 2602
spec 2432 127 2463
spec 2603 17 2604
spec 2599 5 2605
spec 2596 1 2606
mp 2426 2607 2463
mp 2427 2608 2463
mp 1432 2593 2609
* 5 127
= 1379 2611
imp 503 2053
all 2613
= 2611 70
imp 2615 927
imp 2614 2616
imp 2531 931
imp 2533 2618
all 2619
spec 2432 1 2463
spec 2431 5 2621
spec 2620 17 2622
spec 2617 127 2623
mp 2039 2624 2518
= 2611 1
= 163 1
* 1 142
= 1428 2628
spec 66 127 2463
spec 2629 5 2630
= 1 161
refl 163
law 2633
subst 2632 163 70 2463 2634
subst 2627 163 2611 2631 2635
= 1 163
spec 2522 1 2523
refl 70
law 2639
subst 2637 70 1379 2638 2640
subst 2626 70 2611 2636 2641
mp 2612 2625 2642
mp 584 2610 2643
intro 2644
intro 2645
intro 2646
gen 2647
gen 2648
gen 2649
gen 2650
mp 2444 2589 2651
intro 2652
imp 584 2037
spec 2654 1 2463
mp 503 2655 2463
mp 371 2656 2463
intro 2657
intro 2658
gen 2659
intro 2660
gen 2661
gen 2662
mp 2436 2653 2663
intro 2664
= 1428 2611
imp 2666 89
all 2667
imp 2668 89
imp 2669 1432
imp 1432 2669
imp 2671 89
imp 2670 2672
imp 371 2477
all 2674
imp 1997 371
imp 371 1997
imp 2677 89
imp 2676 2678
imp 2679 89
imp 2675 2680
spec 2051 1 2463
spec 2050 17 2682
spec 2681 127 2683
mp 2426 2684 2463
mp 2670 2463 2463
intro 2686
intro 2687
mp 2673 2685 2688
intro 2689
dne 2690
= 163 1379
spec 2667 5 2463
= 161 1
subst 2694 70 1379 2638 2463
mp 2692 2693 2695
intro 2696
mp 2669 2691 2697
intro 2698
intro 2699
gen 2700
gen 2701
gen 2702
gen 2703
mp 2433 2665 2704
intro 2705
imp 367 1885
imp 136 2707
spec 229 5 2463
spec 2708 1 2709
imp 207 136
imp 931 2711
spec 2413 5 2463
spec 2712 1 2713
mp 927 2714 2463
mp 207 2715 2463
mp 123 2710 2716
spec 2413 1 2463
spec 2412 5 2718
mp 371 2719 2463
mp 2277 2720 2463
mp 219 2717 2721
mp 119 2463 2722
intro 2723
= 1 5
refl 5
law 2726
subst 1622 5 0 2463 2727
subst 119 0 5 2728 2463
intro 2729
= 48 17
imp 2731 89
all 2732
imp 2733 89
spec 2419 5 2463
subst 503 1 0 2463 2463
mp 2734 2735 2736
mp 1415 2730 2737
refl 1
law 2739
subst 2725 1 5 2738 2740
mp 119 2463 2741
intro 2742
mp 207 2724 2743
intro 2744
dne 2745
mp 119 2463 2746
intro 2747
subst 2725 1 0 2463 2740
subst 1885 0 1 2749 2463
intro 2750
spec 2419 1 2463
subst 371 5 0 2463 2463
mp 2418 2752 2753
mp 206 2751 2754
mp 119 2463 2755
intro 2756
mp 2277 2748 2757
intro 2758
dne 2759
intro 2760
intro 2761
gen 2762
gen 2763
mp 2424 2706 2764
intro 2765
spec 49 1 2463
* 0 5
= 1 2768
refl 48
law 2770
subst 2769 48 5 2463 2771
subst 1885 48 0 2767 2772
mp 1415 2463 2773
intro 2774
gen 2775
mp 2417 2463 2776
intro 2777
dne 2778
intro 2779
gen 2780
mp 2420 2766 2781
intro 2782
+ 163 1
= 2784 17
imp 2785 89
all 2786
imp 2787 89
= 128 163
imp 2789 89
all 2790
imp 2791 89
= 143 161
imp 2793 89
all 2794
imp 2795 89
= 162 5
imp 2797 89
all 2798
imp 2799 89
imp 2800 722
imp 2796 2801
= 1344 17
imp 2803 89
all 2804
imp 2805 89
= 1344 5
imp 2807 89
all 2808
imp 2809 89
imp 123 2810
imp 2806 2811
all 2812
spec 140 17 2463
spec 2813 70 2814
spec 2802 5 2815
= 143 1776
imp 2817 89
all 2818
imp 2819 89
imp 332 2820
spec 362 17 2463
spec 2821 1 2822
= 0 1
imp 2824 89
imp 2825 332
imp 112 2826
spec 225 0 2463
spec 2827 1 2828
spec 112 1 2463
mp 112 2829 2830
refl 0
law 2832
subst 206 0 1 2463 2833
mp 206 2463 2834
intro 2835
mp 2825 2831 2836
mp 332 2823 2837
mp 2792 2816 2838
imp 2627 2800
spec 125 70 2463
spec 2840 5 2841
mp 924 2842 2463
mp 2788 2839 2843
intro 2844
* 17 0
mul0 17
law 2847
= 163 341
subst 2849 1 0 2463 2640
subst 2627 2846 0 2848 2850
subst 2637 70 5 2463 2640
subst 1885 70 0 2851 2852
mp 1415 2463 2853
intro 2854
mp 207 2845 2855
mp 132 2463 2856
intro 2857
gen 2858
mp 926 2463 2859
intro 2860
dne 2861
intro 2862
intro 2863
gen 2864
gen 2865
mp 2414 2783 2866
intro 2867
imp 1507 1233
imp 1180 1527
all 2870
all 2871
imp 2872 1367
imp 2873 89
imp 2874 89
imp 262 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 1588
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 1601
imp 2889 89
imp 2890 89
imp 2160 2891
imp 2892 89
imp 2893 89
imp 2869 2894
imp 2895 89
imp 2896 89
all 2897
= 127 17
= 1379 282
imp 2900 89
imp 1541 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
= 1554 17
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1553 2911
imp 1552 2912
imp 2913 89
imp 2906 2914
imp 2915 89
imp 2916 89
imp 1510 2917
imp 2918 89
imp 2919 89
imp 1508 2920
imp 2921 89
imp 2101 1509
imp 2095 1509
= 184 1249
imp 2925 89
all 2926
imp 2927 89
imp 2928 2120
all 2929
all 2930
s 777
* 2932 5
s 2933
= 752 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 127
= 17 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
imp 2947 89
imp 2931 2948
imp 2949 89
imp 2950 89
imp 262 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
= 1058 599
imp 2960 89
imp 2959 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 2142 127
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2096 2971
imp 2083 2972
imp 2973 89
imp 2966 2974
imp 2975 89
imp 2976 89
imp 2924 2977
imp 2978 89
imp 2979 89
imp 2923 2980
imp 2981 89
imp 2134 2302
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 2310
imp 2988 89
imp 2989 89
imp 2103 2990
imp 2991 89
imp 2992 89
imp 2102 2993
imp 2994 89
= 142 127
imp 2995 2996
imp 2982 2997
+ 777 1
= 2999 51
imp 3000 89
all 3001
imp 3002 89
imp 3003 2095
= 599 0
imp 3005 2095
= 184 1511
imp 3007 89
all 3008
imp 3009 89
v n13
* 5 3011
s 3012
+ 3013 1
= 3014 288
imp 3015 89
all 3016
imp 3017 89
+ 293 3012
= 142 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 281 3026
imp 3010 3027
all 3028
all 3029
s 810
* 3031 5
s 3032
= 752 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 127
= 17 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
imp 3046 89
imp 3030 3047
imp 3048 89
imp 3049 89
imp 262 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
= 2628 606
imp 3059 89
imp 3058 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
= 247 777
imp 3066 89
all 3067
imp 3068 89
imp 3005 89
* 777 1
= 3071 142
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3069 3077
imp 3078 89
imp 3065 3079
imp 3080 89
imp 3081 89
imp 3006 3082
imp 3083 89
imp 3084 89
imp 3004 3085
imp 3086 89
imp 3003 1415
imp 3005 1415
imp 1011 3027
all 3090
all 3091
imp 3092 1046
imp 3093 89
imp 3094 89
imp 262 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
= 64 606
imp 3104 89
imp 3103 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
= 3071 5
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3070 3115
imp 3069 3116
imp 3117 89
imp 3110 3118
imp 3119 89
imp 3120 89
imp 3089 3121
imp 3122 89
imp 3123 89
imp 3088 3124
imp 3125 89
= 282 5
imp 3126 3127
imp 3087 3128
all 3129
+ 810 1
= 3131 51
imp 3132 89
all 3133
imp 3134 89
imp 3135 3005
= 606 0
imp 3137 3005
= 184 2104
imp 3139 89
all 3140
imp 3141 89
v n14
* 5 3143
s 3144
+ 3145 1
= 3146 288
imp 3147 89
all 3148
imp 3149 89
+ 293 3144
= 142 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 281 3158
imp 3142 3159
all 3160
all 3161
s 1249
* 3163 5
s 3164
= 752 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 127
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 89
imp 3162 3179
imp 3180 89
imp 3181 89
imp 262 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
= 1058 777
imp 3191 89
imp 3190 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 247 810
imp 3198 89
all 3199
imp 3200 89
imp 3137 89
* 810 1
= 3203 127
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3202 3208
imp 3201 3209
imp 3210 89
imp 3197 3211
imp 3212 89
imp 3213 89
imp 3138 3214
imp 3215 89
imp 3216 89
imp 3136 3217
imp 3218 89
imp 3135 1415
imp 3137 1415
imp 1011 3159
all 3222
all 3223
imp 3224 1046
imp 3225 89
imp 3226 89
imp 262 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
= 64 777
imp 3236 89
imp 3235 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 3203 5
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3202 3247
imp 3201 3248
imp 3249 89
imp 3242 3250
imp 3251 89
imp 3252 89
imp 3221 3253
imp 3254 89
imp 3255 89
imp 3220 3256
imp 3257 89
= 599 5
imp 3258 3259
imp 3219 3260
all 3261
all 3262
+ 1249 1
= 3264 51
imp 3265 89
all 3266
imp 3267 89
imp 3268 1350
= 777 0
imp 3270 1350
v n15
* 5 3272
s 3273
+ 3274 1
= 3275 288
imp 3276 89
all 3277
imp 3278 89
+ 293 3273
= 142 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 281 3287
imp 1292 3288
all 3289
all 3290
imp 3291 1312
imp 3292 89
imp 3293 89
imp 262 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
= 1058 810
imp 3303 89
imp 3302 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
= 247 1249
imp 3310 89
all 3311
imp 3312 89
imp 3270 89
* 1249 1
= 3315 127
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3313 3321
imp 3322 89
imp 3309 3323
imp 3324 89
imp 3325 89
imp 3271 3326
imp 3327 89
imp 3328 89
imp 3269 3329
imp 3330 89
imp 3268 1415
imp 3270 1415
imp 1011 3288
all 3334
all 3335
imp 3336 1046
imp 3337 89
imp 3338 89
imp 262 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
= 64 810
imp 3348 89
imp 3347 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 3315 5
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3314 3359
imp 3313 3360
imp 3361 89
imp 3354 3362
imp 3363 89
imp 3364 89
imp 3333 3365
imp 3366 89
imp 3367 89
imp 3332 3368
imp 3369 89
imp 3370 1610
imp 3331 3371
all 3372
all 3373
all 3374
+ 1511 1
= 3376 51
imp 3377 89
all 3378
imp 3379 89
imp 3380 1350
v n16
* 5 3382
s 3383
+ 3384 1
= 3385 288
imp 3386 89
all 3387
imp 3388 89
+ 293 3383
= 142 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3389 3395
imp 3396 89
imp 281 3397
imp 1292 3398
all 3399
all 3400
imp 3401 1312
imp 3402 89
imp 3403 89
imp 262 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 1543
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 247 1511
imp 3418 89
all 3419
imp 3420 89
* 1511 1
= 3422 127
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 1553 3427
imp 3421 3428
imp 3429 89
imp 3417 3430
imp 3431 89
imp 3432 89
imp 1510 3433
imp 3434 89
imp 3435 89
imp 3381 3436
imp 3437 89
imp 3380 1415
imp 1011 3398
all 3440
all 3441
imp 3442 1046
imp 3443 89
imp 3444 89
imp 262 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 1588
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 3422 5
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 1553 3463
imp 3421 3464
imp 3465 89
imp 3458 3466
imp 3467 89
imp 3468 89
imp 1572 3469
imp 3470 89
imp 3471 89
imp 3439 3472
imp 3473 89
imp 3474 1610
imp 3438 3475
all 3476
all 3477
all 3478
all 3479
spec 1617 282 2463
spec 3480 142 3481
spec 3375 127 3482
spec 3263 5 3483
spec 3130 17 3484
spec 2998 1 3485
mp 2922 3486 2463
mp 2896 3487 2463
mp 2899 2463 3488
intro 3489
gen 3490
mp 2898 2463 3491
intro 3492
dne 3493
mp 37 2463 3494
intro 3495
gen 3496
mp 2385 2463 3497
intro 3498
dne 3499
intro 3500
intro 3501
gen 3502
gen 3503
gen 3504
gen 3505
mp 2410 2868 3506
intro 3507
= 127 18
imp 3003 1233
imp 1180 3027
all 3511
all 3512
imp 3513 1367
imp 3514 89
imp 3515 89
imp 262 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 2302
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 2096 3115
imp 3069 3530
imp 3531 89
imp 3529 3532
imp 3533 89
imp 3534 89
imp 2300 3535
imp 3536 89
imp 3537 89
imp 3510 3538
imp 3539 89
imp 3540 89
all 3541
= 142 2196
imp 3135 2095
* 606 599
= 3545 0
imp 3546 2095
imp 3010 3159
all 3548
all 3549
imp 3550 3047
imp 3551 89
imp 3552 89
imp 262 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
* 777 606
= 64 3562
imp 3563 89
imp 3561 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3546 89
imp 3570 3247
imp 3201 3571
imp 3572 89
imp 3569 3573
imp 3574 89
imp 3575 89
imp 3547 3576
imp 3577 89
imp 3578 89
imp 3544 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
= 3562 0
imp 3585 1415
* 810 777
= 64 3587
imp 3588 89
imp 3347 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3585 89
imp 3595 3359
imp 3313 3596
imp 3597 89
imp 3594 3598
imp 3599 89
imp 3600 89
imp 3586 3601
imp 3602 89
imp 3603 89
imp 3332 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
+ 142 127
= 1 3610
imp 3609 3611
imp 3003 2197
= 2240 0
imp 3614 2197
imp 2206 3027
all 3616
all 3617
imp 3618 2227
imp 3619 89
imp 3620 89
imp 262 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
= 2239 3545
imp 3630 89
imp 3629 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3614 89
= 3071 69
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3637 3642
imp 3069 3643
imp 3644 89
imp 3636 3645
imp 3646 89
imp 3647 89
imp 3615 3648
imp 3649 89
imp 3650 89
imp 3613 3651
imp 3652 89
= 3610 0
imp 3135 3654
imp 3546 3654
+ 1249 810
= 184 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 3159
all 3662
all 3663
+ 777 606
s 3665
* 3666 5
s 3667
= 752 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 127
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
imp 3681 89
imp 3664 3682
imp 3683 89
imp 3684 89
imp 262 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 3564
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 3573
imp 3699 89
imp 3700 89
imp 3656 3701
imp 3702 89
imp 3703 89
imp 3655 3704
imp 3705 89
= 3587 0
imp 3707 1415
* 1249 810
= 64 3709
imp 3710 89
imp 3453 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3707 89
imp 3717 3463
imp 3421 3718
imp 3719 89
imp 3716 3720
imp 3721 89
imp 3722 89
imp 3708 3723
imp 3724 89
imp 3725 89
imp 3439 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
+ 282 142
= 1 3732
imp 3731 3733
all 3734
imp 3706 3735
+ 2104 1
= 3737 51
imp 3738 89
all 3739
imp 3740 89
imp 3741 1415
= 3709 0
imp 3743 1415
v n17
* 5 3745
s 3746
+ 3747 1
= 3748 288
imp 3749 89
all 3750
imp 3751 89
+ 293 3746
= 142 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3752 3758
imp 3759 89
imp 281 3760
imp 1011 3761
all 3762
all 3763
imp 3764 1046
imp 3765 89
imp 3766 89
imp 262 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
* 1511 1249
= 64 3776
imp 3777 89
imp 3775 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
= 247 2104
imp 3784 89
all 3785
imp 3786 89
imp 3743 89
* 2104 1
= 3789 5
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3787 3795
imp 3796 89
imp 3783 3797
imp 3798 89
imp 3799 89
imp 3744 3800
imp 3801 89
imp 3802 89
imp 3742 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 1622
all 3809
imp 3606 3810
all 3811
imp 3453 1418
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 1234 3463
imp 3421 3818
imp 3819 89
imp 3817 3820
imp 3821 89
imp 3822 89
imp 1417 3823
imp 3824 89
imp 3825 89
imp 3439 3826
imp 3827 89
+ 3011 1
= 3829 51
imp 3830 89
all 3831
imp 3832 89
imp 3833 1415
v n18
* 5 3835
s 3836
+ 3837 1
= 3838 288
imp 3839 89
all 3840
imp 3841 89
+ 293 3836
= 142 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 281 3850
imp 1011 3851
all 3852
all 3853
imp 3854 1046
imp 3855 89
imp 3856 89
imp 262 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 1588
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
= 247 3011
imp 3871 89
all 3872
imp 3873 89
* 3011 1
= 3875 5
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 1553 3880
imp 3874 3881
imp 3882 89
imp 3870 3883
imp 3884 89
imp 3885 89
imp 1572 3886
imp 3887 89
imp 3888 89
imp 3834 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 1622
all 3895
imp 3828 3896
all 3897
all 3898
spec 1628 606 2463
spec 3899 2240 3900
spec 3812 2196 3901
spec 3736 59 3902
imp 3003 1350
imp 3005 1350
imp 1292 3027
all 3906
all 3907
imp 3908 1312
imp 3909 89
imp 3910 89
imp 262 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
= 1379 606
imp 3920 89
imp 3919 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
= 3071 17
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3070 3931
imp 3069 3932
imp 3933 89
imp 3926 3934
imp 3935 89
imp 3936 89
imp 3905 3937
imp 3938 89
imp 3939 89
imp 3904 3940
imp 3941 89
= 59 810
imp 3943 89
all 3944
imp 3945 89
= 1 777
imp 2065 3947
imp 3946 3948
all 3949
imp 3950 89
imp 3069 3951
imp 3952 89
= 59 1249
imp 3954 89
all 3955
imp 3956 89
= 1 810
imp 2065 3958
imp 3957 3959
all 3960
imp 3961 89
imp 3201 3962
imp 3963 89
imp 3135 1509
imp 3137 1509
imp 2928 3159
all 3967
all 3968
imp 3969 2948
imp 3970 89
imp 3971 89
imp 262 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 3192
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 3211
imp 3986 89
imp 3987 89
imp 3966 3988
imp 3989 89
imp 3990 89
imp 3965 3991
imp 3992 89
imp 3135 1350
imp 1292 3159
all 3995
all 3996
imp 3997 1312
imp 3998 89
imp 3999 89
imp 262 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 3105
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3070 3247
imp 3201 4014
imp 4015 89
imp 4013 4016
imp 4017 89
imp 4018 89
imp 3905 4019
imp 4020 89
imp 4021 89
imp 3994 4022
imp 4023 89
* 1 163
= 4025 3562
imp 4026 89
imp 3693 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 3203 163
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 3570 4037
imp 3201 4038
imp 4039 89
imp 4032 4040
imp 4041 89
imp 4042 89
imp 3656 4043
imp 4044 89
imp 4045 89
imp 3655 4046
imp 4047 89
imp 4024 4048
imp 3993 4049
imp 3070 4050
imp 3202 4051
imp 3964 4052
= 59 1511
imp 4054 89
all 4055
imp 4056 89
= 1 1249
imp 2065 4058
imp 4057 4059
all 4060
imp 4061 89
imp 3313 4062
imp 4063 89
imp 3268 2095
imp 3270 2095
imp 3010 3288
all 4067
all 4068
imp 4069 3047
imp 4070 89
imp 4071 89
imp 262 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
= 1379 810
imp 4081 89
imp 4080 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
= 3315 17
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 3314 4092
imp 3313 4093
imp 4094 89
imp 4087 4095
imp 4096 89
imp 4097 89
imp 4066 4098
imp 4099 89
imp 4100 89
imp 4065 4101
imp 4102 89
imp 3268 1509
imp 2928 3288
all 4105
all 4106
imp 4107 2948
imp 4108 89
imp 4109 89
imp 262 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 3237
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 3202 3359
imp 3313 4124
imp 4125 89
imp 4123 4126
imp 4127 89
imp 4128 89
imp 3966 4129
imp 4130 89
imp 4131 89
imp 4104 4132
imp 4133 89
= 3732 0
imp 3268 4135
imp 3585 4135
+ 1511 1249
= 184 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 3288
all 4143
all 4144
s 2202
* 4146 5
s 4147
= 752 4148
imp 4149 89
all 4150
imp 4151 89
* 1 4148
+ 4153 127
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4152 4159
imp 4160 89
imp 4161 89
imp 4145 4162
imp 4163 89
imp 4164 89
imp 262 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 2239 3587
imp 4174 89
imp 4173 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 3315 69
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 3595 4185
imp 3313 4186
imp 4187 89
imp 4180 4188
imp 4189 89
imp 4190 89
imp 4137 4191
imp 4192 89
imp 4193 89
imp 4136 4194
imp 4195 89
imp 4134 4196
imp 4103 4197
imp 3202 4198
imp 3314 4199
imp 4064 4200
all 4201
= 59 2104
imp 4203 89
all 4204
imp 4205 89
= 1 1511
imp 2065 4207
imp 4206 4208
all 4209
imp 4210 89
imp 3421 4211
imp 4212 89
= 810 0
imp 4214 89
imp 3380 3005
imp 4214 3005
imp 3142 3398
all 4218
all 4219
imp 4220 3179
imp 4221 89
imp 4222 89
imp 262 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
= 1379 1249
imp 4232 89
imp 4231 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
= 3422 17
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4215 4243
imp 3421 4244
imp 4245 89
imp 4238 4246
imp 4247 89
imp 4248 89
imp 4217 4249
imp 4250 89
imp 4251 89
imp 4216 4252
imp 4253 89
imp 3380 1233
imp 3270 1233
imp 1180 3398
all 4257
all 4258
imp 4259 1367
imp 4260 89
imp 4261 89
imp 262 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 3349
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 3314 3463
imp 3421 4276
imp 4277 89
imp 4275 4278
imp 4279 89
imp 4280 89
imp 4256 4281
imp 4282 89
imp 4283 89
imp 4255 4284
imp 4285 89
+ 599 17
= 4287 0
imp 3380 4288
imp 3707 4288
+ 2104 777
= 184 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 3398
all 4296
all 4297
+ 1249 599
s 4299
* 4300 5
s 4301
= 752 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 127
= 17 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 89
imp 4298 4316
imp 4317 89
imp 4318 89
imp 262 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 2239 3709
imp 4328 89
imp 4327 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
= 3422 69
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 3717 4339
imp 3421 4340
imp 4341 89
imp 4334 4342
imp 4343 89
imp 4344 89
imp 4290 4345
imp 4346 89
imp 4347 89
imp 4289 4348
imp 4349 89
imp 4286 4350
imp 4254 4351
imp 3314 4352
imp 4215 4353
imp 4213 4354
all 4355
all 4356
= 59 3011
imp 4358 89
all 4359
imp 4360 89
= 1 2104
imp 2065 4362
imp 4361 4363
all 4364
imp 4365 89
imp 3787 4366
imp 4367 89
= 1249 0
imp 4369 89
imp 3741 1350
imp 4369 1350
imp 1292 3761
all 4373
all 4374
imp 4375 1312
imp 4376 89
imp 4377 89
imp 262 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
= 1379 1511
imp 4387 89
imp 4386 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
= 3789 17
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4370 4398
imp 3787 4399
imp 4400 89
imp 4393 4401
imp 4402 89
imp 4403 89
imp 4372 4404
imp 4405 89
imp 4406 89
imp 4371 4407
imp 4408 89
imp 3741 1233
imp 4214 1233
imp 1180 3761
all 4412
all 4413
imp 4414 1367
imp 4415 89
imp 4416 89
imp 262 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
= 64 1249
imp 4426 89
imp 4425 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4215 3794
imp 3787 4433
imp 4434 89
imp 4432 4435
imp 4436 89
imp 4437 89
imp 4411 4438
imp 4439 89
imp 4440 89
imp 4410 4441
imp 4442 89
imp 3741 2197
imp 3743 2197
imp 2206 3761
all 4446
all 4447
imp 4448 2227
imp 4449 89
imp 4450 89
imp 262 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 2239 3776
imp 4460 89
imp 4459 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
= 3789 69
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 3788 4471
imp 3787 4472
imp 4473 89
imp 4466 4474
imp 4475 89
imp 4476 89
imp 4445 4477
imp 4478 89
imp 4479 89
imp 4444 4480
imp 4481 89
imp 4443 4482
imp 4409 4483
imp 4215 4484
imp 4370 4485
imp 4368 4486
all 4487
all 4488
all 4489
= 59 3143
imp 4491 89
all 4492
imp 4493 89
= 1 3011
imp 2065 4495
imp 4494 4496
all 4497
imp 4498 89
imp 3874 4499
imp 4500 89
= 1511 0
imp 4502 89
imp 3833 1350
imp 4502 1350
imp 1292 3851
all 4506
all 4507
imp 4508 1312
imp 4509 89
imp 4510 89
imp 262 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
= 1379 2104
imp 4520 89
imp 4519 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
= 3875 17
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4503 4531
imp 3874 4532
imp 4533 89
imp 4526 4534
imp 4535 89
imp 4536 89
imp 4505 4537
imp 4538 89
imp 4539 89
imp 4504 4540
imp 4541 89
imp 3833 1233
imp 1180 3851
all 4544
all 4545
imp 4546 1367
imp 4547 89
imp 4548 89
imp 262 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 1588
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 3883
imp 4563 89
imp 4564 89
imp 2160 4565
imp 4566 89
imp 4567 89
imp 4543 4568
imp 4569 89
imp 3833 2197
* 1511 142
= 4572 0
imp 4573 2197
imp 2206 3851
all 4575
all 4576
imp 4577 2227
imp 4578 89
imp 4579 89
imp 262 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
* 2104 282
= 2239 4589
imp 4590 89
imp 4588 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4573 89
= 3875 69
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4597 4602
imp 3874 4603
imp 4604 89
imp 4596 4605
imp 4606 89
imp 4607 89
imp 4574 4608
imp 4609 89
imp 4610 89
imp 4571 4611
imp 4612 89
imp 4570 4613
imp 4542 4614
imp 1553 4615
imp 4503 4616
imp 4501 4617
all 4618
all 4619
all 4620
all 4621
= 247 3143
imp 4623 89
all 4624
imp 4625 89
= 59 3272
imp 4627 89
all 4628
imp 4629 89
= 1 3143
imp 2065 4631
imp 4630 4632
all 4633
imp 4634 89
imp 4626 4635
imp 4636 89
+ 3143 1
= 4638 51
imp 4639 89
all 4640
imp 4641 89
imp 4642 1350
v n19
* 5 4644
s 4645
+ 4646 1
= 4647 288
imp 4648 89
all 4649
imp 4650 89
+ 293 4645
= 142 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
imp 281 4659
imp 1292 4660
all 4661
all 4662
imp 4663 1312
imp 4664 89
imp 4665 89
imp 262 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 2136
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
* 3143 1
= 4680 17
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 2096 4685
imp 4626 4686
imp 4687 89
imp 4679 4688
imp 4689 89
imp 4690 89
imp 2103 4691
imp 4692 89
imp 4693 89
imp 4643 4694
imp 4695 89
imp 4642 1233
imp 1180 4660
all 4698
all 4699
imp 4700 1367
imp 4701 89
imp 4702 89
imp 262 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 1588
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
= 4680 5
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 1553 4721
imp 4626 4722
imp 4723 89
imp 4716 4724
imp 4725 89
imp 4726 89
imp 2160 4727
imp 4728 89
imp 4729 89
imp 4697 4730
imp 4731 89
imp 4642 2197
imp 2206 4660
all 4734
all 4735
imp 4736 2227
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
imp 4747 2242
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
= 4680 69
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 2248 4757
imp 4626 4758
imp 4759 89
imp 4752 4760
imp 4761 89
imp 4762 89
imp 2201 4763
imp 4764 89
imp 4765 89
imp 4733 4766
imp 4767 89
imp 4732 4768
imp 4696 4769
imp 1553 4770
imp 2096 4771
imp 4637 4772
all 4773
all 4774
all 4775
all 4776
all 4777
spec 2275 606 2463
spec 4778 599 4779
spec 4622 282 4780
spec 4490 127 4781
spec 4357 17 4782
spec 4202 5 4783
spec 4053 1 4784
mp 3953 4785 2463
mp 3070 4786 2463
mp 2096 4787 2463
mp 3942 4788 2463
mp 3540 4789 2463
mp 3653 3903 4790
spec 3612 142 4791
mp 3584 4792 2463
mp 3543 2463 4793
intro 4794
gen 4795
mp 3542 2463 4796
intro 4797
dne 4798
mp 3509 2463 4799
intro 4800
gen 4801
mp 2320 2463 4802
intro 4803
dne 4804
intro 4805
intro 4806
intro 4807
gen 4808
gen 4809
gen 4810
intro 4811
intro 4812
intro 4813
gen 4814
gen 4815
gen 4816
mp 2365 3508 4817
intro 4818
imp 3003 3654
imp 3614 3654
imp 3661 3027
all 4822
all 4823
imp 4824 3682
imp 4825 89
imp 4826 89
imp 262 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
* 1 436
= 4836 3545
imp 4837 89
imp 4835 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
= 3071 436
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 3637 4848
imp 3069 4849
imp 4850 89
imp 4843 4851
imp 4852 89
imp 4853 89
imp 4821 4854
imp 4855 89
imp 4856 89
imp 4820 4857
imp 4858 89
imp 3919 2136
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 2096 3931
imp 3069 4865
imp 4866 89
imp 4864 4867
imp 4868 89
imp 4869 89
imp 2103 4870
imp 4871 89
imp 4872 89
imp 3904 4873
imp 4874 89
imp 3135 4135
imp 3546 4135
imp 4142 3159
all 4878
all 4879
imp 4880 4162
imp 4881 89
imp 4882 89
imp 262 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
* 1 1870
= 4892 3562
imp 4893 89
imp 4891 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
= 3203 1870
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 3570 4904
imp 3201 4905
imp 4906 89
imp 4899 4907
imp 4908 89
imp 4909 89
imp 4877 4910
imp 4911 89
imp 4912 89
imp 4876 4913
imp 4914 89
= 247 51
imp 4916 89
all 4917
imp 4918 89
spec 196 51 2463
= 3264 5
imp 4921 89
all 4922
imp 4923 89
= 247 5
imp 4925 89
all 4926
imp 4927 89
imp 4924 4928
imp 3313 4929
= 247 17
imp 4931 89
all 4932
imp 4933 89
imp 123 4928
imp 4934 4935
all 4936
spec 140 246 2463
spec 4937 777 4938
spec 4930 51 4939
mp 3201 2463 2463
intro 4941
intro 4942
mp 3963 2463 4943
intro 4944
dne 4945
mp 3201 4940 4946
mp 3135 4947 2463
mp 4919 4920 4948
intro 4949
dne 4950
intro 4951
mp 4876 2463 4952
= 0 3545
= 319 3562
imp 4955 89
all 4956
imp 4957 89
imp 332 2825
spec 204 0 2463
spec 4959 3545 4960
= 319 606
imp 4962 89
all 4963
imp 4964 89
= 319 777
imp 4966 89
all 4967
imp 4968 89
= 319 810
imp 4970 89
all 4971
imp 4972 89
* 810 5
= 319 4974
imp 4975 89
all 4976
imp 4977 89
imp 332 4978
imp 4973 4979
spec 339 606 2463
spec 4980 599 4981
= 0 606
imp 4983 89
= 2 777
imp 4985 89
all 4986
imp 4987 89
spec 2827 606 2828
spec 112 606 2463
mp 4988 4989 4990
subst 206 0 606 2463 2833
mp 3137 2463 4992
intro 4993
mp 4984 4991 4994
mp 4969 4982 4995
= 0 599
imp 4997 89
= 2 606
imp 4999 89
all 5000
imp 5001 89
spec 2827 599 2828
spec 112 599 2463
mp 5002 5003 5004
subst 206 0 599 2463 2833
mp 3005 2463 5006
intro 5007
mp 4998 5005 5008
mp 4965 4996 5009
mp 4958 4961 5010
= 1 3562
refl 3545
law 5013
subst 5012 3545 0 2463 5014
mp 4954 5011 5015
intro 5016
mp 3546 5017 2463
intro 5018
dne 5019
intro 5020
mp 4877 2463 5021
s 1870
+ 5023 1
= 5024 3668
imp 5025 89
all 5026
imp 5027 89
+ 3673 1870
= 17 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
imp 5036 89
imp 4824 5037
imp 5038 89
imp 5039 89
imp 262 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
* 59 436
= 5049 3545
imp 5050 89
imp 5048 5051
imp 5052 89
spec 4897 59 2463
= 1140 4148
imp 5055 89
all 5056
imp 5057 89
+ 4153 1138
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
imp 5066 89
imp 4880 5067
imp 5068 89
imp 5069 89
imp 262 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 3980 5078
imp 770 3288
all 5080
all 5081
imp 5082 864
imp 5083 89
imp 5084 89
imp 262 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
+ 2104 599
= 184 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 3288
all 5099
all 5100
* 599 127
s 5102
+ 5103 1
+ 1249 142
s 5105
* 5106 5
s 5107
= 5104 5108
imp 5109 89
all 5110
imp 5111 89
* 1 5108
+ 5113 5102
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5112 5119
imp 5120 89
imp 5121 89
imp 5101 5122
imp 5123 89
imp 5124 89
imp 262 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5093 5133
all 5134
imp 2928 3027
all 5136
all 5137
= 649 2934
imp 5139 89
all 5140
imp 5141 89
+ 2939 142
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 5138 5151
imp 5152 89
imp 5153 89
imp 262 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 770 3398
all 5163
all 5164
imp 5165 864
imp 5166 89
imp 5167 89
imp 262 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
+ 3011 599
= 184 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 3398
all 5182
all 5183
+ 1511 142
s 5185
* 5186 5
s 5187
= 1140 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 1138
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
imp 5201 89
imp 5184 5202
imp 5203 89
imp 5204 89
imp 262 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5176 5213
all 5214
all 5215
imp 3561 5216
imp 770 3761
all 5218
all 5219
imp 5220 864
imp 5221 89
imp 5222 89
imp 262 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 1134 3761
all 5232
all 5233
imp 5234 1158
imp 5235 89
imp 5236 89
imp 262 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5231 5245
all 5246
all 5247
imp 5093 5248
all 5249
spec 1175 777 2463
spec 5250 282 5251
spec 5217 5 5252
mp 5162 5253 2463
spec 5135 142 5254
spec 5079 1 5255
mp 3919 5256 2463
mp 5048 2463 5257
* 69 1870
= 5259 1
* 2611 1379
* 1993 2611
= 5262 1
* 606 1379
* 777 2611
= 5265 3071
refl 5264
law 5267
subst 5266 1379 599 2463 5268
* 1 2611
= 5262 5270
refl 5261
law 5272
subst 5271 2611 606 2463 5273
subst 5263 5264 3545 5269 5274
* 5 1998
* 1 5276
= 1 5262
* 1 1998
* 5 5279
* 127 142
* 5 5281
* 17 5282
= 5283 1
* 64 1998
* 2445 1
* 5 70
= 5286 5287
spec 86 1 2463
spec 85 5 5289
spec 5288 1998 5290
* 59 1998
* 69 5281
* 1 5281
= 5293 5294
= 70 1379
spec 66 5 2463
spec 5296 1 5297
refl 5292
law 5299
subst 5295 59 64 5298 5300
= 1 5293
* 163 1
* 127 59
= 5303 5304
all 5305
spec 86 5 2463
spec 5306 1 5307
spec 84 1998 5308
subst 5302 5292 5280 5309 5300
subst 5284 5292 5285 5301 5310
subst 5284 5285 5277 5291 5311
* 127 1379
* 5 5313
* 142 2611
* 17 5315
= 5316 70
= 5315 1
* 5 1870
= 5319 59
spec 2629 17 2630
refl 4836
law 5322
subst 5320 436 1998 5321 5323
* 1058 17
* 5 142
* 5326 1
* 5 1428
= 5327 5328
spec 85 127 5289
spec 5329 17 5330
* 341 17
* 1776 127
= 5333 1058
spec 2629 1 2630
refl 5332
law 5336
subst 5334 341 1058 5335 5337
= 1 5333
* 1776 1
* 142 59
= 5340 5341
* 1744 1
* 282 59
= 5343 5344
all 5345
spec 86 127 2463
spec 5346 1 5347
spec 5342 17 5348
subst 5339 5332 5313 5349 5337
subst 5318 5332 5325 5338 5350
subst 5318 5325 4836 5331 5351
subst 5318 4836 5279 5324 5352
refl 5314
law 5354
subst 5317 5313 5279 5353 5355
* 1993 1
* 17 1428
= 5357 5358
spec 5306 127 5307
spec 5359 1379 5360
subst 5263 5314 5280 5356 5361
subst 5263 5280 5277 5312 5362
subst 5278 5261 5277 5363 5273
* 64 436
* 2445 1870
= 5366 5286
refl 5365
law 5368
subst 5367 436 1998 5321 5369
= 5259 4892
refl 5049
law 5372
subst 5371 59 64 5298 5373
subst 5260 5365 5285 5370 5374
subst 5260 5285 5277 5291 5375
subst 5260 5277 5261 5364 5376
subst 5260 5261 3545 5275 5377
mp 5050 5258 5378
intro 5379
mp 5053 5054 5380
intro 5381
mp 4899 2463 5382
= 3203 142
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
= 3315 282
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
= 3315 1744
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 3359 5398
imp 5393 5399
imp 4064 5400
imp 3463 4339
imp 4243 5402
imp 4213 5403
all 5404
spec 2078 777 2463
spec 5405 127 5406
spec 5401 17 5407
mp 3964 5408 2463
imp 3137 2095
= 2628 777
imp 5411 89
imp 3561 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 3202 5388
imp 3201 5418
imp 5419 89
imp 5417 5420
imp 5421 89
imp 5422 89
imp 5410 5423
imp 5424 89
imp 5425 89
imp 3544 5426
imp 5427 89
imp 3268 3005
imp 3270 3005
imp 3142 3288
all 5431
all 5432
imp 5433 3179
imp 5434 89
imp 5435 89
imp 262 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 3349
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 3362
imp 5450 89
imp 5451 89
imp 5430 5452
imp 5453 89
imp 5454 89
imp 5429 5455
imp 5456 89
imp 5457 3361
imp 4214 1415
imp 3453 4427
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 4215 3463
imp 3421 5465
imp 5466 89
imp 5464 5467
imp 5468 89
imp 5469 89
imp 5459 5470
imp 5471 89
imp 5472 89
imp 3439 5473
imp 5474 89
imp 5475 5466
all 5476
imp 3775 1418
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 1234 3794
imp 3787 5483
imp 5484 89
imp 5482 5485
imp 5486 89
imp 5487 89
imp 1417 5488
imp 5489 89
imp 5490 89
imp 3742 5491
imp 5492 89
imp 5493 5484
all 5494
all 5495
spec 1454 777 2463
spec 5496 606 5497
spec 5477 282 5498
spec 5458 127 5499
mp 5428 5500 2463
mp 3201 5501 4946
mp 3202 5502 2463
mp 5388 5409 5503
imp 3005 1509
= 1058 606
imp 5506 89
imp 3980 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 3070 3208
imp 3201 5513
imp 5514 89
imp 5512 5515
imp 5516 89
imp 5517 89
imp 5505 5518
imp 5519 89
imp 5520 89
imp 3965 5521
imp 5522 89
imp 4080 3237
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 4126
imp 5529 89
imp 5530 89
imp 5410 5531
imp 5532 89
imp 5533 89
imp 4065 5534
imp 5535 89
imp 5536 4125
imp 3453 3349
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 4278
imp 5543 89
imp 5544 89
imp 3333 5545
imp 5546 89
imp 5547 89
imp 3439 5548
imp 5549 89
imp 5550 4277
all 5551
spec 5496 599 5497
spec 5552 142 5553
spec 5537 17 5554
mp 5523 5555 2463
mp 3201 5556 4946
mp 3070 5557 2463
mp 3208 5504 5558
intro 5559
intro 5560
mp 4906 5383 5561
intro 5562
mp 4909 5022 5563
intro 5564
mp 4912 4953 5565
intro 5566
intro 5567
mp 2135 2463 2463
intro 5569
intro 5570
mp 4860 2463 5571
intro 5572
dne 5573
mp 2135 5568 5574
intro 5575
mp 3919 2463 2463
intro 5577
intro 5578
mp 4860 2463 5579
intro 5580
dne 5581
mp 3919 5576 5582
intro 5583
mp 4861 5584 2463
mp 4915 2463 5585
intro 5586
gen 5587
mp 4863 2463 5588
intro 5589
dne 5590
intro 5591
mp 4866 2463 2463
intro 5593
intro 5594
mp 4868 2463 5595
intro 5596
dne 5597
mp 4866 5592 5598
intro 5599
mp 4864 2463 2463
intro 5601
intro 5602
mp 4868 2463 5603
intro 5604
dne 5605
mp 4864 5600 5606
intro 5607
mp 4869 2463 2463
intro 5609
intro 5610
mp 4871 2463 5611
intro 5612
dne 5613
mp 4869 5608 5614
intro 5615
mp 2103 2463 2463
intro 5617
intro 5618
mp 4871 2463 5619
intro 5620
dne 5621
mp 2103 5616 5622
intro 5623
mp 4872 2463 2463
intro 5625
intro 5626
mp 4874 2463 5627
intro 5628
dne 5629
mp 4872 5624 5630
intro 5631
mp 3904 2463 2463
intro 5633
intro 5634
mp 4874 2463 5635
intro 5636
dne 5637
mp 3904 5632 5638
intro 5639
mp 4875 5640 2463
intro 5641
mp 2137 2463 5571
intro 5643
dne 5644
mp 2135 5642 5645
intro 5646
mp 2134 2463 2463
intro 5648
intro 5649
mp 2137 2463 5650
intro 5651
dne 5652
mp 2134 5647 5653
intro 5654
mp 2138 5655 2463
mp 4859 2463 5656
intro 5657
gen 5658
mp 2140 2463 5659
intro 5660
dne 5661
intro 5662
mp 2149 2463 2463
intro 5664
intro 5665
mp 2151 2463 5666
intro 5667
dne 5668
mp 2149 5663 5669
intro 5670
mp 2141 2463 2463
intro 5672
intro 5673
mp 2151 2463 5674
intro 5675
dne 5676
mp 2141 5671 5677
intro 5678
mp 2152 2463 2463
intro 5680
intro 5681
mp 2154 2463 5682
intro 5683
dne 5684
mp 2152 5679 5685
intro 5686
mp 2154 2463 5619
intro 5688
dne 5689
mp 2103 5687 5690
intro 5691
mp 2155 2463 2463
intro 5693
intro 5694
mp 2157 2463 5695
intro 5696
dne 5697
mp 2155 5692 5698
intro 5699
mp 2102 2463 2463
intro 5701
intro 5702
mp 2157 2463 5703
intro 5704
dne 5705
mp 2102 5700 5706
intro 5707
mp 2158 5708 2463
intro 5709
intro 5710
intro 5711
intro 5712
intro 5713
gen 5714
gen 5715
gen 5716
gen 5717
gen 5718
gen 5719
gen 5720
mp 2276 4819 5721
intro 5722
imp 349 931
imp 931 349
imp 5725 89
imp 5724 5726
all 2654
= 59 161
imp 5729 89
all 5730
imp 5731 89
imp 5732 371
imp 371 5732
imp 5734 89
imp 5733 5735
imp 5736 89
imp 2675 5737
all 5738
spec 2063 5 2463
spec 5739 1 5740
spec 2061 17 5741
= 1 142
imp 2065 5743
imp 455 5744
all 5745
imp 5746 89
imp 1427 5747
mp 5746 2463 2463
intro 5749
intro 5750
mp 5748 2463 5751
intro 5752
dne 5753
spec 5745 1 5754
mp 584 5755 2463
mp 2065 5756 2463
subst 584 1 127 5757 2463
mp 1802 2463 5758
intro 5759
dne 5760
intro 5761
intro 5762
gen 5763
mp 5728 5742 5764
mp 5724 2463 2463
intro 5766
intro 5767
mp 5727 5765 5768
intro 5769
dne 5770
mp 349 5771 2463
mp 931 2463 5772
intro 5773
intro 5774
intro 5775
intro 5776
gen 5777
gen 5778
gen 5779
mp 2079 5723 5780
intro 5781
imp 2002 371
imp 371 2002
imp 5784 89
imp 5783 5785
= 59 5281
imp 5787 89
all 5788
imp 5789 89
imp 5790 503
imp 503 5790
imp 5792 89
imp 5791 5793
imp 5794 89
imp 2675 5795
imp 5732 584
imp 584 5732
imp 5798 89
imp 5797 5799
imp 5800 89
imp 2039 5801
all 5802
spec 2051 5 2463
spec 5803 17 5804
spec 5796 1 5805
mp 2055 5806 2463
mp 5783 2463 2463
intro 5808
intro 5809
mp 5786 5807 5810
intro 5811
dne 5812
subst 927 69 2445 2524 2463
mp 2002 5813 5814
intro 5815
mp 2056 2463 5816
= 70 127
imp 5818 89
all 5819
imp 5820 89
= 70 163
imp 5822 89
all 5823
imp 5824 89
imp 5821 5825
spec 352 1 2463
spec 351 5 5827
spec 5826 17 5828
mp 371 5829 2463
subst 927 2445 69 2527 5830
intro 5831
mp 2057 5817 5832
intro 5833
intro 5834
gen 5835
gen 5836
gen 5837
mp 2064 5782 5838
intro 5839
* 17 51
spec 53 17 2463
= 59 163
imp 5843 89
all 5844
imp 5845 89
imp 503 2024
imp 371 5847
all 5848
imp 5849 89
imp 2020 5850
imp 5851 89
imp 5852 89
imp 97 5853
imp 5854 89
= 55 127
imp 5856 89
all 5857
imp 5858 89
imp 584 2024
imp 503 5860
all 5861
imp 5862 89
imp 5859 5863
imp 5864 89
imp 5865 89
imp 2020 5866
imp 5867 89
= 59 1870
imp 5869 89
all 5870
imp 5871 89
* 142 51
= 59 5873
imp 5874 89
all 5875
imp 5876 89
imp 5872 5877
imp 5732 5878
imp 5868 5879
= 55 142
imp 5881 89
all 5882
imp 5883 89
imp 455 2024
imp 584 5885
all 5886
imp 5887 89
imp 5884 5888
imp 5889 89
imp 5890 89
imp 5859 5891
imp 5892 89
= 59 5841
imp 5894 89
all 5895
imp 5896 89
imp 1997 5897
imp 2002 5898
imp 5893 5899
all 5900
imp 1978 584
imp 455 5902
all 5903
imp 5904 89
imp 1970 5905
imp 5906 89
imp 5907 89
imp 1974 5908
imp 5909 89
imp 1992 2002
imp 1997 5911
imp 5910 5912
all 5913
all 5914
spec 2009 1 2463
spec 2008 5 5916
spec 5915 51 5917
spec 5901 17 5918
spec 5880 1 5919
spec 2035 1 2463
spec 2034 5 5921
mp 2039 5922 2463
mp 5855 5920 5923
= 1379 70
spec 5844 17 2463
mp 5925 5926 2641
intro 5927
mp 5846 5924 5928
mp 2043 5929 2463
subst 927 5841 17 5842 5930
intro 5931
mp 2044 2463 5932
= 70 142
imp 5934 89
all 5935
imp 5936 89
= 70 1776
imp 5938 89
all 5939
imp 5940 89
imp 5937 5941
spec 351 17 5827
spec 5942 5 5943
mp 503 5944 2463
intro 5945
mp 2045 5933 5946
intro 5947
intro 5948
gen 5949
gen 5950
gen 5951
mp 2052 5840 5952
intro 5953
spec 97 5 2463
mp 2020 2463 5955
spec 97 1 2463
mp 97 2463 5957
spec 2012 1 2463
spec 2011 51 5959
mp 980 5960 2657
intro 5961
intro 5962
gen 5963
mp 2027 5958 5964
intro 5965
mp 2030 5956 5966
intro 5967
intro 5968
gen 5969
gen 5970
mp 2036 5954 5971
intro 5972
spec 92 5 2463
subst 931 5 1 2463 5974
intro 5975
gen 5976
gen 5977
mp 2013 5973 5978
intro 5979
* 127 599
= 59 5981
imp 5982 89
all 5983
imp 5984 89
= 59 884
imp 5986 89
all 5987
imp 5988 89
* 142 606
= 59 5990
imp 5991 89
all 5992
imp 5993 89
* 142 599
= 59 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 371
imp 5994 6000
all 6001
imp 6002 89
imp 5989 6003
imp 6004 89
imp 6005 89
imp 5985 6006
imp 6007 89
imp 6008 89
all 6009
* 282 777
= 59 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 1696
all 6016
imp 6017 89
imp 371 6018
imp 6019 89
imp 6020 89
imp 5994 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
spec 1961 5326 2463
spec 6026 2611 6027
= 70 5281
imp 6029 89
all 6030
imp 6031 89
= 341 884
imp 6033 89
all 6034
imp 6035 89
= 341 5981
imp 6037 89
all 6038
imp 6039 89
mp 6005 2463 2463
intro 6041
intro 6042
mp 6007 2463 6043
intro 6044
dne 6045
mp 6002 2463 2463
intro 6047
intro 6048
mp 6004 6046 6049
intro 6050
dne 6051
spec 6001 17 6052
= 1988 1988
spec 6038 282 2463
refl 1988
law 6056
mp 6054 6055 6057
intro 6058
mp 6040 6053 6059
= 1993 1993
spec 6034 142 2463
refl 1993
law 6063
mp 6061 6062 6064
intro 6065
mp 6036 6060 6066
* 142 282
= 341 6068
imp 6069 89
all 6070
imp 6071 89
= 70 6068
imp 6073 89
all 6074
imp 6075 89
imp 931 1432
imp 1802 6077
imp 927 1287
imp 1391 6079
all 6080
spec 935 17 2463
spec 6081 5 6082
spec 6078 5281 6083
= 341 5995
imp 6085 89
all 6086
imp 6087 89
= 341 5990
imp 6089 89
all 6090
imp 6091 89
* 282 606
= 59 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 503
imp 6015 6098
= 70 5995
imp 6100 89
all 6101
imp 6102 89
all 6099
imp 6104 89
imp 6103 6105
= 70 5990
imp 6107 89
all 6108
imp 6109 89
imp 6106 89
imp 6111 89
imp 6110 6112
mp 6111 2463 2463
intro 6114
intro 6115
mp 6113 2463 6116
intro 6117
dne 6118
mp 6104 2463 2463
intro 6120
intro 6121
mp 6106 6119 6122
intro 6123
dne 6124
spec 6099 17 6125
mp 6092 6126 2463
mp 6088 6127 2463
mp 345 6084 6128
* 282 599
= 59 6130
imp 6131 89
all 6132
imp 6133 89
* 282 17
* 6135 1
= 6136 1744
imp 6137 89
all 6138
imp 6139 89
imp 927 6140
* 599 17
* 6142 1
= 6143 2500
imp 6144 89
all 6145
imp 6146 89
imp 927 6147
all 6148
spec 1965 127 2463
spec 6149 1 6150
spec 6141 142 6151
imp 2488 1978
imp 2087 6153
= 1283 599
imp 6155 89
all 6156
imp 6157 89
all 6154
imp 6159 89
imp 6158 6160
= 1283 606
imp 6162 89
all 6163
imp 6164 89
imp 6161 89
imp 6166 89
imp 6165 6167
mp 6166 2463 2463
intro 6169
intro 6170
mp 6168 2463 6171
intro 6172
dne 6173
mp 6159 2463 2463
intro 6175
intro 6176
mp 6161 6174 6177
intro 6178
dne 6179
spec 6154 1 6180
= 5340 5990
imp 6182 89
all 6183
imp 6184 89
imp 6140 927
imp 1553 6186
imp 6147 927
imp 2096 6188
all 6189
spec 1243 127 2463
spec 6190 1 6191
spec 6187 599 6192
mp 1387 6193 2463
subst 2574 341 5 2463 2573
mp 6110 2463 2463
intro 6196
intro 6197
mp 6113 2463 6198
intro 6199
dne 6200
subst 6015 5 341 6195 6201
mp 6185 6194 6202
mp 2488 6181 6203
= 5340 5995
imp 6205 89
all 6206
imp 6207 89
spec 6187 282 6192
mp 1387 6209 2463
mp 6103 2463 2463
intro 6211
intro 6212
mp 6106 6119 6213
intro 6214
dne 6215
subst 6097 5 341 6195 6216
mp 6208 6210 6217
mp 1978 6204 6218
mp 455 6152 6219
subst 6134 341 5 2463 6220
mp 6076 6129 6221
mp 6072 2463 6222
intro 6223
gen 6224
mp 930 6067 6225
intro 6226
dne 6227
mp 6032 2463 6228
intro 6229
gen 6230
mp 6010 6028 6231
intro 6232
dne 6233
mp 2002 2463 6234
intro 6235
= 1 1998
= 1058 0
spec 49 17 2463
subst 6238 0 5 2728 6239
refl 2445
law 6241
subst 6237 2445 0 6240 6242
spec 102 1 2463
subst 927 0 2445 6243 6244
mp 2002 2463 6245
intro 6246
mp 2277 6236 6247
intro 6248
dne 6249
intro 6250
intro 6251
intro 6252
gen 6253
gen 6254
gen 6255
gen 6256
gen 6257
mp 2010 5980 6258
intro 6259
* 1870 1
= 6261 161
imp 6262 89
all 6263
imp 6264 89
spec 6263 1 2463
* 1870 5
= 6267 1
* 127 70
* 142 163
= 6270 1428
refl 6269
law 6272
subst 6271 70 5 2463 6273
= 1 6270
= 6270 1
subst 6271 70 1379 2638 6273
subst 6276 5313 5279 5353 6277
subst 6275 6269 5279 6278 6273
* 1998 1
* 5281 5
= 6281 1
* 17 1058
* 127 5326
= 6284 1
* 1379 127
* 2611 1
* 5 341
= 6287 6288
spec 85 17 5289
spec 6289 127 6290
* 70 127
* 163 142
= 6293 2628
refl 6292
law 6295
subst 6294 70 1379 2638 6296
= 1 6293
all 5342
spec 86 17 2463
spec 6299 1 6300
spec 5305 127 6301
subst 6298 6292 6283 6302 6296
subst 6285 6292 6286 6297 6303
subst 6285 6286 5279 6291 6304
* 17 341
* 127 1776
= 6307 341
refl 6306
law 6309
subst 6308 341 1058 5335 6310
* 5281 1
* 127 1428
= 6312 6313
spec 6299 127 6300
spec 6314 1 6315
subst 6282 6306 6283 6311 6316
subst 6282 6283 5279 6305 6317
= 6267 64
refl 1235
law 6320
subst 6319 436 1998 5321 6321
subst 6268 6280 5279 6318 6322
subst 6268 5279 6269 6279 6323
subst 6268 6269 163 6274 6324
mp 1236 6266 6325
intro 6326
mp 6265 2463 6327
intro 6328
gen 6329
mp 926 2463 6330
intro 6331
dne 6332
intro 6333
gen 6334
gen 6335
gen 6336
mp 1966 6260 6337
intro 6338
= 25 17
imp 6340 89
all 6341
imp 6342 89
= 128 127
imp 6344 89
all 6345
imp 6346 89
imp 455 1696
all 6348
imp 6349 89
imp 371 6350
imp 6351 89
imp 6352 89
imp 584 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6347 6358
= 25 142
imp 6360 89
all 6361
imp 6362 89
imp 6363 1956
all 6364
spec 1959 5 2463
spec 6365 5 6366
spec 6359 1 6367
spec 107 5 2463
mp 6343 6368 6369
gen 6370
gen 6371
mp 1962 6339 6372
intro 6373
= 25 386
imp 6375 89
all 6376
imp 6377 89
imp 6378 1956
all 6379
all 6380
imp 1959 6381
all 6382
= 25 0
imp 6384 89
all 6385
imp 6386 89
imp 6387 1956
all 6388
all 6389
ind 1959
imp 503 1635
all 6392
imp 6393 89
imp 92 6394
imp 6395 89
imp 6396 89
imp 371 6397
imp 6398 89
spec 1954 1 2463
= 70 17
imp 6401 89
all 6402
imp 6403 89
imp 503 503
imp 371 6405
all 6406
imp 6407 89
imp 6404 6408
imp 6409 89
imp 6410 89
imp 927 6411
imp 6412 89
spec 1633 5 2463
mp 6387 6414 2463
subst 1622 5 0 6415 2727
spec 1643 1 2463
subst 6413 0 5 6416 6417
mp 6399 6400 6418
intro 6419
intro 6420
gen 6421
gen 6422
mp 6390 6391 6423
imp 1233 2725
= 1661 17
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 510 6430
imp 6431 89
imp 580 6432
imp 6433 89
imp 6425 6434
imp 6435 89
imp 6436 89
all 6437
spec 1694 1 2463
spec 1693 5 6439
imp 1947 89
all 6441
imp 6442 89
imp 1828 89
all 6444
= 25 282
imp 6446 89
all 6447
imp 6448 89
imp 6449 1956
= 25 599
imp 6451 89
all 6452
imp 6453 89
imp 6454 1956
all 6455
spec 6456 1 2463
spec 6450 17 6457
= 7 648
imp 6459 89
all 6460
imp 6461 89
spec 355 1 2463
spec 354 127 6463
= 128 648
imp 6465 89
all 6466
imp 6467 89
imp 722 201
imp 1927 6469
= 752 17
imp 6471 89
all 6472
imp 6473 89
= 752 5
imp 6475 89
all 6476
imp 6477 89
imp 123 6478
imp 6474 6479
all 6480
spec 140 208 2463
spec 6481 17 6482
spec 6470 386 6483
mp 6433 2463 2463
intro 6485
intro 6486
mp 6435 2463 6487
intro 6488
dne 6489
= 0 17
imp 6491 89
= 2 127
imp 6493 89
all 6494
imp 6495 89
spec 2827 17 2828
spec 112 17 2463
mp 6496 6497 6498
subst 206 0 17 2463 2833
mp 1233 2463 6500
intro 6501
mp 6492 6499 6502
mp 580 6490 6503
mp 510 2463 2463
intro 6505
intro 6506
mp 6431 6504 6507
intro 6508
dne 6509
mp 510 6484 6510
mp 6468 6511 2463
mp 6462 6464 6512
mp 451 6458 6513
imp 1978 1812
all 6515
imp 6516 89
imp 584 6517
imp 6518 89
imp 6519 89
imp 455 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
spec 6523 1 2463
= 17 127
imp 1509 6527
= 319 282
imp 6529 89
all 6530
imp 6531 89
+ 1283 127
= 6533 142
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 1869 6538
imp 6539 89
imp 6532 6540
imp 6541 89
imp 6528 6542
imp 6543 89
imp 1978 371
imp 584 6545
all 6546
imp 6547 89
imp 455 6548
imp 6549 89
imp 6550 89
imp 503 6551
imp 6552 89
imp 6553 6522
imp 6544 6554
= 5 142
imp 2095 6556
= 319 599
imp 6558 89
all 6559
imp 6560 89
+ 1554 17
= 6562 282
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 770 6567
imp 6568 89
imp 6561 6569
imp 6570 89
imp 6557 6571
imp 6572 89
imp 2488 371
imp 503 6574
all 6575
imp 6576 89
imp 1978 6577
imp 6578 89
imp 6579 89
imp 371 6580
imp 6581 89
imp 2488 6545
all 6583
imp 6584 89
imp 455 6585
imp 6586 89
imp 6587 89
imp 1978 6588
imp 6589 89
imp 6582 6590
imp 6573 6591
all 6592
imp 3005 1922
+ 2142 17
= 6595 127
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 1011 6600
imp 6601 89
imp 4965 6602
imp 6603 89
imp 6594 6604
imp 6605 89
imp 2087 371
imp 503 6607
all 6608
imp 6609 89
imp 2488 6610
imp 6611 89
imp 6612 89
imp 371 6613
imp 6614 89
imp 2087 1705
all 6616
imp 6617 89
imp 503 6618
imp 6619 89
imp 6620 89
imp 2488 6621
imp 6622 89
imp 6615 6623
imp 6606 6624
all 6625
all 6626
spec 1952 127 2463
spec 6627 17 6628
spec 6593 5 6629
spec 6555 1 6630
mp 1939 6631 2463
mp 1828 6632 2463
mp 1947 6526 6633
intro 6634
mp 6525 2463 6635
intro 6636
gen 6637
mp 6445 6514 6638
intro 6639
dne 6640
mp 6443 2463 6641
intro 6642
gen 6643
mp 6438 6440 6644
intro 6645
dne 6646
mp 1956 2463 6647
intro 6648
subst 6413 0 5 2728 6417
mp 6399 6400 6650
intro 6651
mp 1956 2463 6652
intro 6653
mp 2277 6649 6654
intro 6655
dne 6656
intro 6657
gen 6658
gen 6659
intro 6660
gen 6661
mp 6383 6424 6662
mp 1960 6374 6663
intro 6664
imp 455 6545
all 6666
imp 6667 89
imp 455 6668
imp 6669 89
imp 6670 89
imp 584 6671
imp 6672 89
imp 6673 6522
imp 1978 1696
all 6675
imp 6676 89
imp 371 6677
imp 6678 89
imp 6679 89
imp 455 6680
imp 6681 89
imp 503 6545
all 6683
imp 6684 89
imp 455 6685
imp 6686 89
imp 6687 89
imp 371 6688
imp 6689 89
imp 6682 6690
all 6691
spec 1716 17 2463
spec 6692 127 6693
spec 6674 1 6694
+ 142 1283
= 1754 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
+ 142 2500
+ 282 1554
= 6704 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6553 6673
imp 6712 6713
* 606 5
+ 282 6715
+ 127 2142
= 6716 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 455 6574
all 6725
imp 6726 89
imp 1978 6727
imp 6728 89
imp 6729 89
imp 584 6730
imp 6731 89
imp 6732 6582
imp 6724 6733
all 6734
* 777 5
+ 142 6736
+ 127 3071
= 6737 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 584 6607
all 6746
imp 6747 89
imp 2488 6748
imp 6749 89
imp 6750 89
imp 503 6751
imp 6752 89
imp 6753 6615
imp 6745 6754
all 6755
all 6756
spec 1833 127 2463
spec 6757 5 6758
spec 6735 17 6759
spec 6714 1 6760
imp 1509 1659
+ 1283 5
= 6763 142
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 1879 6768
imp 6769 89
imp 6532 6770
imp 6771 89
imp 6762 6772
imp 6773 89
+ 17 2500
= 6775 6705
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6774 6782
imp 1415 5743
= 1679 282
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 466 6789
imp 6790 89
imp 328 6791
imp 6792 89
imp 6784 6793
imp 6794 89
+ 599 341
= 1732 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6795 6803
all 6804
spec 1920 17 2463
spec 6805 127 6806
spec 6783 5 6807
mp 1939 6808 2463
mp 6703 6761 6809
mp 1828 6810 2463
mp 1820 6695 6811
intro 6812
intro 6813
gen 6814
gen 6815
gen 6816
gen 6817
mp 1953 6665 6818
intro 6819
imp 1233 206
= 2784 142
imp 6822 89
imp 1838 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 580 6828
imp 6829 89
imp 6821 6830
imp 6831 89
imp 6832 89
all 6833
= 1645 282
imp 6835 89
imp 510 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 328 6841
imp 6842 89
imp 1856 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
spec 1864 17 2463
spec 6848 5 6849
+ 282 1428
= 1777 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
spec 6856 1 2463
+ 5 70
+ 127 2846
= 6860 6861
spec 1912 0 2463
= 1732 1
+ 163 17
= 6865 1
* 127 0
+ 142 6867
= 1 6868
= 6868 1
+ 127 0
add0 127
law 6872
= 6868 143
refl 6861
law 6875
subst 6874 2846 0 2848 6876
subst 6870 6871 127 6873 6877
subst 6869 6861 127 6878 6876
= 5 127
imp 1233 6880
+ 341 17
= 6882 142
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 827 6887
imp 6888 89
imp 580 6889
imp 6890 89
imp 6881 6891
imp 6892 89
= 162 282
imp 6894 89
imp 1879 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 447 6900
imp 6901 89
imp 2388 6902
imp 6903 89
imp 1350 5743
+ 1428 5
= 6906 282
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 1838 6911
imp 6912 89
imp 447 6913
imp 6914 89
imp 6905 6915
imp 6916 89
imp 6917 6822
imp 6904 6918
= 7 599
imp 6920 89
all 6921
imp 6922 89
+ 6135 1
= 6924 599
imp 6925 89
imp 6923 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6532 6931
imp 6932 89
imp 1572 6933
imp 6934 89
= 1 282
imp 1509 6936
= 6763 599
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 1879 6942
imp 6943 89
imp 6532 6944
imp 6945 89
imp 6937 6946
imp 6947 89
imp 6948 1881
imp 6935 6949
all 6950
= 1839 606
imp 6952 89
imp 1838 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 580 6958
imp 6959 89
imp 1417 6960
imp 6961 89
= 1 599
imp 1233 6963
= 1661 606
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 510 6969
imp 6970 89
imp 580 6971
imp 6972 89
imp 6964 6973
imp 6974 89
= 1645 599
imp 6975 6976
imp 6962 6977
all 6978
all 6979
spec 1908 127 2463
spec 6980 17 6981
spec 6951 1 6982
spec 6919 5 6983
mp 6832 6984 2463
mp 6893 6985 2463
subst 6866 127 6861 6879 6986
+ 1379 5
= 1 6865
= 6865 42
refl 1679
law 6991
subst 6990 70 1379 2638 6992
subst 6989 1679 6988 6993 6992
+ 5 1379
= 25 42
spec 15 5 2463
spec 6996 1379 6997
= 1732 25
refl 6860
law 7000
subst 6999 70 1379 2638 7001
subst 6864 6995 6988 6998 7002
subst 6864 6988 1679 6994 7003
subst 6864 1679 6861 6987 7004
mp 6862 6863 7005
intro 7006
mp 1914 6859 7007
intro 7008
mp 6858 2463 7009
intro 7010
gen 7011
mp 6834 6850 7012
intro 7013
dne 7014
intro 7015
gen 7016
gen 7017
gen 7018
mp 1921 6820 7019
intro 7020
+ 1870 1
= 7022 282
imp 7023 89
imp 1879 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 447 7029
imp 7030 89
imp 1351 7031
imp 7032 89
imp 6917 1843
imp 7033 7034
imp 447 7035
imp 6948 1884
imp 6935 7037
imp 6532 7038
all 7039
imp 6976 89
imp 510 7041
imp 7042 89
imp 6975 7043
imp 6962 7044
imp 580 7045
all 7046
all 7047
spec 1902 127 2463
spec 7048 17 7049
spec 7040 5 7050
spec 7036 1 7051
mp 580 7052 6503
mp 1850 7053 2463
mp 1672 7054 2463
mp 1646 2463 2463
intro 7056
intro 7057
mp 1648 7055 7058
intro 7059
dne 7060
mp 1646 2463 7061
intro 7062
= 532 1
mp 1660 2463 2463
intro 7065
intro 7066
mp 1671 2463 7067
intro 7068
dne 7069
mp 1233 7070 2463
spec 3 1 2463
= 532 13
spec 49 5 2463
= 436 1379
subst 7075 17 0 2463 2526
subst 2570 2768 0 7074 7076
refl 1645
law 7078
subst 7073 69 0 7077 7079
subst 7064 2 1 7072 7080
subst 7064 1 127 7071 7081
mp 1646 2463 7082
intro 7083
mp 1234 7063 7084
intro 7085
dne 7086
intro 7087
intro 7088
gen 7089
gen 7090
gen 7091
gen 7092
mp 1909 7021 7093
intro 7094
mp 1847 2463 2463
intro 7096
intro 7097
mp 1849 2463 7098
intro 7099
dne 7100
mp 580 7101 2463
= 532 142
imp 7103 89
imp 1927 7104
imp 7105 89
= 1928 282
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 1927 7111
imp 7112 89
imp 1869 7108
imp 7114 89
+ 2199 1
= 7116 599
imp 7117 89
imp 6923 7118
imp 7119 89
imp 1922 89
imp 2437 7121
+ 1870 5
= 7123 282
imp 7124 89
imp 598 7125
imp 7126 89
= 752 599
imp 7128 89
all 7129
imp 7130 89
+ 2199 17
= 7132 599
imp 7133 89
imp 7131 7134
imp 7135 89
+ 1744 1
= 7137 599
imp 7138 89
imp 6923 7139
imp 7140 89
= 142 5
imp 7142 1886
imp 7143 89
imp 7141 7144
imp 7136 7145
= 649 606
imp 7147 89
all 7148
imp 7149 89
+ 2240 127
= 7151 606
imp 7152 89
imp 7150 7153
imp 7154 89
= 7 606
imp 7156 89
all 7157
imp 7158 89
+ 2500 1
= 7160 606
imp 7161 89
imp 7159 7162
imp 7163 89
imp 2437 89
imp 3127 7165
imp 7166 89
imp 7164 7167
imp 7155 7168
all 7169
= 752 777
imp 7171 89
all 7172
imp 7173 89
+ 3545 17
= 7175 777
imp 7176 89
imp 7174 7177
imp 7178 89
= 7 777
imp 7180 89
all 7181
imp 7182 89
+ 6715 1
= 7184 777
imp 7185 89
imp 7183 7186
imp 7187 89
imp 3259 1886
imp 7189 89
imp 7188 7190
imp 7179 7191
all 7192
all 7193
= 752 810
imp 7195 89
all 7196
imp 7197 89
* 777 127
+ 7199 17
= 7200 810
imp 7201 89
imp 7198 7202
imp 7203 89
= 7 810
imp 7205 89
all 7206
imp 7207 89
+ 6736 1
= 7209 810
imp 7210 89
imp 7208 7211
imp 7212 89
imp 7213 1888
imp 7204 7214
all 7215
all 7216
all 7217
= 1871 1249
imp 7219 89
imp 1869 7220
imp 7221 89
= 1880 1249
imp 7223 89
imp 1879 7224
imp 7225 89
imp 7226 1888
imp 7222 7227
all 7228
all 7229
all 7230
all 7231
spec 1895 282 2463
spec 7232 142 7233
spec 7218 127 7234
spec 7194 5 7235
spec 7170 1 7236
spec 7146 17 7237
mp 7127 7238 2463
mp 7115 7239 2463
mp 1922 2463 2463
intro 7241
intro 7242
mp 7122 7240 7243
intro 7244
dne 7245
subst 7120 5 17 7246 2463
intro 7247
mp 1869 2463 2463
mp 7107 7249 2463
intro 7250
mp 7115 7248 7251
mp 1875 2463 7252
intro 7253
gen 7254
mp 7109 2463 7255
intro 7256
dne 7257
intro 7258
mp 7110 2463 2463
intro 7260
intro 7261
mp 7112 2463 7262
intro 7263
dne 7264
mp 7110 7259 7265
intro 7266
mp 1927 2463 2463
intro 7268
intro 7269
mp 7112 2463 7270
intro 7271
dne 7272
mp 1927 7267 7273
intro 7274
imp 1350 6556
imp 447 7113
imp 7277 89
imp 7276 7278
mp 7277 2463 2463
intro 7280
intro 7281
mp 7279 2463 7282
intro 7283
dne 7284
mp 447 7285 2463
mp 7113 7275 7286
intro 7287
mp 1840 2463 2463
intro 7289
intro 7290
mp 1842 2463 7291
intro 7292
dne 7293
mp 1840 7288 7294
intro 7295
mp 1838 2463 2463
intro 7297
intro 7298
mp 1842 2463 7299
intro 7300
dne 7301
mp 1838 7296 7302
intro 7303
mp 1843 7304 2463
mp 7106 2463 7305
intro 7306
gen 7307
mp 1845 7102 7308
intro 7309
dne 7310
intro 7311
intro 7312
intro 7313
gen 7314
gen 7315
gen 7316
gen 7317
mp 1903 7095 7318
intro 7319
= 282 208
imp 7321 89
all 7322
spec 425 142 2463
= 319 386
imp 7325 89
all 7326
imp 7327 89
= 319 648
imp 7329 89
all 7330
imp 7331 89
= 649 5
imp 7333 89
all 7334
imp 7335 89
imp 7336 332
imp 7332 7337
imp 123 332
imp 328 7339
all 7340
spec 140 51 2463
spec 7341 183 7342
spec 7338 142 7343
imp 112 323
spec 190 0 2463
spec 7345 17 7346
mp 6496 7347 6498
mp 7328 7344 7348
intro 7249
intro 7350
mp 1874 2463 7351
intro 7352
dne 7353
mp 1869 7349 7354
mp 6532 7324 7355
= 142 17
imp 1610 89
imp 7357 7358
imp 7359 89
= 649 6
imp 7361 89
all 7362
imp 7363 89
* 208 142
+ 7365 127
= 7366 599
imp 7367 89
imp 7364 7368
imp 7369 89
* 208 17
+ 7371 5
= 7372 599
imp 7373 89
imp 188 7374
imp 7375 89
= 128 282
imp 7377 89
all 7378
imp 7379 89
= 1344 127
imp 7381 89
all 7382
imp 7383 89
= 1503 5
imp 7385 89
all 7386
imp 7387 89
= 8 599
imp 7389 89
all 7390
imp 7391 89
imp 7392 2493
imp 7388 7393
spec 229 142 2463
spec 7394 17 7395
= 752 183
imp 7397 89
all 7398
imp 7399 89
* 6 127
+ 7401 17
= 7402 606
+ 58 142
= 7404 606
imp 7405 451
imp 7403 7406
imp 7400 7407
= 649 386
imp 7409 89
all 7410
imp 7411 89
* 183 5
+ 7413 127
= 7414 777
* 183 1
+ 7416 282
= 7417 777
imp 7418 219
imp 7415 7419
imp 7412 7420
all 7421
+ 650 1
= 7423 648
imp 7424 89
all 7425
imp 7426 89
* 386 5
+ 7428 142
= 7429 810
= 674 810
imp 7431 219
imp 7430 7432
imp 7427 7433
all 7434
all 7435
= 656 1249
= 659 1249
imp 7438 219
imp 7437 7439
imp 654 7440
all 7441
all 7442
all 7443
= 656 1511
= 659 1511
imp 7446 219
imp 7445 7447
imp 654 7448
all 7449
all 7450
all 7451
all 7452
spec 668 599 2463
spec 7453 1 7454
spec 7444 5 7455
spec 7436 127 7456
spec 7422 17 7457
spec 7408 142 7458
mp 188 7459 2463
mp 7373 7460 2463
mp 7367 7461 2463
mp 7384 7396 7462
= 7423 183
imp 7464 89
all 7465
imp 7466 89
* 6 282
+ 7468 142
= 7469 606
+ 58 17
= 7471 606
imp 7472 7392
imp 7470 7473
imp 7467 7474
+ 876 1
= 7476 386
imp 7477 89
all 7478
imp 7479 89
+ 7413 282
= 7481 777
+ 7416 127
= 7483 777
imp 7484 219
imp 7482 7485
imp 7480 7486
all 7487
+ 1296 1
= 7489 648
imp 7490 89
all 7491
imp 7492 89
+ 7428 599
= 7494 810
imp 7495 7432
imp 7493 7496
all 7497
all 7498
spec 7444 127 7455
spec 7499 5 7500
spec 7488 142 7501
spec 7475 17 7502
mp 7364 7503 2463
mp 7367 7504 2463
mp 7373 7505 2463
mp 7380 7463 7506
mp 7357 2463 7507
+ 7365 5
= 7366 7509
+ 1 142
= 7511 42
imp 7512 7357
+ 1 282
= 7514 13
imp 7515 3127
all 7516
spec 46 127 2463
spec 7517 5 7518
spec 7513 7365 7519
= 7469 1
= 606 1
= 7402 7471
refl 142
law 7524
subst 6936 142 17 7507 7525
refl 7372
law 7527
subst 7523 17 142 7526 7528
= 1 7402
subst 7530 7372 599 2463 7528
subst 7522 7372 7509 7529 7531
subst 7521 599 7509 7532 2463
mp 7510 7520 7533
mp 1610 7508 7534
intro 7535
intro 7536
mp 7373 2463 2463
intro 7538
intro 7539
mp 7375 2463 7540
intro 7541
dne 7542
mp 7373 7537 7543
intro 7544
mp 188 2463 2463
intro 7546
intro 7547
mp 7375 2463 7548
intro 7549
dne 7550
mp 188 7545 7551
intro 7552
+ 1058 17
= 7554 606
imp 7555 89
imp 6478 7556
imp 7557 89
subst 7558 282 208 2463 2463
mp 7376 7553 7559
intro 7560
mp 7367 2463 2463
intro 7562
intro 7563
mp 7369 2463 7564
intro 7565
dne 7566
mp 7367 7561 7567
intro 7568
mp 7364 2463 2463
intro 7570
intro 7571
mp 7369 2463 7572
intro 7573
dne 7574
mp 7364 7569 7575
intro 7576
= 7423 5
imp 7578 89
all 7579
imp 7580 89
* 1 282
+ 7582 142
= 7583 606
imp 7584 89
imp 7581 7585
imp 7586 89
subst 7587 282 208 2463 2463
mp 7370 7577 7588
mp 7360 2463 7589
intro 7590
gen 7591
mp 7323 7356 7592
intro 7593
dne 7594
intro 7595
intro 7596
gen 7597
gen 7598
gen 7599
gen 7600
gen 7601
gen 7602
mp 1896 7320 7603
intro 7604
= 1645 142
imp 7606 89
imp 510 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 332 7615
spec 1657 5 2463
spec 7616 1 7617
mp 332 7618 2837
imp 6834 89
imp 1350 206
imp 1884 89
all 7622
imp 7623 89
imp 447 7624
imp 7625 89
imp 7621 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
spec 7629 5 2463
imp 1843 7033
imp 1884 6935
all 7634
imp 7043 6962
all 7636
all 7637
spec 1854 127 2463
spec 7638 17 7639
spec 7635 5 7640
spec 7633 1 7641
mp 1649 7642 2463
mp 1850 7632 7643
intro 7644
mp 7631 2463 7645
intro 7646
gen 7647
mp 1651 2463 7648
intro 7649
dne 7650
mp 7620 2463 7651
intro 7652
gen 7653
mp 1654 7619 7654
intro 7655
dne 7656
mp 1863 2463 7657
intro 7658
imp 206 1468
* 5 0
+ 7661 1
= 7662 17
imp 7663 89
imp 466 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 332 7669
imp 7670 89
imp 7660 7671
imp 7672 89
spec 1861 0 2463
intro 2833
mp 7660 2463 7675
spec 4959 1 4960
mp 332 7677 2463
mp 2824 7678 2749
intro 7679
dne 7680
intro 7681
mp 7670 7676 7682
intro 7683
mp 7673 7674 7684
intro 7685
mp 1863 2463 7686
intro 7687
mp 207 7659 7688
intro 7689
dne 7690
gen 7691
gen 7692
mp 1865 7605 7693
intro 7694
spec 4959 17 4960
= 319 183
imp 7697 89
all 7698
imp 7699 89
imp 201 332
imp 7700 7701
spec 7341 208 7342
spec 7702 17 7703
spec 7345 1 7346
mp 112 7705 2830
mp 323 7704 7706
mp 1648 2463 6507
intro 7708
dne 7709
mp 510 7707 7710
mp 580 7696 7711
refl 17
law 7713
subst 1659 17 0 2463 7714
mp 6491 7712 7715
intro 7716
dne 7717
intro 7718
mp 1417 2463 7719
spec 1844 1 2463
mp 1649 7721 2463
intro 7722
intro 7723
mp 1847 7720 7724
intro 7725
intro 7726
gen 7727
gen 7728
gen 7729
gen 7730
mp 1855 7695 7731
intro 7732
+ 127 69
+ 0 70
= 7734 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
spec 1742 1 2463
spec 1741 5 7743
+ 142 69
= 7745 7735
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
+ 142 70
= 7734 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
+ 142 163
+ 282 341
= 7761 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
+ 282 163
+ 17 341
= 7770 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
= 7761 7771
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7778 7785
imp 7769 7786
+ 282 1776
= 7788 1787
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
= 7788 1778
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 1785 7802
imp 7795 7803
all 7804
spec 1774 1 2463
spec 1773 5 7806
spec 7805 17 7807
spec 7787 0 7808
+ 127 70
= 7745 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
= 1732 7762
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7778 7824
spec 1797 1 2463
spec 1796 17 7826
spec 7825 5 7827
= 70 282
imp 7829 89
all 7830
imp 7831 89
+ 282 2500
+ 17 1554
= 7833 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 7778
imp 7832 7842
= 341 599
imp 7844 89
all 7845
imp 7846 89
+ 127 6715
+ 17 2142
= 7848 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 1785
imp 7847 7857
all 7858
spec 1807 1 2463
spec 1806 127 7860
spec 7859 17 7861
spec 7843 5 7862
mp 1817 2463 2463
intro 7864
intro 7865
mp 1819 2463 7866
intro 7867
dne 7868
mp 584 2463 2463
intro 7870
intro 7871
mp 1816 7869 7872
intro 7873
dne 7874
mp 584 7863 7875
mp 1753 7876 2463
mp 7817 7828 7877
mp 7760 7809 7878
spec 1810 1 2463
spec 1809 17 7880
mp 503 2463 2463
intro 7882
intro 7883
mp 1819 2463 7884
intro 7885
dne 7886
mp 503 7881 7887
mp 7752 7879 7888
mp 7742 7744 7889
mp 371 2463 7890
mp 584 2463 7875
imp 1978 503
imp 455 7893
all 7894
imp 7895 89
imp 7832 7896
imp 7897 89
imp 7898 89
imp 5937 7899
mp 7898 2463 2463
intro 7901
intro 7902
mp 7900 2463 7903
intro 7904
dne 7905
mp 7895 2463 2463
intro 7907
intro 7908
mp 7897 7906 7909
intro 7910
dne 7911
spec 7894 1 7912
+ 282 69
= 7914 7735
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
spec 1741 127 7743
= 7914 7753
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
+ 599 163
= 7930 7762
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
= 7930 7771
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7778 7944
imp 7937 7945
+ 606 1776
= 7947 1787
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
= 7947 1778
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 1785 7961
imp 7954 7962
all 7963
spec 1773 127 7806
spec 7964 17 7965
spec 7946 0 7966
+ 282 70
= 7745 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
spec 7825 127 7827
= 70 599
imp 7977 89
all 7978
imp 7979 89
= 6716 7849
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 7778
imp 7980 7988
= 341 606
imp 7990 89
all 7991
imp 7992 89
+ 127 6736
+ 17 3071
= 7994 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 1785
imp 7993 8003
all 8004
spec 1806 142 7860
spec 8005 17 8006
spec 7989 127 8007
mp 455 8008 2463
+ 142 1554
= 7833 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
+ 599 6715
= 8018 7849
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
+ 17 6715
+ 599 2142
= 8026 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8025 8034
+ 17 6736
= 8036 6738
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8002 8043
all 8044
spec 1797 142 2463
spec 8045 127 8046
spec 8035 17 8047
mp 8017 8048 2463
mp 6712 8009 8049
mp 7975 7976 8050
mp 7929 7967 8051
mp 503 7881 2463
mp 7752 8052 8053
mp 7921 7922 8054
mp 584 7913 8055
mp 455 8056 2463
intro 8057
intro 8058
gen 8059
mp 1822 7892 8060
intro 8061
mp 1825 7891 8062
intro 8063
intro 8064
intro 8065
gen 8066
gen 8067
gen 8068
gen 8069
mp 1834 7733 8070
intro 8071
+ 0 1428
= 1777 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
+ 17 6867
= 8081 1733
imp 8082 89
all 8083
imp 8084 89
spec 8078 0 2463
+ 5 2846
= 8087 7735
spec 8083 1 2463
= 8081 1
+ 0 163
= 1 8091
= 8091 1
+ 0 1379
spec 3 1379 2463
= 8091 2
refl 7735
law 8097
subst 8096 70 1379 2638 8098
subst 8093 8094 1379 8095 8099
subst 8092 7735 1379 8100 8098
subst 2627 1379 7735 8101 2638
subst 1885 70 7735 8102 2852
+ 5 0
add0 5
law 8105
= 8081 25
refl 8087
law 8108
subst 8107 2846 0 2848 8109
subst 8090 8104 5 8106 8110
subst 8090 5 7735 8103 8111
mp 8088 8089 8112
intro 8113
mp 8085 8086 8114
intro 8115
mp 8080 2463 8116
intro 8117
gen 8118
mp 926 2463 8119
intro 8120
dne 8121
intro 8122
gen 8123
gen 8124
mp 1811 8072 8125
intro 8126
+ 127 1554
= 6704 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
+ 142 2142
= 6716 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
+ 599 6736
+ 282 3071
= 8144 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
* 606 436
+ 282 8153
= 8154 8136
imp 8155 89
all 8156
imp 8157 89
spec 8150 69 2463
* 599 69
+ 142 8160
* 599 70
+ 127 8162
= 8161 8163
spec 8156 70 2463
= 8154 1
* 6142 5
+ 142 8167
* 606 127
* 8169 17
+ 282 8170
= 8171 1
+ 282 6142
= 8173 1
= 6704 1
+ 127 6143
* 8169 5
+ 142 8177
= 8178 1
* 17 599
* 1 8180
+ 8181 127
* 606 163
+ 142 8183
= 1 8184
= 8184 1
+ 127 8181
= 143 7511
spec 15 127 2463
spec 8188 8181 8189
= 8184 143
= 8183 1
* 599 1379
* 606 2611
= 8194 1
* 1 6142
* 5 8169
= 8197 59
* 1 606
= 2142 8199
spec 66 599 2463
spec 8200 17 8201
refl 8196
law 8203
subst 8198 6142 8180 8202 8204
* 1 599
* 8206 17
* 845 1
* 5 2142
= 8208 8209
spec 85 599 5289
spec 8210 17 8211
* 1554 17
* 6715 127
= 8214 1058
spec 8200 1 8201
refl 8213
law 8217
subst 8215 1554 8206 8216 8218
= 1 8214
* 6715 1
* 606 59
= 8221 8222
* 6736 1
* 777 59
= 8224 8225
all 8226
spec 86 599 2463
spec 8227 1 8228
spec 8223 17 8229
subst 8220 8213 8193 8230 8218
subst 8195 8213 8207 8219 8231
subst 8195 8207 8196 8212 8232
subst 8195 8196 8181 8205 8233
= 8183 2142
refl 8162
law 8236
subst 8235 70 1379 2638 8237
subst 8192 8193 8181 8234 8238
refl 8163
law 8240
subst 8191 8162 8181 8239 8241
subst 8186 8187 8182 8190 8242
subst 8185 8163 8182 8243 8241
= 8178 143
= 8177 1
* 8180 1
* 127 606
* 8248 5
= 8249 1
* 17 8206
* 127 845
= 8252 1
* 1379 599
spec 6289 599 6290
* 70 599
* 163 606
= 8257 8199
refl 8256
law 8259
subst 8258 70 1379 2638 8260
= 1 8257
spec 5305 599 6301
subst 8262 8256 8251 8263 8260
subst 8253 8256 8254 8261 8264
subst 8253 8254 8181 8255 8265
* 17 1554
* 127 6715
= 8268 341
refl 8267
law 8270
subst 8269 1554 8206 8216 8271
* 8248 1
* 127 2142
= 8273 8274
spec 6299 599 6300
spec 8275 1 8276
subst 8250 8267 8251 8272 8277
subst 8250 8251 8181 8266 8278
= 8177 64
refl 6143
law 8281
subst 8280 6142 8180 8202 8282
subst 8246 8247 8181 8279 8283
refl 8176
law 8285
subst 8245 6143 8181 8284 8286
subst 8179 8187 8182 8190 8287
subst 8179 8182 8163 8244 8288
+ 142 64
= 6704 8290
= 1 8169
refl 6142
law 8293
subst 8292 6142 282 2463 8294
refl 1746
law 8296
subst 8291 282 6142 8295 8297
subst 8175 8176 8163 8289 8298
subst 8174 1746 8163 8299 2463
+ 282 1379
= 8171 8301
refl 8168
law 8303
subst 8302 6142 282 2463 8304
subst 8172 1745 8163 8300 8305
* 5 8180
+ 8307 142
= 1 8171
+ 142 8307
= 1344 7514
spec 15 142 2463
spec 8311 8307 8312
= 8171 1344
= 8170 1
* 8180 5
* 8248 17
= 8317 1
* 17 937
* 17 606
* 127 8320
= 8321 1
* 2445 599
= 6280 6306
spec 5306 17 5307
spec 8324 599 8325
* 69 599
* 436 606
= 8328 8199
refl 8327
law 8330
subst 8329 69 2445 2524 8331
= 1 8328
= 1235 6269
spec 6299 5 6300
spec 8334 599 8335
subst 8333 8327 8319 8336 8331
subst 8322 8327 8323 8332 8337
subst 8322 8323 8307 8326 8338
* 17 2500
* 606 17
* 127 8341
= 8342 341
spec 8200 5 8201
refl 8340
law 8345
subst 8343 2500 937 8344 8346
spec 8275 5 8276
subst 8318 8340 8319 8347 8348
subst 8318 8319 8307 8339 8349
= 8170 1379
refl 8167
law 8352
subst 8351 6142 8180 8202 8353
subst 8315 8316 8307 8350 8354
subst 8314 8167 8307 8355 8304
subst 8172 8310 8308 8313 8356
subst 8309 8168 8308 8357 8304
= 8154 1344
= 8153 1
* 599 2445
* 606 1998
= 8362 1
* 5 6142
* 17 8169
= 8365 70
refl 8364
law 8367
subst 8366 6142 8180 8202 8368
* 937 17
* 8320 1
* 17 2142
= 8371 8372
spec 5306 599 5307
spec 8373 17 8374
* 2500 17
* 8341 127
= 8377 1058
refl 8376
law 8379
subst 8378 2500 937 8344 8380
= 1 8377
* 8341 1
* 606 70
= 8383 8384
spec 8227 5 8228
spec 8385 17 8386
subst 8382 8376 8361 8387 8380
subst 8363 8376 8370 8381 8388
subst 8363 8370 8364 8375 8389
subst 8363 8364 8307 8369 8390
= 8153 2142
refl 8160
law 8393
subst 8392 69 2445 2524 8394
subst 8360 8361 8307 8391 8395
refl 8161
law 8397
subst 8359 8160 8307 8396 8398
subst 8166 8310 8308 8313 8399
subst 8166 8308 8168 8358 8400
subst 8166 8168 8163 8306 8401
mp 8164 8165 8402
intro 8403
mp 8158 8159 8404
intro 8405
mp 8152 2463 8406
intro 8407
gen 8408
mp 1749 2463 8409
intro 8410
dne 8411
mp 8143 2463 8412
intro 8413
gen 8414
mp 1752 2463 8415
intro 8416
dne 8417
mp 8135 2463 8418
intro 8419
gen 8420
mp 1801 2463 8421
intro 8422
dne 8423
intro 8424
intro 8425
gen 8426
gen 8427
gen 8428
gen 8429
mp 1808 8127 8430
intro 8431
spec 6710 1 2463
= 1778 1777
spec 6698 5 2463
+ 142 6135
= 1 8436
refl 1777
law 8438
subst 8437 1777 1778 2463 8439
mp 8434 8435 8440
intro 8441
mp 6700 8433 8442
intro 8443
mp 6712 2463 8444
intro 8445
gen 8446
mp 1781 2463 8447
intro 8448
dne 8449
mp 6703 2463 8450
intro 8451
gen 8452
mp 1784 2463 8453
intro 8454
dne 8455
intro 8456
gen 8457
gen 8458
gen 8459
mp 1798 8432 8460
intro 8461
= 7833 8128
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
= 8018 8136
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
+ 606 6736
= 8477 8145
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
+ 777 4974
+ 599 3203
= 8485 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
* 777 148
+ 606 8494
= 8495 8145
imp 8496 89
all 8497
imp 8498 89
spec 8491 150 2463
* 606 150
+ 599 8501
* 606 25
+ 142 8503
= 8502 8504
spec 8497 25 2463
= 8495 1
+ 599 8169
+ 8508 6715
* 777 142
+ 606 8510
* 777 17
+ 8511 8512
= 8513 1
+ 282 8341
+ 8515 6715
+ 599 7199
+ 8517 8512
= 8518 1
+ 6716 8341
+ 599 8512
+ 8521 7199
= 8522 1
+ 8136 8341
+ 282 6736
+ 8525 7199
= 8526 1
+ 8320 142
+ 8199 8528
* 777 150
+ 282 8530
= 1 8531
= 8531 1
+ 8199 8320
+ 142 8534
* 127 777
+ 1012 8536
+ 282 8537
= 8538 1
+ 142 8320
+ 8199 8540
+ 282 8536
+ 1012 8542
+ 1012 1
= 8543 8544
spec 8311 8320 8312
refl 8541
law 8547
subst 8545 8540 8528 8546 8548
+ 282 8544
+ 1012 1344
= 8550 8551
+ 599 8
+ 5 1503
= 8553 8554
all 8555
spec 34 142 2463
spec 8556 8199 8557
spec 8552 8320 8558
subst 8539 8541 8529 8549 8559
= 8531 1344
= 8530 1
* 606 42
+ 5 127
* 777 8564
= 8565 1
+ 2142 8341
+ 6736 7199
= 8568 1
+ 8199 8341
+ 1012 7199
= 8571 8544
* 1 777
= 3071 8573
spec 66 606 2463
spec 8574 17 8575
refl 8570
law 8577
subst 8572 8341 8320 8576 8578
+ 1 7199
= 8568 8580
spec 8574 1 8575
refl 8567
law 8583
subst 8581 2142 8199 8582 8584
subst 8569 8570 8534 8579 8585
* 777 8
+ 6736 3071
= 8587 8588
* 810 8
+ 4974 3203
= 8590 8591
all 8592
spec 74 606 2463
spec 8593 1 8594
spec 8589 17 8595
subst 8566 8567 8534 8586 8596
= 8530 3071
+ 1 127
= 128 8599
spec 15 17 2463
spec 8600 1 8601
refl 8503
law 8603
subst 8598 25 42 8602 8604
subst 8562 8563 8534 8597 8605
refl 8504
law 8607
subst 8561 8503 8534 8606 8608
subst 8533 8535 8529 8560 8609
subst 8532 8504 8529 8610 8608
+ 8199 142
+ 8612 8320
+ 1012 282
+ 8614 8536
= 8615 1
+ 8614 1
= 8617 8551
* 17 810
+ 8619 5
+ 8620 1
+ 8619 8
= 8621 8622
all 8623
spec 23 8199 2463
spec 8624 142 8625
spec 8618 8320 8626
subst 8616 8541 8529 8549 8627
+ 8612 8341
+ 8614 7199
= 8630 8617
refl 8629
law 8632
subst 8631 8341 8320 8576 8633
= 8526 8580
= 8525 1
+ 142 8199
spec 8311 8199 8312
= 8525 1344
refl 8136
law 8640
subst 8639 2142 8199 8582 8641
subst 8636 8637 8612 8638 8642
refl 8524
law 8644
subst 8635 8136 8612 8643 8645
subst 8527 8629 8613 8634 8646
subst 8527 8613 8529 8628 8647
subst 8527 8529 8504 8611 8648
= 8522 8580
refl 8520
law 8651
subst 8650 6716 8136 2463 8652
subst 8523 8524 8504 8649 8653
+ 8320 282
+ 845 8655
= 1 8522
+ 845 282
+ 8658 8320
* 17 777
+ 8660 599
+ 8661 8536
= 8662 1
+ 282 8320
+ 845 8664
+ 599 8536
+ 8660 8666
+ 8660 1
= 8667 8668
+ 1 599
= 1503 8670
spec 15 282 2463
spec 8671 8320 8672
refl 8665
law 8674
subst 8669 8664 8655 8673 8675
+ 8661 1
+ 8660 1503
= 8677 8678
* 127 810
+ 8680 5
+ 8681 1
+ 8680 8
= 8682 8683
all 8684
spec 23 845 2463
spec 8685 282 8686
spec 8679 8320 8687
subst 8663 8665 8656 8676 8688
+ 8658 8341
+ 8661 7199
= 8691 8677
refl 8690
law 8693
subst 8692 8341 8320 8576 8694
= 8521 1
+ 282 845
spec 8671 845 8672
= 8521 1503
spec 8574 5 8575
refl 6716
law 8701
subst 8699 6715 845 8700 8702
subst 8696 8697 8658 8698 8703
subst 8650 6716 8658 8704 8652
subst 8523 8690 8659 8695 8705
subst 8523 8659 8656 8689 8706
subst 8657 8520 8656 8707 8652
+ 8655 845
+ 8536 599
+ 8710 8660
= 8711 1
+ 8320 8658
+ 8536 8668
+ 8536 1
+ 8660 8715
= 8714 8716
* 142 810
+ 8718 8
+ 8718 1
+ 5 8720
= 8719 8721
all 8722
spec 34 8320 2463
spec 8723 845 8724
spec 8717 282 8725
+ 8320 8697
+ 599 8660
+ 8536 8728
= 8729 8715
refl 8727
law 8731
subst 8730 8697 8658 8698 8732
+ 8710 1
+ 8536 1503
= 8734 8735
+ 8718 5
+ 8737 1
= 8738 8719
all 8739
spec 23 8320 2463
spec 8740 282 8741
spec 8736 845 8742
subst 8712 8727 8713 8733 8743
subst 8712 8713 8656 8726 8744
+ 8655 6715
+ 8710 8512
= 8747 8734
refl 8746
law 8749
subst 8748 6715 845 8700 8750
+ 1 8512
= 8518 8752
= 8517 1
= 8517 1503
refl 8515
law 8756
subst 8755 8341 8320 8576 8757
subst 8754 8664 8655 8673 8758
refl 8516
law 8760
subst 8753 8515 8655 8759 8761
subst 8519 8746 8709 8751 8762
subst 8519 8709 8656 8745 8763
subst 8519 8656 8520 8708 8764
subst 8519 8520 8504 8654 8765
= 8513 8752
refl 8509
law 8768
subst 8767 8508 8515 2463 8769
subst 8514 8516 8504 8766 8770
+ 8248 599
+ 845 8772
= 1 8513
+ 8772 845
* 142 777
+ 8776 606
+ 8777 8660
= 8778 1
+ 845 599
+ 8248 8780
+ 8776 8668
+ 8776 1
+ 8660 8783
= 8782 8784
* 282 810
+ 8786 8
+ 8786 1
+ 5 8788
= 8787 8789
all 8790
spec 34 8248 2463
spec 8791 845 8792
spec 8785 599 8793
+ 599 845
+ 8248 8795
+ 606 8660
+ 8776 8797
= 8798 8783
+ 1 606
= 2097 8800
spec 15 599 2463
spec 8801 845 8802
refl 8796
law 8804
subst 8799 8795 8780 8803 8805
+ 8777 1
+ 8776 2097
= 8807 8808
+ 8786 5
+ 8810 1
= 8811 8787
all 8812
spec 23 8248 2463
spec 8813 599 8814
spec 8809 845 8815
subst 8779 8796 8781 8806 8816
subst 8779 8781 8773 8794 8817
+ 8772 6715
+ 8777 8512
= 8820 8807
refl 8819
law 8822
subst 8821 6715 845 8700 8823
= 8511 1
+ 599 8248
spec 8801 8248 8802
= 8511 2097
spec 8574 127 8575
refl 8508
law 8830
subst 8828 8169 8248 8829 8831
subst 8825 8826 8772 8827 8832
subst 8767 8508 8772 8833 8769
subst 8514 8819 8775 8824 8834
subst 8514 8775 8773 8818 8835
subst 8774 8509 8773 8836 8769
+ 845 8248
+ 599 8838
+ 8660 8776
+ 606 8840
= 8841 1
+ 845 8826
+ 606 8776
+ 8660 8844
= 8845 8668
refl 8843
law 8847
subst 8846 8826 8772 8827 8848
+ 606 8668
+ 8660 2097
= 8850 8851
+ 777 8
+ 5 2999
= 8853 8854
all 8855
spec 34 599 2463
spec 8856 845 8857
spec 8852 8248 8858
subst 8842 8843 8773 8849 8859
= 8495 2097
= 8494 1
* 606 8564
+ 17 142
* 777 8864
= 8865 1
+ 6715 8169
+ 8512 8510
= 8868 1
+ 845 8169
+ 8660 8510
= 8871 8668
refl 8870
law 8873
subst 8872 8169 8248 8829 8874
+ 1 8510
= 8868 8876
refl 8867
law 8878
subst 8877 6715 845 8700 8879
subst 8869 8870 8838 8875 8880
* 777 25
+ 8512 3071
= 8882 8883
spec 8593 5 8594
spec 8884 127 8885
subst 8866 8867 8838 8881 8886
= 8494 3071
spec 8188 5 8189
refl 8501
law 8890
subst 8888 150 8564 8889 8891
subst 8862 8863 8838 8887 8892
refl 8502
law 8894
subst 8861 8501 8838 8893 8895
subst 8507 8839 8773 8860 8896
subst 8507 8773 8509 8837 8897
subst 8507 8509 8504 8771 8898
mp 8505 8506 8899
intro 8900
mp 8499 8500 8901
intro 8902
mp 8493 2463 8903
intro 8904
gen 8905
mp 8139 2463 8906
intro 8907
dne 8908
mp 8484 2463 8909
intro 8910
gen 8911
mp 8142 2463 8912
intro 8913
dne 8914
mp 8476 2463 8915
intro 8916
gen 8917
mp 1749 2463 8918
intro 8919
dne 8920
mp 8469 2463 8921
intro 8922
gen 8923
mp 1752 2463 8924
intro 8925
dne 8926
intro 8927
intro 8928
gen 8929
gen 8930
gen 8931
gen 8932
mp 1775 8462 8933
intro 8934
+ 127 161
= 1428 8936
imp 8937 89
all 8938
imp 8939 89
= 1428 161
imp 8941 89
all 8942
imp 8943 89
+ 142 5
= 1283 8945
imp 8946 89
all 8947
imp 8948 89
= 1283 142
imp 8950 89
all 8951
imp 8952 89
imp 8949 8953
imp 1287 8954
= 1554 18
imp 8956 89
all 8957
imp 8958 89
imp 8959 2910
imp 1597 8960
all 8961
spec 1730 127 2463
spec 8962 17 8963
spec 8955 163 8964
= 163 163
spec 8942 5 2463
mp 8966 8967 2634
intro 8968
mp 8944 8965 8969
= 341 1732
spec 8938 1 2463
= 1 8936
refl 1732
law 8974
subst 8973 1732 1733 2463 8975
+ 0 1776
= 1 8977
= 8977 1
+ 0 1058
spec 3 1058 2463
= 8977 2
refl 1733
law 8983
subst 8982 341 1058 5335 8984
subst 8979 8980 1058 8981 8985
subst 8978 1733 1058 8986 8984
subst 2520 1058 1733 8987 5335
subst 2520 1733 1732 8976 8988
mp 8971 8972 8989
intro 8990
mp 8940 8970 8991
mp 1802 2463 8992
intro 8993
gen 8994
mp 1736 2463 8995
intro 8996
dne 8997
mp 345 2463 8998
intro 8999
gen 9000
mp 1739 2463 9001
intro 9002
dne 9003
intro 9004
gen 9005
gen 9006
mp 1743 8935 9007
intro 9008
+ 5 17
= 341 9010
imp 9011 89
all 9012
imp 9013 89
= 1428 17
imp 9015 89
all 9016
imp 9017 89
= 1428 18
imp 9019 89
all 9020
imp 9021 89
imp 9022 1432
imp 9018 9023
= 1283 18
imp 9025 89
all 9026
imp 9027 89
imp 9028 1287
imp 1391 9029
all 9030
spec 1725 17 2463
spec 9031 1 9032
spec 9024 5 9033
mp 931 9034 2463
spec 6996 1 6997
subst 1432 8 13 9036 2463
mp 9014 9035 9037
intro 9038
intro 9039
gen 9040
gen 9041
gen 9042
mp 1731 9009 9043
intro 9044
= 1428 2196
imp 9046 89
all 9047
= 1283 127
imp 9049 89
all 9050
imp 9051 89
+ 3610 1
= 9053 142
imp 9054 89
all 9055
imp 9056 89
spec 102 142 2463
subst 1597 0 17 7715 9058
intro 9059
= 128 0
imp 9061 89
all 9062
imp 9063 89
spec 1633 17 2463
+ 127 142
+ 9066 1
+ 0 142
= 9067 9068
imp 9069 89
all 9070
imp 9071 89
+ 8945 1
+ 0 5
= 9073 9074
imp 9075 89
all 9076
imp 9077 89
= 143 0
imp 9079 89
all 9080
imp 9081 89
imp 9078 9082
+ 562 1
= 9084 18
imp 9085 89
all 9086
imp 9087 89
imp 9088 2806
all 9089
spec 181 17 2463
spec 9090 0 9091
spec 9083 127 9092
= 9053 9068
imp 9094 89
all 9095
imp 9096 89
= 9067 3610
imp 9098 89
all 9099
imp 9100 89
+ 142 282
+ 9102 1
= 9103 3732
imp 9104 89
all 9105
imp 9106 89
+ 3732 1
= 9108 5
imp 9109 89
all 9110
imp 9111 89
= 9103 5
imp 9113 89
all 9114
imp 9115 89
imp 9112 9116
imp 9107 9117
+ 0 127
+ 282 599
+ 9120 1
= 9121 17
imp 9122 89
all 9123
imp 9124 89
= 9121 5
imp 9126 89
all 9127
imp 9128 89
imp 123 9129
imp 9125 9130
all 9131
+ 17 127
spec 140 9133 2463
spec 9132 2196 9134
spec 9118 9119 9135
= 9133 2196
= 9066 1
imp 9138 9116
spec 125 9133 2463
spec 9139 2196 9140
spec 8188 17 8189
refl 2196
law 9143
subst 3611 2196 9133 9142 9144
mp 9137 9141 9145
mp 9101 9136 9146
= 143 9068
imp 9148 89
all 9149
imp 9150 89
= 9108 282
imp 9152 89
all 9153
imp 9154 89
imp 2810 9112
imp 9155 9156
+ 599 282
+ 9158 1
= 9159 17
imp 9160 89
all 9161
imp 9162 89
= 9159 5
imp 9164 89
all 9165
imp 9166 89
imp 123 9167
imp 9163 9168
all 9169
spec 140 2196 2463
spec 9170 127 9171
spec 9157 9119 9172
mp 9057 9173 2463
= 127 9119
imp 2481 2810
spec 125 127 2463
spec 9176 9119 9177
= 1 9068
spec 3 127 2463
refl 9119
law 9181
subst 9179 9119 127 9180 9182
mp 9175 9178 9183
mp 9151 9174 9184
mp 9097 9147 9185
mp 9072 9093 9186
mp 9064 9065 9187
mp 1233 9060 9188
intro 9189
= 7137 142
imp 9191 89
all 9192
imp 9193 89
= 9053 1744
imp 9195 89
all 9196
imp 9197 89
= 9108 6142
imp 9199 89
all 9200
imp 9201 89
+ 6142 1
= 9203 5
imp 9204 89
all 9205
imp 9206 89
imp 9207 9112
imp 9202 9208
spec 9170 1428 9171
spec 9209 127 9210
= 2196 1428
= 3610 1
imp 9213 9112
spec 125 2196 2463
spec 9214 1428 9215
= 1 1744
refl 1428
law 9218
subst 9217 1428 2196 2463 9219
mp 9212 9216 9220
mp 9198 9211 9221
= 6924 142
imp 9223 89
all 9224
imp 9225 89
= 7137 6135
imp 9227 89
all 9228
imp 9229 89
= 9203 5102
imp 9231 89
all 9232
imp 9233 89
+ 5102 1
= 9235 5
imp 9236 89
all 9237
imp 9238 89
imp 9239 9207
imp 9234 9240
+ 8169 1
= 9242 17
imp 9243 89
all 9244
imp 9245 89
= 9242 5
imp 9247 89
all 9248
imp 9249 89
imp 123 9250
imp 9246 9251
all 9252
spec 140 1428 2463
spec 9253 1776 9254
spec 9241 127 9255
= 1344 282
imp 9257 89
all 9258
imp 9259 89
= 1503 599
imp 9261 89
all 9262
imp 9263 89
= 9203 2500
imp 9265 89
all 9266
imp 9267 89
imp 123 9268
imp 9264 9269
= 2097 606
imp 9271 89
all 9272
imp 9273 89
+ 8341 1
= 9275 6715
imp 9276 89
all 9277
imp 9278 89
imp 123 9279
imp 9274 9280
all 9281
= 2999 127
imp 9283 89
all 9284
imp 9285 89
+ 8512 1
= 9287 163
imp 9288 89
all 9289
imp 9290 89
imp 123 9291
imp 9286 9292
all 9293
all 9294
spec 172 142 2463
spec 9295 142 9296
spec 9282 1 9297
spec 9270 5 9298
spec 107 142 2463
mp 9260 9299 9300
imp 375 367
spec 221 5 2463
spec 9302 1 9303
mp 215 9304 2463
mp 219 9301 9305
mp 9230 9256 9306
= 1776 127
= 6135 1
imp 9309 9239
spec 125 1776 2463
spec 9310 127 9311
mp 9308 9312 2463
mp 9226 9307 9313
mp 9194 9222 9314
mp 9057 9190 9315
mp 9052 2463 9316
intro 9317
= 1554 142
imp 9319 89
all 9320
imp 9321 89
spec 9320 1 2463
= 6696 3610
+ 1 2500
= 9325 7511
= 2500 142
imp 9326 9327
+ 1 8341
= 9329 13
= 8341 5
imp 9330 9331
all 9332
spec 46 1283 2463
spec 9333 127 9334
spec 9328 142 9335
= 7833 1
+ 6135 1283
+ 5102 2500
= 9339 1
* 282 25
* 599 150
= 9342 1
= 9342 1554
refl 9341
law 9345
subst 9344 25 5 2463 9346
subst 9343 1744 3610 2463 9347
= 1 9342
* 599 128
+ 5102 1554
= 9350 9351
* 606 8
+ 6715 2142
= 9353 9354
all 9355
spec 74 282 2463
spec 9356 17 9357
spec 9352 1 9358
subst 9349 9341 9338 9359 9346
subst 9340 9341 3610 9348 9360
= 7833 9325
= 1 5102
refl 6135
law 9364
subst 9363 6135 142 2463 9365
refl 6696
law 9367
subst 9362 142 6135 9366 9368
subst 9337 9338 3610 9361 9369
mp 9324 9336 9370
mp 9049 9323 9371
intro 9372
mp 9322 2463 9373
intro 9374
gen 9375
mp 122 2463 9376
intro 9377
dne 9378
mp 9052 2463 9379
intro 9380
mp 215 9318 9381
intro 9382
dne 9383
mp 9052 2463 9384
intro 9385
gen 9386
mp 9048 2463 9387
intro 9388
dne 9389
mp 9018 2463 9390
intro 9391
gen 9392
mp 344 2463 9393
intro 9394
dne 9395
intro 9396
intro 9397
gen 9398
gen 9399
gen 9400
mp 1726 9045 9401
intro 9402
mp 1701 2463 2463
intro 9404
intro 9405
mp 1703 2463 9406
intro 9407
dne 9408
mp 371 2463 2463
intro 9410
intro 9411
mp 1700 9409 9412
intro 9413
dne 9414
mp 371 2463 9415
mp 1703 2463 7884
intro 9417
dne 9418
mp 503 2463 9419
imp 584 503
imp 455 9421
all 9422
imp 9423 89
imp 5821 9424
imp 9425 89
imp 9426 89
imp 5937 9427
mp 9426 2463 2463
intro 9429
intro 9430
mp 9428 2463 9431
intro 9432
dne 9433
mp 9423 2463 2463
intro 9435
intro 9436
mp 9425 9434 9437
intro 9438
dne 9439
spec 9422 1 9440
mp 584 9441 2463
mp 503 9442 2463
intro 9443
intro 9444
gen 9445
mp 1707 9420 9446
intro 9447
mp 1710 9416 9448
intro 9449
intro 9450
gen 9451
gen 9452
gen 9453
mp 1717 9403 9454
intro 9455
imp 1672 89
all 9457
imp 9458 89
imp 6917 89
all 9460
imp 9461 89
spec 9460 1 2463
imp 1843 6917
imp 1884 6948
all 9465
imp 7043 6975
all 9467
all 9468
spec 1676 127 2463
spec 9469 17 9470
spec 9466 5 9471
spec 9464 1 9472
mp 1649 9473 2463
mp 1672 9463 9474
intro 9475
mp 9462 2463 9476
intro 9477
gen 9478
mp 1651 2463 9479
intro 9480
dne 9481
mp 9459 2463 9482
intro 9483
gen 9484
mp 1654 7619 9485
intro 9486
dne 9487
mp 1693 2463 9488
intro 9489
= 5 5
imp 206 9491
+ 59 17
= 9493 17
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 201 9498
imp 9499 89
imp 332 9500
imp 9501 89
imp 9492 9502
imp 9503 89
spec 1691 5 2463
intro 2727
mp 9492 2463 9506
mp 9501 9507 7682
intro 9508
mp 9504 9505 9509
intro 9510
mp 1693 2463 9511
intro 9512
mp 207 9490 9513
intro 9514
dne 9515
gen 9516
gen 9517
mp 1695 9456 9518
intro 9519
mp 1660 2463 7719
mp 510 2463 7710
spec 1663 5 2463
mp 1648 2463 7058
intro 9524
dne 9525
mp 1646 9523 9526
intro 9527
mp 1665 9522 9528
intro 9529
intro 9530
mp 1669 9521 9531
intro 9532
intro 9533
gen 9534
gen 9535
gen 9536
gen 9537
mp 1677 9520 9538
intro 9539
spec 425 1 2463
mp 332 9541 2463
imp 6828 89
all 9543
imp 9544 89
imp 6841 89
all 9546
imp 9547 89
subst 1622 5 208 2463 2727
= 7 183
imp 9550 89
all 9551
imp 9552 89
+ 7416 5
= 9554 142
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9553 9559
imp 9560 89
imp 9561 89
all 9562
spec 403 1 2463
spec 402 17 9564
+ 7428 1
= 9566 282
imp 9567 89
imp 6462 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
= 7 650
imp 9577 89
all 9578
imp 9579 89
+ 655 1
= 9581 599
imp 9582 89
imp 9580 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
spec 9589 1 2463
imp 673 9556
imp 9593 89
spec 9571 5 2463
mp 673 2463 2463
mp 9555 9596 2463
intro 9597
mp 9594 9595 9598
intro 9599
mp 9573 9592 9600
intro 9601
mp 9591 2463 9602
intro 9603
gen 9604
mp 9557 2463 9605
intro 9606
dne 9607
intro 9608
mp 9558 2463 2463
intro 9610
intro 9611
mp 9560 2463 9612
intro 9613
dne 9614
mp 9558 9609 9615
intro 9616
mp 9553 2463 2463
intro 9618
intro 9619
mp 9560 2463 9620
intro 9621
dne 9622
mp 9553 9617 9623
intro 9624
mp 9561 9625 2463
mp 9576 2463 9626
intro 9627
gen 9628
mp 9563 9565 9629
intro 9630
dne 9631
subst 9548 208 5 9549 9632
mp 9545 2463 9633
intro 9634
gen 9635
mp 211 9542 9636
intro 9637
dne 9638
intro 9639
gen 9640
gen 9641
mp 1658 9540 9642
intro 9643
mp 102 2463 6244
spec 92 1 2463
mp 92 2463 9646
intro 2463
intro 9648
gen 9649
mp 1637 9647 9650
intro 9651
mp 1640 9645 9652
intro 9653
gen 9654
mp 1644 9644 9655
intro 9656
spec 229 1 2463
spec 228 0 9658
mp 1632 9659 2463
mp 112 9660 2830
intro 9661
gen 9662
mp 1634 9657 9663
intro 9664
imp 2174 2136
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 2150
imp 9671 89
imp 9672 89
imp 2300 9673
imp 9674 89
imp 9675 89
imp 2159 9676
imp 9677 89
imp 2959 2302
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 2310
imp 9684 89
imp 9685 89
imp 2924 9686
imp 9687 89
imp 9688 89
imp 2923 9689
imp 9690 89
= 17 142
imp 9691 9692
imp 9678 9693
imp 3919 5507
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
= 3071 127
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 3070 9704
imp 3069 9705
imp 9706 89
imp 9699 9707
imp 9708 89
imp 9709 89
imp 3905 9710
imp 9711 89
imp 9712 89
imp 3904 9713
imp 9714 89
imp 3126 1610
imp 9715 9716
all 9717
imp 3258 7142
imp 3993 9719
all 9720
all 9721
spec 3375 5 3482
spec 9722 1 9723
spec 9718 127 9724
spec 9694 17 9725
mp 1609 9726 2463
mp 1570 9727 2463
mp 6880 2463 9728
intro 9729
gen 9730
mp 1620 2463 9731
intro 9732
dne 9733
intro 9734
gen 9735
intro 9736
gen 9737
gen 9738
gen 9739
gen 9740
mp 1629 9665 9741
intro 9742
imp 1507 89
= 8 282
imp 9745 89
all 9746
imp 9747 89
imp 9748 2481
imp 2810 9749
spec 229 127 2463
spec 9750 5 9751
imp 1541 1978
all 9753
imp 9754 1329
imp 1329 9754
imp 9756 89
imp 9755 9757
imp 1586 1587
all 9759
imp 2174 2301
all 9761
imp 2959 2488
all 9763
imp 9764 7384
imp 7384 9764
imp 9766 89
imp 9765 9767
imp 9768 89
imp 2184 9769
imp 9762 9770
imp 2096 9771
imp 2083 9772
imp 3103 3104
all 9774
imp 3058 2087
all 9776
= 1503 17
imp 9778 89
all 9779
imp 9780 89
imp 9777 9781
imp 9781 9777
imp 9783 89
imp 9782 9784
imp 9785 89
imp 3115 9786
imp 9775 9787
imp 3070 9788
imp 3069 9789
all 9790
imp 3235 1280
all 9792
imp 3190 584
all 9794
= 2097 17
imp 9796 89
all 9797
imp 9798 89
imp 9795 9799
imp 9799 9795
imp 9801 89
imp 9800 9802
imp 9803 89
imp 3247 9804
imp 9793 9805
imp 1234 9806
imp 3201 9807
all 9808
all 9809
imp 3347 1280
all 9811
imp 3302 584
all 9813
imp 9814 1329
imp 1329 9814
imp 9816 89
imp 9815 9817
imp 9818 89
imp 3359 9819
imp 9812 9820
imp 1234 9821
imp 3313 9822
all 9823
all 9824
all 9825
spec 1342 282 2463
spec 9826 127 9827
spec 9810 142 9828
spec 9791 5 9829
spec 9773 1 9830
= 2097 5
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9836 7159
spec 646 282 2463
spec 9837 51 9838
mp 9744 9839 2463
mp 1552 9831 9840
mp 1553 9841 2463
imp 2318 9762
imp 3126 9775
all 9844
imp 3235 1418
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 1234 3247
imp 3201 9851
imp 9852 89
imp 9850 9853
imp 9854 89
imp 9855 89
imp 1417 9856
imp 9857 89
imp 9858 89
imp 3220 9859
imp 9860 89
imp 9861 9793
all 9862
all 9863
spec 1449 282 2463
spec 9864 142 9865
spec 9845 5 9866
spec 9843 1 9867
mp 1609 9868 2463
mp 9760 9842 9869
imp 2318 2309
imp 3126 3117
all 9872
imp 9861 9852
all 9874
all 9875
spec 1454 282 2463
spec 9876 142 9877
spec 9873 5 9878
spec 9871 1 9879
mp 1609 9880 2463
mp 1552 9881 9840
mp 1553 9882 2463
mp 1598 9870 9883
mp 9755 2463 2463
intro 9885
intro 9886
mp 9758 9884 9887
intro 9888
dne 9889
imp 9691 9764
imp 3103 2087
all 9892
imp 3126 9893
all 9894
imp 3235 584
all 9896
imp 9861 9897
all 9898
all 9899
spec 1461 282 2463
spec 9900 142 9901
spec 9895 127 9902
spec 9891 17 9903
mp 1570 9904 2463
mp 9754 9890 9905
mp 1329 9752 9906
imp 1586 1978
all 9908
imp 9909 6363
imp 6363 9909
imp 9911 89
imp 9910 9912
imp 1541 1542
all 9914
imp 2959 2301
all 9916
imp 2174 2488
all 9918
imp 9919 7380
imp 7380 9919
imp 9921 89
imp 9920 9922
imp 9923 89
imp 2184 9924
imp 9917 9925
imp 2096 9926
imp 2083 9927
imp 3919 2087
all 9929
imp 9930 1329
imp 1329 9930
imp 9932 89
imp 9931 9933
imp 9934 89
imp 3115 9935
imp 9775 9936
imp 3070 9937
imp 3069 9938
all 9939
imp 3980 584
all 9941
imp 9942 2806
imp 2806 9942
imp 9944 89
imp 9943 9945
imp 9946 89
imp 3247 9947
imp 9793 9948
imp 1234 9949
imp 3201 9950
all 9951
all 9952
spec 9826 5 9827
spec 9953 142 9954
spec 9940 127 9955
spec 9928 17 9956
mp 1552 9957 9840
mp 1553 9958 2463
imp 9691 9917
spec 9845 127 9866
spec 9960 17 9961
mp 1570 9962 2463
mp 9915 9959 9963
imp 9691 2309
spec 9873 127 9878
spec 9965 17 9966
mp 1570 9967 2463
mp 1552 9968 9840
mp 1553 9969 2463
mp 1559 9964 9970
mp 9910 2463 2463
intro 9972
intro 9973
mp 9913 9971 9974
intro 9975
dne 9976
imp 2318 9919
spec 9895 5 9902
spec 9978 1 9979
mp 1609 9980 2463
mp 9909 9977 9981
mp 6363 9907 9982
mp 1610 2463 9983
intro 9984
imp 1586 1471
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 1481 1598
imp 1552 9991
imp 9992 89
imp 9990 9993
imp 9994 89
imp 9995 89
imp 1469 9996
imp 9997 89
imp 9998 89
imp 1571 9999
imp 10000 89
imp 1468 1233
imp 2174 1471
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 1481 2184
imp 2083 10008
imp 10009 89
imp 10007 10010
imp 10011 89
imp 10012 89
imp 10002 10013
imp 10014 89
imp 10015 89
imp 2159 10016
imp 10017 89
imp 10018 1233
imp 3103 1471
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 1481 3115
imp 3069 10025
imp 10026 89
imp 10024 10027
imp 10028 89
imp 10029 89
imp 1469 10030
imp 10031 89
imp 10032 89
imp 3088 10033
imp 10034 89
imp 10035 1415
all 10036
spec 1496 282 2463
spec 10037 5 10038
spec 10019 1 10039
imp 206 1233
= 1379 5
imp 10042 89
imp 2174 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 207 2147
imp 2083 10049
imp 10050 89
imp 10048 10051
imp 10052 89
imp 10053 89
imp 10041 10054
imp 10055 89
imp 10056 89
imp 2159 10057
imp 10058 89
subst 10059 142 0 2463 2463
mp 10001 10040 10060
subst 1622 5 0 10061 2727
imp 1468 1350
imp 6238 89
imp 1541 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 1481 1559
imp 1552 10070
imp 10071 89
imp 10069 10072
imp 10073 89
imp 10074 89
imp 10063 10075
imp 10076 89
imp 10077 89
imp 1508 10078
imp 10079 89
imp 1468 1509
imp 2959 1471
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 10010
imp 10087 89
imp 10088 89
imp 10081 10089
imp 10090 89
imp 10091 89
imp 2923 10092
imp 10093 89
imp 10094 1509
spec 10037 127 10038
spec 10095 17 10096
imp 206 1509
= 2628 5
imp 10099 89
imp 2959 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
= 2142 142
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 207 10110
imp 2083 10111
imp 10112 89
imp 10105 10113
imp 10114 89
imp 10115 89
imp 10098 10116
imp 10117 89
imp 10118 89
imp 2923 10119
imp 10120 89
subst 10121 142 0 2463 2463
mp 10080 10097 10122
subst 2481 0 5 10062 10123
mp 1610 2463 10124
intro 10125
mp 1553 9985 10126
intro 10127
dne 10128
mp 1610 2463 10129
intro 10130
imp 2318 2159
imp 3126 3088
all 10133
imp 9861 3220
all 10135
all 10136
spec 1501 282 2463
spec 10137 142 10138
spec 10134 5 10139
spec 10132 1 10140
mp 1609 10141 2463
mp 1507 10142 2463
subst 1622 5 0 10143 2727
imp 9691 2923
spec 10134 127 10139
spec 10145 17 10146
mp 1570 10147 2463
mp 1507 10148 2463
subst 2481 0 5 10144 10149
mp 1610 2463 10150
intro 10151
mp 9744 10131 10152
intro 10153
dne 10154
intro 10155
intro 10156
gen 10157
gen 10158
gen 10159
gen 10160
gen 10161
gen 10162
mp 1618 9743 10163
intro 10164
mp 1414 2463 2463
intro 10166
mp 1435 2463 2463
intro 10168
intro 10169
mp 1437 2463 10170
intro 10171
dne 10172
mp 1435 10167 10173
intro 10174
mp 1423 2463 2463
intro 10176
intro 10177
mp 1437 2463 10178
intro 10179
dne 10180
mp 1423 10175 10181
intro 10182
mp 1438 2463 2463
intro 10184
intro 10185
mp 1440 2463 10186
intro 10187
dne 10188
mp 1438 10183 10189
intro 10190
mp 1417 2463 2463
intro 10192
intro 10193
mp 1440 2463 10194
intro 10195
dne 10196
mp 1417 10191 10197
intro 10198
mp 1441 2463 2463
intro 10200
intro 10201
mp 1443 2463 10202
intro 10203
dne 10204
mp 1441 10199 10205
intro 10206
mp 1416 2463 2463
intro 10208
intro 10209
mp 1443 2463 10210
intro 10211
dne 10212
mp 1416 10207 10213
intro 10214
mp 1444 10215 2463
intro 10216
intro 10217
gen 10218
gen 10219
gen 10220
gen 10221
mp 1502 10165 10222
intro 10223
mp 1468 2463 2833
intro 10225
mp 1484 2463 2463
intro 10227
intro 10228
mp 1486 2463 10229
intro 10230
dne 10231
mp 1484 10226 10232
intro 10233
mp 1476 2463 2463
intro 10235
intro 10236
mp 1486 2463 10237
intro 10238
dne 10239
mp 1476 10234 10240
intro 10241
mp 1487 2463 2463
intro 10243
intro 10244
mp 1489 2463 10245
intro 10246
dne 10247
mp 1487 10242 10248
intro 10249
mp 1469 2463 2463
intro 10251
intro 10252
mp 1489 2463 10253
intro 10254
dne 10255
mp 1469 10250 10256
intro 10257
mp 1490 2463 2463
intro 10259
intro 10260
mp 1492 2463 10261
intro 10262
dne 10263
mp 1490 10258 10264
intro 10265
mp 1467 2463 2463
intro 10267
intro 10268
mp 1492 2463 10269
intro 10270
dne 10271
mp 1467 10266 10272
intro 10273
mp 1493 10274 2463
intro 10275
gen 10276
gen 10277
gen 10278
mp 1497 10224 10279
intro 10280
spec 582 5 2463
imp 1378 1380
imp 1570 10283
imp 2959 2136
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 2150
imp 10290 89
imp 10291 89
imp 2924 10292
imp 10293 89
imp 10294 89
imp 2923 10295
imp 10296 89
imp 1541 1587
imp 10297 10298
all 10299
imp 3005 1233
imp 3524 3921
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 3934
imp 10307 89
imp 10308 89
imp 10301 10309
imp 10310 89
imp 10311 89
imp 3510 10312
imp 10313 89
imp 2336 2301
imp 10314 10315
all 10316
all 10317
imp 3135 1233
imp 1180 3159
all 10320
all 10321
imp 10322 1367
imp 10323 89
imp 10324 89
imp 262 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 1381
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
= 3203 17
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 1387 10343
imp 3201 10344
imp 10345 89
imp 10338 10346
imp 10347 89
imp 10348 89
imp 1351 10349
imp 10350 89
imp 10351 89
imp 10319 10352
imp 10353 89
imp 3103 1280
imp 10354 10355
all 10356
all 10357
all 10358
spec 1409 142 2463
spec 10359 127 10360
spec 10318 17 10361
spec 10300 5 10362
spec 10284 1 10363
mp 1403 10364 2463
mp 1224 10365 2463
mp 1280 10282 10366
intro 10367
intro 10368
gen 10369
intro 10370
gen 10371
gen 10372
gen 10373
gen 10374
mp 1462 10281 10375
intro 10376
mp 1427 2463 2463
mp 1234 10378 2463
intro 10379
mp 1435 10380 10173
intro 10381
mp 1423 10382 10181
intro 10383
mp 1438 10384 10189
intro 10385
mp 1417 10386 10197
intro 10387
mp 1441 10388 10205
intro 10389
mp 1416 10390 10213
intro 10391
mp 1444 10392 2463
intro 10393
intro 10394
intro 10395
gen 10396
gen 10397
gen 10398
gen 10399
mp 1455 10377 10400
intro 10401
intro 10366
gen 10403
intro 10404
gen 10405
gen 10406
gen 10407
gen 10408
mp 1450 10402 10409
intro 10410
= 2445 142
imp 1354 1199
imp 10413 89
imp 10414 89
imp 262 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
= 649 1298
imp 10424 89
all 10425
imp 10426 89
+ 1303 142
= 17 10428
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10427 10433
imp 10434 89
imp 10435 89
imp 1530 10436
imp 10437 89
imp 10438 89
imp 262 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 1541 119
imp 10447 10448
imp 2931 5151
imp 10450 89
imp 10451 89
imp 262 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 2959 119
imp 10460 10461
all 10462
imp 3092 1082
imp 10464 89
imp 10465 89
imp 262 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 3103 119
imp 10474 10475
all 10476
all 10477
spec 1098 282 2463
spec 10478 127 10479
spec 10463 1 10480
spec 10449 5 10481
mp 1378 10482 2463
mp 10423 10483 2463
subst 1542 1 5 10484 2463
intro 10485
mp 1380 2463 2463
intro 10487
intro 10488
mp 1382 2463 10489
intro 10490
dne 10491
mp 1380 10486 10492
intro 10493
mp 1378 2463 2463
intro 10495
intro 10496
mp 1382 2463 10497
intro 10498
dne 10499
mp 1378 10494 10500
intro 10501
mp 1383 10502 2463
mp 10412 2463 10503
intro 10504
gen 10505
mp 1385 2463 10506
intro 10507
dne 10508
intro 10509
mp 1394 2463 2463
intro 10511
intro 10512
mp 1396 2463 10513
intro 10514
dne 10515
mp 1394 10510 10516
intro 10517
mp 1386 2463 2463
intro 10519
intro 10520
mp 1396 2463 10521
intro 10522
dne 10523
mp 1386 10518 10524
intro 10525
mp 1397 2463 2463
intro 10527
intro 10528
mp 1399 2463 10529
intro 10530
dne 10531
mp 1397 10526 10532
intro 10533
mp 1351 2463 2463
intro 10535
intro 10536
mp 1399 2463 10537
intro 10538
dne 10539
mp 1351 10534 10540
intro 10541
mp 1400 2463 2463
intro 10543
intro 10544
mp 1402 2463 10545
intro 10546
dne 10547
mp 1400 10542 10548
intro 10549
mp 1349 2463 2463
intro 10551
intro 10552
mp 1402 2463 10553
intro 10554
dne 10555
mp 1349 10550 10556
intro 10557
mp 1403 10558 2463
intro 10559
intro 10560
gen 10561
gen 10562
gen 10563
gen 10564
gen 10565
mp 1410 10411 10566
intro 10567
imp 1279 89
all 10569
imp 770 1527
all 10571
all 10572
imp 10573 864
imp 10574 89
imp 10575 89
imp 262 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
spec 922 142 2463
spec 10587 5 10588
imp 2928 1527
all 10590
all 10591
imp 10592 2948
imp 10593 89
imp 10594 89
imp 262 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 770 2120
all 10606
all 10607
imp 10608 864
imp 10609 89
imp 10610 89
imp 262 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
spec 922 282 2463
spec 10622 142 10623
= 8371 282
imp 10625 89
all 10626
imp 10627 89
= 8371 1998
imp 10629 89
all 10630
imp 10631 89
* 8536 1
= 10633 163
imp 10634 89
all 10635
imp 10636 89
imp 10637 3114
imp 1234 10638
* 161 1
= 10640 1776
imp 10641 89
all 10642
imp 10643 89
imp 10644 927
imp 1387 10645
all 10646
spec 1243 5 2463
spec 10647 599 10648
spec 10639 17 10649
subst 6237 2445 142 2463 6242
subst 2493 2445 0 6240 10651
mp 1509 2463 10652
intro 10653
mp 2277 10650 10654
= 10633 5
imp 10656 89
all 10657
imp 10658 89
subst 10659 142 2445 10651 2463
mp 10632 10655 10660
mp 2970 2463 10661
intro 10662
= 8371 5
imp 10664 89
all 10665
imp 10666 89
= 10633 17
imp 10668 89
all 10669
imp 10670 89
imp 927 10659
imp 10671 10672
* 8718 1
= 10674 17
imp 10675 89
all 10676
imp 10677 89
= 10674 5
imp 10679 89
all 10680
imp 10681 89
imp 927 10682
imp 10678 10683
all 10684
spec 935 937 2463
spec 10685 1 10686
spec 10673 142 10687
= 184 2932
imp 10689 89
all 10690
imp 10691 89
imp 10692 1527
all 10693
all 10694
s 8718
+ 10696 1
s 876
* 10698 5
s 10699
= 10697 10700
imp 10701 89
all 10702
imp 10703 89
* 1 10700
+ 10705 8718
= 17 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10704 10711
imp 10712 89
imp 10713 89
imp 10695 10714
imp 10715 89
imp 10716 89
imp 262 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
= 649 599
imp 10726 89
all 10727
imp 10728 89
= 7423 606
imp 10730 89
all 10731
imp 10732 89
= 184 3031
imp 10734 89
all 10735
imp 10736 89
imp 10737 2120
all 10738
all 10739
* 282 1249
s 10741
+ 10742 1
s 1296
* 10744 5
s 10745
= 10743 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 10741
= 17 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
imp 10759 89
imp 10740 10760
imp 10761 89
imp 10762 89
imp 262 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 3010 2120
all 10772
all 10773
imp 10774 3047
imp 10775 89
imp 10776 89
imp 262 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 10659
imp 10771 10786
imp 10733 10787
= 7476 777
imp 10789 89
all 10790
imp 10791 89
= 184 3163
imp 10793 89
all 10794
imp 10795 89
imp 10796 3027
all 10797
all 10798
s 2932
* 10800 5
s 10801
= 649 10802
imp 10803 89
all 10804
imp 10805 89
* 1 10802
+ 10807 142
= 17 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10806 10813
imp 10814 89
imp 10815 89
imp 10799 10816
imp 10817 89
imp 10818 89
imp 262 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 3142 3027
all 10828
all 10829
imp 10830 3179
imp 10831 89
imp 10832 89
imp 262 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 927
imp 10827 10842
imp 10792 10843
all 10844
= 7489 127
imp 10846 89
all 10847
imp 10848 89
s 1511
= 184 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 3159
all 10855
all 10856
s 3031
* 10858 5
s 10859
= 649 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 142
= 17 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
imp 10873 89
imp 10857 10874
imp 10875 89
imp 10876 89
imp 262 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 3235 927
imp 10885 10886
imp 10849 10887
all 10888
all 10889
imp 1180 3288
all 10891
all 10892
imp 10893 1199
imp 10894 89
imp 10895 89
imp 262 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 3347 927
imp 10904 10905
imp 147 10906
all 10907
all 10908
all 10909
spec 1231 599 2463
spec 10910 386 10911
spec 10890 282 10912
spec 10845 937 10913
spec 10788 1 10914
= 1503 142
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
spec 9837 127 9838
mp 10920 10921 2463
mp 10729 10915 10922
imp 2872 1199
imp 10924 89
imp 10925 89
imp 262 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
* 127 1249
s 10935
+ 10936 1
= 10937 10746
imp 10938 89
all 10939
imp 10940 89
+ 10751 10935
= 17 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 89
imp 10740 10950
imp 10951 89
imp 10952 89
imp 262 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 2134 10961
imp 770 3027
all 10963
all 10964
imp 10965 864
imp 10966 89
imp 10967 89
imp 262 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 880 3027
all 10977
all 10978
* 127 1511
s 10980
+ 10981 1
= 10982 889
imp 10983 89
all 10984
imp 10985 89
+ 894 10980
= 17 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10986 10992
imp 10993 89
imp 10994 89
imp 10979 10995
imp 10996 89
imp 10997 89
imp 262 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 10976 11006
all 11007
spec 917 599 2463
spec 11008 127 11009
spec 10962 5 11010
mp 10934 11011 2463
mp 10725 10923 11012
mp 10603 11013 2463
mp 10667 10688 11014
imp 10785 1978
spec 11016 1 2463
mp 10603 11017 2463
mp 455 11015 11018
mp 10628 10663 11019
intro 11020
imp 2134 1542
spec 11022 5 2463
mp 10934 11023 2463
mp 10412 11021 11024
mp 89 2463 11025
intro 11026
gen 11027
mp 10605 10624 11028
intro 11029
dne 11030
mp 89 2463 11031
intro 11032
gen 11033
mp 10570 10589 11034
intro 11035
dne 11036
intro 11037
dne 11038
intro 11039
mp 1330 2463 11040
imp 2883 89
all 11042
spec 10622 17 10623
imp 927 1432
imp 9018 11045
all 11046
spec 935 5 2463
spec 11047 1 11048
spec 933 142 11049
imp 10592 5151
imp 11051 89
imp 11052 89
imp 262 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
= 2097 282
imp 11062 89
all 11063
imp 11064 89
= 7423 3033
imp 11066 89
all 11067
imp 11068 89
+ 3038 282
= 17 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 11077 89
imp 10774 11078
imp 11079 89
imp 11080 89
imp 262 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 2134 931
imp 11089 11090
imp 11065 11091
= 2999 599
imp 11093 89
all 11094
imp 11095 89
= 649 3165
imp 11097 89
all 11098
imp 11099 89
+ 3170 142
= 17 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11100 11106
imp 11107 89
imp 11108 89
imp 10830 11109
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
imp 5138 2948
imp 11121 89
imp 11122 89
imp 262 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 927
imp 11120 11132
imp 11096 11133
all 11134
= 3131 127
imp 11136 89
all 11137
imp 11138 89
= 184 3011
imp 11140 89
all 11141
imp 11142 89
imp 11143 3159
all 11144
all 11145
* 10850 5
s 11147
= 649 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 142
= 17 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
imp 11161 89
imp 11146 11162
imp 11163 89
imp 11164 89
imp 262 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 10886
imp 11139 11174
all 11175
all 11176
spec 10910 282 10911
spec 11177 127 11178
spec 11135 5 11179
spec 11092 1 11180
mp 10919 11181 2463
mp 11061 11182 2463
mp 2883 11183 2463
mp 927 11050 11184
spec 453 17 2463
spec 11022 1 2463
mp 2883 11187 2463
mp 1380 11186 11188
intro 11189
mp 455 11185 11190
mp 7832 2463 11191
intro 11192
gen 11193
mp 11043 11044 11194
intro 11195
dne 11196
intro 11197
gen 11198
intro 11199
mp 1331 11041 11200
intro 11201
intro 11202
intro 11203
intro 11204
intro 11205
gen 11206
gen 11207
gen 11208
gen 11209
gen 11210
mp 1343 10568 11211
intro 11212
spec 343 1 2463
= 142 208
imp 11215 89
all 11216
spec 213 127 2463
mp 1387 11218 2463
= 163 17
* 163 208
= 11221 235
* 161 208
* 127 208
= 11223 11224
= 161 127
imp 11225 11226
* 1138 208
= 11228 236
= 1138 5
imp 11229 11230
all 11231
spec 244 163 2463
spec 11232 17 11233
spec 11227 1 11234
= 10640 341
* 161 282
= 11237 1
* 2199 17
= 11239 1
= 1283 7582
spec 66 142 2463
spec 11241 17 11242
subst 11240 161 1993 11243 2463
= 1 11239
* 6068 17
= 11246 1
* 142 1988
= 11248 1
* 2611 142
spec 5359 142 5360
= 11237 7582
refl 6293
law 11253
subst 11252 163 2611 2631 11254
= 1 11237
* 142 70
= 10640 11257
spec 5346 5 5347
spec 11258 142 11259
subst 11256 6293 6284 11260 11254
subst 11249 6293 11250 11255 11261
subst 11249 11250 5282 11251 11262
* 142 6135
= 11264 1428
spec 11241 5 11242
refl 6307
law 11267
subst 11265 1776 5326 11266 11268
* 6068 1
* 142 1283
= 11270 11271
spec 5346 142 5347
spec 11272 5 11273
subst 11247 6307 6284 11269 11274
subst 11247 6284 5282 11263 11275
= 11239 1379
spec 11241 127 11242
refl 6267
law 11279
subst 11277 1870 5281 11278 11280
subst 11240 6281 5282 11276 11281
subst 11245 6267 5282 11282 11280
subst 11238 11250 5282 11251 11255
subst 11238 5282 6267 11283 11284
subst 11238 6267 1993 11244 11285
subst 11236 142 208 2463 11286
mp 11222 11235 11287
mp 11220 2463 11288
intro 11289
gen 11290
mp 11217 11219 11291
intro 11292
dne 11293
mp 924 11214 11294
intro 11295
mp 345 2463 11296
intro 11297
gen 11298
mp 1238 2463 11299
intro 11300
dne 11301
intro 11302
intro 11303
gen 11304
gen 11305
gen 11306
mp 1244 11213 11307
intro 11308
spec 10622 1 10623
= 7423 1298
imp 11311 89
all 11312
imp 11313 89
+ 1303 282
= 17 11315
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 11314 11320
imp 11321 89
imp 11322 89
imp 1530 11323
imp 11324 89
imp 11325 89
imp 262 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
= 5104 1298
imp 11335 89
all 11336
imp 11337 89
+ 1303 5102
= 17 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11338 11344
imp 11345 89
imp 11346 89
imp 1530 11347
imp 11348 89
imp 11349 89
imp 262 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
* 606 142
s 11359
+ 11360 1
= 11361 2934
imp 11362 89
all 11363
imp 11364 89
+ 2939 11359
= 17 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
imp 11373 89
imp 2931 11374
imp 11375 89
imp 11376 89
imp 262 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 2959 2520
imp 11385 11386
= 649 3033
imp 11388 89
all 11389
imp 11390 89
+ 3038 142
= 17 11392
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 11391 11397
imp 11398 89
imp 11399 89
imp 3030 11400
imp 11401 89
imp 11402 89
imp 262 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 3058 119
imp 11411 11412
all 11413
imp 3224 1082
imp 11415 89
imp 11416 89
imp 262 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 3235 119
imp 11425 11426
all 11427
all 11428
spec 1098 599 2463
spec 11429 142 11430
spec 11414 341 11431
spec 11387 17 11432
imp 598 2120
all 11434
all 11435
s 7428
= 11361 11437
imp 11438 89
all 11439
imp 11440 89
* 1 11437
+ 11442 11359
= 17 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11441 11448
imp 11449 89
imp 11450 89
imp 11436 11451
imp 11452 89
imp 11453 89
imp 262 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
+ 1511 606
= 184 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 2120
all 11468
all 11469
s 8169
+ 11471 1
+ 810 282
s 11473
* 11474 5
s 11475
= 11472 11476
imp 11477 89
all 11478
imp 11479 89
* 1 11476
+ 11481 8169
= 17 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11480 11487
imp 11488 89
imp 11489 89
imp 11470 11490
imp 11491 89
imp 11492 89
imp 262 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 2336 11501
imp 5098 3027
all 11503
all 11504
s 7199
+ 11506 1
= 11507 5108
imp 11508 89
all 11509
imp 11510 89
+ 5113 7199
= 17 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11511 11517
imp 11518 89
imp 11519 89
imp 11505 11520
imp 11521 89
imp 11522 89
imp 262 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 10976 11531
all 11532
= 7476 2934
imp 11534 89
all 11535
imp 11536 89
+ 2939 599
= 17 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11537 11543
imp 11544 89
imp 11545 89
imp 10592 11546
imp 11547 89
imp 11548 89
imp 262 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 770 3159
all 11558
all 11559
imp 11560 864
imp 11561 89
imp 11562 89
imp 262 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 5181 3159
all 11572
all 11573
imp 11574 5202
imp 11575 89
imp 11576 89
imp 262 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11571 11585
all 11586
all 11587
imp 10785 11588
imp 1134 3288
all 11590
all 11591
imp 11592 1158
imp 11593 89
imp 11594 89
imp 262 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 5093 11603
all 11604
all 11605
imp 10976 11606
all 11607
spec 1175 599 2463
spec 11608 282 11609
spec 11589 127 11610
mp 11557 11611 2463
spec 11533 5 11612
spec 11502 1 11613
mp 10584 11614 2463
subst 11462 562 142 2463 11615
mp 11358 11433 11616
mp 11334 11617 2463
= 341 341
= 1428 1776
imp 11620 89
spec 11621 1 2463
mp 11619 11622 2573
intro 11623
subst 1287 341 17 11618 11624
mp 1802 2463 11625
intro 11626
gen 11627
mp 10586 11310 11628
intro 11629
dne 11630
mp 345 2463 11631
intro 11632
gen 11633
mp 146 2463 11634
intro 11635
dne 11636
intro 11637
intro 11638
intro 11639
gen 11640
gen 11641
gen 11642
gen 11643
gen 11644
mp 1232 11309 11645
intro 11646
imp 880 1115
all 11648
all 11649
imp 11650 996
imp 11651 89
imp 11652 89
imp 262 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
+ 777 876
= 184 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 1115
all 11667
all 11668
+ 599 648
s 11670
* 11671 5
s 11672
= 1140 11673
imp 11674 89
all 11675
imp 11676 89
* 1 11673
+ 11678 1138
= 17 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11677 11684
imp 11685 89
imp 11686 89
imp 11669 11687
imp 11688 89
imp 11689 89
imp 262 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11661 11698
all 11699
imp 1171 11700
all 11701
imp 266 1027
all 11703
all 11704
imp 11705 968
imp 11706 89
imp 11707 89
imp 262 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
+ 606 0
= 184 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 1027
all 11722
all 11723
+ 282 0
s 11725
* 11726 5
s 11727
= 5024 11728
imp 11729 89
all 11730
imp 11731 89
* 1 11728
+ 11733 1870
= 17 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11732 11739
imp 11740 89
imp 11741 89
imp 11724 11742
imp 11743 89
imp 11744 89
imp 262 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11716 11753
all 11754
ind 1171
+ 777 0
= 184 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 1115
all 11762
all 11763
+ 599 0
s 11765
* 11766 5
s 11767
= 752 11768
imp 11769 89
all 11770
imp 11771 89
* 1 11768
+ 11773 127
= 17 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11772 11779
imp 11780 89
imp 11781 89
imp 11764 11782
imp 11783 89
imp 11784 89
imp 262 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
= 1 69
imp 266 1115
all 11795
all 11796
imp 11797 968
imp 11798 89
imp 11799 89
imp 262 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 980
spec 982 127 2463
spec 11809 1 11810
mp 11716 11811 2463
subst 2725 1 51 11812 2740
spec 53 5 2463
subst 6401 51 1 11813 11814
refl 59
law 11816
subst 11794 59 5 11815 11817
imp 598 1115
all 11819
all 11820
= 7423 11437
imp 11822 89
all 11823
imp 11824 89
+ 11442 282
= 17 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11825 11831
imp 11832 89
imp 11833 89
imp 11821 11834
imp 11835 89
imp 11836 89
imp 262 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
+ 17 0
= 1 6871
add0 17
law 11848
refl 11846
law 11850
subst 11847 11846 17 11849 11851
subst 11845 17 11846 11852 2463
subst 11793 5 59 11818 11853
intro 11854
gen 11855
mp 11755 11756 11856
= 5 7582
imp 11858 89
imp 1279 11859
imp 11860 89
imp 11861 89
all 11862
= 184 1296
imp 11864 89
all 11865
imp 11866 89
imp 11867 1265
all 11868
all 11869
s 650
* 11871 5
s 11872
= 752 11873
imp 11874 89
all 11875
imp 11876 89
* 1 11873
+ 11878 127
= 17 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11877 11884
imp 11885 89
imp 11886 89
imp 11870 11887
imp 11888 89
imp 11889 89
imp 262 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
= 5 8206
imp 11899 89
imp 2883 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11898 11905
imp 880 1527
all 11907
all 11908
imp 11909 996
imp 11910 89
imp 11911 89
imp 262 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
= 5 8199
imp 11921 89
imp 2336 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11920 11927
all 11928
spec 1068 142 2463
spec 11929 5 11930
spec 11906 1 11931
mp 11661 11932 2463
+ 810 1296
= 184 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 1265
all 11939
all 11940
* 599 142
s 11942
+ 11943 1
+ 606 650
s 11945
* 11946 5
s 11947
= 11944 11948
imp 11949 89
all 11950
imp 11951 89
* 1 11948
+ 11953 11942
= 17 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11952 11959
imp 11960 89
imp 11961 89
imp 11941 11962
imp 11963 89
imp 11964 89
imp 262 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
+ 1249 2932
= 184 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 1527
all 11979
all 11980
s 11662
* 11982 5
s 11983
= 752 11984
imp 11985 89
all 11986
imp 11987 89
* 1 11984
+ 11989 127
= 17 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11988 11995
imp 11996 89
imp 11997 89
imp 11981 11998
imp 11999 89
imp 12000 89
imp 262 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
* 341 282
* 1776 599
= 12011 1
* 127 7582
* 142 937
= 12014 1428
subst 1622 5 7582 2463 2727
refl 12013
law 12017
subst 12015 7582 5 12016 12018
* 1 884
= 1 12014
= 12014 1
* 1058 282
spec 5329 282 5330
= 12011 8206
refl 12010
law 12026
subst 12025 341 1058 5335 12027
= 1 12011
spec 5342 282 5348
subst 12029 12010 12013 12030 12027
subst 12022 12010 12023 12028 12031
subst 12022 12023 12020 12024 12032
subst 12021 12013 12020 12033 12018
subst 12012 12023 12020 12024 12028
subst 12012 12020 12013 12034 12035
subst 12012 12013 163 12019 12036
imp 598 1527
all 12038
all 12039
* 11359 810
s 12041
+ 12042 1
= 12043 11437
imp 12044 89
all 12045
imp 12046 89
+ 11442 12041
= 17 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12047 12053
imp 12054 89
imp 12055 89
imp 12040 12056
imp 12057 89
imp 12058 89
imp 262 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
s 148
+ 142 183
+ 282 127
s 12070
= 12071 1
+ 51 8864
+ 282 386
= 1 12074
= 12074 1
+ 51 17
+ 142 12077
+ 51 127
+ 282 12079
= 12080 1
+ 51 148
+ 51 12070
= 12083 319
spec 8311 17 8312
refl 12082
law 12086
subst 12084 148 8864 12085 12087
+ 282 319
+ 51 1344
= 12089 12090
spec 8556 51 8557
spec 12091 17 12092
subst 12081 12082 12073 12088 12093
= 12074 1344
= 386 1
+ 17 51
spec 8600 51 8601
+ 127 51
= 1 12099
= 12099 1
s 11846
s 6871
= 12103 208
refl 12102
law 12105
subst 12104 11846 17 11849 12106
addS 17 0
law 12108
subst 12101 12102 183 12107 12109
refl 12097
law 12111
subst 12100 12097 183 12110 12112
subst 12096 12097 12077 12098 12113
refl 12069
law 12115
subst 12095 183 12077 12114 12116
subst 12076 12078 12073 12094 12117
subst 12075 12069 12073 12118 12116
+ 8864 51
+ 127 282
+ 12121 51
= 12122 1
+ 51 142
+ 17 12124
+ 127 319
+ 51 128
= 12126 12127
+ 142 8
+ 5 143
= 12129 12130
all 12131
spec 34 17 2463
spec 12132 51 12133
spec 12128 142 12134
+ 142 51
+ 17 12136
+ 282 51
+ 127 12138
= 12139 128
spec 8311 51 8312
refl 12137
law 12142
subst 12140 12136 12124 12141 12143
+ 12121 1
+ 127 1344
= 12145 12146
= 9073 12129
all 12148
spec 23 17 2463
spec 12149 142 12150
spec 12147 51 12151
subst 12123 12137 12125 12144 12152
subst 12123 12125 12073 12135 12153
s 8864
= 1 12122
+ 8864 0
s 12157
+ 12121 0
s 12159
= 12160 208
add0 8864
law 12162
refl 12158
law 12164
subst 12161 12157 8864 12163 12165
addS 8864 0
law 12167
subst 12123 12158 12155 12166 12168
refl 12120
law 12170
subst 12156 12120 12155 12169 12171
= 12071 208
refl 12068
law 12174
subst 12173 148 8864 12085 12175
subst 12072 12155 12120 12172 12176
subst 12072 12120 12073 12154 12177
subst 12072 12073 12069 12119 12178
+ 810 606
= 184 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 1265
all 12185
all 12186
+ 606 282
s 12188
* 12189 5
s 12190
= 5104 12191
imp 12192 89
all 12193
imp 12194 89
* 1 12191
+ 12196 5102
= 17 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12195 12202
imp 12203 89
imp 12204 89
imp 12187 12205
imp 12206 89
imp 12207 89
imp 262 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
+ 1249 777
= 184 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 1527
all 12222
all 12223
s 1130
* 12225 5
s 12226
= 752 12227
imp 12228 89
all 12229
imp 12230 89
* 1 12227
+ 12232 127
= 17 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12231 12238
imp 12239 89
imp 12240 89
imp 12224 12241
imp 12242 89
imp 12243 89
imp 262 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
s 12217
= 184 12253
imp 12254 89
all 12255
imp 12256 89
imp 12257 1527
all 12258
all 12259
s 8680
+ 12261 1
s 12225
* 12263 5
s 12264
= 12262 12265
imp 12266 89
all 12267
imp 12268 89
* 1 12265
+ 12270 8680
= 17 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
imp 12278 89
imp 12260 12279
imp 12280 89
imp 12281 89
imp 262 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12252 12290
imp 880 2120
all 12292
all 12293
= 10937 889
imp 12295 89
all 12296
imp 12297 89
+ 894 10935
= 17 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 89
imp 12294 12307
imp 12308 89
imp 12309 89
imp 262 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 10619 12318
all 12319
spec 917 282 2463
spec 12320 148 12321
spec 12291 341 12322
= 11472 12227
imp 12324 89
all 12325
imp 12326 89
+ 12232 8169
= 17 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12327 12333
imp 12334 89
imp 12335 89
imp 12224 12336
imp 12337 89
imp 12338 89
imp 262 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 2883 12347
spec 12348 1 2463
mp 1279 12349 2463
mp 12216 12323 12350
subst 12067 12068 12069 12179 12351
subst 12009 12010 163 12037 12352
intro 12353
mp 11858 2463 2463
intro 12355
intro 12356
mp 11860 2463 12357
intro 12358
dne 12359
mp 11858 12354 12360
intro 12361
mp 1279 2463 2463
intro 12363
intro 12364
mp 11860 2463 12365
intro 12366
dne 12367
mp 1279 12362 12368
intro 12369
mp 11861 12370 2463
mp 11973 2463 12371
intro 12372
gen 12373
mp 11863 11933 12374
intro 12375
dne 12376
intro 12377
gen 12378
intro 12379
gen 12380
mp 11702 11857 12381
intro 12382
gen 12383
gen 12384
gen 12385
mp 1176 11647 12386
intro 12387
imp 11867 1027
all 12389
all 12390
= 649 11873
imp 12392 89
all 12393
imp 12394 89
+ 11878 142
= 17 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12395 12401
imp 12402 89
imp 12403 89
imp 12391 12404
imp 12405 89
imp 12406 89
imp 262 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12391 11887
imp 12416 89
imp 12417 89
imp 262 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 119
imp 12415 12427
all 12428
all 12429
imp 1097 12430
all 12431
imp 266 860
all 12433
all 12434
= 649 249
imp 12436 89
all 12437
imp 12438 89
+ 254 142
= 17 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12439 12445
imp 12446 89
imp 12447 89
imp 12435 12448
imp 12449 89
imp 12450 89
imp 262 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12435 968
imp 12460 89
imp 12461 89
imp 262 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 119
imp 12459 12471
all 12472
all 12473
ind 1097
imp 11716 980
spec 982 17 2463
spec 12476 1 12477
mp 12470 12478 2463
subst 2725 1 51 12479 2740
spec 12476 5 12477
mp 12459 12481 2463
subst 1885 51 1 12480 12482
intro 12483
intro 12484
gen 12485
gen 12486
mp 12474 12475 12487
imp 1183 1367
imp 12489 89
imp 12490 89
imp 262 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
= 17 2628
imp 12500 89
imp 12499 12501
imp 12502 89
imp 12503 89
all 12504
imp 10692 1115
all 12506
all 12507
= 752 10700
imp 12509 89
all 12510
imp 12511 89
+ 10705 127
= 17 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
imp 12520 89
imp 12508 12521
imp 12522 89
imp 12523 89
imp 262 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 1323 11859
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12532 12537
imp 880 1265
all 12539
all 12540
imp 12541 996
imp 12542 89
imp 12543 89
imp 262 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 1586 11900
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12552 12557
all 12558
spec 1068 127 2463
spec 12559 17 12560
spec 12538 5 12561
mp 12415 12562 2463
= 17 7582
imp 12564 89
imp 1323 12565
imp 12566 89
imp 12567 89
all 12568
= 649 10700
imp 12570 89
all 12571
imp 12572 89
+ 10705 142
= 17 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12573 12579
imp 12580 89
imp 12581 89
imp 12508 12582
imp 12583 89
imp 12584 89
imp 262 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 10737 1265
all 12594
all 12595
= 752 10746
imp 12597 89
all 12598
imp 12599 89
+ 10751 127
= 17 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12600 12606
imp 12607 89
imp 12608 89
imp 12596 12609
imp 12610 89
imp 12611 89
imp 262 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 10603 11900
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12620 12625
spec 11929 127 11930
spec 12626 5 12627
mp 12593 12628 2463
= 8180 1
mp 12564 2463 2463
intro 12631
intro 12632
mp 12566 2463 12633
intro 12634
dne 12635
subst 1659 17 7582 12636 7714
= 8180 8206
imp 1295 10436
imp 12639 89
imp 12640 89
imp 262 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
= 7423 2934
imp 12650 89
all 12651
imp 12652 89
+ 2939 282
= 17 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12653 12659
imp 12660 89
imp 12661 89
imp 10592 12662
imp 12663 89
imp 12664 89
imp 262 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 10603 1885
imp 12673 12674
imp 10774 11400
imp 12676 89
imp 12677 89
imp 262 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 10785 119
imp 12686 12687
all 12688
spec 12689 5 2463
spec 12675 1 12690
= 127 283
imp 12692 89
imp 12649 12693
mp 12649 2463 2463
intro 12695
intro 12696
mp 12694 2463 12697
intro 12698
dne 12699
mp 12649 12691 12700
mp 1323 2463 2463
intro 12702
intro 12703
mp 12566 2463 12704
intro 12705
dne 12706
mp 1323 12701 12707
refl 283
law 12709
subst 12638 5 1 12708 12710
subst 12630 7582 17 12637 12711
mp 12692 2463 2463
intro 12713
intro 12714
mp 12694 2463 12715
intro 12716
dne 12717
subst 2481 283 17 12712 12718
mp 2899 2463 12719
intro 12720
gen 12721
mp 12569 12629 12722
intro 12723
dne 12724
mp 37 2463 12725
intro 12726
gen 12727
mp 12505 12563 12728
intro 12729
dne 12730
intro 12731
intro 12732
gen 12733
gen 12734
intro 12735
gen 12736
mp 12432 12488 12737
gen 12738
mp 1099 12388 12739
intro 12740
imp 12505 89
= 127 7582
imp 12743 89
imp 1323 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
* 650 17
s 12750
= 7 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 5
= 127 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
imp 12764 89
all 12765
= 282 274
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 272 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
all 12776
spec 423 5 2463
spec 12777 1 12778
spec 421 127 12779
= 142 8206
imp 12781 89
imp 10603 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
spec 12785 1 2463
= 142 255
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 253 12793
imp 12794 89
= 599 274
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 272 12800
imp 12801 89
= 599 1107
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 1106 12807
imp 12808 89
imp 12802 12809
imp 1180 12810
all 12811
all 12812
= 184 1185
imp 12814 89
all 12815
imp 12816 89
+ 1190 17
= 142 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 12817 12823
imp 12824 89
imp 12825 89
imp 12813 12826
imp 12827 89
imp 12828 89
imp 12795 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
spec 1321 17 2463
* 51 17
s 12836
= 247 12837
imp 12838 89
all 12839
imp 12840 89
* 1 12837
+ 12842 51
= 127 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12841 12848
imp 12849 89
* 286 142
s 12851
= 1014 12852
imp 12853 89
all 12854
imp 12855 89
* 1 12852
+ 12857 1012
= 282 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 12856 12863
imp 12864 89
imp 834 12865
imp 1011 12866
all 12867
all 12868
imp 12869 12765
imp 12870 89
imp 12871 89
imp 12850 12872
imp 12873 89
spec 12832 5 2463
mp 12850 2463 2463
= 752 2932
imp 12877 89
all 12878
imp 12879 89
= 7 471
imp 12881 89
all 12882
imp 12883 89
* 1 471
+ 12885 5
= 599 12886
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
imp 12884 12891
imp 12892 89
s 386
* 12894 282
s 12895
= 1102 12896
imp 12897 89
all 12898
imp 12899 89
* 1 12896
+ 12901 1100
= 599 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12900 12907
imp 12908 89
imp 12893 12909
imp 12880 12910
* 286 599
s 12912
= 1252 12913
imp 12914 89
all 12915
imp 12916 89
* 1 12913
+ 12918 1250
= 606 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12917 12924
imp 12925 89
imp 615 12926
imp 10737 12927
all 12928
spec 12929 5 2463
spec 12911 1 12930
= 2097 1296
imp 12932 89
all 12933
imp 12934 89
= 2999 5
imp 12936 89
all 12937
imp 12938 89
imp 12939 6478
imp 7174 12940
= 649 17
imp 12942 89
all 12943
imp 12944 89
imp 123 7336
imp 12945 12946
all 12947
spec 140 6 2463
spec 12948 599 12949
spec 12941 876 12950
mp 1011 12951 2463
spec 117 599 2463
mp 12935 12952 12953
mp 11867 12931 12954
mp 834 12955 2463
intro 12956
intro 12957
gen 12958
gen 12959
mp 12869 2463 12960
mp 12764 12961 2463
intro 12962
mp 12871 12876 12963
intro 12964
mp 12874 12875 12965
intro 12966
mp 12834 12835 12967
intro 12968
mp 1323 2463 12969
* 11871 17
s 12971
= 939 12972
imp 12973 89
all 12974
imp 12975 89
* 1 12972
+ 12977 937
= 127 12978
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12976 12983
imp 12984 89
= 649 12972
imp 12986 89
all 12987
imp 12988 89
+ 12977 142
= 127 12990
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 12989 12995
imp 12996 89
* 10698 127
s 12998
= 7423 12999
imp 13000 89
all 13001
imp 13002 89
* 1 12999
+ 13004 282
= 142 13005
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 13003 13010
imp 13011 89
= 7 12999
imp 13013 89
all 13014
imp 13015 89
+ 13004 5
= 142 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 13016 13022
imp 13023 89
imp 13024 2481
imp 13012 13025
* 10744 142
s 13027
= 184 13028
imp 13029 89
all 13030
imp 13031 89
* 1 13028
+ 13033 17
= 282 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13032 13039
imp 13040 89
= 7 13028
imp 13042 89
all 13043
imp 13044 89
+ 13033 5
= 282 13046
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 13045 13051
imp 13052 89
imp 13053 119
imp 13041 13054
all 13055
= 184 471
imp 13057 89
all 13058
imp 13059 89
+ 12885 17
= 599 13061
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 13060 13066
imp 13067 89
imp 12893 119
imp 13068 13069
all 13070
all 13071
= 606 549
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 547 13077
imp 13078 89
= 606 704
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 703 13084
imp 13085 89
imp 13086 119
imp 13079 13087
all 13088
all 13089
all 13090
spec 717 17 2463
spec 13091 5 13092
spec 13072 648 13093
spec 13056 127 13094
spec 13026 7582 13095
mp 12997 13096 2463
= 7423 650
imp 13098 89
all 13099
imp 13100 89
= 7476 876
imp 13102 89
all 13103
imp 13104 89
* 876 127
s 13106
= 7 13107
imp 13108 89
all 13109
imp 13110 89
* 1 13107
+ 13112 5
= 142 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13111 13118
imp 13119 89
= 847 12999
imp 13121 89
all 13122
imp 13123 89
+ 13004 845
= 142 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13124 13130
imp 13131 89
imp 13120 13132
imp 13105 13133
imp 11867 12866
all 13135
spec 13136 142 2463
spec 13134 1 13137
spec 107 648 2463
mp 13101 13138 13139
mp 12764 13140 2463
mp 12985 13097 13141
mp 12743 12970 13142
intro 13143
mp 12746 12788 13144
intro 13145
mp 12787 2463 13146
intro 13147
gen 13148
mp 12766 12780 13149
intro 13150
dne 13151
intro 13152
mp 995 2463 2463
intro 13154
intro 13155
mp 997 2463 13156
intro 13157
dne 13158
mp 995 13153 13159
intro 13160
mp 883 2463 2463
intro 13162
intro 13163
mp 997 2463 13164
intro 13165
dne 13166
mp 883 13161 13167
intro 13168
mp 998 2463 2463
intro 13170
intro 13171
mp 1000 2463 13172
intro 13173
dne 13174
mp 998 13169 13175
intro 13176
mp 262 2463 2463
intro 13178
intro 13179
mp 1000 2463 13180
intro 13181
dne 13182
mp 262 13177 13183
intro 13184
mp 1001 13185 2463
mp 12749 2463 13186
intro 13187
gen 13188
mp 1003 2463 13189
intro 13190
dne 13191
mp 12742 2463 13192
intro 13193
gen 13194
mp 1006 2463 13195
intro 13196
dne 13197
intro 13198
gen 13199
gen 13200
gen 13201
mp 1069 12741 13202
intro 13203
= 5 51
= 17 51
= 649 12837
imp 13207 89
all 13208
imp 13209 89
+ 12842 142
= 127 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13210 13216
imp 13217 89
= 7 12837
imp 13219 89
all 13220
imp 13221 89
+ 12842 5
= 127 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 13222 13228
imp 13229 89
imp 13230 2437
imp 13218 13231
* 51 127
s 13233
= 184 13234
imp 13235 89
all 13236
imp 13237 89
* 1 13234
+ 13239 17
= 142 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13238 13245
imp 13246 89
= 7 13234
imp 13248 89
all 13249
imp 13250 89
+ 13239 5
= 142 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
imp 13259 119
imp 13247 13260
all 13261
= 599 549
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 547 13267
imp 13268 89
= 599 704
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 703 13274
imp 13275 89
imp 13276 119
imp 13269 13277
all 13278
all 13279
all 13280
spec 717 5 2463
spec 13281 1 13282
spec 715 0 13283
spec 13262 17 13284
spec 13232 51 13285
mp 967 13286 2463
mp 262 13287 2463
intro 13288
mp 967 2463 2463
intro 13290
intro 13291
mp 969 2463 13292
intro 13293
dne 13294
mp 967 13289 13295
intro 13296
mp 955 2463 2463
intro 13298
intro 13299
mp 969 2463 13300
intro 13301
dne 13302
mp 955 13297 13303
intro 13304
mp 970 2463 2463
intro 13306
intro 13307
mp 972 2463 13308
intro 13309
dne 13310
mp 970 13305 13311
intro 13312
mp 972 2463 13180
intro 13314
dne 13315
mp 262 13313 13316
intro 13317
mp 973 13318 2463
mp 13206 2463 13319
intro 13320
gen 13321
mp 975 2463 13322
intro 13323
dne 13324
mp 13205 2463 13325
intro 13326
gen 13327
mp 978 2463 13328
intro 13329
dne 13330
intro 13331
gen 13332
gen 13333
mp 983 13204 13334
intro 13335
= 5341 17
spec 9050 59 2463
* 282 69
= 13339 1
* 6135 5
= 13341 1
= 13341 64
refl 5340
law 13344
subst 13343 1776 127 2463 13345
subst 13342 341 17 2463 13346
= 1 13341
* 282 70
= 6136 13349
* 2500 1
* 599 59
= 13351 13352
all 13353
spec 86 142 2463
spec 13354 5 13355
spec 13350 1 13356
subst 13348 5340 5341 13357 13345
subst 13340 5340 17 13347 13358
mp 13337 13338 13359
intro 13360
mp 9052 2463 13361
intro 13362
gen 13363
mp 344 2463 13364
intro 13365
dne 13366
mp 9018 2463 13367
intro 13368
gen 13369
mp 344 2463 13370
intro 13371
dne 13372
intro 13373
intro 13374
gen 13375
gen 13376
gen 13377
mp 936 13336 13378
intro 13379
imp 1007 89
all 13381
imp 13382 89
imp 921 13383
all 13384
imp 979 89
all 13386
imp 13387 89
ind 921
spec 13386 51 2463
spec 317 1 2463
mp 317 13390 13391
intro 13392
mp 13388 13389 13393
imp 12426 89
all 13395
imp 13396 89
spec 13395 1379 2463
s 5981
+ 13399 1
= 13400 11873
imp 13401 89
all 13402
imp 13403 89
+ 11878 5981
= 17 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13404 13410
imp 13411 89
imp 13412 89
imp 12391 13413
imp 13414 89
imp 13415 89
imp 262 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 1057 13424
s 8248
+ 13426 1
= 13427 889
imp 13428 89
all 13429
imp 13430 89
+ 894 8248
= 17 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
imp 13439 89
imp 11650 13440
imp 13441 89
imp 13442 89
imp 262 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 1129 13451
all 13452
spec 917 17 2463
spec 13453 5 13454
spec 13425 1 13455
mp 875 13456 2463
mp 914 13398 13457
intro 13458
mp 13397 2463 13459
intro 13460
gen 13461
mp 920 2463 13462
intro 13463
dne 13464
intro 13465
gen 13466
mp 13385 13394 13467
gen 13468
mp 923 13380 13469
intro 13470
s 5995
+ 13472 1
= 13473 11873
imp 13474 89
all 13475
imp 13476 89
+ 11878 5995
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
imp 13485 89
imp 12391 13486
imp 13487 89
imp 13488 89
imp 262 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
s 6093
+ 13498 1
= 13499 10700
imp 13500 89
all 13501
imp 13502 89
+ 10705 6093
= 17 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 13503 13509
imp 13510 89
imp 13511 89
imp 12508 13512
imp 13513 89
imp 13514 89
imp 262 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
= 7 468
imp 13524 89
all 13525
imp 13526 89
* 1 468
+ 13528 5
= 599 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
imp 13536 281
imp 10692 13537
all 13538
all 13539
imp 13540 89
imp 13511 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 615 281
imp 10737 13549
all 13550
all 13551
imp 13552 89
imp 12608 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
= 810 779
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 776 13566
imp 13567 89
imp 13568 281
imp 770 13569
all 13570
all 13571
imp 13572 89
imp 766 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
all 13581
all 13582
spec 802 5 2463
spec 13583 1 13584
spec 800 386 13585
spec 13561 1993 13586
* 599 777
s 13588
+ 13589 1
= 13590 10746
imp 13591 89
all 13592
imp 13593 89
+ 10751 13588
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
imp 12596 13603
imp 13604 89
imp 13605 89
imp 262 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 10796 1527
all 13615
all 13616
* 606 810
s 13618
+ 13619 1
= 13620 10802
imp 13621 89
all 13622
imp 13623 89
+ 10807 13618
= 17 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13624 13630
imp 13631 89
imp 13632 89
imp 13617 13633
imp 13634 89
imp 13635 89
imp 262 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
= 127 255
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 253 13649
imp 13650 89
= 282 1257
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 1256 13656
imp 13657 89
imp 12773 13658
imp 10737 13659
all 13660
all 13661
= 127 13595
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 13594 13667
imp 13668 89
imp 13669 89
imp 13662 13670
imp 13671 89
imp 13672 89
imp 13651 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
spec 13642 5 2463
spec 13676 1 2463
= 247 13234
imp 13681 89
all 13682
imp 13683 89
+ 13239 51
= 142 13685
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13684 13690
imp 13691 89
= 319 876
imp 13693 89
all 13694
imp 13695 89
= 319 1296
imp 13697 89
all 13698
imp 13699 89
* 51 142
s 13701
= 7 13702
imp 13703 89
all 13704
imp 13705 89
* 1 13702
+ 13707 5
= 282 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13706 13713
imp 13714 89
imp 13715 13230
imp 13700 13716
spec 13539 0 2463
spec 13717 51 13718
spec 323 282 2463
mp 13696 13719 13720
mp 13692 13721 2463
mp 262 2463 13722
= 5 606
imp 13724 89
* 286 282
s 13726
= 1102 13727
imp 13728 89
all 13729
imp 13730 89
* 1 13727
+ 13732 1100
= 599 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13731 13738
imp 13739 89
+ 286 1
= 13741 2932
imp 13742 89
all 13743
imp 13744 89
+ 12894 1
= 13746 3031
imp 13747 89
all 13748
imp 13749 89
* 12894 599
s 13751
= 7 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 5
= 606 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
* 12894 142
s 13766
= 7 13767
imp 13768 89
all 13769
imp 13770 89
* 1 13767
+ 13772 5
= 282 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13771 13778
imp 13779 89
imp 13765 13780
imp 13750 13781
imp 786 13536
imp 10796 13783
all 13784
spec 13785 6 2463
spec 13782 8573 13786
= 13746 6
imp 13788 89
all 13789
imp 13790 89
imp 6478 13791
spec 190 6 2463
spec 13792 606 13793
mp 1180 13794 2463
mp 13745 13787 13795
* 386 599
s 13797
= 7 13798
imp 13799 89
all 13800
imp 13801 89
* 1 13798
+ 13803 5
= 606 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13802 13809
imp 13810 89
= 1252 13752
imp 13812 89
all 13813
imp 13814 89
+ 13757 1250
= 606 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
imp 13811 13823
imp 7198 13824
* 286 606
s 13826
= 1514 13827
imp 13828 89
all 13829
imp 13830 89
* 1 13827
+ 13832 1512
= 777 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13831 13838
imp 13839 89
imp 786 13840
imp 2928 13841
all 13842
spec 13843 5 2463
spec 13825 1 13844
mp 1180 13845 2463
all 13785
imp 10854 820
all 13848
all 13849
= 752 3031
imp 13851 89
all 13852
imp 13853 89
imp 711 13811
imp 13854 13855
imp 13850 13856
s 2104
= 184 13858
imp 13859 89
all 13860
imp 13861 89
* 183 810
s 13863
= 7 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 5
= 1249 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
imp 13877 786
imp 13862 13878
all 13879
all 13880
imp 13536 786
imp 10796 13882
imp 13881 13883
all 13884
* 183 1249
s 13886
= 7 13887
imp 13888 89
all 13889
imp 13890 89
* 1 13887
+ 13892 5
= 1511 13893
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 13891 13898
imp 13899 89
imp 13900 819
imp 598 13901
all 13902
all 13903
imp 615 819
imp 827 13905
imp 13904 13906
all 13907
all 13908
* 183 1511
s 13910
= 7 13911
imp 13912 89
all 13913
imp 13914 89
* 1 13911
+ 13916 5
= 2104 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13915 13922
imp 13923 89
= 1249 608
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 605 13929
imp 13930 89
imp 13924 13931
imp 598 13932
all 13933
all 13934
= 777 730
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 728 13940
imp 13941 89
imp 13942 13877
imp 827 13943
imp 13935 13944
all 13945
all 13946
all 13947
* 183 2104
s 13949
= 7 13950
imp 13951 89
all 13952
imp 13953 89
* 1 13950
+ 13955 5
= 3011 13956
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 13954 13961
imp 13962 89
imp 13963 615
imp 598 13964
all 13965
all 13966
imp 834 13900
imp 827 13968
imp 13967 13969
all 13970
all 13971
all 13972
all 13973
= 3143 812
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 809 13979
imp 13980 89
imp 13981 615
imp 598 13982
all 13983
all 13984
= 2104 608
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 605 13990
imp 13991 89
imp 834 13992
imp 827 13993
imp 13985 13994
all 13995
all 13996
all 13997
all 13998
all 13999
spec 843 282 2463
spec 14000 142 14001
spec 13974 127 14002
spec 13948 17 14003
spec 13909 1296 14004
spec 13885 5 14005
spec 13857 1 14006
mp 13847 14007 2463
mp 10692 14008 2463
mp 281 14009 2463
mp 13536 13846 14010
mp 13740 13796 14011
intro 14012
= 25 777
imp 14014 89
all 14015
imp 14016 89
imp 1886 6478
imp 136 14018
spec 225 5 2463
spec 14019 606 14020
= 752 6
imp 14022 89
all 14023
imp 14024 89
imp 14025 136
spec 355 5 2463
spec 14026 606 14027
mp 10692 14028 2463
mp 14017 14021 14029
mp 13725 14030 2463
mp 1180 14013 14031
mp 1114 2463 14032
intro 14033
* 17 1249
s 14035
+ 14036 1
s 6
* 14038 142
s 14039
= 14037 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 14035
= 282 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
subst 1622 5 606 2463 2727
* 10858 142
s 14055
= 1252 14056
imp 14057 89
all 14058
imp 14059 89
* 1 14056
+ 14061 1250
= 282 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14060 14067
imp 14068 89
* 2932 127
s 14070
= 7 14071
imp 14072 89
all 14073
imp 14074 89
* 1 14071
+ 14076 5
= 142 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14075 14082
imp 14083 89
= 7489 14071
imp 14085 89
all 14086
imp 14087 89
+ 14076 606
= 142 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
+ 2932 1
* 3031 142
s 14098
= 14097 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 777
= 282 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
= 7 14099
imp 14113 89
all 14114
imp 14115 89
+ 14104 5
= 282 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14124 7522
imp 14112 14125
* 3163 282
s 14127
= 184 14128
imp 14129 89
all 14130
imp 14131 89
* 1 14128
+ 14133 17
= 599 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14132 14139
imp 14140 89
= 7 14128
imp 14142 89
all 14143
imp 14144 89
+ 14133 5
= 599 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
imp 14153 119
imp 14141 14154
all 14155
= 184 13798
imp 14157 89
all 14158
imp 14159 89
+ 13803 17
= 606 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14160 14166
imp 14167 89
imp 13811 119
imp 14168 14169
all 14170
all 14171
= 777 549
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 547 14177
imp 14178 89
= 777 704
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 703 14184
imp 14185 89
imp 14186 119
imp 14179 14187
all 14188
all 14189
all 14190
spec 717 127 2463
spec 14191 17 14192
spec 14172 606 14193
spec 14156 599 14194
spec 14126 1 14195
* 2932 282
s 14197
= 7489 14198
imp 14199 89
all 14200
imp 14201 89
* 1 14198
+ 14203 606
= 599 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 14202 14209
imp 14210 89
= 14097 2932
imp 14212 89
all 14213
imp 14214 89
+ 3031 1
= 14216 3031
imp 14217 89
all 14218
imp 14219 89
* 3031 599
s 14221
= 7 14222
imp 14223 89
all 14224
imp 14225 89
* 1 14222
+ 14227 5
= 606 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 14226 14233
imp 14234 89
imp 14235 14124
imp 14220 14236
spec 13785 606 2463
spec 14237 599 14238
spec 107 1296 2463
mp 14215 14239 14240
mp 14211 14241 2463
mp 14096 14196 14242
= 184 512
imp 14244 89
all 14245
imp 14246 89
* 1 512
+ 14248 17
= 282 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14247 14254
imp 14255 89
subst 14256 5 606 2463 2463
mp 14084 14243 14257
subst 14069 599 1 14258 2463
subst 14053 606 5 14054 14259
mp 1114 2463 14260
intro 14261
mp 13725 14034 14262
intro 14263
dne 14264
intro 14265
intro 14266
gen 14267
gen 14268
mp 12508 2463 14269
mp 13511 14270 2463
intro 14271
mp 13514 13723 14272
intro 14273
mp 13517 13680 14274
intro 14275
mp 13678 13679 14276
intro 14277
intro 14278
mp 13540 2463 2463
intro 14280
intro 14281
mp 13542 2463 14282
intro 14283
dne 14284
mp 13540 14279 14285
intro 14286
mp 13511 2463 2463
intro 14288
intro 14289
mp 13542 2463 14290
intro 14291
dne 14292
mp 13511 14287 14293
intro 14294
mp 13543 14295 2463
mp 13644 2463 14296
intro 14297
gen 14298
mp 13545 2463 14299
intro 14300
dne 14301
mp 13614 2463 14302
intro 14303
gen 14304
mp 13548 13587 14305
intro 14306
dne 14307
intro 14308
mp 766 2463 2463
intro 14310
intro 14311
mp 865 2463 14312
intro 14313
dne 14314
mp 766 14309 14315
intro 14316
mp 863 2463 2463
intro 14318
intro 14319
mp 865 2463 14320
intro 14321
dne 14322
mp 863 14317 14323
intro 14324
mp 866 2463 2463
intro 14326
intro 14327
mp 868 2463 14328
intro 14329
dne 14330
mp 866 14325 14331
intro 14332
mp 868 2463 13180
intro 14334
dne 14335
mp 262 14333 14336
intro 14337
mp 869 14338 2463
mp 13523 2463 14339
intro 14340
gen 14341
mp 871 2463 14342
intro 14343
dne 14344
mp 13497 2463 14345
intro 14346
gen 14347
mp 874 2463 14348
intro 14349
dne 14350
intro 14351
gen 14352
gen 14353
gen 14354
mp 918 13471 14355
intro 14356
* 386 606
s 14358
= 7 14359
imp 14360 89
all 14361
imp 14362 89
* 1 14359
+ 14364 5
= 777 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14363 14370
imp 14371 89
imp 14372 89
all 14373
imp 819 89
all 14375
imp 14376 89
= 1249 274
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 272 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
all 14387
spec 423 599 2463
spec 14388 282 14389
spec 14377 5 14390
= 184 14359
imp 14392 89
all 14393
imp 14394 89
+ 14364 17
= 777 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14395 14401
imp 14402 89
* 648 777
s 14404
= 7 14405
imp 14406 89
all 14407
imp 14408 89
* 1 14405
+ 14410 5
= 810 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14409 14416
imp 14417 89
* 648 599
s 14419
= 184 14420
imp 14421 89
all 14422
imp 14423 89
* 1 14420
+ 14425 17
= 606 14426
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 14424 14431
imp 14432 89
= 7 14420
imp 14434 89
all 14435
imp 14436 89
+ 14425 5
= 606 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 14437 14443
imp 14444 89
imp 14445 119
imp 14433 14446
* 650 606
s 14448
= 184 14449
imp 14450 89
all 14451
imp 14452 89
* 1 14449
+ 14454 17
= 777 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14453 14460
imp 14461 89
= 7 14449
imp 14463 89
all 14464
imp 14465 89
+ 14454 5
= 777 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14466 14472
imp 14473 89
imp 14474 119
imp 14462 14475
all 14476
* 386 777
s 14478
= 184 14479
imp 14480 89
all 14481
imp 14482 89
* 1 14479
+ 14484 17
= 810 14485
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 14483 14490
imp 14491 89
= 7 14479
imp 14493 89
all 14494
imp 14495 89
+ 14484 5
= 810 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14496 14502
imp 14503 89
imp 14504 119
imp 14492 14505
all 14506
all 14507
= 1249 549
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 547 14513
imp 14514 89
= 1249 704
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 703 14520
imp 14521 89
imp 14522 119
imp 14515 14523
all 14524
all 14525
all 14526
spec 717 282 2463
spec 14527 142 14528
spec 14508 17 14529
spec 14477 1 14530
spec 14447 5 14531
= 752 142
imp 14533 89
all 14534
imp 14535 89
= 649 282
imp 14537 89
all 14538
imp 14539 89
imp 14418 14445
imp 14540 14541
imp 770 13878
all 14543
spec 14544 17 2463
spec 14542 1 14545
mp 14536 14546 2463
mp 14372 14547 2463
mp 12893 14532 14548
mp 13068 14549 2463
subst 14418 1 5 14550 2463
mp 14403 2463 14551
intro 14552
gen 14553
mp 14374 14391 14554
intro 14555
dne 14556
intro 14557
intro 14558
intro 14559
gen 14560
gen 14561
gen 14562
gen 14563
gen 14564
gen 14565
gen 14566
mp 844 14357 14567
intro 14568
imp 451 371
imp 332 14570
all 14571
+ 282 17
+ 14573 1
= 14574 5
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 14572 14579
imp 14580 89
imp 14581 89
imp 332 14582
imp 14583 89
imp 14584 89
all 14585
+ 599 127
+ 14587 1
= 14588 5
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 374 14593
imp 14594 89
imp 14595 89
imp 332 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
spec 384 128 2463
spec 14601 5 14602
imp 819 281
imp 1011 14604
all 14605
all 14606
imp 14607 89
imp 1081 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 786 737
imp 770 14617
all 14618
all 14619
imp 14620 89
all 14621
imp 9748 371
imp 332 14623
all 14624
imp 819 737
imp 1011 14626
all 14627
all 14628
imp 14629 89
all 14630
imp 14631 89
imp 7388 14632
imp 14625 14633
imp 332 14634
imp 13877 737
imp 598 14636
all 14637
all 14638
imp 14639 89
all 14640
imp 14641 89
imp 9835 14642
imp 374 14643
imp 332 14644
all 14645
= 1511 608
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 605 14651
imp 14652 89
imp 14653 737
imp 598 14654
all 14655
all 14656
imp 14657 89
all 14658
imp 14659 89
imp 12939 14660
imp 374 14661
imp 332 14662
all 14663
all 14664
spec 750 142 2463
spec 14665 127 14666
spec 14646 17 14667
spec 14635 1 14668
mp 332 14669 2463
mp 14572 14670 2463
= 1344 14573
imp 14672 89
all 14673
imp 14674 89
= 1503 14587
imp 14676 89
all 14677
imp 14678 89
imp 14592 7388
imp 14679 14680
imp 123 9835
imp 9799 14682
all 14683
spec 140 142 2463
spec 14684 8945 14685
spec 14681 1 14686
= 8945 8945
spec 14673 5 2463
refl 8945
law 14690
mp 14688 14689 14691
intro 14692
mp 14675 14687 14693
mp 14578 14694 2463
mp 2810 14671 14695
= 7423 1185
imp 14697 89
all 14698
imp 14699 89
+ 1190 282
= 17 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 14700 14706
imp 14707 89
imp 13877 281
imp 1180 14709
all 14710
all 14711
imp 14712 89
imp 14708 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
* 650 127
s 14722
= 649 14723
imp 14724 89
all 14725
imp 14726 89
* 1 14723
+ 14728 142
= 5 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14727 14734
imp 14735 89
= 142 13529
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 13527 14741
imp 14742 89
= 127 13529
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
imp 13527 14748
imp 14749 89
imp 14743 14750
imp 1011 14751
all 14752
all 14753
imp 14754 89
imp 14736 14755
imp 14756 89
imp 14757 89
all 14758
imp 9748 503
imp 332 14760
all 14761
imp 7392 584
imp 332 14763
all 14764
* 876 142
s 14766
= 184 14767
imp 14768 89
all 14769
imp 14770 89
* 1 14767
+ 14772 17
= 5 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14771 14778
imp 14779 89
= 282 608
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 605 14785
imp 14786 89
imp 14787 622
imp 1180 14788
all 14789
all 14790
imp 14791 89
imp 14780 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 367 14797
imp 14765 14798
imp 580 14799
imp 367 455
imp 332 14801
all 14802
= 5 13061
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 13060 14808
imp 14809 89
= 599 779
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 776 14815
imp 14816 89
= 127 779
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 776 14822
imp 14823 89
imp 14817 14824
imp 598 14825
all 14826
all 14827
imp 14828 89
imp 14810 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 451 14834
imp 14803 14835
imp 447 14836
all 14837
spec 638 1 2463
spec 637 5 14839
spec 14838 127 14840
spec 14800 17 14841
mp 328 14842 2463
mp 14762 14843 2463
= 14588 17
imp 14845 89
all 14846
imp 14847 89
= 128 14587
imp 14849 89
all 14850
imp 14851 89
+ 606 142
= 143 14853
imp 14854 89
all 14855
imp 14856 89
+ 14853 1
= 14858 5
imp 14859 89
all 14860
imp 14861 89
imp 14862 722
imp 14857 14863
spec 2813 14573 2814
spec 14864 5 14865
+ 17 282
= 14867 14573
spec 14850 282 2463
spec 8600 282 8601
mp 14868 14869 14870
intro 14871
mp 14852 14866 14872
mp 14848 14873 2463
mp 132 14844 14874
= 7476 1298
imp 14876 89
all 14877
imp 14878 89
+ 1303 599
= 17 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14879 14885
imp 14886 89
imp 13900 281
imp 1292 14888
all 14889
all 14890
imp 14891 89
imp 14887 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
spec 14898 1 2463
imp 819 14750
imp 1011 14902
all 14903
all 14904
imp 14905 89
imp 14736 14906
imp 14907 89
spec 14716 17 2463
mp 14736 2463 2463
= 282 13804
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 13802 14915
imp 14916 89
= 142 13804
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 13802 14922
imp 14923 89
imp 14917 14924
imp 7174 14925
= 282 779
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 776 14931
imp 14932 89
imp 14817 14933
imp 1292 14934
all 14935
spec 14936 5 2463
spec 14926 1 14937
mp 1011 14938 2463
* 386 810
s 14940
= 7 14941
imp 14942 89
all 14943
imp 14944 89
* 1 14941
+ 14946 5
= 1249 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 14945 14952
imp 14953 89
imp 14954 14917
imp 7174 14955
imp 13900 14817
imp 1292 14957
all 14958
spec 14959 5 2463
spec 14956 1 14960
mp 1011 14961 2463
mp 819 14962 2463
mp 14743 14939 14963
intro 14964
intro 14965
gen 14966
gen 14967
mp 14905 14910 14968
intro 14969
mp 14908 14909 14970
intro 14971
mp 14718 14901 14972
intro 14973
intro 14974
mp 14754 2463 2463
intro 14976
intro 14977
mp 14756 2463 14978
intro 14979
dne 14980
mp 14754 14975 14981
intro 14982
intro 14910
intro 14984
mp 14756 2463 14985
intro 14986
dne 14987
mp 14736 14983 14988
intro 14989
mp 14757 14990 2463
mp 14900 2463 14991
intro 14992
gen 14993
mp 14759 14875 14994
intro 14995
dne 14996
mp 14721 2463 14997
intro 14998
gen 14999
mp 14622 14696 15000
intro 15001
dne 15002
intro 15003
mp 14578 2463 2463
intro 15005
intro 15006
mp 14580 2463 15007
intro 15008
dne 15009
mp 14578 15004 15010
intro 15011
mp 14572 2463 2463
intro 15013
intro 15014
mp 14580 2463 15015
intro 15016
dne 15017
mp 14572 15012 15018
intro 15019
mp 14581 2463 2463
intro 15021
intro 15022
mp 14583 2463 15023
intro 15024
dne 15025
mp 14581 15020 15026
intro 15027
mp 332 2463 2463
intro 15029
intro 15030
mp 14583 2463 15031
intro 15032
dne 15033
mp 332 15028 15034
intro 15035
mp 14584 15036 2463
mp 14616 2463 15037
intro 15038
gen 15039
mp 14586 14603 15040
intro 15041
dne 15042
gen 15043
gen 15044
gen 15045
gen 15046
mp 803 14569 15047
intro 15048
imp 786 14750
imp 1927 15050
all 15051
all 15052
imp 15053 89
all 15054
imp 15055 89
imp 367 15056
all 15057
spec 15057 5 2463
mp 6343 15059 6369
intro 15060
= 184 648
imp 15062 89
all 15063
imp 15064 89
imp 15065 15050
all 15066
all 15067
imp 15068 89
all 15069
imp 15070 89
imp 510 15071
imp 15057 15072
all 15073
= 2 17
imp 15075 89
all 15076
imp 15077 89
imp 266 738
all 15079
all 15080
imp 15081 89
all 15082
imp 15083 89
imp 15078 15084
ind 15057
= 0 274
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 272 15091
imp 15092 89
imp 13536 15093
imp 266 15094
all 15095
all 15096
spec 15082 0 2463
= 184 17
imp 15099 89
all 15100
imp 15101 89
spec 196 5 2463
= 752 0
imp 15104 89
all 15105
imp 15106 89
imp 112 6478
imp 15107 15108
spec 12948 0 12949
spec 15109 5 15110
mp 266 15111 2463
spec 112 5 2463
mp 15078 15112 15113
mp 15102 15103 15114
intro 15115
dne 15116
intro 15117
intro 15118
gen 15119
gen 15120
mp 15097 15098 15121
intro 15122
intro 15123
mp 15085 15086 15124
mp 367 2463 2463
= 184 650
imp 15127 89
all 15128
imp 15129 89
imp 819 622
imp 15130 15131
all 15132
all 15133
imp 15134 89
all 15135
imp 15136 89
imp 13811 89
all 15138
imp 786 89
all 15140
imp 15141 89
= 810 274
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 272 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
all 15152
spec 423 282 2463
spec 15153 142 15154
spec 15142 5 15155
imp 13877 14824
imp 880 15157
all 15158
all 15159
imp 15160 89
all 15161
imp 15162 89
* 648 282
s 15164
= 184 15165
imp 15166 89
all 15167
imp 15168 89
* 1 15165
+ 15170 17
= 5 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15169 15176
imp 15177 89
imp 14933 14824
imp 770 15179
all 15180
all 15181
imp 15182 89
imp 15178 15183
imp 15184 89
imp 15185 89
all 15186
imp 9748 1978
imp 332 15188
all 15189
* 650 599
s 15191
= 184 15192
imp 15193 89
all 15194
imp 15195 89
* 1 15192
+ 15197 17
= 5 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15196 15203
imp 15204 89
= 599 812
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 809 15210
imp 15211 89
= 127 812
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 809 15217
imp 15218 89
imp 15212 15219
imp 1011 15220
all 15221
all 15222
imp 15223 89
imp 15205 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 9748 15229
imp 15190 15230
imp 6532 15231
imp 367 2488
imp 332 15233
all 15234
= 5 14396
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 14395 15240
imp 15241 89
= 606 13870
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 13868 15247
imp 15248 89
= 127 13870
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 13868 15254
imp 15255 89
imp 15249 15256
imp 598 15257
all 15258
all 15259
imp 15260 89
imp 15242 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 7392 15266
imp 15235 15267
imp 6561 15268
all 15269
= 777 608
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 605 15275
imp 15276 89
imp 15277 622
imp 598 15278
all 15279
all 15280
imp 15281 89
imp 594 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 367 15287
imp 587 15288
imp 580 15289
all 15290
all 15291
spec 638 5 2463
spec 15292 127 15293
spec 15270 17 15294
spec 15232 1 15295
mp 447 15296 2463
= 8 606
imp 15298 89
all 15299
imp 15300 89
imp 15301 1978
imp 332 15302
spec 15303 1 2463
mp 332 15304 2463
= 143 599
imp 15306 89
all 15307
imp 15308 89
imp 2810 123
imp 6449 15310
spec 140 1 2463
spec 139 127 15312
spec 15311 282 15313
mp 451 15314 2463
mp 15309 15315 2463
mp 7392 15305 15316
intro 15317
intro 15318
gen 15319
mp 458 15297 15320
= 2097 142
imp 15322 89
all 15323
imp 15324 89
imp 12939 123
imp 14017 15326
spec 139 599 15312
spec 15327 127 15328
* 648 606
s 15330
= 7 15331
imp 15332 89
all 15333
imp 15334 89
* 1 15331
+ 15336 5
= 777 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 15335 15342
imp 15343 89
= 8 777
imp 15345 89
all 15346
imp 15347 89
imp 15344 15348
= 8 810
imp 15350 89
all 15351
imp 15352 89
imp 819 15353
all 15354
= 8 1249
imp 15356 89
all 15357
imp 15358 89
imp 14384 15359
all 15360
all 15361
spec 643 599 2463
spec 15362 282 15363
spec 15355 17 15364
spec 15349 1 15365
mp 13811 15366 2463
mp 15301 15329 15367
mp 15325 15368 2463
mp 451 15321 15369
imp 13900 15219
imp 11867 15371
all 15372
all 15373
imp 15374 89
all 15375
imp 15376 89
spec 15375 1 2463
= 5 282
imp 15379 89
= 752 606
imp 15381 89
all 15382
imp 15383 89
= 599 14497
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 14496 15389
imp 15390 89
= 142 14497
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 14496 15396
imp 15397 89
imp 15391 15398
imp 15384 15399
= 282 13870
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 13868 15405
imp 15406 89
imp 15249 15407
imp 1180 15408
all 15409
spec 15410 5 2463
spec 15400 1 15411
mp 770 15412 2463
* 386 1249
s 15414
= 7 15415
imp 15416 89
all 15417
imp 15418 89
* 1 15415
+ 15420 5
= 1511 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15419 15426
imp 15427 89
imp 15428 15391
imp 15384 15429
imp 13924 15249
imp 1180 15431
all 15432
spec 15433 5 2463
spec 15430 1 15434
mp 770 15435 2463
mp 13877 15436 2463
mp 14933 15413 15437
intro 15438
spec 14019 282 14020
spec 14026 282 14027
mp 880 15441 2463
mp 6454 15440 15442
mp 15380 15443 2463
mp 770 15439 15444
mp 14824 2463 15445
intro 15446
* 6 777
s 15448
= 184 15449
imp 15450 89
all 15451
imp 15452 89
* 1 15449
+ 15454 17
= 142 15455
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 15453 15460
imp 15461 89
subst 1622 5 282 2463 2727
* 876 810
s 15464
= 7 15465
imp 15466 89
all 15467
imp 15468 89
* 1 15465
+ 15470 5
= 1249 15471
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15469 15476
imp 15477 89
* 1296 777
s 15479
= 7 15480
imp 15481 89
all 15482
imp 15483 89
* 1 15480
+ 15485 5
= 142 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15484 15491
imp 15492 89
= 649 15465
imp 15494 89
all 15495
imp 15496 89
+ 15470 142
= 1249 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
* 1296 1249
s 15506
= 7423 15507
imp 15508 89
all 15509
imp 15510 89
* 1 15507
+ 15512 282
= 1511 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15511 15518
imp 15519 89
= 7 15507
imp 15521 89
all 15522
imp 15523 89
+ 15512 5
= 1511 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15524 15530
imp 15531 89
imp 15532 2481
imp 15520 15533
* 2932 1511
s 15535
= 184 15536
imp 15537 89
all 15538
imp 15539 89
* 1 15536
+ 15541 17
= 2104 15542
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 15540 15547
imp 15548 89
= 7 15536
imp 15550 89
all 15551
imp 15552 89
+ 15541 5
= 2104 15554
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15553 15559
imp 15560 89
imp 15561 119
imp 15549 15562
all 15563
* 386 2104
s 15565
= 184 15566
imp 15567 89
all 15568
imp 15569 89
* 1 15566
+ 15571 17
= 3011 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15570 15577
imp 15578 89
= 7 15566
imp 15580 89
all 15581
imp 15582 89
+ 15571 5
= 3011 15584
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 15583 15589
imp 15590 89
imp 15591 119
imp 15579 15592
all 15593
all 15594
= 3143 549
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 547 15600
imp 15601 89
= 3143 704
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 703 15607
imp 15608 89
imp 15609 119
imp 15602 15610
all 15611
all 15612
all 15613
spec 717 810 2463
spec 15614 777 15615
spec 15595 282 15616
spec 15564 127 15617
spec 15534 1 15618
mp 15505 15619 2463
mp 15478 15620 2463
subst 15493 127 1 15621 2463
intro 15622
* 6 1249
s 15624
= 184 15625
imp 15626 89
all 15627
imp 15628 89
* 1 15625
+ 15630 17
= 1511 15631
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
imp 15629 15636
imp 15637 89
refl 282
law 15639
subst 6963 282 5 15463 15640
subst 15638 5 282 15641 2463
mp 15478 15623 15642
subst 15462 282 5 15463 15643
mp 14824 2463 15644
intro 15645
mp 15380 15447 15646
intro 15647
dne 15648
intro 15649
intro 15650
gen 15651
gen 15652
mp 15160 15378 15653
intro 15654
intro 15655
mp 15182 2463 2463
intro 15657
intro 15658
mp 15184 2463 15659
intro 15660
dne 15661
mp 15182 15656 15662
intro 15663
mp 15178 2463 2463
intro 15665
intro 15666
mp 15184 2463 15667
intro 15668
dne 15669
mp 15178 15664 15670
intro 15671
mp 15185 15672 2463
mp 15377 2463 15673
intro 15674
gen 15675
mp 15187 15370 15676
intro 15677
dne 15678
mp 15163 2463 15679
intro 15680
gen 15681
mp 15139 15156 15682
intro 15683
dne 15684
mp 15137 2463 15685
intro 15686
gen 15687
mp 15055 15126 15688
intro 15689
dne 15690
intro 15691
= 25 183
imp 15693 89
all 15694
imp 15695 89
imp 201 123
imp 15696 15697
spec 139 208 15312
spec 15698 17 15699
spec 117 1 2463
mp 117 15700 15701
mp 510 15702 2463
mp 367 15692 15703
intro 15704
intro 15705
gen 15706
mp 15074 15125 15707
mp 15058 15061 15708
intro 15709
intro 15710
intro 15711
gen 15712
gen 15713
gen 15714
gen 15715
mp 751 15049 15716
intro 15717
+ 557 5
= 15719 282
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 703 15724
imp 15725 89
+ 557 17
= 15727 282
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 547 15732
imp 15733 89
= 752 15165
imp 15735 89
all 15736
imp 15737 89
* 15165 1
+ 15739 127
= 15740 599
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15738 15745
imp 15746 89
= 7 15165
imp 15748 89
all 15749
imp 15750 89
+ 15739 5
= 15752 599
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 15751 15757
imp 15758 89
imp 15759 1885
imp 15747 15760
* 15192 1
+ 15762 17
= 15763 606
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15196 15768
imp 15769 89
= 7 15192
imp 15771 89
all 15772
imp 15773 89
+ 15762 5
= 15775 606
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 15774 15780
imp 15781 89
imp 15782 119
imp 15770 15783
all 15784
= 674 777
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 673 15790
imp 15791 89
= 392 777
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 390 15797
imp 15798 89
imp 15799 119
imp 15792 15800
all 15801
all 15802
spec 693 142 2463
spec 15803 267 15804
spec 15785 5 15805
spec 15761 1 15806
+ 15170 5
= 599 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 15751 15813
imp 15814 89
imp 15815 15759
* 601 1
+ 15817 5
= 15818 606
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 605 15823
imp 15824 89
imp 615 15825
all 15826
= 777 274
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 272 15832
imp 15833 89
= 406 777
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 272 15839
imp 15840 89
imp 15834 15841
all 15842
all 15843
spec 698 142 2463
spec 15844 127 15845
spec 15827 17 15846
spec 15816 5 15847
mp 556 15848 2463
mp 15734 15807 15849
spec 15816 1 15847
mp 711 15851 2463
mp 15726 15850 15852
intro 15853
intro 15854
gen 15855
gen 15856
gen 15857
gen 15858
gen 15859
mp 718 15718 15860
intro 15861
mp 272 2463 2463
intro 15863
intro 15864
mp 280 2463 15865
intro 15866
dne 15867
mp 272 2463 15868
mp 278 2463 2463
intro 15870
intro 15871
mp 280 2463 15872
intro 15873
dne 15874
spec 15729 1 2463
* 515 5
+ 15877 17
= 15878 1
subst 6936 142 274 2463 7525
= 15878 42
= 557 548
spec 66 268 2463
spec 15882 1 15883
refl 406
law 15885
subst 15881 405 273 15884 15886
subst 15879 274 142 15880 15887
mp 407 15876 15888
intro 15889
mp 15731 2463 15890
intro 15891
gen 15892
mp 277 15875 15893
intro 15894
dne 15895
mp 410 15869 15896
intro 15897
intro 15898
gen 15899
gen 15900
gen 15901
gen 15902
mp 699 15862 15903
intro 15904
imp 660 89
all 15906
+ 655 17
= 656 15908
= 7511 8599
imp 15910 2996
spec 7517 17 7518
spec 15911 655 15912
+ 12750 142
= 15914 1
* 650 1
+ 15916 127
+ 12750 127
= 15917 15918
= 752 650
imp 15920 89
all 15921
imp 15922 89
= 649 876
imp 15924 89
all 15925
imp 15926 89
+ 1031 127
= 15928 599
+ 15916 142
= 15930 599
imp 15931 219
imp 15929 15932
imp 15927 15933
= 7423 1296
imp 15935 89
all 15936
imp 15937 89
+ 1184 142
= 15939 606
* 876 1
+ 15941 282
= 15942 606
imp 15943 219
imp 15940 15944
imp 15938 15945
all 15946
= 7476 2932
imp 15948 89
all 15949
imp 15950 89
+ 1297 282
= 15952 777
* 1296 1
+ 15954 17
= 15955 777
imp 15956 219
imp 15953 15957
imp 15951 15958
all 15959
all 15960
= 649 3031
imp 15962 89
all 15963
imp 15964 89
+ 2933 127
= 15966 810
* 2932 1
+ 15968 17
= 15969 810
imp 15970 219
imp 15967 15971
imp 15965 15972
all 15973
all 15974
all 15975
all 7444
spec 668 282 2463
spec 15977 142 15978
spec 15976 17 15979
spec 15961 127 15980
spec 15947 1 15981
spec 15934 5 15982
mp 15923 15983 2463
mp 660 15984 2463
mp 657 15985 2463
mp 123 2710 15986
= 7423 876
imp 15988 89
all 15989
imp 15990 89
= 15914 599
= 15917 599
imp 15993 367
imp 15992 15994
imp 15991 15995
= 7476 1296
imp 15997 89
all 15998
imp 15999 89
+ 1184 282
= 16001 606
+ 15941 142
= 16003 606
imp 16004 219
imp 16002 16005
imp 16000 16006
all 16007
= 7489 2932
imp 16009 89
all 16010
imp 16011 89
+ 1297 599
= 16013 777
imp 16014 15957
imp 16012 16015
all 16016
all 16017
spec 15976 127 15979
spec 16018 17 16019
spec 16008 5 16020
spec 15996 1 16021
mp 654 16022 2463
mp 657 16023 2463
mp 660 16024 2463
mp 219 15987 16025
subst 1622 5 1 16026 2727
subst 2725 1 5 16027 2740
refl 15908
law 16029
subst 15919 5 1 16028 16030
= 1 15928
refl 659
law 16033
subst 16032 659 282 2463 16034
subst 2502 659 15908 16031 16035
subst 15915 282 15908 16036 2463
mp 15909 15913 16037
mp 2899 2463 16038
intro 16039
gen 16040
mp 15907 2463 16041
intro 16042
dne 16043
mp 37 2463 16044
intro 16045
gen 16046
mp 677 2463 16047
intro 16048
dne 16049
intro 16050
mp 685 2463 2463
intro 16052
intro 16053
mp 687 2463 16054
intro 16055
dne 16056
mp 685 16051 16057
intro 16058
mp 390 2463 2463
intro 16060
intro 16061
mp 687 2463 16062
intro 16063
dne 16064
mp 390 16059 16065
intro 16066
mp 688 16067 2463
intro 16068
mp 678 2463 2463
intro 16070
intro 16071
mp 680 2463 16072
intro 16073
dne 16074
mp 678 16069 16075
intro 16076
intro 9596
intro 16078
mp 680 2463 16079
intro 16080
dne 16081
mp 673 16077 16082
intro 16083
mp 681 16084 2463
intro 16085
intro 16086
gen 16087
gen 16088
gen 16089
gen 16090
mp 694 15905 16091
intro 16092
s 15914
+ 16094 1
= 16095 15914
imp 16096 89
all 16097
imp 16098 89
spec 196 656 2463
+ 15928 1
= 16101 15914
imp 16102 89
all 16103
imp 16104 89
= 16095 15928
imp 16106 89
all 16107
imp 16108 89
+ 13106 282
s 16110
+ 16111 1
* 876 17
+ 16113 142
= 16112 16114
imp 16115 89
all 16116
imp 16117 89
+ 16114 1
= 16119 5
imp 16120 89
all 16121
imp 16122 89
= 16112 5
imp 16124 89
all 16125
imp 16126 89
imp 16123 16127
imp 16118 16128
* 1296 142
+ 16130 599
s 16131
+ 16132 1
= 16133 17
imp 16134 89
all 16135
imp 16136 89
= 16133 5
imp 16138 89
all 16139
imp 16140 89
imp 123 16141
imp 16137 16142
all 16143
s 656
spec 140 16145 2463
spec 16144 659 16146
spec 16129 656 16147
+ 12750 650
+ 16149 1
= 16150 15928
imp 16151 89
all 16152
imp 16153 89
= 16095 16149
imp 16155 89
all 16156
imp 16157 89
+ 13106 876
= 16112 16159
imp 16160 89
all 16161
imp 16162 89
+ 16159 1
= 16164 5
imp 16165 89
all 16166
imp 16167 89
imp 16168 16127
imp 16163 16169
+ 655 648
spec 16144 16171 16146
spec 16170 659 16172
+ 12750 648
+ 16174 1
= 16175 16149
imp 16176 89
all 16177
imp 16178 89
= 16095 16174
imp 16180 89
all 16181
imp 16182 89
+ 13106 650
= 16112 16184
imp 16185 89
all 16186
imp 16187 89
+ 16184 1
= 16189 5
imp 16190 89
all 16191
imp 16192 89
imp 16193 16127
imp 16188 16194
+ 655 386
spec 16144 16196 16146
spec 16195 16171 16197
= 16145 16196
= 16094 1
imp 16200 16127
spec 125 16145 2463
spec 16201 16196 16202
= 1 16174
addS 655 127
law 16205
refl 16196
law 16207
subst 16204 16196 16145 16206 16208
mp 16199 16203 16209
mp 16183 16198 16210
+ 12750 1
= 16212 12750
imp 16213 89
all 16214
imp 16215 89
+ 13106 1
= 16217 13106
imp 16218 89
all 16219
imp 16220 89
+ 13106 5
= 16189 16222
imp 16223 89
all 16224
imp 16225 89
imp 7581 16226
imp 16221 16227
+ 16130 1
= 16229 16130
imp 16230 89
all 16231
imp 16232 89
+ 16130 17
+ 16234 1
+ 16130 5
= 16235 16236
imp 16237 89
all 16238
imp 16239 89
imp 123 16240
imp 16233 16241
all 16242
+ 14197 1
= 16244 127
imp 16245 89
all 16246
imp 16247 89
+ 14197 17
+ 16249 1
= 16250 150
imp 16251 89
all 16252
imp 16253 89
imp 123 16254
imp 16248 16255
all 16256
all 16257
spec 159 655 2463
spec 16258 655 16259
spec 16243 386 16260
spec 16228 648 16261
spec 107 655 2463
mp 16216 16262 16263
mp 654 16264 2463
mp 16179 16211 16265
mp 16158 16173 16266
+ 1031 1
= 16268 15928
imp 16269 89
all 16270
imp 16271 89
= 16150 1031
imp 16273 89
all 16274
imp 16275 89
= 16164 16113
imp 16277 89
all 16278
imp 16279 89
+ 16113 1
= 16281 5
imp 16282 89
all 16283
imp 16284 89
imp 16285 16168
imp 16280 16286
+ 16130 1296
+ 16288 1
= 16289 17
imp 16290 89
all 16291
imp 16292 89
= 16289 5
imp 16294 89
all 16295
imp 16296 89
imp 123 16297
imp 16293 16298
all 16299
spec 140 16171 2463
spec 16300 658 16301
spec 16287 659 16302
* 650 183
+ 16304 1
= 16305 1031
imp 16306 89
all 16307
imp 16308 89
= 16150 16304
imp 16310 89
all 16311
imp 16312 89
* 876 386
= 16164 16314
imp 16315 89
all 16316
imp 16317 89
+ 16314 1
= 16319 5
imp 16320 89
all 16321
imp 16322 89
imp 16323 16168
imp 16318 16324
* 648 6
spec 16300 16326 16301
spec 16325 658 16327
= 16171 16326
= 16149 1
imp 16330 16168
spec 125 16171 2463
spec 16331 16326 16332
= 1 16304
mulS 648 5
law 16335
refl 16326
law 16337
subst 16334 16326 16171 16336 16338
mp 16329 16333 16339
mp 16313 16328 16340
= 16319 1184
imp 16342 89
all 16343
imp 16344 89
imp 6478 16345
imp 13105 16346
= 7489 1296
imp 16348 89
all 16349
imp 16350 89
* 1296 17
+ 16352 1
= 16353 1297
imp 16354 89
all 16355
imp 16356 89
imp 123 16357
imp 16351 16358
all 16359
= 14097 127
imp 16361 89
all 16362
imp 16363 89
* 2932 17
+ 16365 1
= 16366 163
imp 16367 89
all 16368
imp 16369 89
imp 123 16370
imp 16364 16371
all 16372
all 16373
spec 172 648 2463
spec 16374 648 16375
spec 16360 6 16376
spec 16347 1 16377
mp 13101 16378 13139
mp 201 16379 2463
mp 16309 16341 16380
mp 16276 16303 16381
= 659 659
spec 16270 17 2463
mp 16383 16384 16034
intro 16385
mp 16272 16382 16386
mp 16154 16267 16387
mp 16109 16148 16388
= 659 656
= 15928 1
imp 16391 16123
spec 125 659 2463
spec 16392 656 16393
= 1 15914
refl 656
law 16396
subst 16395 656 282 2463 16397
subst 16391 282 656 16398 2463
mp 16390 16394 16399
mp 16105 16389 16400
mp 16099 16100 16401
intro 16402
imp 219 89
spec 646 1 2463
spec 645 5 16405
mp 16404 16406 2463
mp 201 16403 16407
intro 16408
dne 16409
intro 16410
intro 16411
intro 16412
gen 16413
gen 16414
gen 16415
gen 16416
gen 16417
gen 16418
mp 669 16093 16419
intro 16420
imp 2725 89
spec 225 1 2463
spec 224 5 16423
mp 219 16424 9305
imp 1885 136
spec 125 5 2463
spec 16426 1 16427
subst 2725 1 5 2463 2740
mp 119 16428 16429
mp 123 2463 16430
intro 16431
mp 16422 16425 16432
intro 16433
gen 16434
gen 16435
mp 647 16421 16436
intro 16437
+ 5 273
= 16439 142
spec 6447 273 2463
* 5 515
+ 17 16442
= 16443 1
spec 6996 273 6997
subst 16444 274 142 15880 16445
mp 16440 16441 16446
intro 16447
mp 6449 2463 16448
intro 16449
gen 16450
mp 277 15875 16451
intro 16452
dne 16453
intro 16454
gen 16455
gen 16456
gen 16457
gen 16458
mp 644 16438 16459
intro 16460
s 7468
* 16462 1
* 15165 17
s 16464
= 16463 16465
imp 16466 89
all 16467
imp 16468 89
imp 1838 16469
all 16470
imp 16471 89
all 16472
imp 219 455
imp 332 16474
all 16475
* 6 599
s 16477
* 16478 1
* 13798 17
s 16480
= 16479 16481
imp 16482 89
all 16483
imp 16484 89
imp 510 16485
all 16486
imp 16487 89
all 16488
imp 16489 89
imp 16476 16490
imp 447 16491
spec 529 17 2463
spec 16492 5 16493
mp 580 16494 2463
mp 587 16495 2463
+ 15170 127
= 5 16497
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 15738 16502
imp 16503 89
imp 786 14824
imp 770 16505
all 16506
all 16507
imp 16508 89
imp 16504 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
s 15877
* 514 282
+ 16516 17
* 16515 16517
+ 282 16518
= 16519 549
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 547 16524
imp 16525 89
* 15192 127
s 16527
* 15191 606
+ 16529 142
* 16528 16530
+ 606 16531
= 16532 608
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 605 16537
imp 16538 89
imp 615 16539
imp 598 16540
all 16541
all 16542
imp 16543 89
imp 16526 16544
imp 16545 89
s 405
* 267 142
+ 16548 5
* 16547 16549
+ 142 16550
spec 16512 16551 2463
= 25 514
imp 16553 89
all 16554
imp 16555 89
imp 136 14025
spec 190 5 2463
spec 16557 267 16558
= 143 514
imp 16560 89
all 16561
imp 16562 89
imp 2810 136
imp 7380 16564
imp 123 722
imp 1329 16566
all 16567
spec 140 5 2463
spec 16568 127 16569
spec 16565 267 16570
mp 6363 16571 2463
+ 13701 1
= 16573 514
imp 16574 89
all 16575
imp 16576 89
= 143 13701
imp 16578 89
all 16579
imp 16580 89
* 51 282
= 1344 16582
imp 16583 89
all 16584
imp 16585 89
+ 16582 1
= 16587 5
imp 16588 89
all 16589
imp 16590 89
imp 16591 2810
imp 16586 16592
imp 123 7388
imp 9781 16594
all 16595
spec 140 127 2463
spec 16596 13233 16597
spec 16593 267 16598
= 127 13233
spec 9176 13233 9177
= 1 13701
spec 56 127 2463
refl 13233
law 16604
subst 16602 13233 127 16603 16605
mp 16600 16601 16606
mp 16581 16599 16607
= 143 142
imp 16609 89
all 16610
imp 16611 89
= 16587 655
imp 16613 89
all 16614
imp 16615 89
imp 2810 16616
imp 7332 16617
= 319 650
imp 16619 89
all 16620
imp 16621 89
+ 12836 1
= 16623 1031
imp 16624 89
all 16625
imp 16626 89
imp 123 16627
imp 16622 16628
all 16629
= 16623 163
imp 16631 89
all 16632
imp 16633 89
imp 123 16634
imp 580 16635
all 16636
all 16637
spec 172 51 2463
spec 16638 183 16639
spec 16630 127 16640
spec 16618 127 16641
spec 323 17 2463
mp 7328 16642 16643
spec 107 127 2463
mp 16612 16644 16645
mp 16577 16608 16646
mp 16563 16572 16647
mp 16556 16559 16648
mp 547 2463 16649
* 1 16549
+ 16651 142
* 16652 268
+ 16653 5
= 16551 16654
spec 16521 16652 2463
s 557
* 16657 16517
+ 282 16658
* 1 16517
+ 16660 282
* 16661 515
+ 16662 17
= 16659 16663
s 15739
* 15164 599
+ 16666 5
* 16665 16667
+ 599 16668
* 1 16667
+ 16670 599
* 16671 15165
+ 16672 5
= 16669 16673
all 16674
s 15762
* 15191 17
+ 16677 5
* 16676 16678
+ 17 16679
* 1 16678
+ 16681 17
* 16682 15192
+ 16683 5
= 16680 16684
all 16685
all 16686
spec 542 267 2463
spec 16687 142 16688
spec 16675 5 16689
spec 16664 1 16690
mp 16655 16656 16691
intro 16692
mp 16523 16650 16693
intro 16694
mp 16526 2463 16695
= 15817 16531
imp 16697 89
all 16698
imp 16699 89
* 14359 1
= 16701 5
imp 16702 89
all 16703
imp 16704 89
+ 777 5
= 16706 14396
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
imp 14395 16711
imp 16712 89
imp 16705 16713
imp 14403 16714
+ 16666 127
* 16465 16716
= 184 14405
imp 16718 89
all 16719
imp 16720 89
+ 14410 17
= 810 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
imp 16721 16727
imp 16728 89
* 14405 1
= 16730 5
imp 16731 89
all 16732
imp 16733 89
+ 810 5
= 16735 16722
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 16721 16740
imp 16741 89
imp 16734 16742
imp 16729 16743
all 16744
= 184 14941
imp 16746 89
all 16747
imp 16748 89
+ 14946 17
= 1249 16750
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16749 16755
imp 16756 89
* 14941 1
= 16758 5
imp 16759 89
all 16760
imp 16761 89
+ 1249 5
= 16763 16750
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 16749 16768
imp 16769 89
imp 16762 16770
imp 16757 16771
all 16772
all 16773
= 1511 549
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 547 16779
imp 16780 89
+ 1511 5
= 16782 549
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 547 16787
imp 16788 89
imp 561 16789
imp 16781 16790
all 16791
all 16792
all 16793
spec 575 599 2463
spec 16794 282 16795
spec 16774 5 16796
spec 16745 1 16797
spec 16715 16717 16798
mp 615 16799 2463
= 15817 16528
imp 16801 89
all 16802
imp 16803 89
* 876 606
s 16805
* 16806 142
s 16807
= 16701 16808
imp 16809 89
all 16810
imp 16811 89
* 16808 5
= 16701 16813
imp 16814 89
all 16815
imp 16816 89
imp 16812 16817
= 16730 17
imp 16819 89
all 16820
imp 16821 89
= 16730 69
imp 16823 89
all 16824
imp 16825 89
imp 16822 16826
all 16827
spec 352 16462 2463
spec 16828 16465 16829
spec 16818 16716 16830
* 6 606
s 16832
* 16833 1
= 16834 16808
imp 16835 89
all 16836
imp 16837 89
imp 6923 16838
spec 16839 5 2463
mp 598 16840 2463
mp 16804 16831 16841
mp 16700 16800 16842
intro 16843
intro 16844
gen 16845
gen 16846
mp 16543 16696 16847
intro 16848
mp 16546 16552 16849
intro 16850
mp 16514 2463 16851
intro 16852
gen 16853
mp 16473 16496 16854
intro 16855
dne 16856
intro 16857
intro 16858
intro 16859
gen 16860
gen 16861
gen 16862
gen 16863
mp 639 16461 16864
intro 16865
mp 547 2463 2463
intro 16867
intro 16868
mp 555 2463 16869
intro 16870
dne 16871
mp 547 2463 16872
mp 553 2463 2463
intro 16874
intro 16875
mp 555 2463 16876
intro 16877
dne 16878
= 4287 16497
imp 16880 89
all 16881
imp 16882 89
= 15739 17
imp 16884 89
all 16885
+ 606 127
+ 15197 142
= 16887 16888
imp 16889 89
all 16890
imp 16891 89
* 8 15165
+ 16893 127
= 4287 16894
spec 16890 8 2463
* 18 15192
+ 16897 142
= 8599 16898
* 5 15165
+ 16900 127
refl 599
law 16902
subst 2088 599 16901 2463 16903
* 17 15192
+ 16905 142
+ 16906 1
= 16907 16898
* 15192 5
= 1 16909
refl 15739
law 16911
subst 16910 15739 17 2463 16912
subst 1659 17 15739 16913 7714
+ 16906 16909
= 16915 1
* 1 6068
* 5 6068
+ 283 127
+ 16918 16919
+ 5 16920
+ 7582 16921
+ 16917 16922
+ 1 16923
= 1 16898
= 16898 1
+ 16918 283
+ 5 16927
+ 7582 16928
+ 16917 16929
+ 1 16930
+ 16931 127
* 5 6130
* 17 6130
+ 16934 8180
+ 17 16935
+ 937 16936
+ 16933 16937
+ 5 16938
+ 16939 142
= 16940 1
+ 16930 127
+ 1 16942
+ 16938 142
+ 5 16944
= 16945 8
= 16944 1
+ 16929 127
+ 16917 16948
+ 16937 142
+ 16933 16950
+ 16933 1
= 16951 16952
= 16950 1
+ 16928 127
+ 7582 16955
+ 16936 142
+ 937 16957
+ 937 1
= 16958 16959
= 16957 1
+ 16927 127
+ 5 16962
+ 16935 142
+ 17 16964
= 16965 25
+ 16935 1
+ 8180 1
+ 16934 16968
= 16967 16969
* 599 606
* 127 16971
+ 16972 5
+ 16973 1
+ 16972 8
= 16974 16975
all 16976
spec 23 16918 2463
spec 16977 283 16978
spec 16970 127 16979
refl 16963
law 16981
subst 16966 16962 16920 16980 16982
+ 16936 1
+ 17 16967
= 16984 16985
+ 127 8
= 174 16987
all 16988
spec 23 5 2463
spec 16989 16927 16990
spec 16986 127 16991
subst 16961 16963 16921 16983 16992
refl 16956
law 16994
subst 16960 16955 16921 16993 16995
+ 16937 1
+ 937 16984
= 16997 16998
+ 8320 5
+ 17000 1
+ 8320 8
= 17001 17002
all 17003
spec 23 7582 2463
spec 17004 16928 17005
spec 16999 127 17006
subst 16954 16956 16922 16996 17007
refl 16949
law 17009
subst 16953 16948 16922 17008 17010
+ 16938 1
+ 16933 16997
= 17012 17013
* 17 16971
+ 17015 5
+ 17016 1
+ 17015 8
= 17017 17018
all 17019
spec 23 16917 2463
spec 17020 16929 17021
spec 17014 127 17022
subst 16947 16949 16923 17011 17023
refl 16943
law 17025
subst 16946 16942 16923 17024 17026
+ 16939 1
+ 5 17012
= 17028 17029
spec 23 1 2463
spec 22 16930 17031
spec 17030 127 17032
subst 16941 16943 16924 17027 17033
= 16898 7511
= 16897 1
+ 6068 282
+ 51 17037
* 13 17038
+ 6130 599
+ 51 17040
* 9010 17041
= 17042 1
+ 16917 7582
+ 1 17044
+ 17045 16928
+ 16933 937
+ 5 17047
+ 17048 16936
= 17049 1
+ 17044 16928
+ 1 17051
+ 17047 16936
+ 5 17053
= 17054 8
+ 17047 1
+ 16933 16959
= 17056 17057
spec 17020 7582 17021
spec 17058 16928 17059
refl 17052
law 17061
subst 17055 17051 16930 17060 17062
+ 17048 1
+ 5 17056
= 17064 17065
spec 22 17044 17031
spec 17066 16928 17067
subst 17050 17052 16931 17063 17068
* 1 17038
* 5 17038
+ 17070 17071
* 5 17041
* 17 17041
+ 17073 17074
= 17075 1
+ 17045 17071
+ 17048 17074
= 17078 17064
= 17074 1
* 5 51
* 5 17037
+ 17081 17082
* 17 17040
+ 5841 17084
= 17085 1
+ 5 17082
+ 17 17084
= 17088 25
+ 6130 1
* 17 17090
+ 16934 70
= 17091 17092
* 127 8
+ 163 341
= 17094 17095
all 17096
spec 74 5 2463
spec 17097 6068 17098
spec 17093 282 17099
refl 17087
law 17101
subst 17089 17082 16927 17100 17102
+ 1 17084
= 17085 17104
refl 17083
law 17106
subst 17105 17081 5 11814 17107
subst 17086 17087 16928 17103 17108
* 17 319
+ 5841 70
= 17110 17111
spec 17097 51 17098
spec 17112 17037 17113
subst 17080 17083 16928 17109 17114
refl 17077
law 17116
subst 17079 17071 16928 17115 17117
+ 1 17074
= 17075 17119
= 17073 1
* 1 17037
+ 52 17122
* 5 17040
+ 17081 17124
= 17125 1
+ 1 17122
+ 5 17124
= 17128 8
* 5 17090
+ 16933 59
= 17130 17131
spec 74 1 2463
spec 73 6068 17133
spec 17132 282 17134
refl 17127
law 17136
subst 17129 17122 17044 17135 17137
+ 1 17124
= 17125 17139
spec 53 1 2463
refl 17123
law 17142
subst 17140 52 1 17141 17143
subst 17126 17127 17045 17138 17144
* 5 319
+ 17081 59
= 17146 17147
spec 73 51 17133
spec 17148 17037 17149
subst 17121 17123 17045 17145 17150
refl 17072
law 17152
subst 17120 17070 17045 17151 17153
subst 17076 17077 17046 17118 17154
* 9010 1
+ 59 70
= 17156 17157
spec 80 1 2463
spec 79 5 17159
spec 17158 17038 17160
subst 17043 17072 17046 17155 17161
subst 17043 17046 16931 17069 17162
* 13 15165
* 9010 15192
= 17165 17156
= 15192 1
+ 17037 51
+ 17040 51
= 17169 1
+ 51 282
+ 6068 17171
+ 6130 319
+ 51 17090
= 17173 17174
+ 16971 8
+ 16971 1
+ 5 17177
= 17176 17178
all 17179
spec 34 6068 2463
spec 17180 51 17181
spec 17175 282 17182
+ 6068 12138
+ 599 51
+ 6130 17185
= 17186 17090
spec 8671 51 8672
refl 17184
law 17189
subst 17187 12138 17171 17188 17190
+ 17040 1
+ 6130 1503
= 17192 17193
+ 16971 5
+ 17195 1
= 17196 17176
all 17197
spec 23 6068 2463
spec 17198 282 17199
spec 17194 51 17200
subst 17170 17184 17172 17191 17201
subst 17170 17172 17038 17183 17202
s 17037
= 1 17169
+ 17037 0
s 17206
+ 17040 0
s 17208
= 17209 208
add0 17037
law 17211
refl 17207
law 17213
subst 17210 17206 17037 17212 17214
addS 17037 0
law 17216
subst 17170 17207 17204 17215 17217
refl 17168
law 17219
subst 17205 17168 17204 17218 17220
= 15192 208
= 15191 1
* 12124 282
* 17171 599
= 17225 1
+ 282 6068
spec 8671 6068 8672
+ 16582 6068
* 51 599
+ 17230 6130
+ 1 6130
= 17231 17232
spec 56 282 2463
refl 17229
law 17235
subst 17233 16582 282 17234 17236
* 17171 1
+ 55 1283
= 17238 17239
+ 51 5
* 17241 1
+ 55 59
= 17242 17243
all 17244
spec 80 51 2463
spec 17245 142 17246
spec 17240 282 17247
subst 17226 17229 17227 17237 17248
subst 17226 17227 17037 17228 17249
= 15191 8206
= 650 1
= 1 12138
= 12138 1
+ 142 0
s 17255
= 11726 208
add0 142
law 17258
refl 17256
law 17260
subst 17257 17255 142 17259 17261
addS 142 0
law 17263
subst 17254 17256 648 17262 17264
refl 12136
law 17266
subst 17253 12136 648 17265 17267
subst 17252 12136 12124 12141 17268
refl 15164
law 17270
subst 17251 648 12124 17269 17271
subst 17223 17224 17037 17250 17272
refl 15165
law 17274
subst 17222 15164 17037 17273 17275
subst 17167 17204 17168 17221 17276
subst 17167 17168 17038 17203 17277
refl 17164
law 17279
subst 17166 15165 17038 17278 17280
= 16897 15197
refl 16893
law 17283
subst 17282 8 13 9036 17284
subst 17036 17164 17039 17281 17285
subst 17036 17039 16931 17163 17286
refl 16894
law 17288
subst 17035 16893 16931 17287 17289
subst 16926 16932 16924 17034 17290
subst 16925 16894 16924 17291 17289
+ 16921 17045
+ 8180 142
+ 16934 17294
+ 17 17295
+ 17296 17048
= 17297 1
+ 7582 16920
+ 16917 17299
+ 1 17300
+ 5 17301
+ 937 17295
+ 16933 17303
+ 5 17304
+ 17 17305
= 17306 1
+ 5 17300
+ 1 17308
+ 17 17304
+ 5 17310
= 17311 8
= 17310 1
+ 5 17299
+ 16917 17314
+ 17 17303
+ 16933 17316
= 17317 16952
+ 17 16959
+ 937 25
= 17319 17320
+ 5 128
= 16987 17322
all 17323
spec 34 5 2463
spec 17324 7582 17325
spec 17321 16920 17326
refl 17315
law 17328
subst 17318 17314 16922 17327 17329
+ 17 16952
+ 16933 25
= 17331 17332
spec 17324 16917 17325
spec 17333 17299 17334
subst 17313 17315 16923 17330 17335
refl 17309
law 17337
subst 17312 17308 16923 17336 17338
spec 17324 1 17325
spec 32 17300 17340
subst 17307 17309 16924 17339 17341
+ 16920 17045
+ 5 17343
+ 17295 17048
+ 17 17345
= 17346 25
= 17345 1
+ 7582 16919
+ 16917 17349
+ 1 17350
+ 16918 17351
+ 937 17294
+ 16933 17353
+ 5 17354
+ 16934 17355
= 17356 1
+ 16918 17350
+ 1 17358
+ 16934 17354
+ 5 17360
= 17361 8
= 17360 1
+ 16918 17349
+ 16917 17364
+ 16934 17353
+ 16933 17366
= 17367 16952
+ 16934 16959
+ 16934 1
+ 937 17370
= 17369 17371
+ 16972 1
+ 5 17373
= 16975 17374
all 17375
spec 34 16918 2463
spec 17376 7582 17377
spec 17372 16919 17378
refl 17365
law 17380
subst 17368 17364 17299 17379 17381
+ 16934 16952
+ 16933 17370
= 17383 17384
spec 17376 16917 17377
spec 17385 17349 17386
subst 17363 17365 17300 17382 17387
refl 17359
law 17389
subst 17362 17358 17300 17388 17390
+ 16934 8
+ 5 17370
= 17392 17393
spec 17376 1 17377
spec 17394 17350 17395
subst 17357 17359 17301 17391 17396
+ 16919 17045
+ 16918 17398
+ 17294 17048
+ 16934 17400
= 17401 17370
= 17400 1
+ 7582 127
+ 16917 17404
+ 1 17405
+ 283 17406
+ 937 142
+ 16933 17408
+ 5 17409
+ 8180 17410
= 17411 1
+ 283 17405
+ 1 17413
+ 8180 17409
+ 5 17415
= 17416 8
= 17415 1
+ 283 17404
+ 16917 17419
+ 8180 17408
+ 16933 17421
= 17422 16952
+ 8180 16959
+ 937 16968
= 17424 17425
+ 8248 8
+ 8248 1
+ 5 17428
= 17427 17429
all 17430
spec 34 283 2463
spec 17431 7582 17432
spec 17426 127 17433
refl 17420
law 17435
subst 17423 17419 17349 17434 17436
+ 8180 16952
+ 16933 16968
= 17438 17439
spec 17431 16917 17432
spec 17440 17404 17441
subst 17418 17420 17350 17437 17442
refl 17414
law 17444
subst 17417 17413 17350 17443 17445
+ 8180 8
+ 5 16968
= 17447 17448
spec 17431 1 17432
spec 17449 17405 17450
subst 17412 17414 17351 17446 17451
+ 127 17045
+ 283 17453
+ 142 17048
+ 8180 17455
= 17456 16968
= 17455 1
+ 127 17044
+ 1 17459
+ 142 17047
+ 5 17461
= 17462 8
= 17461 1
+ 127 7582
+ 16917 17465
+ 142 937
+ 16933 17467
= 17468 16952
spec 8188 7582 8189
refl 17466
law 17471
subst 17469 17465 17404 17470 17472
+ 142 16952
+ 16933 143
= 17474 17475
+ 282 8
+ 5 1344
= 17477 17478
all 17479
spec 34 127 2463
spec 17480 16917 17481
spec 17476 7582 17482
subst 17464 17466 17405 17473 17483
refl 17460
law 17485
subst 17463 17459 17405 17484 17486
spec 17480 1 17481
spec 12131 17044 17488
subst 17458 17460 17406 17487 17489
refl 17454
law 17491
subst 17457 17453 17406 17490 17492
+ 17294 1
+ 8180 143
= 17494 17495
+ 8248 5
+ 17497 1
= 17498 17427
all 17499
spec 23 283 2463
spec 17500 127 17501
spec 17496 17045 17502
subst 17403 17454 17407 17493 17503
subst 17403 17407 17351 17452 17504
refl 17399
law 17506
subst 17402 17398 17351 17505 17507
+ 17295 1
+ 16934 17494
= 17509 17510
spec 16977 16919 16978
spec 17511 17045 17512
subst 17348 17399 17352 17508 17513
subst 17348 17352 17301 17397 17514
refl 17344
law 17516
subst 17347 17343 17301 17515 17517
+ 17296 1
+ 17 17509
= 17519 17520
spec 16989 16920 16990
spec 17521 17045 17522
subst 17298 17344 17302 17518 17523
subst 17298 17302 16924 17342 17524
+ 16921 15739
+ 17296 16909
= 17527 17519
= 16909 1
* 17038 1
* 17041 5
= 17531 1
* 17037 1
+ 55 17533
* 17040 5
+ 248 17535
= 17536 1
+ 1 17533
+ 5 17535
= 17539 8
= 17535 1
+ 11270 1283
* 6130 5
+ 17543 2500
= 17544 1
+ 16917 1283
+ 16933 2500
= 17547 16952
= 1554 8206
spec 66 282 2463
spec 17549 1 17550
refl 17546
law 17552
subst 17548 1283 7582 17551 17553
= 17544 9325
= 17543 1
* 142 7582
* 282 937
= 17558 1
* 2628 282
* 283 1
* 5 1283
= 17561 17562
spec 85 142 5289
spec 17563 282 17564
* 1428 282
* 1744 599
= 17567 8206
spec 11241 1 11242
refl 17566
law 17570
subst 17568 1428 2628 17569 17571
= 1 17567
spec 13354 1 13355
spec 5345 282 17574
subst 17573 17566 17557 17575 17571
subst 17559 17566 17560 17572 17576
subst 17559 17560 16917 17565 17577
* 282 2500
= 17579 1283
refl 11271
law 17581
subst 17580 1283 7582 17551 17582
* 6130 1
* 282 1554
= 17584 17585
spec 13354 282 13355
spec 17586 1 17587
subst 17556 11271 17557 17583 17588
subst 17556 17557 16917 17578 17589
refl 17542
law 17591
subst 17555 11270 16917 17590 17592
subst 17545 17546 17044 17554 17593
* 17040 1
+ 17584 1554
= 17595 17596
* 17195 1
* 16971 1
+ 17599 59
= 17598 17600
all 17601
spec 80 6068 2463
spec 17602 282 17603
spec 17597 1 17604
subst 17541 17542 17044 17594 17605
refl 17538
law 17607
subst 17540 17533 17044 17606 17608
+ 1 17535
= 17536 17610
spec 56 1 2463
refl 17534
law 17613
subst 17611 55 1 17612 17614
subst 17537 17538 17045 17609 17615
* 17041 1
+ 55 17595
= 17617 17618
spec 17245 17037 17246
spec 17619 1 17620
subst 17532 17534 17045 17616 17621
= 16909 64
subst 17623 15165 17038 17278 16912
subst 17529 17530 17045 17622 17624
refl 17526
law 17626
subst 17528 15739 17045 17625 17627
+ 1 16909
= 16915 17629
= 16906 1
= 16906 7511
= 16905 1
= 16905 70
refl 16900
law 17635
subst 17634 15165 17038 17278 17636
subst 17633 17071 16928 17115 17637
refl 16901
law 17639
subst 17632 16900 16928 17638 17640
subst 17631 16955 16921 16993 17641
+ 16901 15739
refl 17643
law 17644
subst 17630 16901 16921 17642 17645
subst 16916 17526 17293 17628 17646
subst 16916 17293 16924 17525 17647
subst 16916 16924 16894 17292 17648
subst 16908 15739 17 16914 17649
subst 16899 16901 599 16904 17650
mp 16895 16896 17651
intro 17652
mp 16892 2463 17653
intro 17654
gen 17655
mp 16886 2463 17656
intro 17657
dne 17658
mp 16883 2463 17659
intro 17660
gen 17661
mp 552 16879 17662
intro 17663
dne 17664
mp 566 16873 17665
intro 17666
intro 17667
intro 17668
gen 17669
gen 17670
gen 17671
gen 17672
gen 17673
mp 576 16866 17674
intro 17675
* 753 1871
+ 127 17677
= 17678 1
* 127 127
* 17 17680
* 1 17681
+ 17 1998
+ 5 17683
+ 17682 17684
+ 5279 17685
+ 5270 17686
+ 64 17687
* 5 1871
+ 17689 127
* 17690 648
+ 17691 17
= 1 17692
= 17692 1
+ 17682 17683
+ 5279 17695
+ 5270 17696
+ 64 17697
+ 17698 5
* 5 1993
* 142 142
* 127 17701
* 5 17702
+ 127 5281
+ 17703 17704
+ 5282 17705
+ 17700 17706
+ 2445 17707
+ 17708 17
= 17709 1
+ 17697 5
+ 64 17711
+ 17707 17
+ 2445 17713
+ 2445 1
= 17714 17715
= 17713 1
+ 17696 5
+ 5270 17718
+ 17706 17
+ 17700 17720
+ 17700 1
= 17721 17722
= 17720 1
+ 17695 5
+ 5279 17725
+ 17705 17
+ 5282 17727
+ 5282 1
= 17728 17729
= 17727 1
+ 17683 5
+ 17682 17732
+ 17704 17
+ 17703 17734
+ 17703 1
= 17735 17736
= 17734 1
+ 5 1998
+ 17 17739
+ 127 25
+ 17 128
= 17741 17742
spec 12132 5 12133
spec 17743 1998 17744
+ 1998 5
+ 17 17746
+ 5281 17
+ 127 17748
= 17749 128
+ 5281 1
+ 1 5281
= 17751 17752
spec 15 1998 2463
spec 17753 5 17754
refl 17747
law 17756
subst 17750 17746 17739 17755 17757
+ 17704 1
+ 127 17751
= 17759 17760
spec 12149 1998 12150
spec 17761 5 17762
subst 17738 17747 17740 17758 17763
subst 17738 17740 17684 17745 17764
refl 17733
law 17766
subst 17737 17732 17684 17765 17767
+ 17705 1
+ 17703 17759
= 17769 17770
* 282 282
* 142 17772
* 17 17773
+ 17774 5
+ 17775 1
+ 17774 8
= 17776 17777
all 17778
spec 23 17682 2463
spec 17779 17683 17780
spec 17771 5 17781
subst 17731 17733 17685 17768 17782
refl 17726
law 17784
subst 17730 17725 17685 17783 17785
+ 17706 1
+ 5282 17769
= 17787 17788
* 17 6068
+ 17790 5
+ 17791 1
+ 17790 8
= 17792 17793
all 17794
spec 23 5279 2463
spec 17795 17695 17796
spec 17789 5 17797
subst 17724 17726 17686 17786 17798
refl 17719
law 17800
subst 17723 17718 17686 17799 17801
+ 17707 1
+ 17700 17787
= 17803 17804
* 17 884
+ 17806 5
+ 17807 1
+ 17806 8
= 17808 17809
all 17810
spec 23 5270 2463
spec 17811 17696 17812
spec 17805 5 17813
subst 17717 17719 17687 17802 17814
refl 17712
law 17816
subst 17716 17711 17687 17815 17817
+ 17708 1
+ 2445 17803
= 17819 17820
+ 17746 1
+ 1998 8
= 17822 17823
all 17824
spec 23 64 2463
spec 17825 17697 17826
spec 17821 5 17827
subst 17710 17712 17688 17818 17828
= 17692 42
= 17691 1
+ 5279 17
+ 64 17832
* 17833 12079
+ 5282 127
+ 2445 17835
* 17836 12124
= 17837 1
+ 64 5270
+ 17839 17696
+ 2445 17700
+ 17841 1
+ 2445 17722
= 17842 17843
spec 17825 5270 17826
spec 17844 17696 17845
* 64 12079
* 17832 12079
+ 17847 17848
* 2445 12124
* 17835 12124
+ 17850 17851
= 17852 1
+ 17839 17848
+ 17841 17851
= 17855 17842
= 17851 1
+ 5279 17682
+ 17858 17683
+ 5282 17703
+ 17860 1
+ 5282 17736
= 17861 17862
spec 17795 17682 17796
spec 17863 17683 17864
* 5279 12079
* 17 12079
+ 17866 17867
* 5282 12124
* 127 12124
+ 17869 17870
= 17871 1
+ 17858 17867
+ 17860 17870
= 17874 17861
= 17870 1
+ 5841 1998
* 127 51
+ 17878 5281
= 17879 17752
refl 17877
law 17881
subst 17880 5841 17 5842 17882
* 127 319
+ 17878 341
= 17884 17885
* 142 8
+ 1776 1428
= 17887 17888
all 17889
spec 74 17 2463
spec 17890 51 17891
spec 17886 127 17892
subst 17876 17877 17683 17883 17893
refl 17873
law 17895
subst 17875 17867 17683 17894 17896
+ 1 17870
= 17871 17898
= 17869 1
* 5279 51
* 5279 127
+ 17901 17902
* 5282 51
* 5282 142
+ 17904 17905
= 17906 1
+ 5279 17902
+ 5282 17905
= 17909 17729
= 17905 1
* 1998 127
* 1 17912
* 5281 142
* 5 17914
= 17915 59
spec 6314 127 6315
refl 17913
law 17918
subst 17916 17912 17681 17917 17919
* 5282 1
* 5 6312
= 17921 17922
spec 85 1998 5289
spec 17923 127 17924
subst 17911 17913 17682 17920 17925
refl 17908
law 17927
subst 17910 17902 17682 17926 17928
+ 1 17905
= 17906 17930
spec 53 5279 2463
refl 17903
law 17933
subst 17931 17901 5279 17932 17934
subst 17907 17908 17858 17929 17935
* 5282 319
+ 17904 17921
= 17937 17938
* 17790 8
* 17790 5
* 17790 1
+ 17941 17942
= 17940 17943
all 17944
spec 74 5279 2463
spec 17945 51 17946
spec 17939 127 17947
subst 17900 17903 17858 17936 17948
refl 17868
law 17950
subst 17899 17866 17858 17949 17951
subst 17872 17873 17859 17897 17952
* 17835 1
+ 17921 341
= 17954 17955
* 17791 1
+ 17942 59
= 17957 17958
all 17959
spec 80 5279 2463
spec 17960 17 17961
spec 17956 12079 17962
subst 17857 17868 17859 17953 17963
subst 17857 17859 17696 17865 17964
refl 17854
law 17966
subst 17856 17848 17696 17965 17967
+ 1 17851
= 17852 17969
= 17850 1
* 64 51
* 64 127
+ 17972 17973
* 2445 51
* 2445 142
+ 17975 17976
= 17977 1
+ 64 17973
+ 2445 17976
= 17980 17715
spec 5288 127 5290
refl 17979
law 17983
subst 17981 17973 5270 17982 17984
+ 1 17976
= 17977 17986
spec 53 64 2463
refl 17974
law 17989
subst 17987 17972 64 17988 17990
subst 17978 17979 17839 17985 17991
* 2445 319
+ 17975 5286
= 17993 17994
* 1998 8
* 1998 5
+ 17997 6280
= 17996 17998
all 17999
spec 74 64 2463
spec 18000 51 18001
spec 17995 127 18002
subst 17971 17974 17839 17992 18003
refl 17849
law 18005
subst 17970 17847 17839 18004 18006
subst 17853 17854 17840 17968 18007
* 17836 1
+ 5286 17954
= 18009 18010
* 17746 1
+ 6280 59
= 18012 18013
all 18014
spec 80 64 2463
spec 18015 17832 18016
spec 18011 12079 18017
subst 17838 17849 17840 18008 18018
subst 17838 17840 17698 17846 18019
* 17833 386
* 17836 648
= 18022 18009
= 648 1
spec 8188 51 8189
= 1 12136
= 12136 1
= 17256 208
refl 12103
law 18029
subst 18028 6871 127 6873 18030
addS 127 0
law 18032
subst 18027 12103 386 18031 18033
refl 12099
law 18035
subst 18026 12099 386 18034 18036
subst 18024 12099 12079 18025 18037
refl 18021
law 18039
subst 18023 386 12079 18038 18040
* 1 648
= 17691 18042
= 17690 1
+ 64 5279
+ 18045 17
+ 2445 5282
+ 18047 1
+ 2445 17729
= 18048 18049
spec 17825 5279 17826
spec 18050 17 18051
= 17690 8599
= 17689 1
* 1 17739
* 5 25
+ 2445 59
= 18056 18057
spec 73 5 17133
spec 18058 1998 18059
= 17689 59
= 1871 1
= 1871 42
refl 532
law 18064
subst 18063 436 1998 5321 18065
subst 18062 17746 17739 17755 18066
refl 535
law 18068
subst 18061 532 17739 18067 18069
subst 18054 18055 18045 18060 18070
refl 536
law 18072
subst 18053 535 18045 18071 18073
subst 18044 18046 17833 18052 18074
refl 537
law 18076
subst 18043 536 17833 18075 18077
subst 17831 18021 17834 18041 18078
subst 17831 17834 17698 18020 18079
refl 538
law 18081
subst 17830 537 17698 18080 18082
subst 17694 17699 17688 17829 18083
subst 17693 538 17688 18084 18082
+ 17682 17739
+ 5279 18086
+ 5270 18087
+ 64 18088
+ 17 18089
+ 17 5281
+ 17703 18091
+ 5282 18092
+ 17700 18093
+ 2445 18094
+ 127 18095
= 18096 1
+ 17 18088
+ 64 18098
+ 127 18094
+ 2445 18100
= 18101 17715
= 18100 1
+ 17 18087
+ 5270 18104
+ 127 18093
+ 17700 18106
= 18107 17722
= 18106 1
+ 17 18086
+ 5279 18110
+ 127 18092
+ 5282 18112
= 18113 17729
= 18112 1
+ 17682 17740
+ 127 18091
+ 17703 18117
= 18118 17736
refl 18116
law 18120
subst 18119 17740 17684 17745 18121
+ 127 17736
+ 17703 128
= 18123 18124
spec 12132 17682 12133
spec 18125 17739 18126
subst 18115 18116 17685 18122 18127
refl 18111
law 18129
subst 18114 18110 17685 18128 18130
+ 127 17729
+ 5282 128
= 18132 18133
spec 12132 5279 12133
spec 18134 18086 18135
subst 18109 18111 17686 18131 18136
refl 18105
law 18138
subst 18108 18104 17686 18137 18139
+ 127 17722
+ 17700 128
= 18141 18142
spec 12132 5270 12133
spec 18143 18087 18144
subst 18103 18105 17687 18140 18145
refl 18099
law 18147
subst 18102 18098 17687 18146 18148
+ 127 17715
+ 2445 128
= 18150 18151
spec 12132 64 12133
spec 18152 18088 18153
subst 18097 18099 17688 18149 18154
= 17678 128
= 17677 1
+ 1 1058
+ 51 18158
* 18159 17739
+ 5 5326
+ 51 18161
* 18162 18091
= 18163 1
+ 5270 17858
+ 64 18165
+ 17739 18166
+ 17700 17860
+ 2445 18168
+ 18091 18169
= 18170 1
+ 17682 1998
+ 5279 18172
+ 5270 18173
+ 64 18174
+ 5 18175
+ 17703 5281
+ 5282 18177
+ 17700 18178
+ 2445 18179
+ 17 18180
= 18181 1
+ 5 18174
+ 64 18183
+ 17 18179
+ 2445 18185
= 18186 17715
= 18185 1
+ 5 18173
+ 5270 18189
+ 17 18178
+ 17700 18191
= 18192 17722
= 18191 1
+ 5 18172
+ 5279 18195
+ 17 18177
+ 5282 18197
= 18198 17729
+ 17 17736
+ 17703 25
= 18200 18201
spec 17324 17682 17325
spec 18202 1998 18203
refl 18196
law 18205
subst 18199 18195 18086 18204 18206
+ 17 17729
+ 5282 25
= 18208 18209
spec 17324 5279 17325
spec 18210 18172 18211
subst 18194 18196 18087 18207 18212
refl 18190
law 18214
subst 18193 18189 18087 18213 18215
+ 17 17722
+ 17700 25
= 18217 18218
spec 17324 5270 17325
spec 18219 18173 18220
subst 18188 18190 18088 18216 18221
refl 18184
law 18223
subst 18187 18183 18088 18222 18224
+ 17 17715
+ 2445 25
= 18226 18227
spec 17324 64 17325
spec 18228 18174 18229
subst 18182 18184 18089 18225 18230
+ 1998 18166
+ 5 18232
+ 5281 18169
+ 17 18234
= 18235 25
= 18234 1
+ 1998 18165
+ 64 18238
+ 5281 18168
+ 2445 18240
= 18241 17715
= 18240 1
+ 1998 17858
+ 5270 18244
+ 5281 17860
+ 17700 18246
= 18247 17722
= 18246 1
+ 1998 17682
+ 5279 18250
+ 5281 17703
+ 5282 18252
= 18253 17729
spec 17753 17682 17754
refl 18251
law 18256
subst 18254 18250 18172 18255 18257
+ 5281 17729
+ 5282 17751
= 18259 18260
+ 6068 8
+ 6068 1
+ 5 18263
= 18262 18264
all 18265
spec 34 1998 2463
spec 18266 5279 18267
spec 18261 17682 18268
subst 18249 18251 18173 18258 18269
refl 18245
law 18271
subst 18248 18244 18173 18270 18272
+ 5281 17722
+ 17700 17751
= 18274 18275
spec 18266 5270 18267
spec 18276 17858 18277
subst 18243 18245 18174 18273 18278
refl 18239
law 18280
subst 18242 18238 18174 18279 18281
+ 5281 17715
+ 2445 17751
= 18283 18284
spec 18266 64 18267
spec 18285 18165 18286
subst 18237 18239 18175 18282 18287
refl 18233
law 18289
subst 18236 18232 18175 18288 18290
+ 18091 1
+ 17 17751
= 18292 18293
spec 16989 1998 16990
spec 18294 18166 18295
subst 18171 18233 18176 18291 18296
subst 18171 18176 18089 18231 18297
* 51 17739
* 18158 17739
+ 18299 18300
* 51 18091
* 18161 18091
+ 18302 18303
= 18304 1
+ 17739 18300
+ 18091 18303
= 18307 18292
= 18303 1
+ 5270 17682
+ 18045 18310
+ 17700 17703
+ 18047 18312
= 18313 1
+ 5279 18310
+ 64 18315
+ 5282 18312
+ 2445 18317
= 18318 17715
+ 5282 17722
+ 17700 17729
= 18320 18321
+ 17790 1
+ 5 18323
= 17793 18324
all 18325
spec 34 5279 2463
spec 18326 5270 18327
spec 18322 17682 18328
refl 18316
law 18330
subst 18319 18315 18165 18329 18331
spec 18050 18310 18051
subst 18314 18316 18166 18332 18333
* 1058 17739
+ 18055 18335
* 5 18091
* 5326 18091
+ 18337 18338
= 18339 1
+ 18045 18335
+ 18047 18338
= 18342 18048
= 18338 1
* 1058 5
* 1058 1998
+ 18345 18346
* 5326 17
* 5326 5281
+ 18348 18349
= 18350 1
+ 5270 18346
+ 17700 18349
= 18353 17722
= 18349 1
* 127 1998
* 1 18356
* 142 5281
* 5 18358
= 18359 59
= 18358 1
* 436 127
* 1870 142
= 18363 2628
refl 18362
law 18365
subst 18364 436 1998 5321 18366
= 1 18363
* 142 341
= 6261 18369
spec 5346 17 5347
spec 18370 127 18371
subst 18368 18362 18356 18372 18366
subst 18361 18362 17912 18367 18373
subst 18361 17912 17681 17917 18374
refl 18357
law 18376
subst 18360 18356 17681 18375 18377
spec 5329 1998 5330
subst 18355 18357 17682 18378 18379
refl 18352
law 18381
subst 18354 18346 17682 18380 18382
+ 1 18349
= 18350 18384
= 18348 1
* 5 161
= 18387 59
refl 4025
law 18389
subst 18388 163 2611 2631 18390
spec 5329 5 5330
subst 18386 4025 5270 18391 18392
refl 18347
law 18394
subst 18385 18345 5270 18393 18395
subst 18351 18352 18310 18383 18396
* 5326 25
+ 18348 5327
= 18398 18399
* 1988 8
* 1988 5
* 1988 1
+ 18402 18403
= 18401 18404
all 18405
spec 74 1058 2463
spec 18406 5 18407
spec 18400 1998 18408
subst 18344 18347 18310 18397 18409
refl 18341
law 18411
subst 18343 18335 18310 18410 18412
+ 1 18338
= 18339 18414
refl 18336
law 18416
subst 18415 18055 18045 18060 18417
subst 18340 18341 18311 18413 18418
* 18161 1
+ 59 5327
= 18420 18421
spec 79 1058 17159
spec 18422 17739 18423
subst 18309 18336 18311 18419 18424
subst 18309 18311 18166 18334 18425
refl 18306
law 18427
subst 18308 18300 18166 18426 18428
+ 1 18303
= 18304 18430
= 18302 1
* 51 1998
+ 248 18433
* 51 5281
+ 12836 18435
= 18436 1
+ 5 18433
+ 17 18435
= 18439 25
spec 56 1998 2463
refl 18438
law 18442
subst 18440 18433 1998 18441 18443
+ 1 18435
= 18436 18445
spec 56 5 2463
refl 18434
law 18448
subst 18446 248 5 18447 18449
subst 18437 18438 17739 18444 18450
* 51 25
+ 12836 55
= 18452 18453
* 51 8
+ 248 55
= 18455 18456
all 18457
spec 74 51 2463
spec 18458 5 18459
spec 18454 1998 18460
subst 18432 18434 17739 18451 18461
refl 18301
law 18463
subst 18431 18299 17739 18462 18464
subst 18305 18306 18167 18429 18465
* 18162 1
+ 55 18420
= 18467 18468
spec 17245 18158 17246
spec 18469 17739 18470
subst 18164 18301 18167 18466 18471
subst 18164 18167 18089 18298 18472
* 18159 532
* 18162 1871
= 18475 18467
refl 18474
law 18477
subst 18476 532 17739 18067 18478
* 1 1871
= 17677 18480
= 753 1
+ 18158 51
+ 18161 51
= 18484 1
+ 51 1058
+ 1 18486
+ 5 319
+ 51 8
= 18488 18489
spec 34 1 2463
spec 33 51 18491
spec 18490 1058 18492
+ 1058 51
+ 1 18494
+ 5326 51
+ 5 18496
= 18497 8
+ 5326 1
+ 1 5326
= 18499 18500
spec 15 1058 2463
spec 18501 51 18502
refl 18495
law 18504
subst 18498 18494 18486 18503 18505
+ 18161 1
+ 5 18499
= 18507 18508
spec 22 1058 17031
spec 18509 51 18510
subst 18485 18495 18487 18506 18511
subst 18485 18487 18159 18493 18512
s 18158
= 1 18484
+ 18158 0
s 18516
+ 18161 0
s 18518
= 18519 208
add0 18158
law 18521
refl 18517
law 18523
subst 18520 18516 18158 18522 18524
addS 18158 0
law 18526
subst 18485 18517 18514 18525 18527
refl 18483
law 18529
subst 18515 18483 18514 18528 18530
= 753 208
= 655 1
* 12079 1
* 12124 5
= 18535 1
+ 55 341
+ 248 1776
= 18538 1
+ 1 341
+ 5 1776
= 18541 8
refl 18540
law 18543
subst 18542 341 1058 5335 18544
+ 1 1776
= 18538 18546
refl 18537
law 18548
subst 18547 55 1 17612 18549
subst 18539 18540 18158 18545 18550
* 12124 1
+ 55 1428
= 18552 18553
spec 17245 127 17246
spec 18554 1 18555
subst 18536 18537 18158 18551 18556
= 655 64
refl 391
law 18559
subst 18558 386 12079 18038 18560
subst 18533 18534 18158 18557 18561
refl 531
law 18563
subst 18532 391 18158 18562 18564
subst 18482 18514 18483 18531 18565
subst 18482 18483 18159 18513 18566
refl 533
law 18568
subst 18481 531 18159 18567 18569
subst 18157 18474 18160 18479 18570
subst 18157 18160 18089 18473 18571
refl 534
law 18573
subst 18156 533 18089 18572 18574
subst 17679 18090 17688 18155 18575
subst 17679 17688 538 18085 18576
gen 18577
gen 18578
gen 18579
gen 18580
mp 543 17676 18581
intro 18582
imp 510 16469
all 18584
imp 18585 89
all 18586
imp 18587 89
imp 219 18588
all 18589
spec 18589 1 2463
spec 107 1 2463
mp 107 18591 18592
intro 18593
imp 390 16469
all 18595
imp 18596 89
all 18597
imp 18598 89
imp 466 18599
imp 18589 18600
all 18601
= 7 0
imp 18603 89
all 18604
imp 18605 89
imp 18606 521
all 18607
imp 18608 89
all 18609
imp 18610 89
imp 112 18611
ind 18589
s 7401
* 18614 1
* 268 0
s 18616
= 18615 18617
imp 18618 89
all 18619
imp 18620 89
imp 18606 18621
all 18622
spec 18609 0 2463
spec 196 1 2463
imp 112 201
imp 266 18626
spec 6481 0 6482
spec 18627 1 18628
mp 18606 18629 2463
mp 112 18630 2830
mp 195 18625 18631
intro 18632
dne 18633
intro 18634
gen 18635
mp 18623 18624 18636
intro 18637
intro 18638
mp 18612 18613 18639
spec 15698 5 15699
mp 117 18641 15701
mp 466 18642 2463
mp 219 2463 18643
* 15192 17
s 18645
= 16479 18646
imp 18647 89
all 18648
imp 18649 89
imp 6462 18650
all 18651
imp 18652 89
all 18653
imp 18654 89
* 471 5
= 18656 16665
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
* 601 5
= 18663 16676
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
imp 1838 18670
imp 16612 18671
imp 15190 18672
imp 6532 18673
imp 7392 2488
imp 332 18675
all 18676
* 772 5
s 16701
= 18678 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
imp 466 18686
imp 6449 18687
imp 18677 18688
imp 6561 18689
all 18690
imp 451 2087
imp 332 18692
all 18693
* 805 5
* 14479 1
s 18696
= 18695 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 466 18704
imp 462 18705
imp 18694 18706
imp 4965 18707
all 18708
all 18709
spec 487 127 2463
spec 18710 17 18711
spec 18691 17 18712
spec 18674 5 18713
mp 447 18714 2463
mp 458 18715 2463
spec 107 17 2463
mp 6347 18716 18717
mp 827 18718 2463
* 16806 17
s 18720
= 16834 18721
imp 18722 89
all 18723
imp 18724 89
imp 9580 18725
all 18726
imp 18727 89
all 18728
imp 18729 89
= 7 876
imp 18731 89
all 18732
imp 18733 89
* 15449 1
* 15480 17
s 18736
= 18735 18737
imp 18738 89
all 18739
imp 18740 89
imp 18734 18741
all 18742
imp 18743 89
all 18744
imp 18745 89
* 142 18721
+ 18747 17
* 16806 18748
s 18749
= 16834 18750
imp 18751 89
all 18752
imp 18753 89
imp 9580 18754
all 18755
* 17 16665
+ 18757 1
spec 18744 18758 2463
* 805 1
= 18760 5
imp 18761 89
all 18762
imp 18763 89
s 16909
* 16528 18765
* 127 18765
+ 18767 5
* 15192 18768
s 18769
= 1 18750
* 16806 1
s 18772
* 142 18773
+ 18774 1
* 16806 18775
s 18776
* 16808 18773
= 18777 18778
* 15480 1
s 18780
* 5 18781
+ 18782 1
* 15480 18783
s 18784
* 15480 5
s 18786
* 18787 18781
= 18785 18788
all 18789
spec 498 15192 2463
spec 18790 127 18791
spec 18779 5 18792
refl 18770
law 18794
subst 18771 18770 18766 18793 18795
imp 5743 89
* 16808 18721
= 16834 18798
imp 18799 89
all 18800
imp 18801 89
* 15480 282
s 18803
= 18760 18804
imp 18805 89
all 18806
imp 18807 89
* 18804 5
= 18760 18809
imp 18810 89
all 18811
imp 18812 89
imp 18808 18813
= 16758 17
imp 18815 89
all 18816
imp 18817 89
= 16758 69
imp 18819 89
all 18820
imp 18821 89
imp 18818 18822
all 18823
* 208 599
s 18825
spec 352 18826 2463
spec 18824 16528 18827
spec 18814 18765 18828
= 18735 18804
imp 18830 89
all 18831
imp 18832 89
imp 6923 18833
spec 18834 1 2463
spec 224 142 16423
spec 354 142 6463
mp 9580 18837 2463
mp 9748 18836 18838
mp 18797 18839 2463
mp 1879 18835 18840
mp 16838 18829 18841
mp 18802 2463 18842
intro 18843
* 15480 127
s 18845
* 18804 18846
= 18735 18847
imp 18848 89
all 18849
imp 18850 89
subst 2725 1 142 2463 2740
* 876 777
s 18853
* 18854 1
= 18855 5
imp 18856 89
all 18857
imp 18858 89
* 18765 16528
= 1 18798
* 16808 1
* 1 16808
= 18862 18863
spec 66 16528 2463
spec 18864 18765 18865
refl 18766
law 18867
subst 18861 18766 18860 18866 18868
* 14449 1
= 18870 18721
imp 18871 89
all 18872
imp 18873 89
= 18855 18846
imp 18875 89
all 18876
imp 18877 89
* 18846 5
= 18855 18879
imp 18880 89
all 18881
imp 18882 89
imp 18878 18883
* 1296 810
s 18885
* 18886 1
= 18887 17
imp 18888 89
all 18889
imp 18890 89
= 18887 69
imp 18892 89
all 18893
imp 18894 89
imp 18891 18895
all 18896
spec 352 14420 2463
spec 18897 18765 18898
spec 18884 16528 18899
* 14420 17
= 18901 18765
spec 18872 17 2463
mp 18902 18903 2463
intro 18904
mp 18874 18900 18905
subst 18859 18860 18766 18869 18906
subst 18851 142 1 18852 18907
mp 18802 2463 18908
intro 18909
mp 18797 18844 18910
intro 18911
dne 18912
subst 18764 18766 18770 18796 18913
intro 18914
gen 18915
mp 18756 18759 18916
intro 18917
mp 18746 2463 18918
intro 18919
gen 18920
mp 18659 2463 18921
intro 18922
dne 18923
mp 18730 2463 18924
intro 18925
gen 18926
mp 18662 18719 18927
intro 18928
dne 18929
mp 18655 2463 18930
intro 18931
gen 18932
mp 18587 18644 18933
intro 18934
dne 18935
intro 18936
intro 18937
gen 18938
mp 18602 18640 18939
mp 18590 18594 18940
intro 18941
intro 18942
gen 18943
gen 18944
mp 530 18583 18945
intro 18946
s 163
* 17 18948
+ 18949 5
* 127 18950
s 18951
= 18952 1
* 17 17
* 5 18954
* 1 18955
+ 1379 2445
+ 18956 18957
+ 51 18958
s 436
* 18960 18948
= 1 18961
= 18961 1
+ 51 2445
+ 51 1379
* 18964 18965
+ 51 1998
+ 51 2611
* 18967 18968
= 18969 1
+ 18956 2445
+ 18965 18971
* 5 17681
+ 18973 1998
+ 18968 18974
= 18975 1
+ 1379 18971
+ 51 18977
+ 2611 18974
+ 51 18979
= 18980 319
+ 18973 1
+ 2611 18982
+ 2611 1
+ 18973 18984
= 18983 18985
+ 1993 8
+ 1993 1
+ 5 18988
= 18987 18989
all 18990
spec 34 1379 2463
spec 18991 18956 18992
spec 18986 2445 18993
refl 18978
law 18995
subst 18981 18977 18958 18994 18996
+ 18968 1
+ 51 18984
= 18998 18999
+ 17241 1
= 19001 18489
all 19002
spec 23 51 2463
spec 19003 1379 19004
spec 19000 18971 19005
subst 18976 18978 18959 18997 19006
* 51 18965
* 2445 18965
+ 19008 19009
* 51 18968
* 1998 18968
+ 19011 19012
= 19013 1
+ 18965 19009
+ 18968 19012
= 19016 18998
= 19012 1
+ 2445 18956
+ 1998 1
+ 1 1998
= 19020 19021
spec 15 2445 2463
spec 19022 18956 19023
* 2445 1379
+ 17975 19025
* 1998 51
* 1998 2611
+ 19027 19028
= 19029 1
+ 2445 19025
+ 1998 19028
= 19032 19020
= 19028 1
* 1 18954
* 5 19035
* 5 17680
* 17 19037
= 19038 1
* 64 18954
spec 5288 18954 5290
* 59 18954
* 69 17680
* 1 17680
= 19043 19044
refl 19042
law 19046
subst 19045 59 64 5298 19047
= 1 19043
spec 84 18954 5308
subst 19049 19042 19036 19050 19047
subst 19039 19042 19040 19048 19051
subst 19039 19040 18956 19041 19052
* 17 1379
* 5 19054
* 127 2611
* 17 19056
= 19057 70
= 19056 1
* 1379 17
spec 6289 17 6290
* 70 17
* 163 127
= 19063 1058
refl 19062
law 19065
subst 19064 70 1379 2638 19066
= 1 19063
spec 5305 17 6301
subst 19068 19062 19054 19069 19066
subst 19059 19062 19060 19067 19070
subst 19059 19060 19035 19061 19071
refl 19055
law 19073
subst 19058 19054 19035 19072 19074
spec 8324 1379 8325
subst 19034 19055 19036 19075 19076
subst 19034 19036 18956 19053 19077
refl 19031
law 19079
subst 19033 19025 18956 19078 19080
+ 1 19028
= 19029 19082
spec 53 2445 2463
refl 19026
law 19085
subst 19083 17975 2445 19084 19086
subst 19030 19031 19019 19081 19087
* 1998 319
+ 19027 6280
= 19089 19090
* 5281 8
+ 6281 6312
= 19092 19093
all 19094
spec 74 2445 2463
spec 19095 51 19096
spec 19091 1379 19097
subst 19018 19026 19019 19088 19098
subst 19018 19019 18971 19024 19099
refl 19015
law 19101
subst 19017 19009 18971 19100 19102
+ 1 19012
= 19013 19104
= 19011 1
* 51 51
* 51 1379
+ 19107 19108
* 51 2611
+ 19107 19110
= 19111 1
+ 51 19108
+ 51 19110
= 19114 319
spec 56 1379 2463
refl 19113
law 19117
subst 19115 19108 1379 19116 19118
+ 1 19110
= 19111 19120
spec 56 51 2463
refl 19109
law 19123
subst 19121 19107 51 19122 19124
subst 19112 19113 18965 19119 19125
* 51 319
+ 19107 55
= 19127 19128
spec 18458 51 18459
spec 19129 1379 19130
subst 19106 19109 18965 19126 19131
refl 19010
law 19133
subst 19105 19008 18965 19132 19134
subst 19014 19015 18972 19103 19135
* 18967 1
+ 55 6280
= 19137 19138
spec 17245 2445 17246
spec 19139 18965 19140
subst 18970 19010 18972 19136 19141
subst 18970 18972 18959 19007 19142
* 18964 489
* 18967 18948
= 19145 19137
= 18948 1
+ 1379 51
+ 1 2611
= 18984 19149
spec 15 1379 2463
spec 19150 51 19151
s 1379
+ 2611 51
= 1 19154
= 19154 1
+ 1379 0
s 19157
+ 2611 0
s 19159
= 19160 208
add0 1379
law 19162
refl 19158
law 19164
subst 19161 19157 1379 19163 19165
addS 1379 0
law 19167
subst 19156 19158 19153 19166 19168
refl 19148
law 19170
subst 19155 19148 19153 19169 19171
= 18948 208
refl 489
law 19174
subst 19173 70 1379 2638 19175
subst 19147 19153 19148 19172 19176
subst 19147 19148 18965 19152 19177
refl 19144
law 19179
subst 19146 489 18965 19178 19180
* 1 18948
= 18961 19182
= 18960 1
+ 2445 51
spec 19022 51 19023
s 2445
+ 1998 51
= 1 19188
= 19188 1
+ 2445 0
s 19191
+ 1998 0
s 19193
= 19194 208
add0 2445
law 19196
refl 19192
law 19198
subst 19195 19191 2445 19197 19199
addS 2445 0
law 19201
subst 19190 19192 19187 19200 19202
refl 19185
law 19204
subst 19189 19185 19187 19203 19205
= 18960 208
refl 494
law 19208
subst 19207 69 2445 2524 19209
subst 19184 19187 19185 19206 19210
subst 19184 19185 18964 19186 19211
refl 495
law 19213
subst 19183 494 18964 19212 19214
subst 18963 19144 18966 19181 19215
subst 18963 18966 18959 19143 19216
subst 18962 495 18959 19217 19214
+ 18958 51
+ 2611 1998
+ 18973 19220
+ 19221 51
= 19222 1
+ 51 18957
+ 18956 19224
+ 18973 319
+ 51 18982
= 19226 19227
* 17 17702
+ 19229 8
+ 19229 1
+ 5 19231
= 19230 19232
all 19233
spec 34 18956 2463
spec 19234 51 19235
spec 19228 18957 19236
+ 18957 51
+ 18956 19238
+ 19220 51
+ 18973 19240
= 19241 18982
= 19240 1
+ 1379 18964
+ 2611 319
= 19245 18999
spec 18991 51 18992
spec 19246 2445 19247
+ 1379 19185
+ 2611 19188
= 19250 18984
refl 19249
law 19252
subst 19251 19185 18964 19186 19253
+ 19220 1
+ 2611 19020
= 19255 19256
+ 1993 5
+ 19258 1
= 19259 18987
all 19260
spec 23 1379 2463
spec 19261 2445 19262
spec 19257 51 19263
subst 19243 19249 19244 19254 19264
subst 19243 19244 19224 19248 19265
refl 19239
law 19267
subst 19242 19238 19224 19266 19268
+ 19221 1
+ 18973 19255
= 19270 19271
+ 19229 5
+ 19273 1
= 19274 19230
all 19275
spec 23 18956 2463
spec 19276 18957 19277
spec 19272 51 19278
subst 19223 19239 19225 19269 19279
subst 19223 19225 18959 19237 19280
s 18958
= 1 19222
+ 18958 0
s 19284
+ 19221 0
s 19286
= 19287 208
add0 18958
law 19289
refl 19285
law 19291
subst 19288 19284 18958 19290 19292
addS 18958 0
law 19294
subst 19223 19285 19282 19293 19295
refl 19219
law 19297
subst 19283 19219 19282 19296 19298
= 18952 208
= 18951 1
* 1 2445
+ 19302 5
+ 1 19303
* 17 19304
+ 5276 17
+ 5 19306
* 127 19307
= 19308 1
* 17 19303
+ 70 19310
* 127 19306
+ 163 19312
= 19313 1
+ 1379 19310
+ 2611 19312
= 19316 18984
= 19312 1
* 17 19302
+ 19319 69
* 127 5276
+ 19321 436
= 19322 1
+ 18956 69
+ 18973 436
= 19325 18982
refl 19324
law 19327
subst 19326 69 2445 2524 19328
+ 1 436
= 19322 19330
= 19321 1
* 17 2445
* 1 19333
* 5 18356
= 19335 59
= 18356 1
* 2445 17
spec 8324 17 8325
* 69 17
= 18362 1058
refl 19340
law 19342
subst 19341 69 2445 2524 19343
= 1 18362
spec 8334 17 8335
subst 19345 19340 19333 19346 19343
subst 19337 19340 19338 19344 19347
subst 19337 19338 18955 19339 19348
refl 19334
law 19350
subst 19336 19333 18955 19349 19351
* 1379 2445
spec 6289 2445 6290
* 70 2445
* 163 1998
= 19356 5279
refl 19355
law 19358
subst 19357 70 1379 2638 19359
= 1 19356
spec 5305 2445 6301
subst 19361 19355 19319 19362 19359
subst 19332 19355 19353 19360 19363
subst 19332 19353 19334 19354 19364
subst 19332 19334 18956 19352 19365
refl 19320
law 19367
subst 19331 19319 18956 19366 19368
subst 19323 19324 18971 19329 19369
+ 5276 1
* 127 19371
+ 19321 341
= 19372 19373
spec 17890 19302 17891
spec 19374 5 19375
subst 19318 19320 18971 19370 19376
refl 19315
law 19378
subst 19317 19310 18971 19377 19379
+ 1 19312
= 19313 19381
refl 19311
law 19383
subst 19382 70 1379 2638 19384
subst 19314 19315 18977 19380 19385
spec 17890 1 17891
spec 17096 19303 19387
subst 19309 19311 18977 19386 19388
subst 19309 18977 18958 18994 19389
= 18951 341
= 18950 1
+ 19303 1
+ 19306 5
= 19394 1
+ 19302 13
+ 5276 8
+ 5 19371
= 19397 19398
* 17 5281
+ 19400 8
+ 19400 1
+ 5 19402
= 19401 19403
all 19404
spec 34 19302 2463
spec 19405 1 19406
spec 19399 5 19407
+ 19302 8
+ 5276 18
= 19410 19371
refl 19409
law 19412
subst 19411 8 13 9036 19413
+ 19306 1
+ 5276 25
= 19415 19416
+ 19400 5
+ 19418 1
= 19419 19401
all 19420
spec 23 19302 2463
spec 19421 5 19422
spec 19417 1 19423
subst 19395 19409 19396 19414 19424
subst 19395 19396 19304 19408 19425
= 18950 13
= 18949 1
* 5 18965
* 17 18968
= 19430 1
+ 5 19302
spec 6996 19302 6997
* 5 1379
+ 17081 19434
* 17 2611
+ 5841 19436
= 19437 1
+ 5 19434
+ 17 19436
= 19440 25
= 19436 1
* 64 17
spec 5288 17 5290
* 59 17
* 69 127
= 19446 1058
refl 19445
law 19448
subst 19447 59 64 5298 19449
= 1 19446
spec 84 17 5308
subst 19451 19445 19434 19452 19449
subst 19442 19445 19443 19450 19453
subst 19442 19443 19302 19444 19454
refl 19439
law 19456
subst 19441 19434 19302 19455 19457
+ 1 19436
= 19437 19459
refl 19435
law 19461
subst 19460 17081 5 11814 19462
subst 19438 19439 19432 19458 19463
spec 17112 1379 17113
subst 19431 19435 19432 19464 19465
subst 19431 19432 19303 19433 19466
= 18949 70
refl 490
law 19469
subst 19468 489 18965 19178 19470
subst 19428 19429 19303 19467 19471
refl 491
law 19473
subst 19427 490 19303 19472 19474
subst 19392 19393 19304 19426 19475
refl 492
law 19477
subst 19391 491 19304 19476 19478
subst 19301 19305 18958 19390 19479
refl 493
law 19481
subst 19300 492 18958 19480 19482
subst 18953 19282 19219 19299 19483
subst 18953 19219 18959 19281 19484
subst 18953 18959 495 19218 19485
gen 19486
gen 19487
gen 19488
mp 499 18947 19489
intro 19490
* 13798 5
* 14420 1
s 19493
= 19492 19494
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
= 58 282
imp 19502 89
all 19503
spec 15189 208 2463
spec 323 1 2463
mp 323 19505 19506
= 128 142
imp 19508 89
all 19509
imp 19510 89
spec 6470 127 6483
+ 208 5
= 19513 17
spec 508 5 2463
+ 6 17
= 19516 1
+ 51 13
+ 183 5
= 1 19519
= 19519 1
+ 12077 5
= 19522 1
+ 51 18
= 19524 319
refl 18489
law 19526
subst 19525 8 13 9036 19527
+ 12077 1
+ 51 25
= 19529 19530
spec 19003 5 19004
spec 19531 1 19532
subst 19523 18489 19518 19528 19533
= 19519 13
= 183 1
+ 5 51
spec 6996 51 6997
= 1 12097
= 12097 1
s 8104
= 12102 208
refl 19541
law 19543
subst 19542 8104 5 8106 19544
addS 5 0
law 19546
subst 19540 19541 6 19545 19547
refl 19537
law 19549
subst 19539 19537 6 19548 19550
subst 19536 19537 17241 19538 19551
refl 7
law 19553
subst 19535 6 17241 19552 19554
subst 19521 19001 19518 19534 19555
subst 19520 7 19518 19556 19554
+ 319 5
spec 19003 1 19004
spec 19002 5 19559
= 19516 42
= 6 1
+ 1 51
spec 15 1 2463
spec 14 51 19564
= 1 19537
= 19537 1
+ 1 0
s 19568
= 19541 208
add0 1
law 19571
refl 19569
law 19573
subst 19570 19568 1 19572 19574
addS 1 0
law 19576
subst 19567 19569 208 19575 19577
refl 19563
law 19579
subst 19566 19563 208 19578 19580
subst 19562 19563 319 19565 19581
refl 19513
law 19583
subst 19561 208 319 19582 19584
subst 19517 19558 19518 19560 19585
subst 19517 19518 7 19557 19586
subst 19517 7 17 2463 19587
mp 19514 19515 19588
intro 19589
mp 510 19512 19590
mp 19511 19591 2463
mp 1838 19507 19592
* 15331 5
s 18870
= 19594 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
* 13798 1
* 13797 13797
* 13797 19604
s 19605
= 19603 19606
imp 19607 89
all 19608
= 319 13797
imp 19610 89
all 19611
imp 19612 89
spec 434 467 2463
= 319 655
imp 19615 89
all 19616
imp 19617 89
imp 332 19618
imp 7332 19619
spec 339 183 2463
spec 19620 282 19621
mp 7328 19622 16643
mp 6561 19623 2463
mp 19613 19614 19624
* 650 777
s 19626
* 19627 5
s 18855
= 19628 19629
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
* 648 17
* 648 15330
* 19637 19638
+ 19639 5
* 15331 19640
= 19641 19595
imp 19642 89
all 19643
imp 19644 89
* 386 13797
* 7428 19646
+ 19647 1
spec 19634 19648 2463
* 13798 19648
* 14420 19647
s 19651
= 19650 19652
spec 19643 19647 2463
= 19641 1
* 13798 19647
+ 19656 19603
* 15331 19639
+ 19658 19594
= 19659 1
+ 19656 19606
* 15330 15330
* 15330 19662
s 19663
+ 19658 19664
= 19665 1
* 600 19647
s 19667
+ 19656 19668
* 14358 19639
s 19670
+ 19658 19671
= 19672 1
+ 13798 600
* 19674 19647
s 19675
+ 15331 14358
* 19677 19639
s 19678
* 1 19639
s 19680
= 19679 19681
= 1 14449
= 14449 1
+ 386 183
* 19685 599
s 19686
+ 648 386
* 19688 606
s 19689
= 19690 1
+ 13797 600
s 19692
= 1 19677
+ 15331 1
+ 15330 1
s 19696
= 19695 19697
spec 11 13797 2463
spec 19698 600 19699
refl 19674
law 19701
subst 19694 19674 19693 19700 19702
= 19690 208
* 19688 1
+ 658 391
= 19705 19706
+ 650 5
* 19708 1
+ 15916 59
= 19709 19710
all 19711
spec 80 386 2463
spec 19712 183 19713
spec 19707 599 19714
refl 19687
law 19716
subst 19704 19686 19692 19715 19717
subst 19691 19693 19674 19703 19718
s 8199
= 14449 19720
+ 386 17
s 19722
= 1 19688
addS 386 17
law 19725
refl 19685
law 19727
subst 19724 19685 19723 19726 19728
= 650 208
+ 648 127
= 1 19731
refl 19722
law 19733
subst 19732 19722 142 2463 19734
refl 648
law 19736
subst 19730 142 19722 19735 19737
subst 17252 19723 19685 19729 19738
refl 14420
law 19740
subst 19721 648 19685 19739 19741
subst 19684 19687 19674 19719 19742
subst 19683 14420 19674 19743 19741
refl 19676
law 19745
subst 19682 19674 14420 19744 19746
+ 19656 19667
s 19748
+ 19658 19670
s 19750
= 19751 208
= 1 19678
* 19677 1
* 15331 1
* 14358 1
+ 19755 19756
= 19754 19757
+ 19627 5
* 19759 1
* 19627 1
+ 19761 59
= 19760 19762
all 19763
spec 80 13798 2463
spec 19764 600 19765
spec 19758 19647 19766
refl 19675
law 19768
subst 19753 19675 19748 19767 19769
refl 19749
law 19771
subst 19752 19748 19675 19770 19772
addS 19656 19667
law 19774
subst 19673 19749 19676 19773 19775
subst 19673 19676 19652 19747 19776
+ 19658 208
= 19665 19778
= 1 19670
= 19670 1
* 183 7428
* 599 19646
* 19782 19783
* 606 19638
* 1 19785
= 19786 19663
* 386 19637
= 1 19788
= 19788 1
* 386 7413
* 386 17
* 648 19792
= 19793 658
refl 19791
law 19795
subst 19794 7413 599 2463 19796
+ 5276 2611
+ 2445 19798
+ 5 19799
= 1 19793
= 19793 1
+ 5 2445
* 12079 19803
* 12124 17683
= 19805 1
+ 19803 19798
+ 17683 1
+ 17 19020
= 19808 19809
spec 16989 2445 16990
spec 19810 19798 19811
* 51 19803
* 127 19803
+ 19813 19814
* 51 17683
* 142 17683
+ 19816 19817
= 19818 1
+ 19803 19814
+ 17683 19817
= 19821 19808
= 19817 1
+ 2611 5276
+ 1 1993
= 18988 19825
spec 15 2611 2463
spec 19826 5276 19827
* 127 2445
+ 163 19829
* 142 1998
+ 161 19831
= 19832 1
+ 2611 19829
+ 1993 19831
= 19835 18988
= 19831 1
* 5 436
* 17 1870
= 19839 70
refl 19838
law 19841
subst 19840 436 1998 5321 19842
* 2611 17
spec 5359 17 5360
* 163 17
* 161 127
= 19847 1058
refl 19846
law 19849
subst 19848 163 2611 2631 19850
= 1 19847
spec 11258 17 11259
subst 19852 19846 19829 19853 19850
subst 19837 19846 19844 19851 19854
subst 19837 19844 19838 19845 19855
subst 19837 19838 5276 19843 19856
refl 19834
law 19858
subst 19836 19829 5276 19857 19859
+ 1 19831
= 19832 19861
refl 19830
law 19863
subst 19862 163 2611 2631 19864
subst 19833 19834 19824 19860 19865
* 142 25
+ 161 1428
= 19867 19868
* 282 8
+ 1744 1283
= 19870 19871
all 19872
spec 74 127 2463
spec 19873 5 19874
spec 19869 2445 19875
subst 19823 19830 19824 19866 19876
subst 19823 19824 19798 19828 19877
refl 19820
law 19879
subst 19822 19814 19798 19878 19880
+ 1 19817
= 19818 19882
= 19816 1
* 51 2445
+ 248 19885
+ 12836 18433
= 19887 1
+ 5 19885
+ 17 18433
= 19890 25
spec 56 2445 2463
refl 19889
law 19893
subst 19891 19885 2445 19892 19894
+ 1 18433
= 19887 19896
refl 19886
law 19898
subst 19897 248 5 18447 19899
subst 19888 19889 19803 19895 19900
spec 18454 2445 18460
subst 19884 19886 19803 19901 19902
refl 19815
law 19904
subst 19883 19813 19803 19903 19905
subst 19819 19820 19807 19881 19906
spec 18554 19803 18555
subst 19806 19815 19807 19907 19908
subst 19806 19807 19800 19812 19909
* 12079 7413
* 12124 19792
= 19912 18552
= 19792 1
* 12077 5
* 12079 17
= 19916 1
+ 248 69
+ 12836 436
= 19919 1
+ 5 69
+ 17 436
= 19922 25
refl 19921
law 19924
subst 19923 69 2445 2524 19925
= 19919 19330
refl 19918
law 19928
subst 19927 248 5 18447 19929
subst 19920 19921 19803 19926 19930
= 18534 18537
spec 17245 17 17246
spec 19932 5 19933
subst 19917 19918 19803 19931 19934
= 19792 1379
refl 7413
law 19937
subst 19936 183 12077 12114 19938
subst 19914 19915 19803 19935 19939
refl 19911
law 19941
subst 19913 7413 19803 19940 19942
* 1 19792
= 19793 19944
subst 19945 386 12079 18038 19796
subst 19802 19911 19804 19943 19946
subst 19802 19804 19800 19910 19947
subst 19801 19791 19800 19948 19796
+ 5 2611
* 12077 19950
+ 17 1993
* 12079 19952
= 19953 1
+ 2445 5276
+ 19950 19955
+ 1998 19400
+ 19952 19957
= 19958 1
+ 2611 19955
+ 5 19960
+ 1993 19957
+ 17 19962
= 19963 25
= 19962 1
+ 2445 19824
+ 1993 19400
+ 1998 19967
= 19968 19020
refl 19966
law 19970
subst 19969 19824 19798 19828 19971
+ 1993 19020
+ 1998 18988
= 19973 19974
+ 884 8
+ 884 1
+ 5 19977
= 19976 19978
all 19979
spec 34 2611 2463
spec 19980 2445 19981
spec 19975 5276 19982
subst 19965 19966 19799 19972 19983
refl 19961
law 19985
subst 19964 19960 19799 19984 19986
+ 19952 1
+ 17 18988
= 19988 19989
spec 16989 2611 16990
spec 19990 19955 19991
subst 19959 19961 19800 19987 19992
* 51 19950
* 17 19950
+ 19994 19995
* 51 19952
* 127 19952
+ 19997 19998
= 19999 1
+ 19950 19995
+ 19952 19998
= 20002 19988
= 19998 1
+ 69 19436
* 127 1993
+ 436 20006
= 20007 1
+ 2445 19436
+ 1998 20006
= 20010 19020
= 20006 1
* 2445 127
spec 8324 127 8325
* 436 142
= 20015 2628
refl 19446
law 20017
subst 20016 69 2445 2524 20018
= 1 20015
spec 8334 127 8335
subst 20020 19446 19436 20021 20018
subst 20012 19446 20013 20019 20022
subst 20012 20013 5276 20014 20023
refl 20009
law 20025
subst 20011 19436 5276 20024 20026
+ 1 20006
= 20007 20028
refl 20005
law 20030
subst 20029 69 2445 2524 20031
subst 20008 20009 19955 20027 20032
* 127 25
+ 436 341
= 20034 20035
spec 17890 5 17891
spec 20036 2611 20037
subst 20004 20005 19955 20033 20038
refl 20001
law 20040
subst 20003 19995 19955 20039 20041
+ 1 19998
= 19999 20043
= 19997 1
+ 248 19110
* 51 1993
+ 12836 20047
= 20048 1
+ 5 19110
+ 17 20047
= 20051 25
spec 56 2611 2463
refl 20050
law 20054
subst 20052 19110 2611 20053 20055
+ 1 20047
= 20048 20057
refl 20046
law 20059
subst 20058 248 5 18447 20060
subst 20049 20050 19950 20056 20061
spec 18454 2611 18460
subst 20045 20046 19950 20062 20063
refl 19996
law 20065
subst 20044 19994 19950 20064 20066
subst 20000 20001 19956 20042 20067
spec 19932 19950 19933
subst 19954 19996 19956 20068 20069
subst 19954 19956 19800 19993 20070
* 12077 7428
* 12079 19637
= 20073 18534
= 19637 1
* 12079 5
* 12124 17
= 20077 1
+ 248 163
+ 12836 161
= 20080 1
+ 5 163
+ 17 161
= 20083 25
refl 20082
law 20085
subst 20084 163 2611 2631 20086
+ 1 161
= 20080 20088
refl 20079
law 20090
subst 20089 248 5 18447 20091
subst 20081 20082 19950 20087 20092
spec 18554 5 18555
subst 20078 20079 19950 20093 20094
= 19637 1379
refl 7428
law 20097
subst 20096 386 12079 18038 20098
subst 20075 20076 19950 20095 20099
refl 20072
law 20101
subst 20074 7428 19950 20100 20102
* 1 19637
= 19788 20104
refl 19782
law 20106
subst 20105 183 12077 12114 20107
subst 19790 20072 19951 20103 20108
subst 19790 19951 19800 20071 20109
subst 19790 19800 19791 19949 20110
subst 19790 19791 13797 19797 20111
subst 19789 19782 13797 20112 20107
* 15330 1
= 20114 19663
= 1 19785
= 19785 1
* 599 386
* 20118 13797
* 606 648
* 20120 15330
* 1 15330
= 20121 20122
spec 8200 386 8201
refl 20119
law 20125
subst 20123 20118 13797 20124 20126
= 1 20121
* 20120 1
* 606 658
= 20129 20130
spec 8227 386 8228
spec 20131 13797 20132
subst 20128 20119 19783 20133 20126
subst 20117 20119 19604 20127 20134
refl 19783
law 20136
subst 20116 19783 19604 20135 20137
refl 19605
law 20139
subst 20115 19604 19783 20138 20140
subst 19787 13797 19782 20113 20141
* 19637 1
* 14358 20143
* 19788 2142
= 20144 20145
* 14404 59
* 655 3071
= 20147 20148
all 20149
* 12750 59
* 1031 70
= 20151 20152
all 20153
all 20154
spec 442 183 2463
spec 20155 599 20156
spec 20150 7428 20157
spec 20146 19646 20158
subst 19781 19784 19605 20142 20159
refl 19667
law 20161
subst 19780 19667 19605 20160 20162
refl 19661
law 20164
subst 19779 19605 19667 20163 20165
subst 19666 19669 19652 19777 20166
+ 19658 1
= 19659 20168
refl 19657
law 20170
subst 20169 19603 19606 2463 20171
subst 19660 19661 19652 20167 20172
+ 19639 1
* 15331 20174
+ 19658 19755
= 20175 20176
* 19627 8
+ 19628 19761
= 20178 20179
all 20180
spec 74 13798 2463
spec 20181 19647 20182
spec 20177 1 20183
subst 19655 19657 19652 20173 20184
mp 19653 19654 20185
intro 20186
mp 19645 19649 20187
intro 20188
mp 19636 2463 20189
intro 20190
gen 20191
mp 19609 19625 20192
intro 20193
dne 20194
mp 19602 2463 20195
intro 20196
gen 20197
mp 19504 19593 20198
intro 20199
dne 20200
mp 19501 2463 20201
intro 20202
gen 20203
mp 465 2463 20204
intro 20205
dne 20206
intro 20207
intro 20208
intro 20209
intro 20210
gen 20211
gen 20212
gen 20213
gen 20214
mp 488 19491 20215
intro 20216
* 1870 69
= 20218 1
* 127 83
* 127 69
* 142 20221
= 20222 1
* 127 5287
* 161 163
= 1 20225
spec 11258 70 11259
refl 438
law 20228
subst 20226 438 20224 20227 20229
= 20222 1428
= 20221 1
* 17 163
= 1 20233
= 20233 1
= 20233 70
refl 5287
law 20237
subst 20236 70 1379 2638 20238
subst 20235 19434 19302 19455 20239
subst 20234 5287 19302 20240 20238
* 17 64
= 19829 1
= 19838 59
refl 2239
law 20245
subst 20244 69 2445 2524 20246
* 1379 5
spec 6289 5 6290
* 70 5
= 19846 1379
refl 20250
law 20252
subst 20251 70 1379 2638 20253
= 1 19846
spec 5305 5 6301
subst 20255 20250 20242 20256 20253
subst 20243 20250 20248 20254 20257
subst 20243 20248 2239 20249 20258
subst 20243 2239 19302 20247 20259
= 20221 341
refl 83
law 20262
subst 20261 59 64 5298 20263
subst 20232 20242 19302 20260 20264
subst 20232 19302 5287 20241 20265
refl 20220
law 20267
subst 20231 83 5287 20266 20268
subst 20223 20224 438 20230 20269
spec 18370 59 18371
subst 20219 20220 438 20270 20271
gen 20272
gen 20273
gen 20274
gen 20275
mp 443 20217 20276
intro 20277
* 17 18954
s 20279
= 7416 20280
imp 20281 89
all 20282
imp 20283 89
s 59
* 6 20285
= 20286 429
spec 20282 20285 2463
s 64
* 208 20289
* 1 1
* 1 20291
s 20292
= 20290 20293
* 6 5
s 20295
* 14038 20296
= 20297 1
+ 20291 20292
+ 20291 20299
+ 20291 20300
+ 1 20301
+ 1 20302
+ 1 20303
+ 51 20304
+ 51 20305
* 208 208
* 208 20307
s 20308
* 6 6
* 6 20310
s 20311
= 1 20312
= 20312 1
+ 20305 51
+ 427 428
+ 427 20316
+ 427 20317
+ 5 20318
+ 5 20319
+ 5 20320
+ 51 20321
+ 20322 51
= 20323 1
+ 20304 51
+ 51 20325
+ 20321 51
+ 51 20327
= 20328 319
= 20327 1
+ 51 20303
+ 1 20331
spec 18490 20303 18492
+ 20303 51
+ 1 20334
+ 20320 51
+ 5 20336
= 20337 8
= 20336 1
+ 51 20302
+ 1 20340
spec 18490 20302 18492
+ 20302 51
+ 1 20343
+ 20319 51
+ 5 20345
= 20346 8
= 20345 1
+ 51 20301
+ 1 20349
spec 18490 20301 18492
+ 20301 51
+ 1 20352
+ 20318 51
+ 5 20354
= 20355 8
= 20354 1
+ 51 20300
+ 20291 20358
+ 427 319
+ 427 1
+ 51 20361
= 20360 20362
+ 18954 8
+ 18954 1
+ 5 20365
= 20364 20366
all 20367
spec 34 20291 2463
spec 20368 51 20369
spec 20363 20300 20370
+ 20300 51
+ 20291 20372
+ 20317 51
+ 427 20374
= 20375 20361
= 20374 1
+ 51 20299
+ 20291 20378
spec 20363 20299 20370
+ 20299 51
+ 20291 20381
+ 20316 51
+ 427 20383
= 20384 20361
= 20383 1
+ 51 20292
+ 20291 20387
spec 20363 20292 20370
+ 20292 51
+ 20291 20390
+ 428 51
+ 427 20392
= 20393 20361
+ 428 1
+ 1 428
= 20395 20396
spec 15 20292 2463
spec 20397 51 20398
refl 20391
law 20400
subst 20394 20390 20387 20399 20401
+ 20316 1
+ 427 20395
= 20403 20404
+ 18954 5
+ 20406 1
= 20407 20364
all 20408
spec 23 20291 2463
spec 20409 20292 20410
spec 20405 51 20411
subst 20386 20391 20388 20402 20412
subst 20386 20388 20378 20389 20413
refl 20382
law 20415
subst 20385 20381 20378 20414 20416
+ 20317 1
+ 427 20403
= 20418 20419
spec 20409 20299 20410
spec 20420 51 20421
subst 20377 20382 20379 20417 20422
subst 20377 20379 20358 20380 20423
refl 20373
law 20425
subst 20376 20372 20358 20424 20426
+ 20318 1
+ 427 20418
= 20428 20429
spec 20409 20300 20410
spec 20430 51 20431
subst 20357 20373 20359 20427 20432
subst 20357 20359 20349 20371 20433
refl 20353
law 20435
subst 20356 20352 20349 20434 20436
+ 20319 1
+ 5 20428
= 20438 20439
spec 22 20301 17031
spec 20440 51 20441
subst 20348 20353 20350 20437 20442
subst 20348 20350 20340 20351 20443
refl 20344
law 20445
subst 20347 20343 20340 20444 20446
+ 20320 1
+ 5 20438
= 20448 20449
spec 22 20302 17031
spec 20450 51 20451
subst 20339 20344 20341 20447 20452
subst 20339 20341 20331 20342 20453
refl 20335
law 20455
subst 20338 20334 20331 20454 20456
+ 20321 1
+ 5 20448
= 20458 20459
spec 22 20303 17031
spec 20460 51 20461
subst 20330 20335 20332 20457 20462
subst 20330 20332 20305 20333 20463
refl 20326
law 20465
subst 20329 20325 20305 20464 20466
+ 20322 1
+ 51 20458
= 20468 20469
spec 19003 20304 19004
spec 20470 51 20471
subst 20324 20326 20306 20467 20472
s 20305
= 1 20323
+ 20305 0
s 20476
+ 20322 0
s 20478
= 20479 208
add0 20305
law 20481
refl 20477
law 20483
subst 20480 20476 20305 20482 20484
addS 20305 0
law 20486
subst 20324 20477 20474 20485 20487
refl 20315
law 20489
subst 20475 20315 20474 20488 20490
= 20312 208
= 20311 1
+ 1 20291
+ 1 20494
+ 51 20495
* 319 20496
+ 5 427
+ 5 20498
+ 51 20499
* 17241 20500
= 20501 1
+ 1 20300
+ 20496 20503
+ 5 20317
+ 20500 20505
= 20506 1
+ 20495 20503
+ 51 20508
+ 20499 20505
+ 51 20510
= 20511 319
= 20510 1
+ 20494 20503
+ 1 20514
+ 20498 20505
+ 5 20516
= 20517 8
= 20516 1
+ 20291 20503
+ 1 20520
+ 427 20505
+ 5 20522
= 20523 8
+ 427 8
+ 5 20361
= 20525 20526
spec 20368 1 20369
spec 20527 20300 20528
refl 20521
law 20530
subst 20524 20520 20302 20529 20531
+ 20498 1
= 20533 20526
spec 22 20291 17031
spec 20534 20503 20535
subst 20519 20521 20303 20532 20536
refl 20515
law 20538
subst 20518 20514 20303 20537 20539
+ 20499 1
+ 5 20533
= 20541 20542
spec 22 20494 17031
spec 20543 20503 20544
subst 20513 20515 20304 20540 20545
refl 20509
law 20547
subst 20512 20508 20304 20546 20548
+ 20500 1
+ 51 20541
= 20550 20551
spec 19003 20495 19004
spec 20552 20503 20553
subst 20507 20509 20305 20549 20554
* 51 20496
* 1 20496
+ 20556 20557
* 51 20500
* 5 20500
+ 20559 20560
= 20561 1
+ 20496 20557
+ 20500 20560
= 20564 20550
= 20560 1
* 1 20495
+ 52 20567
* 5 20499
+ 17081 20569
= 20570 1
+ 1 20567
+ 5 20569
= 20573 8
= 20569 1
* 1 20494
+ 20291 20576
* 5 20498
+ 427 20578
= 20579 20361
* 5 8
+ 427 59
= 20581 20582
spec 73 1 17133
spec 20583 20291 20584
refl 20577
law 20586
subst 20580 20576 20299 20585 20587
spec 20583 20494 20584
subst 20575 20577 20300 20588 20589
refl 20572
law 20591
subst 20574 20567 20300 20590 20592
+ 1 20569
= 20570 20594
refl 20568
law 20596
subst 20595 52 1 17141 20597
subst 20571 20572 20503 20593 20598
spec 17148 20495 17149
subst 20566 20568 20503 20599 20600
refl 20563
law 20602
subst 20565 20557 20503 20601 20603
+ 1 20560
= 20561 20605
= 20559 1
* 51 20495
+ 19107 20608
* 51 20499
+ 19107 20610
= 20611 1
+ 51 20608
+ 51 20610
= 20614 319
= 20610 1
* 51 20494
+ 55 20617
* 51 20498
+ 248 20619
= 20620 1
+ 1 20617
+ 5 20619
= 20623 8
= 20619 1
* 51 20291
+ 55 20626
* 51 427
+ 248 20628
= 20629 1
+ 1 20626
+ 5 20628
= 20632 8
spec 56 20291 2463
refl 20631
law 20635
subst 20633 20626 20291 20634 20636
+ 1 20628
= 20629 20638
refl 20627
law 20640
subst 20639 55 1 17612 20641
subst 20630 20631 20494 20637 20642
spec 18458 1 18459
spec 18457 20291 20644
subst 20625 20627 20494 20643 20645
refl 20622
law 20647
subst 20624 20617 20494 20646 20648
+ 1 20619
= 20620 20650
refl 20618
law 20652
subst 20651 55 1 17612 20653
subst 20621 20622 20495 20649 20654
spec 18457 20494 20644
subst 20616 20618 20495 20655 20656
refl 20613
law 20658
subst 20615 20608 20495 20657 20659
+ 1 20610
= 20611 20661
refl 20609
law 20663
subst 20662 19107 51 19122 20664
subst 20612 20613 20496 20660 20665
spec 19129 20495 19130
subst 20607 20609 20496 20666 20667
refl 20558
law 20669
subst 20606 20556 20496 20668 20670
subst 20562 20563 20504 20604 20671
spec 17245 1 17246
spec 17244 20496 20673
subst 20502 20558 20504 20672 20674
subst 20502 20504 20305 20555 20675
* 319 20307
* 17241 20310
= 20678 17242
= 20310 1
* 319 319
* 17241 17241
= 20682 1
+ 319 20494
spec 19002 20494 19559
* 1 319
+ 19127 20686
* 51 17241
* 5 17241
+ 20688 20689
= 20690 1
+ 319 20686
+ 17241 20689
= 20693 19001
= 20689 1
+ 52 20291
+ 17081 427
+ 1 427
= 20697 20698
refl 20696
law 20700
subst 20699 52 1 17141 20701
spec 17148 1 17149
subst 20695 20696 20494 20702 20703
refl 20692
law 20705
subst 20694 20686 20494 20704 20706
+ 1 20689
= 20690 20708
= 20688 1
+ 19107 248
= 20711 1
+ 51 55
+ 51 248
= 20714 319
refl 20713
law 20716
subst 20715 55 1 17612 20717
+ 1 248
= 20711 20719
refl 19128
law 20721
subst 20720 19107 51 19122 20722
subst 20712 20713 319 20718 20723
spec 19129 1 19130
subst 20710 19128 319 20724 20725
refl 20687
law 20727
subst 20709 19127 319 20726 20728
subst 20691 20692 20684 20707 20729
spec 17244 319 20673
subst 20683 20687 20684 20730 20731
subst 20683 20684 20496 20685 20732
* 319 208
* 17241 6
= 20735 17242
refl 20734
law 20737
subst 20736 208 319 19582 20738
* 1 6
= 20310 20740
refl 20307
law 20742
subst 20741 208 319 19582 20743
subst 20680 20734 20681 20739 20744
subst 20680 20681 20496 20733 20745
refl 20677
law 20747
subst 20679 20307 20496 20746 20748
* 1 20310
= 20311 20750
refl 20308
law 20752
subst 20751 208 319 19582 20753
subst 20493 20677 20497 20749 20754
subst 20493 20497 20305 20676 20755
refl 20309
law 20757
subst 20492 20308 20305 20756 20758
subst 20314 20474 20315 20491 20759
subst 20314 20315 20306 20473 20760
subst 20313 20309 20306 20761 20758
+ 51 319
+ 51 20494
* 20763 20764
+ 51 17241
+ 51 20498
* 20766 20767
= 20768 1
+ 1 20503
+ 51 20770
+ 20764 20771
+ 5 20505
+ 51 20773
+ 20767 20774
= 20775 1
+ 20494 20771
+ 51 20777
+ 20498 20774
+ 51 20779
= 20780 319
= 20779 1
+ 20291 20771
+ 1 20783
+ 427 20774
+ 5 20785
= 20786 8
= 20785 1
+ 20291 20770
+ 51 20789
+ 427 20773
+ 51 20791
= 20792 319
= 20791 1
spec 20527 20503 20528
subst 20794 20521 20303 20532 20795
refl 20790
law 20797
subst 20793 20789 20303 20796 20798
spec 20363 20770 20370
subst 20788 20790 20331 20799 20800
refl 20784
law 20802
subst 20787 20783 20331 20801 20803
spec 20534 20771 20535
subst 20782 20784 20332 20804 20805
subst 20782 20332 20305 20333 20806
refl 20778
law 20808
subst 20781 20777 20305 20807 20809
+ 20767 1
+ 51 20533
= 20811 20812
spec 19003 20494 19004
spec 20813 20771 20814
subst 20776 20778 20306 20810 20815
* 51 20764
* 319 20764
+ 20817 20818
* 51 20767
* 17241 20767
+ 20820 20821
= 20822 1
+ 20764 20818
+ 20767 20821
= 20825 20811
= 20821 1
+ 1 20299
+ 20764 20828
+ 5 20316
+ 20767 20830
= 20831 1
+ 20494 20828
+ 51 20833
+ 20498 20830
+ 51 20835
= 20836 319
= 20835 1
+ 20291 20828
+ 1 20839
+ 427 20830
+ 5 20841
= 20842 8
spec 20527 20299 20528
refl 20840
law 20845
subst 20843 20839 20503 20844 20846
spec 20534 20828 20535
subst 20838 20840 20770 20847 20848
refl 20834
law 20850
subst 20837 20833 20770 20849 20851
spec 20813 20828 20814
subst 20832 20834 20771 20852 20853
* 1 20764
+ 20817 20855
* 5 20767
+ 20820 20857
= 20858 1
+ 20764 20855
+ 20767 20857
= 20861 20811
= 20857 1
+ 52 20576
+ 17081 20578
= 20865 1
+ 1 20576
+ 5 20578
= 20868 8
refl 20867
law 20870
subst 20869 20576 20299 20585 20871
+ 1 20578
= 20865 20873
refl 20864
law 20875
subst 20874 52 1 17141 20876
subst 20866 20867 20828 20872 20877
spec 17148 20494 17149
subst 20863 20864 20828 20878 20879
refl 20860
law 20881
subst 20862 20855 20828 20880 20882
+ 1 20857
= 20858 20884
= 20820 1
+ 19107 20617
+ 19107 20619
= 20888 1
+ 51 20617
+ 51 20619
= 20891 319
refl 20890
law 20893
subst 20892 20617 20494 20646 20894
= 20888 20650
refl 20887
law 20897
subst 20896 19107 51 19122 20898
subst 20889 20890 20764 20895 20899
spec 19129 20494 19130
subst 20886 20887 20764 20900 20901
refl 20856
law 20903
subst 20885 20817 20764 20902 20904
subst 20859 20860 20829 20883 20905
spec 17244 20764 20673
subst 20827 20856 20829 20906 20907
subst 20827 20829 20771 20854 20908
refl 20824
law 20910
subst 20826 20818 20771 20909 20911
+ 1 20821
= 20822 20913
refl 20819
law 20915
subst 20914 20817 20764 20902 20916
subst 20823 20824 20772 20912 20917
* 20766 1
+ 55 17242
= 20919 20920
spec 17245 319 17246
spec 20921 20764 20922
subst 20769 20819 20772 20918 20923
subst 20769 20772 20306 20816 20924
* 208 1
s 20926
* 20763 20927
* 20766 20296
= 20929 20919
= 20296 1
+ 20494 51
+ 20498 51
= 20933 1
+ 51 20291
+ 1 20935
spec 18490 20291 18492
+ 20291 51
+ 1 20938
+ 427 51
+ 5 20940
= 20941 8
= 20361 20698
spec 15 20291 2463
spec 20943 51 20944
refl 20939
law 20946
subst 20942 20938 20935 20945 20947
spec 20534 51 20535
subst 20934 20939 20936 20948 20949
subst 20934 20936 20764 20937 20950
s 20494
= 1 20933
+ 20494 0
s 20954
+ 20498 0
s 20956
= 20957 208
add0 20494
law 20959
refl 20955
law 20961
subst 20958 20954 20494 20960 20962
addS 20494 0
law 20964
subst 20934 20955 20952 20963 20965
refl 20932
law 20967
subst 20953 20932 20952 20966 20968
= 20296 208
= 20295 1
* 319 1
* 17241 5
= 20973 1
+ 55 20291
+ 248 427
= 20976 20698
refl 20975
law 20978
subst 20977 55 1 17612 20979
spec 17244 1 20673
subst 20974 20975 20494 20980 20981
= 20295 64
refl 20926
law 20984
subst 20983 208 319 19582 20985
subst 20971 20972 20494 20982 20986
refl 20927
law 20988
subst 20970 20926 20494 20987 20989
subst 20931 20952 20932 20969 20990
subst 20931 20932 20764 20951 20991
refl 20928
law 20993
subst 20930 20927 20764 20992 20994
* 1 20296
= 20297 20996
s 208
= 14038 1
+ 319 51
+ 17241 51
= 21001 1
+ 51 19563
+ 51 19537
= 21004 319
refl 21003
law 21006
subst 21005 19563 319 19565 21007
spec 19002 51 19559
subst 21002 21003 20763 21008 21009
s 319
= 1 21001
+ 319 0
s 21013
+ 17241 0
s 21015
= 21016 208
add0 319
law 21018
refl 21014
law 21020
subst 21017 21013 319 21019 21021
addS 319 0
law 21023
subst 21002 21014 21011 21022 21024
refl 21000
law 21026
subst 21012 21000 21011 21025 21027
= 14038 208
refl 20998
law 21030
subst 21029 208 319 19582 21031
subst 20999 21011 21000 21028 21032
subst 20999 21000 20763 21010 21033
* 20998 20927
refl 21035
law 21036
subst 20997 20998 20763 21034 21037
subst 20298 20928 20765 20995 21038
subst 20298 20765 20306 20925 21039
subst 20298 20306 20309 20762 21040
subst 20294 208 5 9549 21041
mp 20287 20288 21042
intro 21043
mp 20284 2463 21044
intro 21045
gen 21046
mp 211 9542 21047
intro 21048
dne 21049
intro 21050
gen 21051
mp 435 20278 21052
intro 21053
spec 213 1 2463
mp 207 21055 7680
intro 21056
gen 21057
mp 426 21054 21058
intro 21059
imp 413 89
all 21061
= 15719 17
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
imp 703 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
* 208 5
spec 403 21073 2463
spec 21072 17 21074
imp 711 89
all 21076
imp 21077 89
spec 21076 1 2463
imp 15726 711
* 468 1
+ 21081 5
= 21082 599
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 13527 21087
imp 21088 89
imp 21089 13536
all 21090
= 406 606
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 272 21096
imp 21097 89
= 606 274
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
imp 272 21103
imp 21104 89
imp 21098 21105
all 21106
all 21107
spec 417 127 2463
spec 21108 17 21109
spec 21091 5 21110
spec 21080 1 21111
mp 413 21112 2463
mp 281 21079 21113
intro 21114
mp 21078 2463 21115
intro 21116
gen 21117
mp 21062 21075 21118
intro 21119
dne 21120
gen 21121
gen 21122
gen 21123
mp 424 21060 21124
intro 21125
mp 412 2463 15865
intro 21127
dne 21128
mp 272 2463 21129
mp 410 2463 2463
intro 21131
intro 21132
mp 412 2463 21133
intro 21134
dne 21135
spec 551 1 2463
= 1 15878
subst 21138 406 142 2463 15886
subst 2493 406 274 15887 21139
mp 275 21137 21140
intro 21141
mp 553 2463 21142
intro 21143
gen 21144
mp 409 21136 21145
intro 21146
dne 21147
mp 278 21130 21148
intro 21149
intro 21150
gen 21151
gen 21152
gen 21153
gen 21154
mp 418 21126 21155
intro 21156
= 392 183
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
imp 390 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 402 21167
all 21168
= 9554 0
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 9553 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
ind 402
+ 58 0
= 21181 0
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
imp 323 21186
imp 21187 89
spec 21177 0 2463
mp 323 2463 19506
* 208 0
+ 21191 0
= 21192 0
spec 21183 0 2463
* 6 0
+ 21195 0
= 21196 1
mul0 208
law 21198
add0 21191
law 21200
subst 21197 21191 0 21199 21201
mp 21193 21194 21202
intro 21203
mp 21185 21190 21204
intro 21205
mp 21188 21189 21206
intro 21207
mp 21179 21180 21208
+ 658 5
= 21210 386
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 6462 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
mp 396 2463 2463
intro 21221
intro 21222
mp 398 2463 21223
intro 21224
dne 21225
+ 15916 5
= 21227 648
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 9580 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
= 6 386
imp 21238 89
= 13741 648
imp 21240 89
all 21241
imp 21242 89
+ 658 183
= 21244 386
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
imp 21243 21249
imp 21250 89
spec 21235 6 2463
imp 19536 89
= 13746 5
imp 21254 89
all 21255
imp 21256 89
imp 21253 21257
imp 6478 21258
spec 225 6 2463
spec 21259 386 21260
mp 15065 21261 2463
mp 21239 21262 2463
mp 21243 2463 21263
+ 391 6
= 21265 183
spec 21246 1 2463
+ 655 183
= 21268 1
s 392
s 15908
= 21271 208
refl 21270
law 21273
subst 21272 392 17 2463 21274
addS 391 5
law 21276
subst 21269 21270 183 21275 21277
mp 21266 21267 21278
intro 21279
mp 21248 21264 21280
intro 21281
mp 21251 21252 21282
intro 21283
mp 21237 2463 21284
intro 21285
+ 658 0
= 21287 386
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
imp 7332 21292
imp 21293 89
spec 21235 0 2463
spec 323 127 2463
mp 7332 2463 21296
* 386 208
+ 21298 0
= 21299 183
spec 21289 208 2463
+ 16326 0
= 21302 1
+ 391 386
= 16171 1
+ 64 1
+ 64 183
= 21306 21307
= 1 648
= 1 183
refl 6
law 21311
subst 21310 6 386 2463 21312
refl 386
law 21314
subst 21309 386 6 21313 21315
+ 58 6
refl 21317
law 21318
subst 21308 6 386 21316 21319
subst 21305 21265 183 21278 21320
mulS 386 1
law 21322
add0 21298
law 21324
subst 21303 21298 21304 21323 21325
subst 21303 21304 183 21321 21326
mp 21300 21301 21327
intro 21328
mp 21291 21297 21329
intro 21330
mp 21294 21295 21331
intro 21332
mp 21237 2463 21333
intro 21334
mp 21239 21286 21335
intro 21336
dne 21337
mp 21237 2463 21338
intro 21339
gen 21340
mp 395 21226 21341
intro 21342
dne 21343
intro 21344
mp 398 2463 16062
intro 21346
dne 21347
mp 390 21345 21348
mp 21220 2463 21349
intro 21350
gen 21351
mp 401 2463 21352
intro 21353
dne 21354
intro 21355
gen 21356
mp 21169 21209 21357
gen 21358
mp 404 21157 21359
intro 21360
= 8 386
imp 21362 89
all 21363
imp 21364 89
imp 21365 371
imp 332 21366
all 21367
imp 21368 375
imp 21369 89
imp 21370 89
imp 332 21371
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 383 21376
all 21377
imp 1632 371
imp 332 21379
all 21380
imp 21381 215
imp 21382 89
imp 21383 89
imp 332 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
ind 383
= 59 183
imp 21391 89
all 21392
imp 21393 89
imp 1632 21394
imp 332 21395
all 21396
imp 117 89
imp 21397 21398
imp 21399 89
imp 21400 89
imp 323 21401
imp 21402 89
spec 21387 208 2463
= 319 0
imp 21405 89
all 21406
imp 21407 89
spec 196 0 2463
spec 7341 1 7342
spec 7340 0 21410
mp 332 21411 2463
mp 1632 21412 2463
mp 21408 21409 21413
intro 21414
dne 21415
intro 21416
intro 21417
gen 21418
mp 21397 2463 21419
mp 117 21420 15701
intro 21421
mp 21400 21190 21422
intro 21423
mp 21403 21404 21424
intro 21425
mp 21389 21390 21426
= 8 648
imp 21428 89
all 21429
imp 21430 89
imp 21431 371
imp 332 21432
all 21433
imp 722 89
imp 21434 21435
imp 21436 89
imp 21437 89
imp 332 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
* 5 183
= 319 21444
imp 21445 89
all 21446
imp 21447 89
* 17 386
= 59 21449
imp 21450 89
all 21451
imp 21452 89
imp 21365 21453
imp 332 21454
all 21455
= 128 21444
imp 21457 89
all 21458
imp 21459 89
imp 21460 89
imp 21456 21461
imp 21462 89
imp 21463 89
imp 21448 21464
imp 21465 89
spec 21441 20740 2463
spec 339 1 2463
spec 338 6 21468
mp 332 21469 2463
spec 323 5 2463
mp 7700 21470 21471
mp 21448 2463 21472
imp 21310 89
spec 5826 183 5828
imp 451 503
imp 332 21476
spec 21477 1 2463
mp 332 21478 2463
spec 354 17 6463
spec 224 183 16423
mp 21365 21481 2463
mp 21474 21482 2463
mp 390 21480 21483
mp 367 21479 21484
mp 371 21475 21485
mp 21453 2463 21486
intro 21487
= 64 21444
spec 21451 5 2463
= 1379 21449
subst 2725 1 183 2463 2740
* 1 386
= 391 21493
spec 66 183 2463
spec 21494 5 21495
subst 21491 183 1 21492 21496
mp 21489 21490 21497
intro 21498
mp 21453 2463 21499
intro 21500
mp 21474 21488 21501
intro 21502
dne 21503
intro 21504
intro 21505
gen 21506
mp 21456 2463 21507
= 8 21444
imp 21509 89
all 21510
imp 21511 89
spec 2813 1 2814
spec 16567 20740 21513
mp 136 21514 2463
spec 362 1 2463
spec 361 6 21516
mp 7700 21517 21471
mp 21512 21515 21518
mp 21460 21508 21519
intro 21520
mp 21463 21473 21521
intro 21522
mp 21466 21467 21523
intro 21524
intro 21525
mp 136 2463 2463
intro 21527
intro 21528
mp 376 2463 21529
intro 21530
dne 21531
mp 136 21526 21532
intro 21533
mp 374 2463 2463
intro 21535
intro 21536
mp 376 2463 21537
intro 21538
dne 21539
mp 374 21534 21540
intro 21541
mp 377 2463 2463
intro 21543
intro 21544
mp 379 2463 21545
intro 21546
dne 21547
mp 377 21542 21548
intro 21549
mp 379 2463 15031
intro 21551
dne 21552
mp 332 21550 21553
intro 21554
mp 380 21555 2463
mp 21443 2463 21556
intro 21557
gen 21558
mp 382 2463 21559
intro 21560
dne 21561
intro 21562
gen 21563
mp 21378 21427 21564
gen 21565
mp 385 21361 21566
intro 21567
+ 5841 1
= 21569 69
imp 21570 89
all 21571
imp 21572 89
= 25 5841
imp 21574 89
all 21575
imp 21576 89
= 128 17878
imp 21578 89
all 21579
imp 21580 89
+ 17878 1
= 21582 5
imp 21583 89
all 21584
imp 21585 89
imp 21586 136
imp 21581 21587
spec 16568 17081 16569
spec 21588 59 21589
= 5 17081
spec 16426 17081 16427
= 1 5841
refl 17081
law 21594
subst 21593 17081 5 11814 21595
mp 21591 21592 21596
mp 21577 21590 21597
= 21582 163
imp 21599 89
all 21600
imp 21601 89
imp 332 21602
imp 6347 21603
= 162 1776
imp 21605 89
all 21606
imp 21607 89
imp 123 21608
imp 16612 21609
all 21610
= 6924 163
imp 21612 89
all 21613
imp 21614 89
imp 123 21615
imp 7384 21616
all 21617
all 21618
spec 172 5 2463
spec 21619 5 21620
spec 21611 51 21621
spec 21604 1 21622
mp 6343 21623 6369
mp 332 21624 2463
mp 21573 21598 21625
intro 21626
gen 21627
gen 21628
mp 363 21568 21629
intro 21630
+ 12097 1
= 21632 19537
imp 21633 89
all 21634
imp 21635 89
= 9073 18
imp 21637 89
all 21638
imp 21639 89
imp 21640 1329
all 21641
spec 181 5 2463
spec 21642 1 21643
spec 179 51 21644
= 184 19537
imp 21646 89
all 21647
imp 21648 89
= 21632 183
imp 21650 89
all 21651
imp 21652 89
+ 12099 1
= 21654 386
imp 21655 89
all 21656
imp 21657 89
= 21654 5
imp 21659 89
all 21660
imp 21661 89
imp 6478 21662
imp 21658 21663
+ 12136 1
= 21665 17
imp 21666 89
all 21667
imp 21668 89
= 21665 5
imp 21670 89
all 21671
imp 21672 89
imp 123 21673
imp 21669 21674
all 21675
spec 140 19537 2463
spec 21676 6 21677
spec 21664 19563 21678
= 19537 6
imp 19540 21662
spec 125 19537 2463
spec 21681 6 21682
subst 21310 6 17241 19552 21312
subst 19540 17241 6 21684 19538
mp 21680 21683 21685
mp 21653 21679 21686
= 7 19537
imp 21688 89
all 21689
imp 21690 89
imp 201 6478
imp 7400 21692
spec 12948 208 12949
spec 21693 19563 21694
mp 188 21695 2463
= 208 19563
imp 19562 201
spec 125 208 2463
spec 21698 19563 21699
subst 19566 19563 319 19565 19580
subst 19562 319 19563 21701 19582
mp 21697 21700 21702
mp 21691 21696 21703
mp 21649 21687 21704
mp 21636 21645 21705
intro 21706
gen 21707
gen 21708
mp 356 21631 21709
intro 21710
= 1428 436
imp 21712 89
all 21713
imp 21714 89
* 127 64
= 21716 69
spec 21713 64 2463
* 142 2445
= 21719 1
* 341 5
* 1776 17
= 21722 1379
refl 21721
law 21724
subst 21723 341 17 2463 21725
= 1 21722
spec 5342 5 5348
subst 21727 21721 21716 21728 21725
subst 21720 21721 69 21726 21729
mp 21717 21718 21730
intro 21731
mp 21715 2463 21732
intro 21733
gen 21734
mp 344 2463 21735
intro 21736
dne 21737
intro 21738
gen 21739
gen 21740
gen 21741
mp 353 21711 21742
intro 21743
+ 19107 1
= 21745 69
imp 21746 89
all 21747
imp 21748 89
= 319 19107
imp 21750 89
all 21751
imp 21752 89
= 21745 5
imp 21754 89
all 21755
imp 21756 89
imp 21757 332
imp 21753 21758
spec 7341 19107 7342
spec 21759 59 21760
= 51 19107
= 51 1
imp 21763 332
spec 125 51 2463
spec 21764 19107 21765
= 1 19107
refl 19107
law 21768
subst 21767 19107 51 19122 21769
mp 21762 21766 21770
mp 21753 21761 21771
= 21745 163
imp 21773 89
all 21774
imp 21775 89
imp 332 21776
imp 580 21777
= 16623 1776
imp 21779 89
all 21780
imp 21781 89
imp 123 21782
imp 447 21783
all 21784
spec 16638 5 16639
spec 21785 51 21786
spec 21778 1 21787
mp 328 21788 2463
mp 332 21789 2463
mp 21749 21772 21790
intro 21791
intro 21792
gen 21793
gen 21794
mp 340 21744 21795
intro 21796
gen 7706
mp 324 21797 21798
intro 21799
= 51 255
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 253 21805
imp 21806 89
= 51 274
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
imp 272 21812
imp 21813 89
s 5326
+ 21815 1
= 21816 288
imp 21817 89
all 21818
imp 21819 89
+ 293 5326
= 51 21821
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 21820 21826
imp 21827 89
imp 21814 21828
imp 266 21829
all 21830
all 21831
imp 21807 89
imp 21832 21833
imp 21834 89
imp 21835 89
imp 21807 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
spec 315 51 2463
s 19107
= 247 21843
imp 21844 89
all 21845
imp 21846 89
* 1 21843
+ 21848 51
= 51 21849
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
imp 21847 21854
imp 21855 89
* 183 51
s 21857
= 7 21858
imp 21859 89
all 21860
imp 21861 89
* 1 21858
+ 21863 5
= 51 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 21862 21869
imp 21870 89
s 2611
+ 21872 1
* 286 51
s 21874
= 21873 21875
imp 21876 89
all 21877
imp 21878 89
* 1 21875
+ 21880 2611
= 51 21881
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
imp 21879 21886
imp 21887 89
imp 21871 21888
imp 266 21889
all 21890
all 21891
imp 21856 89
imp 21892 21893
imp 21894 89
imp 21895 89
imp 21856 21896
imp 21897 89
spec 21839 51 2463
+ 246 0
= 21900 21843
spec 21845 0 2463
= 21900 1
+ 51 51
= 1 21843
= 21843 1
= 1 21904
= 21904 1
+ 51 0
s 21909
= 21910 208
add0 51
law 21912
refl 21910
law 21914
subst 21911 21909 51 21913 21915
addS 51 0
law 21917
subst 21908 21910 246 21916 21918
refl 21904
law 21920
subst 21907 21904 246 21919 21921
= 21843 208
refl 21843
law 21924
subst 21923 19107 51 19122 21925
subst 21906 246 21904 21922 21926
subst 21905 21843 21904 21927 21925
+ 21904 0
add0 21904
law 21930
= 21900 19568
refl 21900
law 21933
subst 21932 246 21904 21922 21934
subst 21903 21929 21904 21931 21935
subst 21903 21904 21843 21928 21936
mp 21901 21902 21937
intro 21938
mp 21847 2463 21939
* 0 21843
+ 21941 51
= 51 21942
spec 21851 0 2463
= 1 21942
= 21942 1
+ 0 51
spec 3 51 2463
= 21942 19563
= 21941 1
* 0 21904
spec 49 21904 2463
= 21941 48
refl 21941
law 21954
subst 21953 21843 21904 21927 21955
subst 21950 21951 0 21952 21956
refl 21942
law 21958
subst 21949 21941 0 21957 21959
subst 21946 21947 51 21948 21960
subst 21945 21942 51 21961 21959
mp 21943 21944 21962
intro 21963
mp 21853 21940 21964
intro 21965
mp 21856 2463 21966
mp 21892 2463 15121
mp 21856 21968 21966
intro 21969
mp 21895 21967 21970
intro 21971
mp 21898 21899 21972
intro 21973
mp 21841 21842 21974
intro 21975
gen 21976
mp 318 21800 21977
intro 21978
imp 132 89
= 236 235
= 235 11224
imp 21982 6527
imp 19511 21983
= 11224 236
imp 21985 1610
imp 1329 21986
all 21987
spec 241 5 2463
spec 21988 17 21989
spec 21984 1 21990
imp 21435 451
spec 221 17 2463
spec 21992 5 21993
mp 21980 21994 2463
mp 462 21991 21995
* 127 6
= 1 21997
refl 235
law 21999
subst 21998 235 236 2463 22000
mp 21981 21996 22001
subst 1622 5 17 22002 2727
mp 37 2463 22003
intro 22004
= 11224 235
imp 22006 2899
imp 147 22007
* 142 208
= 22009 236
imp 22010 7142
imp 2806 22011
all 22012
spec 241 17 2463
spec 22013 5 22014
spec 22008 1 22015
mp 132 22016 2463
mp 237 22017 2463
mp 37 2463 22018
intro 22019
mp 21980 22005 22020
intro 22021
dne 22022
intro 22023
gen 22024
gen 22025
gen 22026
mp 245 21979 22027
intro 22028
= 20740 0
= 142 143
= 1 17255
refl 6871
law 22033
subst 22032 6871 127 6873 22034
subst 22031 0 1 2749 22035
subst 2481 128 17 2463 22036
intro 22037
= 21306 0
= 17715 0
imp 22040 206
spec 233 64 2463
spec 22041 1 22042
+ 2445 5
= 22044 1
= 1 21444
mulS 1 5
law 22047
refl 20740
law 22049
subst 22046 20740 21306 22048 22050
subst 22045 20740 0 2463 22051
mp 22039 22043 22052
mp 206 22038 22053
intro 22054
+ 21997 20740
+ 21997 0
= 22056 22057
+ 1 21444
= 22059 19568
= 21444 0
imp 22060 22061
+ 1 21449
= 22063 13
= 21449 5
imp 22064 22065
all 22066
spec 46 20740 2463
spec 22067 0 22068
spec 22062 21997 22069
* 142 183
+ 22071 21444
= 22072 1
* 128 6
* 8945 183
= 22075 1
* 17 6
* 127 183
= 22078 1
+ 22071 0
= 1 22080
add0 21997
law 22082
refl 22057
law 22084
subst 22081 22057 21997 22083 22085
= 1 22071
refl 21997
law 22088
subst 22087 21997 22077 2463 22089
subst 22079 21997 22057 22086 22090
* 1 183
= 22075 22092
refl 22074
law 22094
subst 22093 128 17 2463 22095
subst 22076 22077 22057 22091 22096
+ 2611 127
+ 64 22098
+ 1 22099
= 1 22075
* 8599 17241
+ 5 142
* 22103 12077
= 22104 1
+ 1 64
+ 22106 22098
+ 19803 1
+ 5 17715
= 22108 22109
spec 22 64 17031
spec 22110 22098 22111
* 1 17241
* 127 17241
+ 22113 22114
* 5 12077
* 142 12077
+ 22116 22117
= 22118 1
+ 22106 22114
+ 19803 22117
= 22121 22108
= 22117 1
+ 127 2611
spec 8188 2611 8189
+ 17878 163
+ 5873 161
= 22127 1
+ 127 163
+ 142 161
= 22130 143
refl 22129
law 22132
subst 22131 163 2611 2631 22133
= 22127 20088
spec 53 127 2463
refl 22126
law 22137
subst 22135 17878 127 22136 22138
subst 22128 22129 22124 22134 22139
* 142 319
+ 5873 1428
= 22141 22142
spec 19873 51 19874
spec 22143 5 22144
subst 22123 22126 22124 22140 22145
subst 22123 22124 22098 22125 22146
refl 22120
law 22148
subst 22122 22114 22098 22147 22149
+ 1 22117
= 22118 22151
= 22116 1
+ 52 64
+ 17081 2445
+ 1 2445
= 22155 22156
refl 22154
law 22158
subst 22157 52 1 17141 22159
spec 17148 5 17149
subst 22153 22154 22106 22160 22161
refl 22115
law 22163
subst 22152 22113 22106 22162 22164
subst 22119 22120 22107 22150 22165
* 22103 1
+ 59 1428
= 22167 22168
spec 79 127 17159
spec 22169 17241 22170
subst 22105 22115 22107 22166 22171
subst 22105 22107 22100 22112 22172
* 8599 6
* 22103 183
= 22175 22167
refl 22174
law 22177
subst 22176 6 17241 19552 22178
spec 8188 1 8189
subst 22093 128 8599 22180 22095
subst 22076 22174 22102 22179 22181
subst 22076 22102 22100 22173 22182
subst 22101 22074 22100 22183 22095
+ 22098 22106
+ 1993 142
+ 22186 19803
= 22187 1
+ 64 127
+ 1 22189
+ 2611 22190
+ 2445 142
+ 5 22192
+ 1993 22193
= 22194 1
+ 2611 22189
+ 1 22196
+ 1993 22192
+ 5 22198
= 22199 8
+ 1993 17715
+ 2445 18988
= 22201 22202
spec 19980 64 19981
spec 22203 127 22204
refl 22197
law 22206
subst 22200 22196 22099 22205 22207
spec 19980 1 19981
spec 18990 22189 22209
subst 22195 22197 22100 22208 22210
+ 127 22106
+ 2611 22212
+ 142 19803
+ 1993 22214
= 22215 18988
= 22214 1
+ 127 64
+ 1 22218
+ 142 2445
+ 5 22220
= 22221 8
spec 8188 64 8189
refl 22219
law 22224
subst 22222 22218 22189 22223 22225
spec 12131 64 17488
subst 22217 22219 22190 22226 22227
refl 22213
law 22229
subst 22216 22212 22190 22228 22230
+ 22186 1
+ 1993 143
= 22232 22233
+ 884 5
+ 22235 1
= 22236 19976
all 22237
spec 23 2611 2463
spec 22238 127 22239
spec 22234 22106 22240
subst 22188 22213 22191 22231 22241
subst 22188 22191 22100 22211 22242
+ 22098 20740
+ 22186 21444
= 22245 22232
= 21444 1
= 21444 59
subst 22248 6 17241 19552 22050
subst 22247 22113 22106 22162 22249
refl 22244
law 22251
subst 22246 20740 22106 22250 22252
= 22072 22059
= 22071 1
= 22071 1428
subst 22256 6 17241 19552 22089
subst 22255 22114 22098 22147 22257
refl 22056
law 22259
subst 22254 21997 22098 22258 22260
subst 22073 22244 22185 22253 22261
subst 22073 22185 22100 22243 22262
subst 22073 22100 22074 22184 22263
subst 22073 22074 22057 22097 22264
mp 22058 22070 22265
mp 22030 22055 22266
mp 2899 2463 22267
intro 22268
gen 22269
mp 131 2463 22270
intro 22271
dne 22272
intro 22273
intro 22274
gen 22275
gen 22276
gen 22277
mp 242 22029 22278
intro 22279
+ 5 208
= 22281 0
= 208 0
imp 22282 22283
imp 232 22284
all 22285
= 19568 0
imp 22287 1468
ind 232
mp 22288 22289 7675
= 9 0
nz 8
law 22292
s 18
= 22294 1
+ 17 6
= 1 22296
addS 5 1
law 22298
refl 22281
law 22300
subst 22297 22281 9 22299 22301
subst 22295 22281 0 2463 22302
mp 22291 22293 22303
intro 22304
dne 22305
intro 22306
intro 22307
gen 22308
mp 22286 22290 22309
gen 22310
mp 234 22280 22311
intro 22312
spec 12948 1 12949
spec 6480 5 22314
spec 14019 1 14020
mp 123 22316 2463
mp 202 22317 2463
mp 201 22315 22318
mp 219 22319 2463
mp 15102 15103 22320
intro 22321
dne 22322
intro 22323
intro 22324
gen 22325
gen 22326
mp 230 22313 22327
intro 22328
mp 207 21055 2463
= 649 127
imp 22331 89
all 22332
imp 22333 89
spec 22332 1 2463
+ 648 5
= 22336 1
= 1 148
refl 150
law 22339
subst 22338 150 17 2463 22340
subst 1659 17 150 22341 7714
= 22336 143
+ 51 8599
+ 127 208
+ 142 6
= 1 22346
= 22346 1
+ 142 17241
= 22349 1
+ 51 8945
= 22351 319
refl 12127
law 22353
subst 22352 128 8599 22180 22354
+ 142 319
+ 51 143
= 22356 22357
spec 17480 51 17481
spec 22358 1 22359
subst 22350 12127 22344 22355 22360
= 22346 143
refl 22345
law 22363
subst 22362 208 319 19582 22364
subst 22348 12126 22344 22361 22365
subst 22347 22345 22344 22366 22364
+ 12079 1
+ 12124 5
= 22369 1
+ 12124 1
= 22371 22357
spec 19003 127 19004
spec 22372 1 22373
subst 22370 12127 22344 22355 22374
= 22336 13
refl 752
law 22377
subst 22376 386 12079 18038 22378
subst 22337 22368 22344 22375 22379
subst 22337 22344 22345 22367 22380
subst 22343 208 5 9549 22381
subst 22337 150 17 22342 22382
mp 6471 22335 22383
intro 22384
mp 22334 2463 22385
intro 22386
gen 22387
mp 211 22330 22388
intro 22389
dne 22390
mp 6474 2463 22391
intro 22392
= 127 128
subst 22394 0 1 2749 11852
subst 2437 25 5 2463 22395
mp 37 2463 22396
intro 22397
dne 22398
mp 6474 2463 22399
intro 22400
mp 207 22393 22401
intro 22402
dne 22403
mp 6474 2463 22404
intro 22405
gen 22406
mp 122 2463 22407
intro 22408
dne 22409
intro 22410
intro 22411
gen 22412
gen 22413
mp 226 22329 22414
intro 22415
imp 201 89
= 8 183
imp 22418 89
all 22419
imp 22420 89
imp 22417 22421
all 22422
imp 221 22423
all 22424
imp 112 89
imp 22426 1632
all 22427
ind 221
mp 112 2463 2830
intro 22430
dne 22431
intro 22432
gen 22433
mp 22428 22429 22434
spec 190 1 2463
spec 189 17 22436
spec 21992 1 2463
imp 722 7364
spec 190 17 2463
spec 22439 1 22440
mp 136 22441 2463
subst 7336 208 5 9549 22442
mp 6474 2463 22443
intro 22444
mp 375 22438 22445
mp 367 22437 22446
subst 21431 208 5 9549 22447
mp 6378 2463 22448
intro 22449
gen 22450
mp 211 22330 22451
intro 22452
dne 22453
mp 22421 2463 22454
intro 22455
spec 112 6 2463
subst 21365 0 1 2749 22457
mp 22421 2463 22458
intro 22459
mp 207 22456 22460
intro 22461
dne 22462
intro 22463
gen 22464
intro 22465
gen 22466
mp 22425 22435 22467
mp 222 22416 22468
intro 22469
imp 22283 89
= 6 208
imp 22472 89
all 22473
imp 22474 89
imp 22471 22475
imp 213 22476
all 22477
= 0 208
imp 22479 89
all 22480
imp 22481 89
imp 1481 22482
ind 213
dne 10226
intro 22485
mp 22483 22484 22486
= 208 208
spec 22473 1 2463
refl 208
law 22490
mp 22488 22489 22491
intro 22492
intro 22493
intro 22494
gen 22495
mp 22478 22487 22496
mp 214 22470 22497
intro 22498
mp 201 22315 2463
spec 125 1 2463
spec 124 5 22501
subst 1622 5 1 2463 2727
mp 2725 22502 22503
mp 219 22500 22504
mp 15102 15103 22505
intro 22506
intro 22507
gen 22508
gen 22509
mp 205 22499 22510
intro 22511
nz 1
law 22513
= 22281 8104
+ 1 6
= 22516 19568
= 6 0
imp 22517 22518
+ 1 183
= 22520 13
= 183 5
imp 22521 22522
all 22523
spec 46 208 2463
spec 22524 0 22525
spec 22519 5 22526
= 22296 1
= 1 11846
refl 8104
law 22530
subst 22529 8104 5 8106 22531
subst 19521 5 8104 22532 2463
+ 17 17241
= 22534 1
+ 17 319
= 22536 19530
spec 17324 51 17325
spec 22537 1 22538
subst 22535 18489 19518 19528 22539
= 22296 25
subst 22541 208 319 19582 22301
subst 22528 18488 19518 22540 22542
subst 22528 19518 7 19557 22543
subst 22528 7 8104 22533 22544
mp 22515 22527 22545
mp 22283 22514 22546
mp 89 2463 22547
intro 22548
gen 22549
mp 194 2463 22550
intro 22551
dne 22552
intro 22553
gen 22554
mp 197 22512 22555
intro 22556
spec 7398 1 2463
+ 386 5
= 22559 208
= 1 150
refl 25
law 22562
subst 22561 25 5 2463 22563
subst 1622 5 25 22564 2727
= 22559 1
+ 51 42
s 25
s 150
= 1 22569
= 22569 1
+ 42 51
+ 8564 51
= 22573 1
+ 1 12077
spec 18490 17 18492
+ 1 12097
+ 5 12099
= 22578 8
refl 22577
law 22580
subst 22579 12097 12077 12098 22581
+ 8564 1
= 22583 17322
spec 22 17 17031
spec 22584 51 22585
subst 22574 22577 22575 22582 22586
subst 22574 22575 22567 22576 22587
s 42
= 1 22573
+ 42 0
s 22591
+ 8564 0
s 22593
= 22594 208
add0 42
law 22596
refl 22592
law 22598
subst 22595 22591 42 22597 22599
addS 42 0
law 22601
subst 22574 22592 22589 22600 22602
refl 22572
law 22604
subst 22590 22572 22589 22603 22605
= 22569 208
refl 22568
law 22608
subst 22607 25 42 8602 22609
subst 22571 22589 22572 22606 22610
subst 22571 22572 22567 22588 22611
subst 22570 22568 22567 22612 22609
+ 12079 5
= 22614 1
+ 51 150
= 22616 319
refl 19530
law 22618
subst 22617 25 42 8602 22619
= 22368 12127
spec 19003 17 19004
spec 22621 1 22622
subst 22615 19530 22567 22620 22623
= 22559 13
refl 184
law 22626
subst 22625 183 12077 12114 22627
subst 22566 19529 22567 22624 22628
subst 22566 22567 22568 22613 22629
subst 22560 25 5 22565 22630
mp 185 22558 22631
intro 22632
mp 7400 2463 22633
intro 22634
gen 22635
mp 122 2463 22636
intro 22637
dne 22638
intro 22639
gen 22640
gen 22641
mp 191 22557 22642
intro 22643
spec 145 1 2463
+ 128 5
= 22646 18
= 9073 128
= 8945 127
imp 22648 22649
= 14574 8
= 14573 5
imp 22651 22652
all 22653
spec 40 128 2463
spec 22654 17 22655
spec 22650 5 22656
+ 8945 17
= 22658 1
+ 1 8564
+ 148 5
= 1 22661
= 22661 1
+ 8864 5
= 22664 1
+ 5 8599
spec 32 127 17340
+ 17 8945
= 22668 25
refl 17322
law 22670
subst 22669 128 8599 22180 22671
+ 8864 1
+ 17 143
= 22673 22674
spec 16989 127 16990
spec 22675 1 22676
subst 22665 17322 22666 22672 22677
subst 22665 22666 22660 22667 22678
= 22661 13
refl 174
law 22681
subst 22680 150 8564 8889 22682
subst 22663 22583 22660 22679 22683
subst 22662 174 22660 22684 22682
+ 8599 5
+ 22103 17
= 22687 1
+ 1 150
+ 5 148
= 22690 8
refl 22689
law 22692
subst 22691 150 8564 8889 22693
+ 22103 1
= 22695 12130
spec 22 127 17031
spec 22696 5 22697
subst 22688 22689 22660 22694 22698
= 22658 42
refl 22646
law 22701
subst 22700 128 8599 22180 22702
subst 22659 22686 22660 22699 22703
subst 22659 22660 174 22685 22704
subst 22659 174 18 2463 22705
mp 22647 22657 22706
mp 129 22645 22707
intro 22708
mp 147 2463 22709
intro 22710
gen 22711
mp 177 2463 22712
intro 22713
dne 22714
intro 22715
gen 22716
gen 22717
gen 22718
mp 182 22644 22719
intro 22720
+ 1138 1
= 22722 161
imp 22723 89
all 22724
imp 22725 89
+ 11942 1
= 22727 1138
imp 22728 89
all 22729
imp 22730 89
+ 2611 1428
+ 1138 22732
= 22733 161
spec 22729 22732 2463
+ 1993 64
+ 11942 22736
= 22737 1058
= 1 4287
refl 562
law 22740
subst 22739 562 142 2463 22741
subst 6936 142 562 22742 7525
* 4287 5
+ 1993 22744
+ 11942 22745
* 4287 1
= 22746 22747
= 1 8945
refl 128
law 22750
subst 22749 128 17 2463 22751
subst 1659 17 128 22752 7714
= 22746 1
+ 2611 884
+ 7582 22755
+ 64 22756
* 562 128
* 4287 8945
= 1 22759
= 22759 1
+ 5 282
* 22762 8599
+ 17 599
* 22764 22103
= 22765 1
+ 64 2611
+ 7582 884
+ 22767 22768
+ 2445 1993
+ 937 5995
+ 22770 22771
= 22772 1
+ 2611 22768
+ 64 22774
+ 1993 22771
+ 2445 22776
= 22777 17715
+ 1993 16959
+ 937 18988
= 22779 22780
spec 19980 7582 19981
spec 22781 884 22782
refl 22775
law 22784
subst 22778 22774 22756 22783 22785
+ 22770 1
= 22787 22202
spec 17825 2611 17826
spec 22788 22768 22789
subst 22773 22775 22757 22786 22790
* 5 8599
* 282 8599
+ 22792 22793
* 17 22103
* 599 22103
+ 22795 22796
= 22797 1
+ 22767 22793
+ 22770 22796
= 22800 22787
= 22796 1
+ 1283 1138
+ 2500 11942
= 22804 1
+ 7582 1138
+ 937 11942
= 22807 16959
spec 17549 127 17550
refl 22806
law 22810
subst 22808 1138 884 22809 22811
+ 1 11942
= 22804 22813
refl 22803
law 22815
subst 22814 1283 7582 17551 22816
subst 22805 22806 22768 22812 22817
* 599 8
+ 2500 1554
= 22819 22820
spec 9356 1 9357
spec 22821 127 22822
subst 22802 22803 22768 22818 22823
refl 22799
law 22825
subst 22801 22793 22768 22824 22826
+ 1 22796
= 22797 22828
= 22795 1
+ 59 2611
+ 69 1993
= 22832 19825
refl 22831
law 22834
subst 22833 59 64 5298 22835
spec 17097 1 17098
spec 72 127 22837
subst 22830 22831 22767 22836 22838
refl 22794
law 22840
subst 22829 22792 22767 22839 22841
subst 22798 22799 22769 22827 22842
* 22764 1
+ 70 1554
= 22844 22845
* 150 1
+ 341 59
= 22847 22848
all 22849
spec 80 5 2463
spec 22850 282 22851
spec 22846 8599 22852
subst 22766 22794 22769 22843 22853
subst 22766 22769 22757 22791 22854
* 22762 128
* 22764 8945
= 22857 22844
refl 22856
law 22859
subst 22858 128 8599 22180 22860
* 1 8945
= 22759 22862
spec 8671 5 8672
refl 22758
law 22865
subst 22863 562 22762 22864 22866
subst 22761 22856 22763 22861 22867
subst 22761 22763 22757 22855 22868
subst 22760 22758 22757 22869 22866
+ 7582 2611
+ 64 22871
+ 884 22872
+ 937 1993
+ 2445 22874
+ 5995 22875
= 22876 1
+ 884 22871
+ 64 22878
+ 5995 22874
+ 2445 22880
= 22881 17715
= 22880 1
+ 884 2611
+ 7582 22884
+ 5995 1993
+ 937 22886
= 22887 16959
+ 5995 1
+ 1 5995
= 22889 22890
spec 15 884 2463
spec 22891 2611 22892
refl 22885
law 22894
subst 22888 22884 22755 22893 22895
+ 5995 16959
+ 937 22889
= 22897 22898
+ 6093 8
+ 6093 1
+ 5 22901
= 22900 22902
all 22903
spec 34 884 2463
spec 22904 7582 22905
spec 22899 2611 22906
subst 22883 22885 22756 22896 22907
refl 22879
law 22909
subst 22882 22878 22756 22908 22910
+ 5995 17715
+ 2445 22889
= 22912 22913
spec 22904 64 22905
spec 22914 22871 22915
subst 22877 22879 22757 22911 22916
* 562 1
+ 2611 22918
+ 884 22919
+ 5995 22745
= 22921 22889
= 22745 1
+ 64 7582
+ 2611 22924
+ 2445 937
+ 1993 22926
= 22927 1
+ 2611 7582
+ 64 22929
+ 1993 937
+ 2445 22931
= 22932 17715
spec 19826 7582 19827
refl 22930
law 22935
subst 22933 22929 22871 22934 22936
spec 22203 7582 22204
subst 22928 22930 22872 22937 22938
= 22745 18988
= 22744 1
* 22762 1
* 22764 5
= 22943 1
+ 59 1283
+ 69 2500
= 22946 1
+ 64 1283
+ 2445 2500
= 22949 17715
refl 22948
law 22951
subst 22950 1283 7582 17551 22952
= 22946 9325
refl 22945
law 22955
subst 22954 59 64 5298 22956
subst 22947 22948 22924 22953 22957
spec 22846 1 22852
subst 22944 22945 22924 22958 22959
= 22744 64
refl 22918
law 22962
subst 22961 562 22762 22864 22963
subst 22941 22942 22924 22960 22964
refl 22919
law 22966
subst 22940 22918 22924 22965 22967
subst 22923 22925 22872 22939 22968
refl 22920
law 22970
subst 22922 22919 22872 22969 22971
+ 1 22745
= 22746 22973
+ 1138 22919
refl 22975
law 22976
subst 22974 1138 884 22809 22977
subst 22754 22920 22873 22972 22978
subst 22754 22873 22757 22917 22979
subst 22754 22757 22758 22870 22980
subst 22748 128 17 22753 22981
subst 22738 562 142 22743 22982
mp 22734 22735 22983
intro 22984
mp 22731 2463 22985
intro 22986
gen 22987
mp 131 2463 22988
intro 22989
dne 22990
mp 22726 2463 22991
intro 22992
gen 22993
mp 146 2463 22994
intro 22995
dne 22996
intro 22997
intro 22998
gen 22999
gen 23000
gen 23001
gen 23002
mp 173 22721 23003
intro 23004
+ 12070 1
= 23006 148
imp 23007 89
all 23008
imp 23009 89
+ 1141 1
= 23011 12070
imp 23012 89
all 23013
imp 23014 89
+ 12070 8
= 23016 148
spec 23013 8 2463
+ 1141 18
= 23019 8599
+ 4287 1
= 23019 23021
= 23019 1
+ 5 12121
+ 1 23024
+ 562 128
+ 4287 8945
= 1 23027
= 23027 1
+ 22762 8599
+ 22764 22103
= 23031 1
+ 1 12121
+ 5 23033
spec 32 12121 17340
+ 282 8599
+ 5 23036
+ 599 22103
+ 17 23038
= 23039 25
= 23038 1
+ 1 12070
+ 5 1141
= 23043 8
spec 8671 127 8672
refl 23042
law 23046
subst 23044 12070 12121 23045 23047
+ 606 8
+ 5 2097
= 23049 23050
all 23051
spec 34 282 2463
spec 23052 1 23053
spec 8555 127 23054
subst 23041 23042 23033 23048 23055
refl 23037
law 23057
subst 23040 23036 23033 23056 23058
+ 22764 1
+ 17 1503
= 23060 23061
spec 16989 282 16990
spec 23062 8599 23063
subst 23032 23037 23034 23059 23064
subst 23032 23034 23025 23035 23065
+ 22762 128
+ 22764 8945
= 23068 23060
refl 23067
law 23070
subst 23069 128 8599 22180 23071
+ 1 8945
= 23027 23073
refl 23026
law 23075
subst 23074 562 22762 22864 23076
subst 23029 23067 23030 23072 23077
subst 23029 23030 23025 23066 23078
subst 23028 23026 23025 23079 23076
+ 12121 13
+ 142 599
+ 23082 9010
= 23083 1
+ 1 22762
+ 127 23085
+ 5 22764
+ 142 23087
= 23088 1
+ 127 22762
+ 1 23090
+ 142 22764
+ 5 23092
= 23093 8
+ 142 25
= 23095 22674
spec 17480 5 17481
spec 23096 282 23097
refl 23091
law 23099
subst 23094 23090 23024 23098 23100
spec 12131 22762 17488
subst 23089 23091 23025 23101 23102
+ 282 13
+ 127 23104
+ 599 9010
+ 142 23106
= 23107 143
= 23106 1
+ 1 562
+ 5 4287
= 23111 8
refl 23110
law 23113
subst 23112 562 22762 22864 23114
spec 8555 5 23054
subst 23109 23110 23085 23115 23116
refl 23105
law 23118
subst 23108 23104 23085 23117 23119
+ 23082 1
+ 142 1503
= 23121 23122
= 9084 17477
all 23124
spec 23 127 2463
spec 23125 282 23126
spec 23123 13 23127
subst 23084 23105 23086 23120 23128
subst 23084 23086 23025 23103 23129
+ 12121 8
+ 23082 18
= 23132 23121
refl 23131
law 23134
subst 23133 8 13 9036 23135
+ 1 18
= 23019 23137
refl 23016
law 23139
subst 23138 12070 12121 23045 23140
subst 23023 23131 23081 23136 23141
subst 23023 23081 23025 23130 23142
subst 23023 23025 23026 23080 23143
subst 23022 128 17 22753 23144
subst 23020 562 142 22743 23145
mp 23017 23018 23146
intro 23147
mp 23015 2463 23148
intro 23149
gen 23150
mp 131 2463 23151
intro 23152
dne 23153
mp 23010 2463 23154
intro 23155
gen 23156
mp 146 2463 23157
intro 23158
dne 23159
intro 23160
intro 23161
gen 23162
gen 23163
gen 23164
gen 23165
mp 160 23005 23166
intro 23167
= 12129 17
spec 7382 8 2463
+ 282 18
= 23171 1
= 23171 13
= 1 14573
subst 23174 8945 127 2463 14691
refl 127
law 23176
subst 5743 127 8945 23175 23177
+ 1 22103
+ 14573 5
= 1 23180
= 23180 1
+ 14867 5
= 23183 1
+ 5 7511
spec 32 142 17340
+ 17 562
= 23187 25
spec 8311 1 8312
refl 12130
law 23190
subst 23188 143 7511 23189 23191
+ 14867 1
+ 17 1344
= 23193 23194
spec 16989 142 16990
spec 23195 1 23196
subst 23184 12130 23185 23192 23197
subst 23184 23185 23179 23186 23198
= 23180 13
spec 8311 5 8312
refl 9073
law 23202
subst 23200 8945 22103 23201 23203
subst 23182 22695 23179 23199 23204
subst 23181 9073 23179 23205 23203
+ 142 13
+ 282 9010
= 23208 1
+ 5 14573
= 23210 8
refl 23073
law 23212
subst 23211 8945 22103 23201 23213
spec 8556 1 8557
spec 17479 5 23215
subst 23209 23073 23179 23214 23216
= 23171 1344
refl 12129
law 23219
subst 23218 8 13 9036 23220
subst 23172 23207 23179 23217 23221
subst 23172 23179 9073 23206 23222
subst 23173 8945 127 23178 23223
subst 23172 128 17 22753 23224
mp 23169 23170 23225
intro 23226
mp 7384 2463 23227
intro 23228
gen 23229
mp 131 2463 23230
intro 23231
dne 23232
mp 1329 2463 23233
intro 23234
gen 23235
mp 131 2463 23236
intro 23237
dne 23238
intro 23239
intro 23240
gen 23241
gen 23242
gen 23243
mp 141 23168 23244
intro 23245
= 8104 1
spec 121 0 2463
= 11846 1
subst 23249 5 1 2463 8106
mp 23247 23248 23250
intro 23251
intro 23252
gen 23253
gen 23254
mp 126 23246 23255
intro 23256
= 19563 208
spec 115 51 2463
= 1 6
subst 23260 208 319 19582 22491
subst 19567 319 208 23261 19565
mp 23258 23259 23262
intro 23263
gen 23264
mp 118 23257 23265
intro 23266
spec 110 1 2463
mp 3 23268 7072
intro 23269
gen 23270
mp 113 23267 23271
intro 23272
= 19568 1
spec 105 0 2463
mp 23274 23275 19572
intro 23276
gen 23277
mp 108 23273 23278
intro 23279
* 1 0
= 23281 0
spec 100 0 2463
mul0 1
law 23284
mp 23282 23283 23285
intro 23286
gen 23287
mp 103 23280 23288
intro 23289
spec 95 1 2463
mp 56 23291 17612
intro 23292
gen 23293
mp 98 23290 23294
intro 23295
spec 90 51 2463
mp 53 23297 17141
intro 23298
gen 23299
mp 93 23296 23300
intro 23301
* 69 208
* 17 236
= 23303 23304
imp 84 23305
all 23306
* 59 0
* 5 23281
= 23308 23309
ind 84
* 69 0
= 23312 1
= 2846 70
= 1 7661
refl 23281
law 23316
subst 23315 23281 0 23285 23317
refl 7661
law 23319
subst 23314 0 23281 23318 23320
= 1 2846
mul0 5
law 23323
subst 23322 7661 0 23324 23320
subst 2824 7661 23309 23321 23325
mul0 59
law 23327
subst 23313 0 23309 23326 23328
mp 23310 23311 23329
* 436 6
= 23331 1
+ 82 69
* 436 5
+ 23334 436
= 23335 1
+ 83 69
+ 20221 436
= 23338 1
+ 59 5
* 17 23340
+ 69 17
* 127 23342
= 23343 341
= 1 22077
mulS 5 1
law 23346
refl 236
law 23348
subst 23345 236 23340 23347 23349
refl 23341
law 23351
subst 23344 23340 236 23350 23352
= 1 23343
* 127 1645
+ 20221 341
= 23355 23356
spec 17890 59 17891
spec 23357 5 23358
subst 23354 23341 23337 23359 23352
subst 23339 23341 23304 23353 23360
= 23335 19330
refl 23333
law 23363
subst 23362 82 83 2463 23364
subst 23336 23337 23304 23361 23365
mulS 69 1
law 23367
subst 23332 23333 23304 23366 23368
intro 23369
gen 23370
mp 23307 23330 23371
gen 23372
gen 23373
mp 87 23302 23374
intro 23375
* 2196 5
= 23377 1
* 1 18
* 5 2196
= 23380 1
+ 1379 64
+ 2611 2445
= 23383 1
+ 70 64
+ 163 2445
= 23386 2784
spec 66 1 2463
spec 65 5 23388
refl 23385
law 23390
subst 23387 64 59 23389 23391
= 23383 22156
spec 65 17 23388
refl 23382
law 23395
subst 23393 1379 70 23394 23396
subst 23384 23385 77 23392 23397
* 5 128
+ 2611 59
= 23399 23400
spec 73 17 17133
spec 23401 5 23402
subst 23381 23382 77 23398 23403
* 2196 1
* 1 2196
= 23405 23406
spec 66 18 2463
spec 23407 1 23408
subst 23378 23379 77 23404 23409
gen 23410
gen 23411
gen 23412
mp 81 23376 23413
intro 23414
* 17 22281
+ 69 235
= 23416 23417
imp 72 23418
all 23419
* 5 19568
+ 59 7661
= 23421 23422
ind 72
* 17 8104
= 23425 1
= 69 1
+ 59 0
+ 69 0
= 23429 1645
refl 23428
law 23431
subst 23430 0 7661 23325 23432
= 1 23429
add0 59
law 23435
subst 23434 23428 59 23436 23432
subst 23427 23428 23422 23433 23437
= 23425 70
refl 23421
law 23440
subst 23439 19568 1 19572 23441
subst 23426 59 23422 23438 23442
mp 23423 23424 23443
* 127 22296
= 23445 1
* 17 9
* 127 22294
= 23448 1
+ 68 17
* 127 18
+ 23451 127
= 23452 1
+ 71 17
+ 436 163
+ 23455 127
= 23456 1
+ 70 17
+ 69 23458
+ 163 127
+ 436 23460
= 23461 1839
mulS 17 1
law 23463
subst 21998 235 23458 23464 22000
refl 23459
law 23466
subst 23462 23458 235 23465 23467
+ 23455 1
+ 436 2784
= 23469 23470
+ 7123 1
+ 1870 8
= 23472 23473
all 23474
spec 23 69 2463
spec 23475 70 23476
spec 23471 17 23477
subst 23457 23459 23417 23468 23478
= 23452 8599
refl 23450
law 23481
subst 23480 68 71 2463 23482
subst 23453 23454 23417 23479 23483
mulS 17 8
law 23485
subst 23449 23450 23417 23484 23486
= 23445 341
refl 23416
law 23489
subst 23488 22281 9 22299 23490
subst 23446 23447 23417 23487 23491
intro 23492
gen 23493
mp 23420 23444 23494
gen 23495
gen 23496
mp 75 23415 23497
intro 23498
= 236 21073
imp 65 23500
all 23501
= 23281 48
ind 65
= 7661 1
subst 2769 48 0 2767 2771
subst 23505 0 48 23506 23285
mp 23503 23504 23507
= 22077 1
= 23342 1
+ 64 5
* 6 17
= 1 23512
spec 62 1 2463
spec 61 5 23514
refl 21073
law 23516
subst 23513 21073 23511 23515 23517
= 23342 42
refl 23340
law 23520
subst 23519 59 64 2463 23521
subst 23510 23511 21073 23518 23522
subst 23509 23340 21073 23523 23347
intro 23524
gen 23525
mp 23502 23508 23526
gen 23527
mp 67 23499 23528
intro 23529
* 6 208
+ 236 208
= 23531 23532
imp 61 23533
all 23534
+ 23281 0
= 21191 23536
ind 61
= 21195 1
+ 7661 0
= 1 23540
add0 23281
law 23542
refl 23536
law 23544
subst 23541 23536 23281 23543 23545
subst 2824 23281 23536 23546 23318
subst 23539 0 23536 23547 21199
mp 23537 23538 23548
* 183 6
= 23550 1
+ 7413 183
= 23552 1
+ 60 6
+ 69 5
+ 23555 183
= 23556 1
+ 60 5
s 23558
+ 23555 17
s 23560
= 23561 1
+ 23340 1
s 23563
+ 23342 5
s 23565
= 23566 1
+ 23340 208
+ 23342 6
= 23569 22516
refl 23568
law 23571
subst 23570 23340 236 23350 23572
= 1 23569
addS 23340 1
law 23575
subst 23574 23568 23564 23576 23572
subst 23567 23568 23532 23573 23577
= 23561 208
+ 23555 1
+ 1645 5
= 23580 23581
+ 532 1
+ 1839 5
= 23583 23584
all 23585
spec 29 59 2463
spec 23586 1 23587
spec 23582 5 23588
refl 23559
law 23590
subst 23579 23558 23563 23589 23591
subst 23562 23564 23532 23578 23592
addS 60 5
law 23594
subst 23557 23559 23532 23593 23595
= 23552 22520
subst 23597 58 60 2463 21319
subst 23553 23554 23532 23596 23598
mulS 6 1
law 23600
subst 23551 21317 23532 23599 23601
intro 23602
gen 23603
mp 23535 23549 23604
gen 23605
mp 63 23530 23606
intro 23607
* 51 208
= 23609 208
imp 56 23610
all 23611
* 51 0
= 23613 0
ind 56
mul0 51
law 23616
mp 23614 23615 23617
* 51 6
= 23619 1
+ 55 51
+ 248 51
= 23622 1
+ 55 0
s 23624
+ 248 0
s 23626
= 23627 1
s 55
= 249 208
refl 23629
law 23631
subst 23630 55 1 2463 23632
= 23627 208
add0 55
law 23635
refl 23625
law 23637
subst 23634 23624 55 23636 23638
subst 23628 23629 208 23633 23639
addS 55 0
law 23641
subst 23623 23625 208 23640 23642
mulS 51 1
law 23644
subst 23620 23621 208 23643 23645
intro 23646
gen 23647
mp 23612 23618 23648
mp 57 23608 23649
intro 23650
= 17081 1
+ 23281 1
+ 7661 5
= 23654 1
= 23654 13
refl 23653
law 23657
subst 23656 23281 0 23285 23658
subst 23655 2 1 7072 23659
mulS 1 0
law 23661
subst 23652 23653 1 23660 23662
gen 23663
mp 54 23651 23664
intro 23665
* 0 208
= 23667 0
imp 49 23668
all 23669
* 0 0
= 23671 0
ind 49
mul0 0
law 23674
mp 23672 23673 23675
* 0 6
= 23677 1
+ 48 0
+ 2768 0
= 23680 1
add0 48
law 23682
subst 23681 48 0 2463 23683
mulS 0 1
law 23685
subst 23678 23679 0 23684 23686
intro 23687
gen 23688
mp 23670 23676 23689
mp 50 23666 23690
intro 23691
= 128 25
imp 23693 2899
= 143 8
imp 23695 7142
all 23696
spec 40 17 2463
spec 23697 5 23698
spec 23694 1 23699
= 150 1
= 8564 1
spec 14 5 19564
subst 23702 13 8 23703 2463
subst 23701 42 8 23704 8602
mp 36 23700 23705
intro 23706
gen 23707
gen 23708
gen 23709
mp 47 23692 23710
intro 23711
+ 17 208
= 23713 22281
imp 23714 37
imp 38 23715
all 23716
= 8104 19568
imp 23718 119
ind 38
subst 23249 19568 1 19572 2463
subst 1885 8104 1 23721 22532
intro 23722
mp 23719 23720 23723
= 22568 9
inj 25 8
law 23726
+ 127 6
= 23728 1
subst 23729 22281 9 22299 2463
= 1 23728
addS 17 1
law 23732
refl 23713
law 23734
subst 23731 23713 22568 23733 23735
subst 22571 23713 9 23730 23736
mp 23725 23727 23737
mp 36 2463 23738
intro 23739
intro 23740
gen 23741
mp 23717 23724 23742
gen 23743
gen 23744
mp 41 23712 23745
intro 23746
+ 127 18
= 23748 1
+ 2196 5
= 23750 1
+ 9010 1
+ 9133 1
= 23753 17742
spec 16989 17 16990
spec 23754 1 23755
= 23750 13
spec 8600 5 8601
refl 19
law 23759
subst 23757 18 9010 23758 23760
subst 23751 23752 31 23756 23761
= 1 23750
+ 2196 1
= 23764 17741
spec 12149 5 12150
spec 23765 1 23766
subst 23763 19 20 23767 23760
subst 23749 19 31 23762 23768
gen 23769
gen 23770
gen 23771
mp 35 23747 23772
intro 23773
+ 17 13
+ 150 17
= 1 23776
spec 12149 1 12150
spec 16988 5 23778
refl 26
law 23780
subst 23777 26 23775 23779 23781
= 23748 128
refl 20
law 23784
subst 23783 8 13 9036 23785
subst 23749 23775 26 23782 23786
subst 23751 20 26 23787 23767
gen 23788
gen 23789
gen 23790
mp 30 23774 23791
intro 23792
+ 18 208
+ 17 22281
= 23794 23795
imp 21 23796
all 23797
+ 8 0
+ 5 19568
= 23799 23800
ind 21
+ 18 0
= 23803 1
= 18 25
= 1 8104
refl 19568
law 23807
subst 23806 19568 1 19572 23808
refl 8
law 23810
subst 23805 1 19568 23809 23811
add0 8
law 23813
subst 23804 8 23800 23812 23814
mp 23801 23802 23815
+ 2196 6
= 23817 1
s 19
s 23750
= 23820 1
s 20
s 23748
= 23823 1
+ 17 9
+ 127 22294
= 23826 128
refl 23825
law 23828
subst 23827 9 22281 22302 23829
= 1 23826
addS 17 8
law 23832
subst 23831 23825 23822 23833 23829
subst 23824 23825 23795 23830 23834
= 23820 208
refl 23819
law 23837
subst 23836 19 20 2463 23838
subst 23821 23822 23795 23835 23839
addS 18 1
law 23841
subst 23818 23819 23795 23840 23842
intro 23843
gen 23844
mp 23798 23816 23845
gen 23846
gen 23847
mp 24 23793 23848
intro 23849
= 22281 19513
imp 14 23851
all 23852
= 19568 2
ind 14
= 1 9074
refl 2
law 23857
subst 23856 2 1 7072 23858
subst 23247 1 2 23859 19572
mp 23854 23855 23860
s 13
= 1 19516
spec 11 1 2463
spec 10 5 23864
subst 23863 19513 23862 23865 19584
= 22294 208
refl 9
law 23868
subst 23867 8 13 2463 23869
subst 22295 23862 19513 23866 23870
subst 22528 9 19513 23871 22299
intro 23872
gen 23873
mp 23853 23861 23874
gen 23875
mp 16 23850 23876
intro 23877
+ 6 208
s 22281
= 23879 23880
imp 10 23881
all 23882
+ 208 0
= 23884 19569
ind 10
+ 6 0
= 23887 1
subst 22472 1 19568 23809 22491
add0 208
law 23890
subst 23888 208 19569 23889 23891
mp 23885 23886 23892
+ 183 6
= 23894 1
s 7
s 19519
= 23897 1
s 9
s 22294
= 23900 208
refl 23899
law 23902
subst 23901 9 22281 22302 23903
= 23897 208
refl 23896
law 23906
subst 23905 7 9 2463 23907
subst 23898 23899 23880 23904 23908
addS 6 1
law 23910
subst 23895 23896 23880 23909 23911
intro 23912
gen 23913
mp 23883 23893 23914
gen 23915
mp 12 23878 23916
intro 23917
+ 0 208
= 23919 208
imp 3 23920
all 23921
+ 0 0
= 23923 0
ind 3
add0 0
law 23926
mp 23924 23925 23927
+ 0 6
= 23929 1
s 2
s 9074
= 23932 208
refl 23931
law 23934
subst 23933 2 1 2463 23935
addS 0 1
law 23937
subst 23930 23931 208 23936 23938
intro 23939
gen 23940
mp 23922 23928 23941
mp 4 23918 23942"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 * n2) = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n4 + n5)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (((n0 * n3) = (n2 * n1)) → (((n0 = n2) → ((n1 = n3) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 * n2) = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 * n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n3 = (n4 + n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → (((n0 * n3) = (n2 * n1)) → ((n0 = n2) ∧ (n1 = n3))))))))))))) :=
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
