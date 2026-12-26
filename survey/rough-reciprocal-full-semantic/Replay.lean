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
v n11
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
v n12
* 2 87
+ 93 82
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
v n10
s 102
+ 103 2
v n13
s 105
* 106 85
s 107
= 104 108
imp 109 10
all 110
imp 111 10
* 2 108
+ 113 102
= 92 114
imp 115 10
all 116
imp 117 10
imp 118 10
imp 112 119
imp 120 10
v n16
= 3 122
imp 123 10
all 124
imp 125 10
v n14
* 1 127
s 128
= 25 129
imp 130 10
all 131
imp 132 10
v n15
* 2 129
+ 135 14
= 134 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 133 141
imp 142 10
s 1
* 144 127
s 145
= 32 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 6
= 134 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
v n18
+ 160 2
= 161 6
imp 162 10
all 163
imp 164 10
s 83
+ 166 2
= 167 6
imp 168 10
all 169
imp 170 10
* 6 2
= 172 14
imp 173 10
all 174
imp 175 10
= 2 83
imp 177 10
= 2 6
imp 178 179
imp 176 180
all 181
imp 182 10
imp 171 183
imp 184 10
imp 185 10
imp 165 186
imp 187 10
= 172 5
imp 189 10
all 190
imp 191 10
imp 192 10
imp 188 193
imp 194 10
imp 195 10
all 196
imp 197 10
= 2 31
imp 198 199
imp 198 10
imp 201 179
imp 202 10
imp 200 203
imp 204 10
imp 159 205
imp 143 206
imp 126 207
all 208
all 209
all 210
imp 211 10
imp 121 212
imp 213 10
imp 214 10
imp 101 215
imp 216 10
s 33
+ 218 2
* 106 40
s 220
= 219 221
imp 222 10
all 223
imp 224 10
v n9
* 2 221
+ 227 33
= 226 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 225 233
imp 234 10
+ 14 2
= 236 134
imp 237 10
all 238
imp 239 10
* 24 102
s 241
= 32 242
imp 243 10
all 244
imp 245 10
* 2 242
+ 247 6
= 85 248
imp 249 10
all 250
imp 251 10
imp 252 10
imp 246 253
imp 254 10
* 83 6
s 256
= 84 257
imp 258 10
all 259
imp 260 10
* 2 257
+ 262 82
= 14 263
imp 264 10
all 265
imp 266 10
imp 267 10
imp 261 268
imp 269 10
v n17
s 271
s 272
* 273 6
s 274
= 3 275
imp 276 10
all 277
imp 278 10
* 2 275
+ 280 0
= 14 281
imp 282 10
all 283
imp 284 10
imp 285 10
imp 279 286
imp 287 10
v n20
s 289
= 3 290
imp 291 10
all 292
imp 293 10
* 1 4
s 295
= 25 296
imp 297 10
all 298
imp 299 10
v n5
* 2 296
+ 302 14
= 301 303
imp 304 10
all 305
imp 306 10
imp 307 10
imp 300 308
imp 309 10
* 144 4
s 311
= 32 312
imp 313 10
all 314
imp 315 10
* 2 312
+ 317 6
= 301 318
imp 319 10
all 320
imp 321 10
imp 322 10
imp 316 323
imp 324 10
v n21
+ 326 2
= 327 0
imp 328 10
all 329
imp 330 10
= 167 0
imp 332 10
all 333
imp 334 10
= 172 4
imp 336 10
all 337
imp 338 10
= 2 0
imp 178 340
imp 339 341
all 342
imp 343 10
imp 335 344
imp 345 10
imp 346 10
imp 331 347
imp 348 10
= 0 82
= 2 82
imp 350 351
= 84 4
imp 353 10
all 354
imp 355 10
= 32 301
imp 357 10
all 358
imp 359 10
* 4 6
+ 361 2
= 362 40
imp 363 10
imp 360 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 356 369
imp 370 10
imp 352 371
imp 372 10
= 6 236
imp 374 10
imp 373 375
imp 376 10
imp 377 10
all 378
imp 379 10
imp 349 380
imp 349 10
imp 382 179
imp 383 10
imp 381 384
imp 385 10
imp 325 386
imp 310 387
imp 294 388
all 389
all 390
all 391
imp 392 10
imp 288 393
imp 394 10
imp 395 10
imp 270 396
imp 397 10
imp 398 10
all 399
imp 400 10
imp 401 10
all 402
imp 403 10
imp 255 404
imp 240 405
all 406
all 407
imp 408 10
imp 235 409
imp 410 10
* 83 301
s 412
= 167 413
imp 414 10
all 415
imp 416 10
* 2 413
+ 418 83
= 26 419
imp 420 10
all 421
imp 422 10
imp 423 10
imp 417 424
imp 425 10
* 83 0
s 427
= 84 428
imp 429 10
all 430
imp 431 10
* 2 428
+ 433 82
= 4 434
imp 435 10
all 436
imp 437 10
imp 438 10
imp 432 439
imp 440 10
s 106
* 442 301
s 443
= 25 444
imp 445 10
all 446
imp 447 10
* 2 444
+ 449 14
= 26 450
imp 451 10
all 452
imp 453 10
imp 454 10
imp 448 455
imp 456 10
* 442 0
s 458
= 32 459
imp 460 10
all 461
imp 462 10
* 2 459
+ 464 6
= 4 465
imp 466 10
all 467
imp 468 10
imp 469 10
imp 463 470
imp 471 10
s 301
+ 473 2
s 160
= 474 475
imp 476 10
all 477
imp 478 10
+ 5 2
* 473 102
s 481
= 480 482
imp 483 10
all 484
imp 485 10
* 2 482
+ 487 4
= 85 488
imp 489 10
all 490
imp 491 10
imp 492 10
imp 486 493
imp 494 10
* 473 40
s 496
= 3 497
imp 498 10
all 499
imp 500 10
* 2 497
+ 502 0
= 226 503
imp 504 10
all 505
imp 506 10
imp 507 10
imp 501 508
imp 509 10
s 473
* 511 102
s 512
= 25 513
imp 514 10
all 515
imp 516 10
* 2 513
+ 518 14
= 85 519
imp 520 10
all 521
imp 522 10
imp 523 10
imp 517 524
imp 525 10
* 511 40
s 527
= 32 528
imp 529 10
all 530
imp 531 10
* 2 528
+ 533 6
= 226 534
imp 535 10
all 536
imp 537 10
imp 538 10
imp 532 539
imp 540 10
v n19
+ 542 2
= 543 301
imp 544 10
all 545
imp 546 10
= 167 301
imp 548 10
all 549
imp 550 10
= 172 26
imp 552 10
all 553
imp 554 10
= 2 301
imp 178 556
imp 555 557
all 558
imp 559 10
imp 551 560
imp 561 10
imp 562 10
imp 547 563
imp 564 10
* 4 0
= 6 566
* 4 14
+ 0 568
= 2 569
imp 570 10
imp 567 571
imp 572 10
imp 565 573
imp 565 10
= 6 0
= 2 14
imp 577 10
imp 576 578
imp 579 10
imp 575 580
imp 581 10
imp 574 582
imp 583 10
imp 541 584
imp 526 585
imp 510 586
imp 495 587
imp 479 588
all 589
all 590
all 591
all 592
all 593
imp 594 10
imp 472 595
imp 596 10
imp 597 10
imp 457 598
imp 599 10
imp 600 10
imp 441 601
imp 602 10
imp 603 10
imp 426 604
imp 605 10
* 102 14
+ 607 2
* 105 6
= 608 609
imp 610 10
all 611
imp 612 10
imp 606 613
imp 411 614
imp 217 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
imp 630 10
imp 81 631
imp 632 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
= 567 117
imp 722 89
all 723
imp 724 89
s 138
+ 726 1
= 727 140
imp 728 89
all 729
imp 730 89
imp 113 731
imp 725 732
all 733
all 734
all 735
all 736
* 51 524
s 738
= 221 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 0
= 695 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
* 51 369
s 753
= 221 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 0
= 517 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
* 566 524
s 768
= 670 769
imp 770 89
all 771
imp 772 89
* 1 769
+ 774 117
= 695 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 773 780
imp 781 89
* 566 369
s 783
= 174 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 17
= 517 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
+ 568 1
v n9
= 798 799
imp 800 89
all 801
imp 802 89
v n12
* 568 804
s 805
= 567 806
imp 807 89
all 808
imp 809 89
v n13
* 1 806
+ 812 132
= 811 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 810 818
imp 819 89
v n10
* 568 821
s 822
= 670 823
imp 824 89
all 825
imp 826 89
v n11
* 1 823
+ 829 117
= 828 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 827 835
imp 836 89
s 568
* 838 804
s 839
= 174 840
imp 841 89
all 842
imp 843 89
* 1 840
+ 845 17
= 811 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 844 851
imp 852 89
* 838 821
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 828 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
= 117 480
= 17 133
= 517 524
imp 871 191
imp 872 89
imp 113 873
imp 874 89
imp 875 89
imp 870 876
imp 877 89
imp 878 89
imp 869 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 868 887
imp 853 888
imp 837 889
imp 820 890
imp 803 891
all 892
all 893
all 894
all 895
all 896
= 7 132
imp 898 89
all 899
imp 900 89
= 670 17
imp 902 89
all 903
imp 904 89
imp 901 905
imp 906 89
imp 122 907
imp 908 89
imp 897 909
imp 797 910
imp 782 911
imp 767 912
imp 752 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
all 921
= 670 369
imp 923 89
all 924
imp 925 89
* 132 117
+ 927 17
= 928 369
imp 929 89
imp 926 930
imp 931 89
= 7 369
imp 933 89
all 934
imp 935 89
* 132 5
+ 937 1
= 938 369
imp 939 89
imp 936 940
imp 941 89
= 117 5
= 17 1
imp 944 89
imp 943 945
imp 946 89
imp 942 947
imp 932 948
all 949
all 950
all 951
all 952
all 953
all 954
= 17 0
= 5 0
imp 956 957
+ 353 1
= 959 132
imp 960 89
imp 901 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 498 966
imp 967 89
imp 958 968
imp 969 89
imp 956 196
+ 153 1
= 972 132
imp 973 89
imp 901 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 498 979
imp 980 89
imp 971 981
imp 982 89
imp 983 109
imp 970 984
all 985
all 986
all 987
all 988
= 8 0
imp 990 89
all 991
imp 992 89
imp 993 196
all 994
= 243 18
imp 996 89
all 997
imp 998 89
= 243 5
imp 1000 89
all 1001
imp 1002 89
imp 999 1003
imp 247 1004
all 1005
all 1006
all 1007
imp 999 247
imp 1003 1009
all 1010
all 1011
all 1012
+ 17 153
+ 0 243
= 1014 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 70 5
imp 1023 89
all 1024
imp 1025 89
imp 1022 1026
all 1027
all 1028
+ 117 937
* 132 1
+ 17 1031
= 1030 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
+ 17 937
+ 117 1031
= 1040 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1039 1048
all 1049
all 1050
all 1051
+ 69 1
= 1053 117
imp 1054 89
imp 428 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 234 1063
all 1064
all 1065
imp 1057 970
all 1067
all 1068
all 1069
all 1070
imp 957 196
imp 230 1060
imp 1073 89
imp 1072 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
all 1079
all 1080
= 1 117
imp 956 1082
+ 243 5
= 1084 132
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 428 1089
imp 1090 89
imp 498 1091
imp 1092 89
imp 1083 1093
imp 1094 89
imp 1095 1057
imp 970 1096
imp 498 1097
all 1098
all 1099
all 1100
all 1101
imp 1095 1054
imp 970 1103
all 1104
all 1105
all 1106
all 1107
= 1 17
imp 957 1109
+ 70 5
= 1111 117
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 384 1116
imp 1117 89
imp 230 1118
imp 1119 89
imp 1110 1120
imp 1121 89
+ 132 243
= 1014 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1122 1130
all 1131
all 1132
all 1133
imp 1057 1095
all 1135
all 1136
all 1137
all 1138
imp 1122 89
all 1140
imp 1141 89
all 1142
all 1143
imp 197 113
imp 1026 1145
all 1146
all 1147
+ 17 132
* 369 5
+ 1149 1150
+ 17 117
* 369 1
+ 1152 1153
= 1151 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
+ 132 1150
+ 117 1153
= 1162 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1161 1170
all 1171
all 1172
all 1173
all 1174
imp 1170 1161
all 1176
all 1177
all 1178
all 1179
imp 1026 1022
all 1181
all 1182
+ 117 17
+ 1184 1031
= 1030 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 1003
imp 1003 1192
imp 1194 89
imp 1193 1195
imp 1196 89
all 1197
all 1198
all 1199
+ 1152 1
= 1201 5
imp 1202 89
all 1203
imp 1204 89
imp 191 1205
imp 1039 1206
all 1207
all 1208
all 1209
+ 5 117
= 174 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 113
imp 1039 1216
all 1217
all 1218
all 1219
= 174 117
imp 1221 89
all 1222
imp 1223 89
imp 428 109
imp 1224 1225
imp 1039 1226
all 1227
all 1228
all 1229
+ 117 1150
+ 17 1153
= 1231 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
= 1162 1232
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1239 1246
imp 1170 1247
all 1248
all 1249
all 1250
all 1251
+ 17 243
= 1014 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
all 1260
all 1261
* 0 5
+ 117 1263
+ 17 48
= 1264 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 109
imp 109 1272
imp 1274 89
imp 1273 1275
imp 1276 89
all 1277
all 1278
= 132 0
= 5 117
imp 1280 1281
= 221 369
imp 1283 89
all 1284
imp 1285 89
+ 1153 17
= 1287 132
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 516 1292
imp 1293 89
imp 1286 1294
imp 1295 89
imp 1282 1296
imp 1297 89
imp 1280 1109
+ 1153 5
= 1300 117
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 936 1305
imp 1306 89
imp 1286 1307
imp 1308 89
imp 1299 1309
imp 1310 89
* 517 5
+ 369 1312
* 517 1
+ 132 1314
= 1313 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 109
imp 109 1322
imp 1324 89
imp 1323 1325
imp 1326 89
imp 1311 1327
imp 1298 1328
all 1329
all 1330
all 1331
all 1332
all 1333
imp 956 1281
+ 243 17
= 1336 132
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1224 1341
imp 1342 89
imp 498 1343
imp 1344 89
imp 1335 1345
imp 1346 89
imp 1095 109
imp 1347 1348
all 1349
all 1350
all 1351
all 1352
= 1111 0
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 384 1358
imp 1359 89
imp 230 1360
imp 1361 89
imp 1072 1362
imp 1363 89
imp 1364 196
all 1365
all 1366
= 70 117
imp 1368 89
all 1369
imp 1370 89
imp 196 1371
imp 1371 196
imp 1373 89
imp 1372 1374
imp 1375 89
imp 1122 1376
all 1377
all 1378
all 1379
= 48 5
imp 1381 89
all 1382
imp 1383 89
imp 1384 196
all 1385
= 243 566
imp 1387 89
all 1388
imp 1389 89
= 1 6
imp 1390 1391
imp 1390 89
= 1 5
imp 1393 1394
imp 1395 89
imp 1392 1396
imp 1397 89
= 972 566
imp 1399 89
imp 901 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 498 1405
imp 1406 89
imp 971 1407
imp 1408 89
imp 1398 1409
imp 970 1410
all 1411
all 1412
all 1413
all 1414
imp 1409 1398
imp 970 1416
all 1417
all 1418
all 1419
all 1420
* 51 517
s 1422
= 221 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 0
= 524 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
s 695
* 1437 517
s 1438
= 798 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 369
= 524 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
= 670 828
imp 1453 89
all 1454
imp 1455 89
* 288 799
s 1457
= 174 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 17
= 821 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
s 288
* 1472 799
s 1473
= 7 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 5
= 821 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
+ 811 1
= 1488 117
imp 1489 89
all 1490
imp 1491 89
s 51
+ 1493 1
= 1494 117
imp 1495 89
all 1496
imp 1497 89
= 1 51
imp 1499 89
imp 1500 1082
imp 502 1501
all 1502
imp 1503 89
imp 1498 1504
imp 1505 89
imp 1506 89
imp 1492 1507
imp 1508 89
= 117 0
imp 1510 196
= 938 811
imp 1512 89
imp 936 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 364 1518
imp 1519 89
imp 1511 1520
imp 1521 89
= 5 25
imp 1523 89
imp 1522 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1509 1529
imp 1509 89
imp 1531 1394
imp 1532 89
imp 1530 1533
imp 1534 89
imp 1487 1535
imp 1471 1536
imp 1456 1537
all 1538
all 1539
all 1540
imp 1541 89
imp 1452 1542
imp 1543 89
imp 1544 89
imp 1436 1545
imp 1546 89
* 51 117
s 1548
= 221 1549
imp 1550 89
all 1551
imp 1552 89
* 1 1549
+ 1554 0
= 132 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1553 1560
imp 1561 89
* 1437 117
s 1563
= 174 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 17
= 132 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
* 288 517
s 1578
= 174 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 17
= 524 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
* 1472 517
s 1593
= 7 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 5
= 524 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
s 811
= 938 1608
imp 1609 89
imp 936 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 364 1615
imp 1616 89
imp 1511 1617
imp 1618 89
imp 1619 1524
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1509 1624
imp 1625 1533
imp 1626 89
imp 1607 1627
imp 1592 1628
imp 1456 1629
all 1630
all 1631
all 1632
imp 1633 89
imp 1577 1634
imp 1635 89
imp 1636 89
imp 1562 1637
imp 1638 89
= 7 695
imp 1640 89
all 1641
imp 1642 89
+ 821 1
= 1644 5
imp 1645 89
all 1646
imp 1647 89
= 1494 5
imp 1649 89
all 1650
imp 1651 89
imp 1500 1394
imp 273 1653
all 1654
imp 1655 89
imp 1652 1656
imp 1657 89
imp 1658 89
imp 1648 1659
imp 1660 89
s 799
= 59 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1643 1669
+ 369 1
= 1671 17
imp 1672 89
all 1673
imp 1674 89
= 798 17
imp 1676 89
all 1677
imp 1678 89
imp 1643 1679
imp 1680 89
imp 1675 1681
imp 1682 89
imp 1670 1683
imp 1639 1684
imp 1547 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
all 1695
= 670 132
imp 1697 89
all 1698
imp 1699 89
* 51 5
s 1701
= 221 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 0
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
s 517
s 1716
* 1717 5
s 1718
= 567 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 132
= 17 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
= 670 1662
imp 1733 89
all 1734
imp 1735 89
* 1472 132
s 1737
= 7 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 5
= 369 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
= 1644 117
imp 1752 89
all 1753
imp 1754 89
imp 1755 1507
imp 1756 89
= 938 799
imp 1758 89
imp 936 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 364 1764
imp 1765 89
imp 1511 1766
imp 1767 89
imp 1768 1524
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1757 1773
imp 1757 89
imp 1775 1394
imp 1776 89
imp 1774 1777
imp 1778 89
imp 1751 1779
imp 474 1780
imp 1736 1781
all 1782
all 1783
all 1784
imp 1785 89
imp 1732 1786
imp 1787 89
imp 1788 89
imp 1715 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
= 670 1719
imp 1798 89
all 1799
imp 1800 89
+ 1724 117
= 17 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
= 938 1662
imp 1810 89
imp 936 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 364 1816
imp 1817 89
imp 1511 1818
imp 1819 89
imp 1820 1524
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1757 1825
imp 1826 1777
imp 1827 89
imp 1751 1828
imp 474 1829
imp 1736 1830
all 1831
all 1832
all 1833
imp 1834 89
imp 1809 1835
imp 1836 89
imp 1837 89
imp 1715 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
+ 517 1
= 1847 5
imp 1848 89
all 1849
imp 1850 89
imp 1851 1659
imp 1852 89
= 59 566
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1853 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 191
imp 1864 89
imp 113 1865
imp 1866 89
imp 1846 1867
imp 1797 1868
imp 1700 1869
all 1870
all 1871
all 1872
all 1873
all 1874
s 524
* 1876 369
s 1877
= 567 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 132
= 517 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
= 670 821
imp 1892 89
all 1893
imp 1894 89
* 288 695
s 1896
= 174 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 17
= 799 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
* 1472 695
s 1911
= 7 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 5
= 799 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
+ 804 1
= 1926 5
imp 1927 89
all 1928
imp 1929 89
imp 1930 1659
imp 1931 89
imp 1932 1858
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 1391
imp 1937 89
imp 1939 1394
imp 1940 89
imp 1938 1941
imp 1942 89
imp 1925 1943
imp 1910 1944
imp 1895 1945
all 1946
all 1947
all 1948
imp 1949 89
imp 1891 1950
imp 1951 89
imp 1952 89
imp 767 1953
imp 1954 89
* 1876 17
s 1956
= 7 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 5
= 117 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
= 25 799
imp 1971 89
all 1972
imp 1973 89
= 369 648
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 646 1979
imp 1980 89
s 828
s 1982
* 1983 5
s 1984
= 670 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 117
= 17 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
v n14
s 1999
= 670 2000
imp 2001 89
all 2002
imp 2003 89
v n15
+ 2005 1
= 2006 117
imp 2007 89
all 2008
imp 2009 89
imp 2010 1507
imp 2011 89
= 938 695
imp 2013 89
imp 936 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 364 2019
imp 2020 89
imp 1511 2021
imp 2022 89
imp 2023 1524
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2012 2028
imp 2012 89
imp 2030 1394
imp 2031 89
imp 2029 2032
imp 2033 89
imp 1751 2034
imp 474 2035
imp 2004 2036
all 2037
all 2038
all 2039
imp 2040 89
imp 1998 2041
imp 2042 89
imp 2043 89
imp 1715 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1981 2052
imp 1974 2053
all 2054
all 2055
imp 2056 89
imp 1970 2057
imp 2058 89
imp 2059 640
imp 1955 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
all 2067
all 2068
* 369 132
+ 2070 1
= 2071 517
imp 2072 89
all 2073
imp 2074 89
= 959 1312
imp 2076 89
all 2077
imp 2078 89
+ 132 117
* 369 17
* 2080 2081
+ 2082 1
+ 17 1150
* 517 2084
= 2083 2085
imp 2086 89
all 2087
imp 2088 89
imp 2079 2089
imp 2075 2090
all 2091
all 2092
all 2093
all 2094
all 2095
all 2096
all 1055
imp 2098 89
imp 1076 2099
all 2100
all 2101
all 2102
* 51 695
s 2104
= 221 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 0
= 799 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
+ 1876 1
s 821
s 2120
* 2121 695
s 2122
= 2119 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 524
= 799 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
= 670 1608
imp 2137 89
all 2138
imp 2139 89
* 288 828
s 2141
= 174 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 17
= 804 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
* 1472 828
s 2156
= 7 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 5
= 804 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
+ 1999 1
= 2171 117
imp 2172 89
all 2173
imp 2174 89
imp 2175 1507
imp 2176 89
= 938 1999
imp 2178 89
imp 936 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 364 2184
imp 2185 89
imp 1511 2186
imp 2187 89
imp 2188 1524
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2177 2193
imp 2177 89
imp 2195 1394
imp 2196 89
imp 2194 2197
imp 2198 89
imp 2170 2199
imp 2155 2200
imp 2140 2201
all 2202
all 2203
all 2204
imp 2205 89
imp 2136 2206
imp 2207 89
imp 2208 89
imp 2118 2209
imp 2210 89
= 1494 754
imp 2212 89
all 2213
imp 2214 89
+ 759 51
= 517 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2215 2221
imp 2222 89
* 2121 369
s 2224
= 174 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 17
= 517 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
* 2121 117
s 2239
= 7 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 5
= 132 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
s 2005
= 798 2254
imp 2255 89
all 2256
imp 2257 89
= 567 823
imp 2259 89
all 2260
imp 2261 89
+ 829 132
= 828 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
* 568 695
s 2271
= 670 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 117
= 799 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
= 174 855
imp 2286 89
all 2287
imp 2288 89
+ 860 17
= 828 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
* 838 695
s 2298
= 7 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 5
= 799 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
v n16
+ 2313 1
= 2314 369
imp 2315 89
all 2316
imp 2317 89
= 1494 369
imp 2319 89
all 2320
imp 2321 89
= 59 517
imp 2323 89
all 2324
imp 2325 89
= 1 369
imp 1500 2327
imp 2326 2328
all 2329
imp 2330 89
imp 2322 2331
imp 2332 89
imp 2333 89
imp 2318 2334
imp 2335 89
= 5 927
+ 117 151
= 1 2338
imp 2339 89
imp 2337 2340
imp 2341 89
imp 2336 2342
imp 2336 89
imp 1109 89
imp 1281 2345
imp 2346 89
imp 2344 2347
imp 2348 89
imp 2343 2349
imp 2350 89
imp 2312 2351
imp 2297 2352
imp 2285 2353
imp 2270 2354
imp 2258 2355
all 2356
all 2357
all 2358
all 2359
all 2360
imp 2361 89
imp 2253 2362
imp 2363 89
imp 2364 89
imp 2238 2365
imp 2366 89
imp 2367 89
imp 1562 2368
imp 2369 89
imp 2370 89
imp 2223 2371
imp 2372 89
* 524 17
+ 2374 1
* 821 5
= 2375 2376
imp 2377 89
all 2378
imp 2379 89
imp 2373 2380
imp 2211 2381
all 2382
all 2383
all 2384
all 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
* 51 828
s 2394
= 221 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 0
= 804 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
+ 2120 1
* 1608 828
s 2410
= 2409 2411
imp 2412 89
all 2413
imp 2414 89
* 1 2411
+ 2416 821
= 804 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2415 2422
imp 2423 89
= 670 2313
imp 2425 89
all 2426
imp 2427 89
* 288 1999
s 2429
= 174 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 17
= 2005 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
* 1472 1999
s 2444
= 7 2445
imp 2446 89
all 2447
imp 2448 89
* 1 2445
+ 2450 5
= 2005 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2449 2456
imp 2457 89
v n18
+ 2459 1
= 2460 5
imp 2461 89
all 2462
imp 2463 89
imp 2464 1659
imp 2465 89
imp 2466 1858
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 1391
imp 2471 89
imp 2473 1394
imp 2474 89
imp 2472 2475
imp 2476 89
imp 2458 2477
imp 2443 2478
imp 2428 2479
all 2480
all 2481
all 2482
imp 2483 89
imp 2424 2484
imp 2485 89
imp 2486 89
imp 2408 2487
imp 2488 89
* 1608 695
s 2490
= 2119 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 524
= 799 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
= 25 2005
imp 2505 89
all 2506
imp 2507 89
* 173 821
s 2509
= 7 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 5
= 828 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
v n17
s 2524
s 2525
* 2526 5
s 2527
= 670 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 117
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
v n20
s 2542
= 670 2543
imp 2544 89
all 2545
imp 2546 89
v n21
+ 2548 1
= 2549 117
imp 2550 89
all 2551
imp 2552 89
imp 2553 1507
imp 2554 89
imp 2555 2028
imp 2555 89
imp 2557 1394
imp 2558 89
imp 2556 2559
imp 2560 89
imp 1751 2561
imp 474 2562
imp 2547 2563
all 2564
all 2565
all 2566
imp 2567 89
imp 2541 2568
imp 2569 89
imp 2570 89
imp 1715 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2523 2579
imp 2508 2580
all 2581
all 2582
imp 2583 89
imp 2504 2584
imp 2585 89
s 1608
* 2587 369
s 2588
= 174 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 17
= 517 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
* 2587 117
s 2603
= 7 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 5
= 132 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
s 2459
= 798 2618
imp 2619 89
all 2620
imp 2621 89
v n19
+ 2623 1
= 2624 369
imp 2625 89
all 2626
imp 2627 89
imp 2628 2334
imp 2629 89
imp 2630 2342
imp 2630 89
imp 2632 2347
imp 2633 89
imp 2631 2634
imp 2635 89
imp 2312 2636
imp 2297 2637
imp 2285 2638
imp 2270 2639
imp 2622 2640
all 2641
all 2642
all 2643
all 2644
all 2645
imp 2646 89
imp 2617 2647
imp 2648 89
imp 2649 89
imp 2602 2650
imp 2651 89
imp 2652 89
imp 1562 2653
imp 2654 89
imp 2655 89
imp 2223 2656
imp 2657 89
* 821 17
+ 2659 1
* 811 5
= 2660 2661
imp 2662 89
all 2663
imp 2664 89
imp 2658 2665
imp 2586 2666
imp 2489 2667
all 2668
all 2669
all 2670
all 2671
all 2672
all 2673
all 2674
all 2675
all 2676
all 2677
all 2678
all 2679
all 2680
all 2681
hyp
mp 721 2683 2683
mp 2682 2684 2683
intro 2685
intro 2686
= 2375 2661
imp 2688 89
all 2689
imp 2690 89
= 2660 2374
imp 2692 89
all 2693
imp 2694 89
* 828 117
+ 2696 1
* 695 117
= 2697 2698
imp 2699 89
all 2700
imp 2701 89
+ 2698 1
= 2703 5
imp 2704 89
all 2705
imp 2706 89
= 2697 5
imp 2708 89
all 2709
imp 2710 89
imp 2707 2711
imp 2702 2712
* 804 1
* 804 132
+ 2715 1
= 2716 17
imp 2717 89
all 2718
imp 2719 89
= 2716 5
imp 2721 89
all 2722
imp 2723 89
imp 113 2724
imp 2720 2725
all 2726
* 799 5
spec 130 2728 2683
spec 2727 1312 2729
spec 2713 2714 2730
= 25 17
imp 2732 89
all 2733
imp 2734 89
= 1644 524
imp 2736 89
all 2737
imp 2738 89
+ 828 1
= 2740 695
imp 2741 89
all 2742
imp 2743 89
* 695 5
= 2697 2745
imp 2746 89
all 2747
imp 2748 89
imp 126 2749
imp 2744 2750
= 1926 799
imp 2752 89
all 2753
imp 2754 89
* 804 17
+ 2756 1
= 2757 2728
imp 2758 89
all 2759
imp 2760 89
imp 113 2761
imp 2755 2762
all 2763
* 811 17
+ 2765 1
= 2766 153
imp 2767 89
all 2768
imp 2769 89
imp 113 2770
imp 1492 2771
all 2772
all 2773
spec 162 799 2683
spec 2774 517 2775
spec 2764 5 2776
spec 2751 5 2777
* 51 804
s 2779
= 221 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 0
= 811 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
+ 1982 1
* 2000 804
s 2795
= 2794 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 828
= 811 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
= 670 2524
imp 2810 89
all 2811
imp 2812 89
* 288 2005
s 2814
= 174 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 17
= 2313 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
* 1472 2005
s 2829
= 7 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 5
= 2313 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
= 2624 5
imp 2844 89
all 2845
imp 2846 89
imp 2847 1659
imp 2848 89
imp 2849 1858
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 1391
imp 2854 89
imp 2856 1394
imp 2857 89
imp 2855 2858
imp 2859 89
imp 2843 2860
imp 2828 2861
imp 2813 2862
all 2863
all 2864
all 2865
imp 2866 89
imp 2809 2867
imp 2868 89
imp 2869 89
imp 2793 2870
imp 2871 89
* 2000 799
s 2873
= 7 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 5
= 821 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
= 25 2313
imp 2888 89
all 2889
imp 2890 89
* 173 828
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 804 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
s 2618
* 2907 5
s 2908
= 670 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 117
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
s 2548
= 670 2923
imp 2924 89
all 2925
imp 2926 89
v n22
+ 2928 1
= 2929 117
imp 2930 89
all 2931
imp 2932 89
imp 2933 1507
imp 2934 89
imp 2935 2028
imp 2935 89
imp 2937 1394
imp 2938 89
imp 2936 2939
imp 2940 89
imp 1751 2941
imp 474 2942
imp 2927 2943
all 2944
all 2945
all 2946
imp 2947 89
imp 2922 2948
imp 2949 89
imp 2950 89
imp 1715 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2906 2959
imp 2891 2960
all 2961
all 2962
imp 2963 89
imp 2887 2964
imp 2965 89
= 2740 5
imp 2967 89
all 2968
imp 2969 89
imp 2966 2970
imp 2872 2971
* 51 811
s 2973
= 221 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 0
= 1999 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
s 804
+ 2988 1
* 2254 811
s 2990
= 2989 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 804
= 1999 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
= 670 2459
imp 3005 89
all 3006
imp 3007 89
* 288 2313
s 3009
= 174 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 17
= 2524 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
* 1472 2313
s 3024
= 7 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 5
= 2524 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
+ 2542 1
= 3039 5
imp 3040 89
all 3041
imp 3042 89
imp 3043 1659
imp 3044 89
imp 3045 1858
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 1391
imp 3050 89
imp 3052 1394
imp 3053 89
imp 3051 3054
imp 3055 89
imp 3038 3056
imp 3023 3057
imp 3008 3058
all 3059
all 3060
all 3061
imp 3062 89
imp 3004 3063
imp 3064 89
imp 3065 89
imp 2987 3066
imp 3067 89
* 2254 17
s 3069
= 7 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 5
= 828 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
= 25 2524
imp 3084 89
all 3085
imp 3086 89
= 811 648
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 646 3092
imp 3093 89
s 2623
s 3095
* 3096 5
s 3097
= 670 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 117
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
s 2928
= 670 3112
imp 3113 89
all 3114
imp 3115 89
v n23
+ 3117 1
= 3118 117
imp 3119 89
all 3120
imp 3121 89
imp 3122 1507
imp 3123 89
imp 3124 2028
imp 3124 89
imp 3126 1394
imp 3127 89
imp 3125 3128
imp 3129 89
imp 1751 3130
imp 474 3131
imp 3116 3132
all 3133
all 3134
all 3135
imp 3136 89
imp 3111 3137
imp 3138 89
imp 3139 89
imp 1715 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3094 3148
imp 3087 3149
all 3150
all 3151
imp 3152 89
imp 3083 3153
imp 3154 89
imp 3155 1930
imp 3068 3156
all 3157
* 51 1999
s 3159
= 221 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 0
= 2005 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
+ 1608 1
s 2313
* 3175 1999
s 3176
= 3174 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 811
= 2005 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
= 670 2623
imp 3191 89
all 3192
imp 3193 89
* 288 2524
s 3195
= 174 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 17
= 2459 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
* 1472 2524
s 3210
= 7 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 5
= 2459 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
= 2549 5
imp 3225 89
all 3226
imp 3227 89
imp 3228 1659
imp 3229 89
imp 3230 1858
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 1391
imp 3235 89
imp 3237 1394
imp 3238 89
imp 3236 3239
imp 3240 89
imp 3224 3241
imp 3209 3242
imp 3194 3243
all 3244
all 3245
all 3246
imp 3247 89
imp 3190 3248
imp 3249 89
imp 3250 89
imp 3173 3251
imp 3252 89
* 3175 17
s 3254
= 7 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 5
= 117 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
= 25 2459
imp 3269 89
all 3270
imp 3271 89
s 2543
* 3273 5
s 3274
= 670 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 117
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
s 3117
= 670 3289
imp 3290 89
all 3291
imp 3292 89
v n24
+ 3294 1
= 3295 117
imp 3296 89
all 3297
imp 3298 89
imp 3299 1507
imp 3300 89
imp 3301 2028
imp 3301 89
imp 3303 1394
imp 3304 89
imp 3302 3305
imp 3306 89
imp 1751 3307
imp 474 3308
imp 3293 3309
all 3310
all 3311
all 3312
imp 3313 89
imp 3288 3314
imp 3315 89
imp 3316 89
imp 1715 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 1981 3325
imp 3272 3326
all 3327
all 3328
imp 3329 89
imp 3268 3330
imp 3331 89
= 1488 5
imp 3333 89
all 3334
imp 3335 89
imp 3332 3336
imp 3253 3337
all 3338
all 3339
* 51 2005
s 3341
= 221 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 0
= 2313 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
* 2525 2005
s 3356
= 567 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 132
= 2313 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
= 670 2542
imp 3371 89
all 3372
imp 3373 89
* 288 2459
s 3375
= 174 3376
imp 3377 89
all 3378
imp 3379 89
* 1 3376
+ 3381 17
= 2623 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
* 1472 2459
s 3390
= 7 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 5
= 2623 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
= 2929 5
imp 3405 89
all 3406
imp 3407 89
imp 3408 1659
imp 3409 89
imp 3410 1858
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 1391
imp 3415 89
imp 3417 1394
imp 3418 89
imp 3416 3419
imp 3420 89
imp 3404 3421
imp 3389 3422
imp 3374 3423
all 3424
all 3425
all 3426
imp 3427 89
imp 3370 3428
imp 3429 89
imp 3430 89
imp 3355 3431
imp 3432 89
* 2525 17
s 3434
= 7 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 5
= 117 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
= 25 2623
imp 3449 89
all 3450
imp 3451 89
s 2923
* 3453 5
s 3454
= 670 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 117
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
s 3294
= 670 3469
imp 3470 89
all 3471
imp 3472 89
v n25
+ 3474 1
= 3475 117
imp 3476 89
all 3477
imp 3478 89
imp 3479 1507
imp 3480 89
imp 3481 2028
imp 3481 89
imp 3483 1394
imp 3484 89
imp 3482 3485
imp 3486 89
imp 1751 3487
imp 474 3488
imp 3473 3489
all 3490
all 3491
all 3492
imp 3493 89
imp 3468 3494
imp 3495 89
imp 3496 89
imp 1715 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 1981 3505
imp 3452 3506
all 3507
all 3508
imp 3509 89
imp 3448 3510
imp 3511 89
imp 3512 640
imp 3433 3513
all 3514
all 3515
all 3516
= 2524 760
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 758 3522
imp 3523 89
* 2618 369
s 3525
= 567 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 132
= 2524 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
= 670 2548
imp 3540 89
all 3541
imp 3542 89
= 2542 1903
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 1901 3548
imp 3549 89
= 2542 1918
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 1916 3555
imp 3556 89
= 3118 5
imp 3558 89
all 3559
imp 3560 89
imp 3561 1659
imp 3562 89
imp 3563 1858
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 1391
imp 3568 89
imp 3570 1394
imp 3571 89
imp 3569 3572
imp 3573 89
imp 3557 3574
imp 3550 3575
imp 3543 3576
all 3577
all 3578
all 3579
imp 3580 89
imp 3539 3581
imp 3582 89
imp 3583 89
imp 3524 3584
imp 3585 89
* 2618 17
s 3587
= 7 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 5
= 117 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
= 25 2542
imp 3602 89
all 3603
imp 3604 89
s 3112
* 3606 5
s 3607
= 670 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 117
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
s 3474
= 670 3622
imp 3623 89
all 3624
imp 3625 89
v n26
+ 3627 1
= 3628 117
imp 3629 89
all 3630
imp 3631 89
imp 3632 1507
imp 3633 89
imp 3634 2028
imp 3634 89
imp 3636 1394
imp 3637 89
imp 3635 3638
imp 3639 89
imp 1751 3640
imp 474 3641
imp 3626 3642
all 3643
all 3644
all 3645
imp 3646 89
imp 3621 3647
imp 3648 89
imp 3649 89
imp 1715 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 1981 3658
imp 3605 3659
all 3660
all 3661
imp 3662 89
imp 3601 3663
imp 3664 89
imp 3665 640
imp 3586 3666
all 3667
all 3668
all 3669
all 3670
* 3095 369
s 3672
= 567 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 132
= 517 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
= 670 2928
imp 3687 89
all 3688
imp 3689 89
= 3295 5
imp 3691 89
all 3692
imp 3693 89
imp 3694 1659
imp 3695 89
imp 3696 1858
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 1391
imp 3701 89
imp 3703 1394
imp 3704 89
imp 3702 3705
imp 3706 89
imp 1925 3707
imp 1910 3708
imp 3690 3709
all 3710
all 3711
all 3712
imp 3713 89
imp 3686 3714
imp 3715 89
imp 3716 89
imp 767 3717
imp 3718 89
* 3095 17
s 3720
= 7 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 5
= 117 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
= 25 2548
imp 3735 89
all 3736
imp 3737 89
s 3289
* 3739 5
s 3740
= 670 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 117
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
s 3627
= 670 3755
imp 3756 89
all 3757
imp 3758 89
v n27
+ 3760 1
= 3761 117
imp 3762 89
all 3763
imp 3764 89
imp 3765 1507
imp 3766 89
imp 3767 2028
imp 3767 89
imp 3769 1394
imp 3770 89
imp 3768 3771
imp 3772 89
imp 1751 3773
imp 474 3774
imp 3759 3775
all 3776
all 3777
all 3778
imp 3779 89
imp 3754 3780
imp 3781 89
imp 3782 89
imp 1715 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 1981 3791
imp 3738 3792
all 3793
all 3794
imp 3795 89
imp 3734 3796
imp 3797 89
imp 3798 640
imp 3719 3799
all 3800
all 3801
all 3802
all 3803
all 3804
= 3475 5
imp 3806 89
all 3807
imp 3808 89
imp 3809 1659
imp 3810 89
imp 3811 1858
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 1391
imp 3816 89
imp 3818 1394
imp 3819 89
imp 3817 3820
imp 3821 89
imp 1925 3822
imp 1910 3823
imp 1895 3824
all 3825
all 3826
all 3827
imp 3828 89
imp 1891 3829
imp 3830 89
imp 3831 89
imp 767 3832
imp 3833 89
v n28
+ 3835 1
= 3836 117
imp 3837 89
all 3838
imp 3839 89
imp 3840 1507
imp 3841 89
imp 3842 2028
imp 3842 89
imp 3844 1394
imp 3845 89
imp 3843 3846
imp 3847 89
imp 1751 3848
imp 474 3849
imp 2004 3850
all 3851
all 3852
all 3853
imp 3854 89
imp 1998 3855
imp 3856 89
imp 3857 89
imp 1715 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 1981 3866
imp 1974 3867
all 3868
all 3869
imp 3870 89
imp 1970 3871
imp 3872 89
imp 3873 640
imp 3834 3874
all 3875
all 3876
all 3877
all 3878
all 3879
all 3880
spec 2068 811 2683
spec 3881 804 3882
spec 3805 828 3883
spec 3671 821 3884
spec 3517 799 3885
spec 3340 695 3886
spec 3158 524 3887
spec 2972 517 3888
mp 2489 3889 2683
mp 2586 3890 2683
mp 2739 2778 3891
spec 97 5 2683
mp 2735 3892 3893
mp 2695 2731 3894
+ 1662 1
s 2254
* 3897 5
s 3898
= 3896 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 799
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
= 670 2618
imp 3913 89
all 3914
imp 3915 89
= 2624 117
imp 3917 89
all 3918
imp 3919 89
imp 3920 1507
imp 3921 89
= 938 2623
imp 3923 89
imp 936 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 364 3929
imp 3930 89
imp 1511 3931
imp 3932 89
imp 3933 1524
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3922 3938
imp 3922 89
imp 3940 1394
imp 3941 89
imp 3939 3942
imp 3943 89
imp 1751 3944
imp 474 3945
imp 3916 3946
all 3947
all 3948
all 3949
imp 3950 89
imp 3912 3951
imp 3952 89
imp 3953 89
imp 1715 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
= 1488 811
imp 3962 89
all 3963
imp 3964 89
= 2171 1999
imp 3966 89
all 3967
imp 3968 89
s 3175
* 3970 5
s 3971
= 670 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 117
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
= 670 3095
imp 3986 89
all 3987
imp 3988 89
= 3039 117
imp 3990 89
all 3991
imp 3992 89
imp 3993 1507
imp 3994 89
= 938 2542
imp 3996 89
imp 936 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 364 4002
imp 4003 89
imp 1511 4004
imp 4005 89
imp 4006 1524
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 3995 4011
imp 3995 89
imp 4013 1394
imp 4014 89
imp 4012 4015
imp 4016 89
imp 1751 4017
imp 474 4018
imp 3989 4019
all 4020
all 4021
all 4022
imp 4023 89
imp 3985 4024
imp 4025 89
imp 4026 89
imp 1715 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 2887 4035
imp 3969 4036
spec 2582 804 2683
spec 4037 517 4038
mp 3965 4039 2683
mp 2504 4040 2683
intro 4041
mp 2583 2683 2683
intro 4043
intro 4044
mp 2585 2683 4045
intro 4046
dne 4047
mp 2583 4042 4048
intro 4049
mp 2504 2683 2683
intro 4051
intro 4052
mp 2585 2683 4053
intro 4054
dne 4055
mp 2504 4050 4056
intro 4057
mp 2586 4058 2683
intro 4059
spec 97 804 2683
mp 3965 4060 4061
* 1999 17
= 2703 4063
imp 4064 89
all 4065
imp 4066 89
* 799 132
+ 4068 1
* 2005 117
= 4069 4070
imp 4071 89
all 4072
imp 4073 89
= 1494 739
imp 4075 89
all 4076
imp 4077 89
+ 744 51
= 695 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
* 3897 524
s 4087
= 567 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 132
= 695 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
* 3897 369
s 4102
= 670 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 117
= 517 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
= 798 2543
imp 4117 89
all 4118
imp 4119 89
= 2549 369
imp 4121 89
all 4122
imp 4123 89
imp 4124 2334
imp 4125 89
imp 4126 2342
imp 4126 89
imp 4128 2347
imp 4129 89
imp 4127 4130
imp 4131 89
imp 868 4132
imp 853 4133
imp 837 4134
imp 820 4135
imp 4120 4136
all 4137
all 4138
all 4139
all 4140
all 4141
imp 4142 89
imp 4116 4143
imp 4144 89
imp 4145 89
imp 4101 4146
imp 4147 89
imp 4148 89
imp 767 4149
imp 4150 89
imp 4151 89
imp 4086 4152
imp 4153 89
* 51 17
s 4155
= 221 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 0
= 117 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
* 3970 17
s 4170
= 2409 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 821
= 117 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
= 174 389
imp 4185 89
all 4186
imp 4187 89
* 1 389
+ 4189 17
= 517 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
* 1472 369
s 4198
= 7 4199
imp 4200 89
all 4201
imp 4202 89
* 1 4199
+ 4204 5
= 517 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4203 4210
imp 4211 89
imp 4212 4017
imp 4197 4213
imp 3989 4214
all 4215
all 4216
all 4217
imp 4218 89
imp 4184 4219
imp 4220 89
imp 4221 89
imp 4169 4222
imp 4223 89
= 1494 2105
imp 4225 89
all 4226
imp 4227 89
+ 2110 51
= 799 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
* 3970 695
s 4237
= 798 4238
imp 4239 89
all 4240
imp 4241 89
* 1 4238
+ 4243 369
= 799 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4242 4249
imp 4250 89
* 3970 517
s 4252
= 7 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 5
= 524 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
= 798 2923
imp 4267 89
all 4268
imp 4269 89
* 568 811
s 4271
= 567 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 132
= 1999 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
* 568 828
s 4286
= 670 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 117
= 804 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
* 838 811
s 4301
= 174 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 17
= 1999 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
* 838 828
s 4316
= 7 4317
imp 4318 89
all 4319
imp 4320 89
* 1 4317
+ 4322 5
= 804 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
= 2929 369
imp 4331 89
all 4332
imp 4333 89
imp 4334 2334
imp 4335 89
imp 4336 2342
imp 4336 89
imp 4338 2347
imp 4339 89
imp 4337 4340
imp 4341 89
imp 4330 4342
imp 4315 4343
imp 4300 4344
imp 4285 4345
imp 4270 4346
all 4347
all 4348
all 4349
all 4350
all 4351
imp 4352 89
imp 4266 4353
imp 4354 89
imp 4355 89
imp 4251 4356
imp 4357 89
imp 4358 89
imp 1436 4359
imp 4360 89
imp 4361 89
imp 4236 4362
imp 4363 89
* 821 369
+ 4365 1
* 2313 5
= 4366 4367
imp 4368 89
all 4369
imp 4370 89
imp 4364 4371
imp 4224 4372
* 2526 117
s 4374
= 2794 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 828
= 132 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
= 938 2548
imp 4389 89
imp 936 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 364 4395
imp 4396 89
imp 1511 4397
imp 4398 89
imp 4399 1524
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 2555 4404
imp 4405 2559
imp 4406 89
imp 1607 4407
imp 1592 4408
imp 2547 4409
all 4410
all 4411
all 4412
imp 4413 89
imp 4388 4414
imp 4415 89
imp 4416 89
imp 1562 4417
imp 4418 89
* 51 799
s 4420
= 1494 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 51
= 821 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
* 2526 799
s 4435
= 174 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 17
= 821 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
* 2526 524
s 4450
= 7 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 5
= 695 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
= 798 3112
imp 4465 89
all 4466
imp 4467 89
* 568 1999
s 4469
= 567 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 132
= 2005 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
= 670 806
imp 4484 89
all 4485
imp 4486 89
+ 812 117
= 811 4488
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 4487 4493
imp 4494 89
* 838 1999
s 4496
= 174 4497
imp 4498 89
all 4499
imp 4500 89
* 1 4497
+ 4502 17
= 2005 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4501 4508
imp 4509 89
= 7 840
imp 4511 89
all 4512
imp 4513 89
+ 845 5
= 811 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
= 3118 369
imp 4523 89
all 4524
imp 4525 89
imp 4526 2334
imp 4527 89
imp 4528 2342
imp 4528 89
imp 4530 2347
imp 4531 89
imp 4529 4532
imp 4533 89
imp 4522 4534
imp 4510 4535
imp 4495 4536
imp 4483 4537
imp 4468 4538
all 4539
all 4540
all 4541
all 4542
all 4543
imp 4544 89
imp 4464 4545
imp 4546 89
imp 4547 89
imp 4449 4548
imp 4549 89
imp 4550 89
imp 752 4551
imp 4552 89
imp 4553 89
imp 4434 4554
imp 4555 89
* 828 17
+ 4557 1
* 2524 5
= 4558 4559
imp 4560 89
all 4561
imp 4562 89
imp 4556 4563
imp 4419 4564
all 4565
* 51 132
s 4567
= 221 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 0
= 369 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
* 2907 132
s 4582
= 2989 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 804
= 369 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
* 288 524
s 4597
= 174 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 17
= 695 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
* 1472 524
s 4612
= 7 4613
imp 4614 89
all 4615
imp 4616 89
* 1 4613
+ 4618 5
= 695 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4617 4624
imp 4625 89
= 938 2928
imp 4627 89
imp 936 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 364 4633
imp 4634 89
imp 1511 4635
imp 4636 89
imp 4637 1524
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 2935 4642
imp 4643 2939
imp 4644 89
imp 4626 4645
imp 4611 4646
imp 2927 4647
all 4648
all 4649
all 4650
imp 4651 89
imp 4596 4652
imp 4653 89
imp 4654 89
imp 4581 4655
imp 4656 89
* 51 821
s 4658
= 1494 4659
imp 4660 89
all 4661
imp 4662 89
* 1 4659
+ 4664 51
= 828 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4663 4670
imp 4671 89
= 799 1555
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 1553 4677
imp 4678 89
* 2907 821
s 4680
= 174 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 17
= 828 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
* 2907 117
s 4695
= 7 4696
imp 4697 89
all 4698
imp 4699 89
* 1 4696
+ 4701 5
= 799 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4700 4707
imp 4708 89
= 798 3289
imp 4710 89
all 4711
imp 4712 89
* 568 2005
s 4714
= 567 4715
imp 4716 89
all 4717
imp 4718 89
* 1 4715
+ 4720 132
= 2313 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
= 1999 2278
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 2276 4733
imp 4734 89
* 838 2005
s 4736
= 174 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 17
= 2313 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
= 1999 2305
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 2303 4755
imp 4756 89
= 3295 369
imp 4758 89
all 4759
imp 4760 89
imp 4761 2334
imp 4762 89
imp 4763 2342
imp 4763 89
imp 4765 2347
imp 4766 89
imp 4764 4767
imp 4768 89
imp 4757 4769
imp 4750 4770
imp 4735 4771
imp 4728 4772
imp 4713 4773
all 4774
all 4775
all 4776
all 4777
all 4778
imp 4779 89
imp 4709 4780
imp 4781 89
imp 4782 89
imp 4694 4783
imp 4784 89
imp 4785 89
imp 4679 4786
imp 4787 89
imp 4788 89
imp 4672 4789
imp 4790 89
* 2459 5
= 2757 4792
imp 4793 89
all 4794
imp 4795 89
imp 4791 4796
imp 4657 4797
all 4798
all 4799
* 3096 369
s 4801
= 3174 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 811
= 517 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
= 938 3117
imp 4816 89
imp 936 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 364 4822
imp 4823 89
imp 1511 4824
imp 4825 89
imp 4826 1524
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 3124 4831
imp 4832 3128
imp 4833 89
imp 1925 4834
imp 1910 4835
imp 3116 4836
all 4837
all 4838
all 4839
imp 4840 89
imp 4815 4841
imp 4842 89
imp 4843 89
imp 767 4844
imp 4845 89
= 1494 2395
imp 4847 89
all 4848
imp 4849 89
+ 2400 51
= 804 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
* 3096 828
s 4859
= 174 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 17
= 804 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
* 3096 117
s 4874
= 7 4875
imp 4876 89
all 4877
imp 4878 89
* 1 4875
+ 4880 5
= 132 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
= 798 3469
imp 4889 89
all 4890
imp 4891 89
* 568 2313
s 4893
= 567 4894
imp 4895 89
all 4896
imp 4897 89
* 1 4894
+ 4899 132
= 2524 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4898 4905
imp 4906 89
* 838 2313
s 4908
= 174 4909
imp 4910 89
all 4911
imp 4912 89
* 1 4909
+ 4914 17
= 2524 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4913 4920
imp 4921 89
= 3475 369
imp 4923 89
all 4924
imp 4925 89
imp 4926 2334
imp 4927 89
imp 4928 2342
imp 4928 89
imp 4930 2347
imp 4931 89
imp 4929 4932
imp 4933 89
imp 2312 4934
imp 4922 4935
imp 2285 4936
imp 4907 4937
imp 4892 4938
all 4939
all 4940
all 4941
all 4942
all 4943
imp 4944 89
imp 4888 4945
imp 4946 89
imp 4947 89
imp 4873 4948
imp 4949 89
imp 4950 89
imp 1562 4951
imp 4952 89
imp 4953 89
imp 4858 4954
imp 4955 89
* 2623 5
= 2766 4957
imp 4958 89
all 4959
imp 4960 89
imp 4956 4961
imp 4846 4962
all 4963
all 4964
all 4965
+ 2000 1
* 3273 517
s 4968
= 4967 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 1999
= 524 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
= 938 3294
imp 4983 89
imp 936 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 364 4989
imp 4990 89
imp 1511 4991
imp 4992 89
imp 4993 1524
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 3301 4998
imp 4999 3305
imp 5000 89
imp 1487 5001
imp 1471 5002
imp 3293 5003
all 5004
all 5005
all 5006
imp 5007 89
imp 4982 5008
imp 5009 89
imp 5010 89
imp 1436 5011
imp 5012 89
= 811 2216
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 2215 5018
imp 5019 89
* 3273 369
s 5021
= 174 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 17
= 811 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
* 3273 117
s 5036
= 7 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 5
= 132 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
= 798 3622
imp 5051 89
all 5052
imp 5053 89
= 2459 2263
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 2262 5059
imp 5060 89
= 2459 2290
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 2289 5066
imp 5067 89
= 3628 369
imp 5069 89
all 5070
imp 5071 89
imp 5072 2334
imp 5073 89
imp 5074 2342
imp 5074 89
imp 5076 2347
imp 5077 89
imp 5075 5078
imp 5079 89
imp 2312 5080
imp 5068 5081
imp 2285 5082
imp 5061 5083
imp 5054 5084
all 5085
all 5086
all 5087
all 5088
all 5089
imp 5090 89
imp 5050 5091
imp 5092 89
imp 5093 89
imp 5035 5094
imp 5095 89
imp 5096 89
imp 1562 5097
imp 5098 89
imp 5099 89
imp 5020 5100
imp 5101 89
+ 4063 1
* 2542 5
= 5103 5104
imp 5105 89
all 5106
imp 5107 89
imp 5102 5108
imp 5013 5109
all 5110
all 5111
all 5112
all 5113
+ 2254 1
* 3453 524
s 5116
= 5115 5117
imp 5118 89
all 5119
imp 5120 89
* 1 5117
+ 5122 2005
= 695 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5121 5128
imp 5129 89
* 288 821
s 5131
= 174 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 17
= 828 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
* 1472 821
s 5146
= 7 5147
imp 5148 89
all 5149
imp 5150 89
* 1 5147
+ 5152 5
= 828 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5151 5158
imp 5159 89
= 938 3474
imp 5161 89
imp 936 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 364 5167
imp 5168 89
imp 1511 5169
imp 5170 89
imp 5171 1524
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 3481 5176
imp 5177 3485
imp 5178 89
imp 5160 5179
imp 5145 5180
imp 3473 5181
all 5182
all 5183
all 5184
imp 5185 89
imp 5130 5186
imp 5187 89
imp 5188 89
imp 752 5189
imp 5190 89
* 3453 369
s 5192
= 174 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 17
= 517 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
* 3453 117
s 5207
= 7 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 5
= 132 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
= 798 3755
imp 5222 89
all 5223
imp 5224 89
= 3761 369
imp 5226 89
all 5227
imp 5228 89
imp 5229 2334
imp 5230 89
imp 5231 2342
imp 5231 89
imp 5233 2347
imp 5234 89
imp 5232 5235
imp 5236 89
imp 2312 5237
imp 2297 5238
imp 2285 5239
imp 2270 5240
imp 5225 5241
all 5242
all 5243
all 5244
all 5245
all 5246
imp 5247 89
imp 5221 5248
imp 5249 89
imp 5250 89
imp 5206 5251
imp 5252 89
imp 5253 89
imp 1562 5254
imp 5255 89
imp 5256 89
imp 2223 5257
imp 5258 89
* 2005 17
+ 5260 1
* 2548 5
= 5261 5262
imp 5263 89
all 5264
imp 5265 89
imp 5259 5266
imp 5191 5267
all 5268
all 5269
all 5270
all 5271
all 5272
* 3606 695
s 5274
= 2119 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 524
= 799 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
= 938 3627
imp 5289 89
imp 936 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 364 5295
imp 5296 89
imp 1511 5297
imp 5298 89
imp 5299 1524
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 3634 5304
imp 5305 3638
imp 5306 89
imp 2170 5307
imp 2155 5308
imp 3626 5309
all 5310
all 5311
all 5312
imp 5313 89
imp 5288 5314
imp 5315 89
imp 5316 89
imp 2118 5317
imp 5318 89
* 3606 369
s 5320
= 174 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 17
= 517 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
* 3606 117
s 5335
= 7 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 5
= 132 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
s 3760
= 798 5350
imp 5351 89
all 5352
imp 5353 89
= 3836 369
imp 5355 89
all 5356
imp 5357 89
imp 5358 2334
imp 5359 89
imp 5360 2342
imp 5360 89
imp 5362 2347
imp 5363 89
imp 5361 5364
imp 5365 89
imp 2312 5366
imp 2297 5367
imp 2285 5368
imp 2270 5369
imp 5354 5370
all 5371
all 5372
all 5373
all 5374
all 5375
imp 5376 89
imp 5349 5377
imp 5378 89
imp 5379 89
imp 5334 5380
imp 5381 89
imp 5382 89
imp 1562 5383
imp 5384 89
imp 5385 89
imp 2223 5386
imp 5387 89
* 2928 5
= 2375 5389
imp 5390 89
all 5391
imp 5392 89
imp 5388 5393
imp 5319 5394
all 5395
all 5396
all 5397
all 5398
all 5399
all 5400
= 821 2111
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 2109 5406
imp 5407 89
* 3739 695
s 5409
= 2119 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 524
= 821 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
= 811 2148
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 2146 5428
imp 5429 89
= 811 2163
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 2161 5435
imp 5436 89
= 938 3760
imp 5438 89
imp 936 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 364 5444
imp 5445 89
imp 1511 5446
imp 5447 89
imp 5448 1524
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 3767 5453
imp 5454 3771
imp 5455 89
imp 5437 5456
imp 5430 5457
imp 3759 5458
all 5459
all 5460
all 5461
imp 5462 89
imp 5423 5463
imp 5464 89
imp 5465 89
imp 5408 5466
imp 5467 89
* 3739 369
s 5469
= 174 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 17
= 517 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
* 3739 117
s 5484
= 7 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 5
= 132 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
s 3835
= 798 5499
imp 5500 89
all 5501
imp 5502 89
v n29
+ 5504 1
= 5505 369
imp 5506 89
all 5507
imp 5508 89
imp 5509 2334
imp 5510 89
imp 5511 2342
imp 5511 89
imp 5513 2347
imp 5514 89
imp 5512 5515
imp 5516 89
imp 2312 5517
imp 2297 5518
imp 2285 5519
imp 2270 5520
imp 5503 5521
all 5522
all 5523
all 5524
all 5525
all 5526
imp 5527 89
imp 5498 5528
imp 5529 89
imp 5530 89
imp 5483 5531
imp 5532 89
imp 5533 89
imp 1562 5534
imp 5535 89
imp 5536 89
imp 2223 5537
imp 5538 89
* 3117 5
= 2375 5540
imp 5541 89
all 5542
imp 5543 89
imp 5539 5544
imp 5468 5545
all 5546
all 5547
all 5548
all 5549
all 5550
all 5551
all 5552
s 3469
* 5554 695
s 5555
= 2119 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 524
= 799 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
= 670 5350
imp 5570 89
all 5571
imp 5572 89
= 938 3835
imp 5574 89
imp 936 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 364 5580
imp 5581 89
imp 1511 5582
imp 5583 89
imp 5584 1524
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 3842 5589
imp 5590 3846
imp 5591 89
imp 2170 5592
imp 2155 5593
imp 5573 5594
all 5595
all 5596
all 5597
imp 5598 89
imp 5569 5599
imp 5600 89
imp 5601 89
imp 2118 5602
imp 5603 89
* 5554 369
s 5605
= 174 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 17
= 517 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
* 5554 117
s 5620
= 7 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 5
= 132 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
s 5504
= 798 5635
imp 5636 89
all 5637
imp 5638 89
v n30
+ 5640 1
= 5641 369
imp 5642 89
all 5643
imp 5644 89
imp 5645 2334
imp 5646 89
imp 5647 2342
imp 5647 89
imp 5649 2347
imp 5650 89
imp 5648 5651
imp 5652 89
imp 2312 5653
imp 2297 5654
imp 2285 5655
imp 2270 5656
imp 5639 5657
all 5658
all 5659
all 5660
all 5661
all 5662
imp 5663 89
imp 5634 5664
imp 5665 89
imp 5666 89
imp 5619 5667
imp 5668 89
imp 5669 89
imp 1562 5670
imp 5671 89
imp 5672 89
imp 2223 5673
imp 5674 89
* 3294 5
= 2375 5676
imp 5677 89
all 5678
imp 5679 89
imp 5675 5680
imp 5604 5681
all 5682
all 5683
all 5684
all 5685
all 5686
all 5687
all 5688
all 5689
= 5505 117
imp 5691 89
all 5692
imp 5693 89
imp 5694 1507
imp 5695 89
imp 5696 2193
imp 5696 89
imp 5698 1394
imp 5699 89
imp 5697 5700
imp 5701 89
imp 2170 5702
imp 2155 5703
imp 2140 5704
all 5705
all 5706
all 5707
imp 5708 89
imp 2136 5709
imp 5710 89
imp 5711 89
imp 2118 5712
imp 5713 89
v n31
+ 5715 1
= 5716 369
imp 5717 89
all 5718
imp 5719 89
imp 5720 2334
imp 5721 89
imp 5722 2342
imp 5722 89
imp 5724 2347
imp 5725 89
imp 5723 5726
imp 5727 89
imp 2312 5728
imp 2297 5729
imp 2285 5730
imp 2270 5731
imp 2258 5732
all 5733
all 5734
all 5735
all 5736
all 5737
imp 5738 89
imp 2253 5739
imp 5740 89
imp 5741 89
imp 2238 5742
imp 5743 89
imp 5744 89
imp 1562 5745
imp 5746 89
imp 5747 89
imp 2223 5748
imp 5749 89
imp 5750 2380
imp 5714 5751
all 5752
all 5753
all 5754
all 5755
all 5756
all 5757
all 5758
all 5759
all 5760
spec 2392 2005 2683
spec 5761 1999 5762
spec 5690 5 5763
spec 5553 1 5764
spec 5401 695 5765
spec 5273 524 5766
spec 5114 517 5767
spec 4966 369 5768
spec 4800 132 5769
spec 4566 117 5770
spec 4373 17 5771
mp 3956 5772 2683
mp 4154 5773 2683
mp 4074 2683 5774
intro 5775
gen 5776
mp 3958 2683 5777
intro 5778
dne 5779
mp 4067 2683 5780
intro 5781
gen 5782
mp 3961 4062 5783
intro 5784
dne 5785
mp 2691 3895 5786
intro 5787
intro 5788
intro 5789
gen 5790
gen 5791
gen 5792
gen 5793
gen 5794
gen 5795
gen 5796
gen 5797
gen 5798
gen 5799
gen 5800
gen 5801
gen 5802
gen 5803
mp 2682 2687 5804
intro 5805
= 2409 2120
imp 5807 89
all 5808
imp 5809 89
= 2794 1982
imp 5811 89
all 5812
imp 5813 89
+ 1437 1
* 1983 799
s 5816
= 5815 5817
imp 5818 89
all 5819
imp 5820 89
* 1 5817
+ 5822 695
= 821 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5821 5828
imp 5829 89
* 1983 517
s 5831
= 670 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 117
= 524 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
* 1983 132
s 5846
= 7 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 5
= 369 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
* 828 5
= 2703 5861
imp 5862 89
all 5863
imp 5864 89
imp 5860 5865
imp 5845 5866
imp 5830 5867
imp 5814 5868
= 2989 2988
imp 5870 89
all 5871
imp 5872 89
s 2988
* 5874 821
s 5875
= 3896 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 799
= 828 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
* 5874 524
s 5890
= 174 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 17
= 695 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
* 5874 369
s 5905
= 7 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 5
= 517 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
* 799 17
+ 5920 1
* 804 5
= 5921 5922
imp 5923 89
all 5924
imp 5925 89
imp 5919 5926
imp 5904 5927
imp 5889 5928
imp 5873 5929
all 5930
= 3174 1608
imp 5932 89
all 5933
imp 5934 89
* 2587 828
s 5936
= 670 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 117
= 804 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
* 2587 695
s 5951
= 174 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 17
= 799 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
* 2587 517
s 5966
= 7 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 5
= 524 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
= 959 2661
imp 5981 89
all 5982
imp 5983 89
imp 5980 5984
imp 5965 5985
imp 5950 5986
imp 5935 5987
all 5988
all 5989
= 133 2000
imp 5991 89
all 5992
imp 5993 89
* 566 804
s 5995
= 670 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 117
= 811 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
* 566 799
s 6010
= 174 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 17
= 821 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
= 7 769
imp 6025 89
all 6026
imp 6027 89
+ 774 5
= 695 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
* 1999 5
= 959 6037
imp 6038 89
all 6039
imp 6040 89
imp 6036 6041
imp 6024 6042
imp 6009 6043
imp 5994 6044
all 6045
all 6046
all 6047
= 567 2000
imp 6049 89
all 6050
imp 6051 89
s 566
* 6053 804
s 6054
= 670 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 117
= 811 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
* 6053 799
s 6069
= 174 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 17
= 821 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
* 6053 524
s 6084
= 7 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 5
= 695 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 6041
imp 6083 6099
imp 6068 6100
imp 6052 6101
all 6102
all 6103
all 6104
imp 6048 6105
all 6106
= 2 1608
imp 6108 89
all 6109
imp 6110 89
= 670 2395
imp 6112 89
all 6113
imp 6114 89
+ 2400 117
= 804 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
= 174 2105
imp 6124 89
all 6125
imp 6126 89
+ 2110 17
= 799 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6127 6133
imp 6134 89
= 7 1423
imp 6136 89
all 6137
imp 6138 89
+ 1428 5
= 524 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 5984
imp 6135 6148
imp 6123 6149
imp 6111 6150
all 6151
all 6152
all 6153
ind 6048
= 69 2714
= 353 1
+ 927 1
= 6158 5
imp 6159 89
all 6160
imp 6161 89
imp 6157 6162
spec 115 69 2683
spec 6163 2714 6164
* 0 17
= 6166 1
* 804 0
* 811 0
* 811 1
= 6169 6170
= 174 739
imp 6172 89
all 6173
imp 6174 89
+ 744 17
= 695 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
= 7 739
imp 6184 89
all 6185
imp 6186 89
+ 744 5
= 695 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 109
imp 6183 6196
= 7 2105
imp 6198 89
all 6199
imp 6200 89
+ 2110 5
= 799 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6201 6207
imp 6208 89
imp 6209 109
imp 6135 6210
all 6211
= 7 1458
imp 6213 89
all 6214
imp 6215 89
+ 1463 5
= 821 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 109
imp 1471 6225
all 6226
all 6227
= 828 467
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 465 6233
imp 6234 89
= 828 622
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 621 6240
imp 6241 89
imp 6242 109
imp 6235 6243
all 6244
all 6245
all 6246
spec 635 517 2683
spec 6247 369 6248
spec 6228 0 6249
spec 6212 1 6250
spec 6197 0 6251
mp 6147 6252 2683
mp 1436 6253 2683
refl 1
law 6255
subst 1394 1 0 6254 6256
refl 6168
law 6258
subst 6171 0 1 6257 6259
= 1 6169
mul0 804
law 6262
subst 6261 6168 0 6263 6259
spec 49 5 2683
subst 6167 0 6168 6264 6265
subst 6167 6168 2714 6260 6266
* 1 17
= 353 6268
= 567 2780
imp 6270 89
all 6271
imp 6272 89
+ 2785 132
= 811 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6273 6279
imp 6280 89
= 7 2780
imp 6282 89
all 6283
imp 6284 89
+ 2785 5
= 811 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6285 6291
imp 6292 89
= 117 1
imp 6293 6294
imp 6281 6295
= 174 2974
imp 6297 89
all 6298
imp 6299 89
+ 2979 17
= 1999 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
= 7 2974
imp 6309 89
all 6310
imp 6311 89
+ 2979 5
= 1999 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6320 109
imp 6308 6321
all 6322
= 7 2430
imp 6324 89
all 6325
imp 6326 89
+ 2435 5
= 2005 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6327 6333
imp 6334 89
imp 6335 109
imp 2443 6336
all 6337
all 6338
= 2313 467
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 465 6344
imp 6345 89
= 2313 622
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 621 6351
imp 6352 89
imp 6353 109
imp 6346 6354
all 6355
all 6356
all 6357
spec 635 828 2683
spec 6358 821 6359
spec 6339 0 6360
spec 6323 17 6361
spec 6296 0 6362
mp 6123 6363 2683
mp 2408 6364 2683
refl 69
law 6366
subst 6269 17 0 6365 6367
subst 6157 1263 2714 6267 6368
mp 6156 6165 6369
intro 6370
intro 6371
intro 6372
intro 6373
gen 6374
gen 6375
gen 6376
mp 6154 6155 6377
= 7 4272
imp 6379 89
all 6380
imp 6381 89
+ 4277 5
= 1999 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6390 89
all 6391
* 173 1999
s 6393
= 7 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 5
= 2005 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
= 2313 323
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 312 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
all 6420
spec 340 804 2683
spec 6421 828 6422
spec 6410 117 6423
= 6158 5260
imp 6425 89
all 6426
imp 6427 89
* 1716 828
s 6429
= 7 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 5
= 804 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
imp 6443 89
all 6444
* 173 804
s 6446
= 7 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 5
= 811 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
= 1999 323
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 312 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
all 6473
spec 340 821 2683
spec 6474 799 6475
spec 6463 132 6476
* 2313 117
= 2071 6478
imp 6479 89
all 6480
imp 6481 89
* 1876 821
s 6483
= 7 6484
imp 6485 89
all 6486
imp 6487 89
* 1 6484
+ 6489 5
= 828 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6488 6495
imp 6496 89
imp 6497 89
all 6498
imp 2906 89
all 6500
imp 6501 89
= 811 323
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 312 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
all 6512
spec 340 799 2683
spec 6513 695 6514
spec 6502 369 6515
* 517 369
+ 6517 1
* 2524 132
= 6518 6519
imp 6520 89
all 6521
imp 6522 89
= 2460 524
imp 6524 89
all 6525
imp 6526 89
= 1494 524
imp 6528 89
all 6529
imp 6530 89
= 59 695
imp 6532 89
all 6533
imp 6534 89
= 1 524
imp 1500 6536
imp 6535 6537
all 6538
imp 6539 89
imp 6531 6540
imp 6541 89
imp 6542 89
imp 6527 6543
imp 6544 89
imp 6545 89
= 369 17
= 132 5
imp 6294 89
imp 6548 6549
imp 6550 89
* 524 517
+ 6552 1
= 6553 4792
imp 6554 89
all 6555
imp 6556 89
= 1 132
refl 117
law 6559
subst 6558 117 1 2683 6560
* 524 5
+ 6562 1
* 2459 17
= 6563 6564
imp 6565 89
all 6566
imp 6567 89
refl 132
law 6569
subst 2327 132 5 2683 6570
* 5 117
+ 6572 1
= 6573 6564
imp 6574 89
all 6575
imp 6576 89
= 1 517
refl 369
law 6579
subst 6578 369 17 2683 6580
* 1876 804
s 6582
= 174 6583
imp 6584 89
all 6585
imp 6586 89
* 1 6583
+ 6588 17
= 811 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
* 1876 2005
s 6597
= 670 6598
imp 6599 89
all 6600
imp 6601 89
* 1 6598
+ 6603 117
= 2313 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
+ 524 1
= 6612 2525
imp 6613 89
all 6614
imp 6615 89
+ 695 1
= 6617 2618
imp 6618 89
all 6619
imp 6620 89
* 1437 2313
s 6622
= 567 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 132
= 2524 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
* 1437 811
s 6637
= 670 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 117
= 1999 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
* 1437 828
s 6652
= 7 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 5
= 804 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
= 6158 4792
imp 6667 89
all 6668
imp 6669 89
imp 6666 6670
imp 6651 6671
imp 6636 6672
imp 6621 6673
+ 799 1
= 6675 3095
imp 6676 89
all 6677
imp 6678 89
* 1662 2524
s 6680
= 798 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 369
= 2459 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
* 1662 1999
s 6695
= 174 6696
imp 6697 89
all 6698
imp 6699 89
* 1 6696
+ 6701 17
= 2005 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6700 6707
imp 6708 89
* 1662 804
s 6710
= 7 6711
imp 6712 89
all 6713
imp 6714 89
* 1 6711
+ 6716 5
= 811 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
+ 2081 1
= 6725 4957
imp 6726 89
all 6727
imp 6728 89
imp 6724 6729
imp 6709 6730
imp 6694 6731
imp 6679 6732
all 6733
= 1644 2543
imp 6735 89
all 6736
imp 6737 89
* 2120 2459
s 6739
= 670 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 117
= 2623 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
* 2120 2005
s 6754
= 174 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 17
= 2313 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
* 2120 811
s 6769
= 7 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 5
= 1999 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
= 959 5104
imp 6784 89
all 6785
imp 6786 89
imp 6783 6787
imp 6768 6788
imp 6753 6789
imp 6738 6790
all 6791
all 6792
spec 6793 17 2683
spec 6734 5 6794
spec 6674 1 6795
= 2119 2525
imp 6797 89
all 6798
imp 6799 89
= 6612 1876
imp 6801 89
all 6802
imp 6803 89
= 6617 1437
imp 6805 89
all 6806
imp 6807 89
= 5815 5
imp 6809 89
all 6810
imp 6811 89
= 6617 5
imp 6813 89
all 6814
imp 6815 89
imp 6812 6816
imp 6808 6817
= 6675 17
imp 6819 89
all 6820
imp 6821 89
= 6675 5
imp 6823 89
all 6824
imp 6825 89
imp 113 6826
imp 6822 6827
all 6828
spec 130 517 2683
spec 6829 1716 6830
spec 6818 3175 6831
spec 107 517 2683
mp 6804 6832 6833
mp 6800 6834 2683
mp 6616 6796 6835
mp 6611 6836 2683
mp 6596 6837 2683
mp 6497 6838 2683
subst 6577 17 369 6581 6839
subst 6568 5 132 6571 6840
subst 6557 1 117 6561 6841
intro 6842
mp 6294 2683 2683
intro 6844
intro 6845
mp 6550 2683 6846
intro 6847
dne 6848
mp 6294 6843 6849
intro 6850
mp 6548 2683 2683
intro 6852
intro 6853
mp 6550 2683 6854
intro 6855
dne 6856
mp 6548 6851 6857
intro 6858
= 132 1312
+ 5 1314
= 117 6861
imp 6862 89
imp 6860 6863
imp 6864 89
imp 6545 6865
imp 6546 6551
imp 6867 89
imp 6866 6868
s 1876
* 6870 821
s 6871
= 567 6872
imp 6873 89
all 6874
imp 6875 89
* 1 6872
+ 6877 132
= 828 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
* 6870 804
s 6886
= 798 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 369
= 811 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
= 5815 2618
imp 6901 89
all 6902
imp 6903 89
= 174 6653
imp 6905 89
all 6906
imp 6907 89
+ 6658 17
= 804 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
+ 1716 1
s 1437
* 6918 811
s 6919
= 6917 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 517
= 1999 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
* 6918 828
s 6934
= 7 6935
imp 6936 89
all 6937
imp 6938 89
* 1 6935
+ 6940 5
= 804 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6939 6946
imp 6947 89
= 2624 695
imp 6949 89
all 6950
imp 6951 89
= 1494 695
imp 6953 89
all 6954
imp 6955 89
= 59 799
imp 6957 89
all 6958
imp 6959 89
= 1 695
imp 1500 6961
imp 6960 6962
all 6963
imp 6964 89
imp 6956 6965
imp 6966 89
imp 6967 89
imp 6952 6968
imp 6969 89
= 369 2374
+ 17 6562
= 1 6972
imp 6973 89
imp 6971 6974
imp 6975 89
imp 6970 6976
imp 6970 89
imp 1394 89
imp 6547 6979
imp 6980 89
imp 6978 6981
imp 6982 89
imp 6977 6983
imp 6984 89
imp 6948 6985
imp 6933 6986
imp 6916 6987
imp 6651 6988
imp 6904 6989
= 3896 3095
imp 6991 89
all 6992
imp 6993 89
= 567 6696
imp 6995 89
all 6996
imp 6997 89
+ 6701 132
= 2005 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
= 670 6711
imp 7007 89
all 7008
imp 7009 89
+ 6716 117
= 811 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
s 1662
* 7019 1999
s 7020
= 174 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 17
= 2005 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
* 7019 804
s 7035
= 7 7036
imp 7037 89
all 7038
imp 7039 89
* 1 7036
+ 7041 5
= 811 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7040 7047
imp 7048 89
= 3039 799
imp 7050 89
all 7051
imp 7052 89
= 1494 799
imp 7054 89
all 7055
imp 7056 89
= 59 821
imp 7058 89
all 7059
imp 7060 89
= 1 799
imp 1500 7062
imp 7061 7063
all 7064
imp 7065 89
imp 7057 7066
imp 7067 89
imp 7068 89
imp 7053 7069
imp 7070 89
= 5 2698
* 695 17
+ 117 7073
= 1 7074
imp 7075 89
imp 7072 7076
imp 7077 89
imp 7071 7078
imp 7071 89
imp 7080 2347
imp 7081 89
imp 7079 7082
imp 7083 89
imp 7049 7084
imp 7034 7085
imp 7018 7086
imp 7006 7087
imp 6994 7088
all 7089
= 2409 2543
imp 7091 89
all 7092
imp 7093 89
= 798 6755
imp 7095 89
all 7096
imp 7097 89
+ 6760 369
= 2313 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
= 670 6770
imp 7107 89
all 7108
imp 7109 89
+ 6775 117
= 1999 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7110 7116
imp 7117 89
* 2121 2005
s 7119
= 174 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 17
= 2313 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
* 2121 811
s 7134
= 7 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 5
= 1999 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
= 2549 821
imp 7149 89
all 7150
imp 7151 89
= 1494 821
imp 7153 89
all 7154
imp 7155 89
= 59 828
imp 7157 89
all 7158
imp 7159 89
= 1 821
imp 1500 7161
imp 7160 7162
all 7163
imp 7164 89
imp 7156 7165
imp 7166 89
imp 7167 89
imp 7152 7168
imp 7169 89
= 5 4068
+ 132 5920
= 1 7172
imp 7173 89
imp 7171 7174
imp 7175 89
imp 7170 7176
imp 7170 89
= 5 132
imp 7179 2345
imp 7180 89
imp 7178 7181
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7148 7185
imp 7133 7186
imp 7118 7187
imp 7106 7188
imp 7094 7189
all 7190
all 7191
= 2794 2923
imp 7193 89
all 7194
imp 7195 89
* 1982 2313
s 7197
= 567 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 132
= 2524 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
* 1982 1999
s 7212
= 670 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 117
= 2005 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
* 1983 2313
s 7227
= 174 7228
imp 7229 89
all 7230
imp 7231 89
* 1 7228
+ 7233 17
= 2524 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 7232 7239
imp 7240 89
* 1983 1999
s 7242
= 7 7243
imp 7244 89
all 7245
imp 7246 89
* 1 7243
+ 7248 5
= 2005 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7247 7254
imp 7255 89
= 2929 828
imp 7257 89
all 7258
imp 7259 89
= 1494 828
imp 7261 89
all 7262
imp 7263 89
= 59 804
imp 7265 89
all 7266
imp 7267 89
= 1 828
imp 1500 7269
imp 7268 7270
all 7271
imp 7272 89
imp 7264 7273
imp 7274 89
imp 7275 89
imp 7260 7276
imp 7277 89
* 821 117
= 5 7279
+ 117 2659
= 1 7281
imp 7282 89
imp 7280 7283
imp 7284 89
imp 7278 7285
imp 7278 89
imp 7287 2347
imp 7288 89
imp 7286 7289
imp 7290 89
imp 7256 7291
imp 7241 7292
imp 7226 7293
imp 7211 7294
imp 7196 7295
all 7296
all 7297
all 7298
* 568 2524
s 7300
= 567 7301
imp 7302 89
all 7303
imp 7304 89
* 1 7301
+ 7306 132
= 2459 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7305 7312
imp 7313 89
= 670 4715
imp 7315 89
all 7316
imp 7317 89
+ 4720 117
= 2313 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
* 838 2524
s 7327
= 174 7328
imp 7329 89
all 7330
imp 7331 89
* 1 7328
+ 7333 17
= 2459 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
= 7 4737
imp 7342 89
all 7343
imp 7344 89
+ 4742 5
= 2313 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7345 7351
imp 7352 89
imp 7353 4534
imp 7341 7354
imp 7326 7355
imp 7314 7356
imp 4468 7357
all 7358
all 7359
all 7360
all 7361
spec 7362 517 2683
spec 7299 5 7363
spec 7192 1 7364
spec 7090 132 7365
spec 6990 117 7366
mp 6800 7367 2683
mp 6596 7368 2683
mp 6497 7369 2683
mp 6900 7370 2683
mp 6885 7371 2683
mp 6867 2683 2683
intro 7373
intro 7374
mp 6869 7372 7375
intro 7376
dne 7377
mp 6546 7378 2683
mp 6551 6859 7379
intro 7380
= 524 0
imp 7382 196
= 221 695
imp 7384 89
all 7385
imp 7386 89
= 7 799
imp 7388 89
all 7389
imp 7390 89
+ 2745 1
= 7392 2459
imp 7393 89
imp 7391 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7387 7399
imp 7400 89
imp 7383 7401
imp 7402 89
= 517 118
imp 7404 89
imp 7403 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 6545 7410
imp 6546 6547
imp 7412 89
imp 7411 7413
* 6870 2005
s 7415
= 6917 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 517
= 2313 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
* 6918 2313
s 7430
= 7 7431
imp 7432 89
all 7433
imp 7434 89
* 1 7431
+ 7436 5
= 2524 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7435 7442
imp 7443 89
= 695 0
imp 7445 196
= 221 799
imp 7447 89
all 7448
imp 7449 89
= 7 821
imp 7451 89
all 7452
imp 7453 89
+ 2728 1
= 7455 2623
imp 7456 89
imp 7454 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7450 7462
imp 7463 89
imp 7446 7464
imp 7465 89
= 5 133
imp 7467 89
imp 7466 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 6970 7473
imp 6978 1082
imp 7475 89
imp 7474 7476
imp 7477 89
imp 7444 7478
imp 6636 7479
imp 6904 7480
= 174 6681
imp 7482 89
all 7483
imp 7484 89
+ 6686 17
= 2459 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7485 7491
imp 7492 89
* 7019 2524
s 7494
= 7 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 5
= 2459 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
= 799 0
imp 7509 196
= 221 821
imp 7511 89
all 7512
imp 7513 89
= 7 828
imp 7515 89
all 7516
imp 7517 89
+ 2376 1
= 7519 2542
imp 7520 89
imp 7518 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7514 7526
imp 7527 89
imp 7510 7528
imp 7529 89
imp 7530 1524
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7071 7535
imp 7080 1394
imp 7537 89
imp 7536 7538
imp 7539 89
imp 7508 7540
imp 7493 7541
imp 6994 7542
all 7543
imp 3404 4407
imp 3389 7545
imp 2547 7546
all 7547
all 7548
spec 7549 517 2683
spec 7544 17 7550
spec 7481 369 7551
mp 6800 7552 2683
mp 6611 7553 2683
mp 7429 7554 2683
mp 7412 2683 2683
intro 7556
intro 7557
mp 7414 7555 7558
intro 7559
dne 7560
mp 6546 7561 2683
mp 6547 7381 7562
mp 6523 2683 7563
intro 7564
mp 7411 2683 2683
intro 7566
intro 7567
mp 7414 7555 7568
intro 7569
dne 7570
mp 6545 7571 2683
* 2459 369
= 6553 7573
imp 7574 89
all 7575
imp 7576 89
= 132 6972
imp 7578 89
imp 6971 7579
imp 7580 89
* 695 524
+ 7582 1
= 7583 4957
imp 7584 89
all 7585
imp 7586 89
subst 2327 132 6972 2683 6570
* 799 117
+ 132 7589
* 2623 7590
= 7392 7591
imp 7592 89
all 7593
imp 7594 89
subst 6578 369 2374 2683 6580
* 5 4068
+ 7597 1
= 7598 7591
imp 7599 89
all 7600
imp 7601 89
+ 1 117
+ 5 132
= 7604 1
refl 517
law 7606
subst 6536 517 118 2683 7607
+ 132 5
= 1 7609
+ 1 132
= 133 7611
spec 15 117 2683
spec 7612 1 7613
refl 118
law 7615
subst 7610 118 7603 7614 7616
subst 7605 118 517 7608 7617
= 6158 6564
imp 7619 89
all 7620
imp 7621 89
all 7394
imp 7623 89
= 5921 2623
imp 7625 89
all 7626
imp 7627 89
= 2071 4957
imp 7629 89
all 7630
imp 7631 89
+ 17 369
* 7633 4068
+ 7634 1
+ 132 2728
* 2623 7636
= 7635 7637
imp 7638 89
all 7639
imp 7640 89
imp 7632 7641
imp 7628 7642
+ 7279 1
= 7644 2542
imp 7645 89
all 7646
imp 7647 89
* 517 17
+ 7649 1
= 7650 5104
imp 7651 89
all 7652
imp 7653 89
+ 117 517
* 7655 2659
+ 7656 1
+ 17 2376
* 2542 7658
= 7657 7659
imp 7660 89
all 7661
imp 7662 89
imp 7654 7663
imp 7648 7664
all 7665
* 828 132
+ 7667 1
= 7668 2548
imp 7669 89
all 7670
imp 7671 89
= 959 5262
imp 7673 89
all 7674
imp 7675 89
* 2080 4557
+ 7677 1
+ 17 5861
* 2548 7679
= 7678 7680
imp 7681 89
all 7682
imp 7683 89
imp 7676 7684
imp 7672 7685
all 7686
all 7687
= 2716 2928
imp 7689 89
all 7690
imp 7691 89
= 959 5389
imp 7693 89
all 7694
imp 7695 89
* 2080 2756
+ 7697 1
+ 17 5922
* 2928 7699
= 7698 7700
imp 7701 89
all 7702
imp 7703 89
imp 7696 7704
imp 7692 7705
all 7706
all 7707
all 7708
= 2071 3117
imp 7710 89
all 7711
imp 7712 89
= 959 5540
imp 7714 89
all 7715
imp 7716 89
* 3117 2084
= 2083 7718
imp 7719 89
all 7720
imp 7721 89
imp 7717 7722
imp 7713 7723
all 7724
all 7725
all 7726
all 7727
spec 2096 2524 2683
spec 7728 524 7729
spec 7709 1 7730
spec 7688 117 7731
spec 7666 17 7732
spec 7643 5 7733
all 7457
imp 7735 89
imp 7466 7736
= 1053 2542
imp 7738 89
imp 428 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 230 7744
imp 7745 89
imp 1072 7746
imp 7747 89
all 7739
imp 7749 89
imp 7748 7750
all 7751
spec 2102 2524 2683
spec 7752 524 7753
spec 7737 1 7754
mp 7403 7755 2683
mp 7624 7734 7756
imp 6724 7632
imp 7006 7758
imp 6694 7759
imp 6679 7760
= 6917 6740
imp 7762 89
all 7763
imp 7764 89
+ 6745 517
= 2623 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 6783 7654
imp 6768 7774
imp 7773 7775
imp 6738 7776
all 7777
= 2740 2923
imp 7779 89
all 7780
imp 7781 89
* 1982 2623
s 7783
= 670 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 117
= 2542 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
= 174 7198
imp 7798 89
all 7799
imp 7800 89
+ 7203 17
= 2524 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7801 7807
imp 7808 89
= 7 7213
imp 7810 89
all 7811
imp 7812 89
+ 7218 5
= 2005 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7821 7676
imp 7809 7822
imp 7797 7823
imp 7782 7824
all 7825
all 7826
spec 7827 117 2683
spec 7778 17 7828
spec 7761 5 7829
= 6675 1662
imp 7831 89
all 7832
imp 7833 89
= 3896 5
imp 7835 89
all 7836
imp 7837 89
imp 7838 6826
imp 7834 7839
= 1644 17
imp 7841 89
all 7842
imp 7843 89
imp 113 1648
imp 7844 7845
all 7846
spec 130 524 2683
spec 7847 1876 7848
spec 7840 2525 7849
spec 107 524 2683
mp 6808 7850 7851
mp 6904 7852 2683
mp 6621 7830 7853
mp 6636 7854 2683
mp 6651 7855 2683
mp 6916 7856 2683
mp 7622 7757 7857
subst 7602 7603 517 7618 7858
subst 7595 2374 369 7596 7859
subst 7587 6972 132 7588 7860
intro 7861
mp 7578 2683 2683
intro 7863
intro 7864
mp 7580 2683 7865
intro 7866
dne 7867
mp 7578 7862 7868
intro 7869
mp 6971 2683 2683
intro 7871
intro 7872
mp 7580 2683 7873
intro 7874
dne 7875
mp 6971 7870 7876
intro 7877
imp 6970 7581
imp 6548 89
imp 6547 7880
imp 7881 89
imp 6978 7882
imp 7883 89
imp 7879 7884
= 798 6935
imp 7886 89
all 7887
imp 7888 89
+ 6940 369
= 804 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7889 7895
imp 7896 89
= 2119 7021
imp 7898 89
all 7899
imp 7900 89
+ 7026 524
= 2005 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
= 517 2698
imp 7910 7076
imp 7911 89
imp 7071 7912
= 517 117
imp 7914 2345
imp 7915 89
imp 7080 7916
imp 7917 89
imp 7913 7918
imp 7919 89
imp 7049 7920
imp 7909 7921
imp 7018 7922
imp 7006 7923
imp 6994 7924
= 567 6770
imp 7926 89
all 7927
imp 7928 89
+ 6775 132
= 1999 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
= 1 7590
imp 7938 89
imp 7171 7939
imp 7940 89
imp 7170 7941
imp 1082 89
imp 7179 7943
imp 7944 89
imp 7178 7945
imp 7946 89
imp 7942 7947
imp 7948 89
imp 7148 7949
imp 7133 7950
imp 7937 7951
imp 7106 7952
imp 7094 7953
all 7954
= 6917 7198
imp 7956 89
all 7957
imp 7958 89
+ 7203 517
= 2524 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
= 5 4365
+ 369 2659
= 1 7969
imp 7970 89
imp 7968 7971
imp 7972 89
imp 7278 7973
= 5 369
imp 7975 2345
imp 7976 89
imp 7287 7977
imp 7978 89
imp 7974 7979
imp 7980 89
imp 7256 7981
imp 7241 7982
imp 7226 7983
imp 7967 7984
imp 7196 7985
all 7986
all 7987
= 2989 3112
imp 7989 89
all 7990
imp 7991 89
* 2988 2524
s 7993
= 567 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 132
= 2459 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
* 2988 2005
s 8008
= 670 8009
imp 8010 89
all 8011
imp 8012 89
* 1 8009
+ 8014 117
= 2313 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8013 8020
imp 8021 89
* 5874 2524
s 8023
= 174 8024
imp 8025 89
all 8026
imp 8027 89
* 1 8024
+ 8029 17
= 2459 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
* 5874 2005
s 8038
= 7 8039
imp 8040 89
all 8041
imp 8042 89
* 1 8039
+ 8044 5
= 2313 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8043 8050
imp 8051 89
= 3118 804
imp 8053 89
all 8054
imp 8055 89
= 1494 804
imp 8057 89
all 8058
imp 8059 89
= 59 811
imp 8061 89
all 8062
imp 8063 89
= 1 804
imp 1500 8065
imp 8064 8066
all 8067
imp 8068 89
imp 8060 8069
imp 8070 89
imp 8071 89
imp 8056 8072
imp 8073 89
= 5 2696
+ 117 4557
= 1 8076
imp 8077 89
imp 8075 8078
imp 8079 89
imp 8074 8080
imp 8074 89
imp 8082 2347
imp 8083 89
imp 8081 8084
imp 8085 89
imp 8052 8086
imp 8037 8087
imp 8022 8088
imp 8007 8089
imp 7992 8090
all 8091
all 8092
all 8093
* 568 2459
s 8095
= 567 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 132
= 2623 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
= 670 4894
imp 8110 89
all 8111
imp 8112 89
+ 4899 117
= 2524 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8113 8119
imp 8120 89
* 838 2459
s 8122
= 174 8123
imp 8124 89
all 8125
imp 8126 89
* 1 8123
+ 8128 17
= 2623 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
= 7 4909
imp 8137 89
all 8138
imp 8139 89
+ 4914 5
= 2524 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8140 8146
imp 8147 89
imp 8148 4769
imp 8136 8149
imp 8121 8150
imp 8109 8151
imp 4713 8152
all 8153
all 8154
all 8155
all 8156
spec 8157 524 2683
spec 8094 17 8158
spec 7988 5 8159
spec 7955 369 8160
spec 7925 132 8161
mp 6904 8162 2683
mp 6651 8163 2683
mp 6916 8164 2683
mp 6933 8165 2683
mp 7897 8166 2683
mp 7879 2683 2683
intro 8168
intro 8169
mp 7885 8167 8170
intro 8171
dne 8172
mp 6970 8173 2683
mp 7581 7878 8174
intro 8175
mp 7404 2683 2683
intro 8177
intro 8178
mp 7406 2683 8179
intro 8180
dne 8181
mp 7404 8176 8182
intro 8183
mp 7403 2683 2683
intro 8185
intro 8186
mp 7406 2683 8187
intro 8188
dne 8189
mp 7403 8184 8190
intro 8191
mp 7407 8192 2683
mp 7577 2683 8193
intro 8194
gen 8195
mp 7409 7572 8196
intro 8197
dne 8198
mp 6523 2683 8199
intro 8200
mp 6546 7565 8201
intro 8202
dne 8203
mp 6523 2683 8204
intro 8205
gen 8206
mp 6499 6516 8207
intro 8208
dne 8209
mp 6482 2683 8210
intro 8211
gen 8212
mp 6445 6477 8213
intro 8214
dne 8215
mp 6428 2683 8216
intro 8217
gen 8218
mp 6392 6424 8219
intro 8220
dne 8221
intro 8222
intro 8223
intro 8224
intro 8225
gen 8226
gen 8227
gen 8228
intro 8229
gen 8230
mp 6107 6378 8231
spec 6048 1662 8232
spec 5990 517 8233
spec 5931 5 8234
spec 5869 1 8235
spec 97 1662 2683
mp 5810 8236 8237
mp 2136 8238 2683
mp 2238 8239 2683
mp 2253 8240 2683
intro 8241
mp 2361 2683 2683
intro 8243
intro 8244
mp 2363 2683 8245
intro 8246
dne 8247
mp 2361 8242 8248
intro 8249
mp 2253 2683 2683
intro 8251
intro 8252
mp 2363 2683 8253
intro 8254
dne 8255
mp 2253 8250 8256
intro 8257
mp 2364 2683 2683
intro 8259
intro 8260
mp 2366 2683 8261
intro 8262
dne 8263
mp 2364 8258 8264
intro 8265
mp 2238 2683 2683
intro 8267
intro 8268
mp 2366 2683 8269
intro 8270
dne 8271
mp 2238 8266 8272
intro 8273
mp 2367 2683 2683
intro 8275
intro 8276
mp 2369 2683 8277
intro 8278
dne 8279
mp 2367 8274 8280
intro 8281
mp 1562 2683 2683
intro 8283
intro 8284
mp 2369 2683 8285
intro 8286
dne 8287
mp 1562 8282 8288
intro 8289
mp 2370 2683 2683
intro 8291
intro 8292
mp 2372 2683 8293
intro 8294
dne 8295
mp 2370 8290 8296
intro 8297
mp 2223 2683 2683
intro 8299
intro 8300
mp 2372 2683 8301
intro 8302
dne 8303
mp 2223 8298 8304
intro 8305
mp 2373 8306 2683
intro 8307
mp 2205 2683 2683
intro 8309
intro 8310
mp 2207 2683 8311
intro 8312
dne 8313
mp 2205 8308 8314
intro 8315
mp 2136 2683 2683
intro 8317
intro 8318
mp 2207 2683 8319
intro 8320
dne 8321
mp 2136 8316 8322
intro 8323
mp 2208 2683 2683
intro 8325
intro 8326
mp 2210 2683 8327
intro 8328
dne 8329
mp 2208 8324 8330
intro 8331
mp 2118 2683 2683
intro 8333
intro 8334
mp 2210 2683 8335
intro 8336
dne 8337
mp 2118 8332 8338
intro 8339
mp 2211 8340 2683
intro 8341
intro 8342
gen 8343
gen 8344
gen 8345
gen 8346
gen 8347
gen 8348
gen 8349
gen 8350
gen 8351
gen 8352
gen 8353
mp 2393 5806 8354
intro 8355
imp 1095 89
all 8357
imp 957 6558
= 1111 369
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 384 8364
imp 8365 89
imp 230 8366
imp 8367 89
imp 8359 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
spec 1143 17 2683
spec 8373 5 8374
all 961
imp 8376 89
spec 961 1 2683
imp 1510 956
= 6158 369
imp 8380 89
imp 936 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 364 8386
imp 8387 89
imp 8379 8388
imp 8389 89
imp 1510 6558
+ 1031 5
= 8392 369
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 901 8397
imp 8398 89
imp 364 8399
imp 8400 89
imp 8391 8401
imp 8402 89
imp 8403 960
imp 8390 8404
imp 1280 957
= 7 517
imp 8407 89
all 8408
imp 8409 89
= 6725 517
imp 8411 89
imp 8410 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 1286 8417
imp 8418 89
imp 8406 8419
imp 8420 89
imp 1280 2327
= 1300 517
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 936 8427
imp 8428 89
imp 1286 8429
imp 8430 89
imp 8422 8431
imp 8432 89
imp 8433 939
imp 8421 8434
all 8435
= 959 524
imp 8437 89
imp 901 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 498 8443
imp 8444 89
imp 958 8445
imp 8446 89
imp 956 6578
= 1084 524
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 428 8453
imp 8454 89
imp 498 8455
imp 8456 89
imp 8448 8457
imp 8458 89
= 1053 517
imp 8459 8460
imp 8447 8461
all 8462
all 8463
spec 1107 117 2683
spec 8464 17 8465
spec 8436 5 8466
spec 8405 1 8467
mp 970 8468 2683
mp 1095 8469 2683
mp 1054 8378 8470
intro 8471
mp 8377 2683 8472
intro 8473
gen 8474
mp 8358 8375 8475
intro 8476
dne 8477
intro 8478
gen 8479
gen 8480
gen 8481
mp 2103 8356 8482
intro 8483
+ 117 7649
* 524 8485
= 8 8486
imp 8487 89
all 8488
imp 8489 89
* 927 5
* 69 132
+ 8491 8492
* 1184 937
* 2070 17
* 353 369
+ 8495 8496
= 8497 1
* 17 132
* 5 8499
* 117 132
* 5 8501
+ 8500 8502
= 1 2082
= 2082 1
* 5 132
* 1152 8506
+ 117 132
* 17 369
* 8508 8509
= 8510 1
* 17 8506
* 117 8506
+ 8512 8513
* 117 8509
* 132 8509
+ 8515 8516
= 8517 1
+ 8500 8513
* 117 369
* 17 8520
+ 8521 8516
+ 8521 1
= 8522 8523
= 8516 1
* 6572 132
* 8499 1
* 17 1031
= 8527 8528
* 153 1
* 117 59
= 8530 8531
all 8532
spec 86 5 2683
spec 8533 117 8534
spec 8529 132 8535
* 153 132
* 151 369
* 1 369
= 8538 8539
* 1 132
= 1031 8541
spec 66 117 2683
spec 8542 5 8543
refl 8537
law 8545
subst 8540 153 6572 8544 8546
= 1 8538
* 151 1
* 132 70
= 8549 8550
* 1150 1
* 369 59
= 8552 8553
all 8554
spec 86 117 2683
spec 8555 5 8556
spec 8551 132 8557
subst 8548 8537 8513 8558 8546
subst 8525 8537 8526 8547 8559
subst 8525 8526 8502 8536 8560
refl 8519
law 8562
subst 8524 8513 8502 8561 8563
+ 1 8516
= 8517 8565
= 8515 1
* 5 17
* 8568 132
* 17 117
* 8570 1
* 17 243
= 8571 8572
spec 8533 17 8534
spec 8573 132 8574
= 8496 8539
* 1 117
= 243 8577
spec 66 17 2683
spec 8578 5 8579
refl 8492
law 8581
subst 8576 69 8568 8580 8582
= 1 8496
* 353 1
* 117 70
= 8585 8586
* 937 1
* 132 59
= 8588 8589
all 8590
spec 86 17 2683
spec 8591 5 8592
spec 8587 132 8593
subst 8584 8492 8512 8594 8582
subst 8567 8492 8569 8583 8595
subst 8567 8569 8500 8575 8596
refl 8514
law 8598
subst 8566 8512 8500 8597 8599
subst 8518 8519 8503 8564 8600
* 8508 1
+ 243 1031
= 8602 8603
* 7609 1
+ 1031 59
= 8605 8606
all 8607
spec 80 17 2683
spec 8608 117 8609
spec 8604 8506 8610
subst 8511 8514 8503 8601 8611
* 1152 937
* 8508 2081
= 8614 8602
= 1153 8539
spec 66 132 2683
spec 8616 5 8617
refl 8613
law 8619
subst 8615 937 8506 8618 8620
* 1 2081
= 2082 8622
spec 7612 17 7613
refl 8494
law 8625
subst 8623 1184 1152 8624 8626
subst 8505 8613 8507 8621 8627
subst 8505 8507 8503 8612 8628
subst 8504 8494 8503 8629 8626
+ 8502 8500
* 132 369
* 17 8632
+ 8633 1
+ 1 8633
= 8634 8635
spec 15 8502 2683
spec 8636 8500 8637
+ 8502 8492
+ 8633 8496
= 8640 8634
= 8496 1
subst 8642 8569 8500 8575 8583
refl 8639
law 8644
subst 8641 8492 8500 8643 8645
+ 1 8496
= 8497 8647
= 8495 1
* 8501 5
* 8632 17
= 8651 1
* 117 937
* 132 2081
= 8654 1031
refl 8653
law 8656
subst 8655 937 8506 8618 8657
* 8632 1
* 132 1153
= 8659 8660
spec 8555 132 8556
spec 8661 5 8662
subst 8652 8653 8513 8658 8663
subst 8652 8513 8502 8561 8664
= 8495 6268
spec 8616 117 8617
refl 8491
law 8668
subst 8666 927 8501 8667 8669
subst 8649 8650 8502 8665 8670
refl 8493
law 8672
subst 8648 8491 8502 8671 8673
subst 8498 8639 8631 8646 8674
subst 8498 8631 8503 8638 8675
subst 8498 8503 8494 8630 8676
* 6517 117
* 927 517
+ 8678 8679
+ 8680 1
= 8681 5
imp 8682 89
all 8683
imp 8684 89
* 1153 132
+ 1150 8686
+ 5 1031
* 369 8688
* 1312 369
+ 7649 8690
= 8691 1
* 1 8632
* 5 369
+ 8693 8694
= 1 2085
= 2085 1
+ 8541 5
* 369 8698
+ 8694 17
* 517 8700
= 8701 1
* 369 8541
+ 8703 1150
* 517 8694
+ 8705 7649
= 8706 1
+ 8693 1150
* 369 517
* 5 8709
+ 8710 7649
+ 8710 1
= 8711 8712
* 1 517
= 1314 8714
spec 66 369 2683
spec 8715 5 8716
refl 8708
law 8718
subst 8713 1150 8694 8717 8719
+ 1 7649
= 8706 8721
= 8705 1
* 1 2070
* 5 6517
= 8725 59
spec 8715 132 8716
refl 8724
law 8728
subst 8726 2070 8632 8727 8729
* 8539 132
* 5 517
* 8732 1
* 5 1314
= 8733 8734
spec 86 1 2683
spec 85 369 8736
spec 8735 132 8737
= 8690 8539
spec 8715 1 8716
refl 8686
law 8741
subst 8739 1153 8539 8740 8742
= 1 8690
* 1312 1
* 517 59
= 8745 8746
* 6562 1
* 524 59
= 8748 8749
all 8750
spec 86 369 2683
spec 8751 1 8752
spec 8747 132 8753
subst 8744 8686 8703 8754 8742
subst 8723 8686 8731 8743 8755
subst 8723 8731 8724 8738 8756
subst 8723 8724 8693 8730 8757
refl 8704
law 8759
subst 8722 8703 8693 8758 8760
subst 8707 8708 8695 8720 8761
+ 8694 1
* 517 8763
+ 8705 1314
= 8764 8765
* 524 8
* 524 1
+ 6562 8768
= 8767 8769
all 8770
spec 74 369 2683
spec 8771 8541 8772
spec 8766 5 8773
subst 8702 8704 8695 8762 8774
= 2085 1314
= 2084 1
+ 5 8541
= 25 42
spec 15 5 2683
spec 8779 8541 8780
= 2084 25
spec 8616 1 8617
refl 8688
law 8784
subst 8782 1031 8541 8783 8785
subst 8777 8778 8698 8781 8786
refl 8689
law 8788
subst 8776 8688 8698 8787 8789
subst 8697 8699 8695 8775 8790
subst 8696 8689 8695 8791 8789
+ 8694 8693
* 17 517
+ 8794 1
+ 1 8794
= 8795 8796
spec 15 8694 2683
spec 8797 8693 8798
+ 8694 8686
+ 8794 8690
= 8801 8795
= 8690 1
* 8732 369
= 8804 1
subst 8805 8724 8693 8730 8738
subst 8803 8731 8693 8806 8743
refl 8800
law 8808
subst 8802 8686 8693 8807 8809
+ 1 8690
= 8691 8811
refl 8687
law 8813
subst 8812 1150 8694 8717 8814
subst 8692 8800 8793 8810 8815
subst 8692 8793 8695 8799 8816
subst 8692 8695 8689 8792 8817
+ 8496 1
= 8819 8690
imp 8820 89
all 8821
imp 8822 89
+ 8495 1
= 8824 7649
imp 8825 89
all 8826
imp 8827 89
+ 8678 1
* 524 117
= 8829 8830
imp 8831 89
all 8832
imp 8833 89
+ 8679 1
= 8835 5
imp 8836 89
all 8837
imp 8838 89
+ 8830 5
= 8681 8840
imp 8841 89
all 8842
imp 8843 89
imp 8839 8844
imp 8834 8845
* 6552 132
+ 8847 1
* 695 132
= 8848 8849
imp 8850 89
all 8851
imp 8852 89
+ 8847 17
+ 8854 1
+ 8849 5
= 8855 8856
imp 8857 89
all 8858
imp 8859 89
imp 113 8860
imp 8853 8861
all 8862
* 7582 369
+ 8864 1
= 8865 117
imp 8866 89
all 8867
imp 8868 89
+ 8864 17
+ 8870 1
= 8871 140
imp 8872 89
all 8873
imp 8874 89
imp 113 8875
imp 8869 8876
all 8877
all 8878
spec 149 8491 2683
spec 8879 1150 8880
spec 8863 8492 8881
spec 8846 8686 8882
= 6518 524
imp 8884 89
all 8885
imp 8886 89
= 8829 6562
imp 8888 89
all 8889
imp 8890 89
imp 126 8891
imp 8887 8892
= 6553 695
imp 8894 89
all 8895
imp 8896 89
* 6552 17
+ 8898 1
= 8899 2745
imp 8900 89
all 8901
imp 8902 89
imp 113 8903
imp 8897 8904
all 8905
= 7583 117
imp 8907 89
all 8908
imp 8909 89
* 7582 17
+ 8911 1
= 8912 153
imp 8913 89
all 8914
imp 8915 89
imp 113 8916
imp 8910 8917
all 8918
all 8919
spec 162 927 2683
spec 8920 369 8921
spec 8906 5 8922
spec 8893 5 8923
mp 2075 8924 2683
mp 2735 8925 3893
mp 8828 8883 8926
= 1671 369
imp 8928 89
all 8929
imp 8930 89
= 6158 2374
imp 8932 89
all 8933
imp 8934 89
* 2374 5
= 8835 8936
imp 8937 89
all 8938
imp 8939 89
imp 1851 8940
imp 8935 8941
= 2071 2698
imp 8943 89
all 8944
imp 8945 89
* 2698 5
= 8824 8947
imp 8948 89
all 8949
imp 8950 89
imp 113 8951
imp 8946 8952
all 8953
= 6518 117
imp 8955 89
all 8956
imp 8957 89
* 6517 17
+ 8959 1
= 8960 153
imp 8961 89
all 8962
imp 8963 89
imp 113 8964
imp 8958 8965
all 8966
all 8967
spec 162 69 2683
spec 8968 1153 8969
spec 8954 132 8970
spec 8942 132 8971
mp 2079 8972 2683
spec 97 132 2683
mp 8931 8973 8974
mp 8823 8927 8975
subst 8685 8687 8689 8818 8976
subst 8490 8493 8494 8677 8977
intro 8978
intro 8979
gen 8980
gen 8981
gen 8982
gen 8983
gen 8984
gen 8985
mp 2097 8484 8986
intro 8987
= 6612 524
imp 8989 89
all 8990
imp 8991 89
= 6617 695
imp 8993 89
all 8994
imp 8995 89
= 7 1564
imp 8997 89
all 8998
imp 8999 89
+ 1569 5
= 132 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 9000 9006
imp 9007 89
= 1671 5
imp 9009 89
all 9010
imp 9011 89
imp 9008 9012
imp 1452 9013
imp 8996 9014
= 6675 799
imp 9016 89
all 9017
imp 9018 89
* 1662 524
s 9020
= 174 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 17
= 695 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
* 1662 132
s 9035
= 7 9036
imp 9037 89
all 9038
imp 9039 89
* 1 9036
+ 9041 5
= 369 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9040 9047
imp 9048 89
imp 9049 113
imp 9034 9050
imp 9019 9051
all 9052
= 118 821
imp 9054 89
all 9055
imp 9056 89
= 7 389
imp 9058 89
all 9059
imp 9060 89
+ 4189 5
= 517 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9061 9067
imp 9068 89
imp 9069 113
imp 1910 9070
imp 9057 9071
all 9072
all 9073
= 174 1912
imp 9075 89
all 9076
imp 9077 89
+ 1917 17
= 799 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9078 9084
imp 9085 89
imp 4212 113
imp 9086 9087
imp 1895 9088
all 9089
all 9090
imp 9074 9091
all 9092
= 2 799
imp 9094 89
all 9095
imp 9096 89
= 7 4568
imp 9098 89
all 9099
imp 9100 89
+ 4573 5
= 369 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9101 9107
imp 9108 89
imp 9109 113
imp 6183 9110
imp 9097 9111
all 9112
all 9113
ind 9074
= 670 2105
imp 9116 89
all 9117
imp 9118 89
+ 2110 117
= 799 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9119 9125
imp 9126 89
imp 6209 944
imp 9127 9128
= 174 4421
imp 9130 89
all 9131
imp 9132 89
+ 4426 17
= 821 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
= 7 4421
imp 9142 89
all 9143
imp 9144 89
+ 4426 5
= 821 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 9145 9151
imp 9152 89
imp 9153 109
imp 9141 9154
all 9155
= 7 5132
imp 9157 89
all 9158
imp 9159 89
+ 5137 5
= 828 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9160 9166
imp 9167 89
imp 9168 109
imp 5145 9169
all 9170
all 9171
= 804 467
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 465 9177
imp 9178 89
= 804 622
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 621 9184
imp 9185 89
imp 9186 109
imp 9179 9187
all 9188
all 9189
all 9190
spec 635 524 2683
spec 9191 517 9192
spec 9172 0 9193
spec 9156 5 9194
spec 9129 0 9195
mp 6183 9196 2683
mp 752 9197 2683
refl 5
law 9199
subst 1109 5 0 9198 9200
spec 102 1 2683
subst 209 0 5 9201 9202
intro 9203
intro 9204
intro 9205
gen 9206
gen 9207
mp 9114 9115 9208
= 7 6011
imp 9210 89
all 9211
imp 9212 89
+ 6016 5
= 821 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9213 9219
imp 9220 89
imp 9221 89
all 9222
imp 2523 89
all 9224
imp 9225 89
= 804 323
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 312 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
all 9236
spec 340 695 2683
spec 9237 524 9238
spec 9226 17 9239
* 568 524
s 9241
= 7 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 5
= 695 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
imp 9255 89
all 9256
* 173 695
s 9258
= 7 9259
imp 9260 89
all 9261
imp 9262 89
* 1 9259
+ 9264 5
= 799 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9263 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
= 821 323
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 312 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
all 9285
spec 340 517 2683
spec 9286 369 9287
spec 9275 117 9288
= 2171 5
imp 9290 89
all 9291
imp 9292 89
imp 9293 1659
imp 9294 89
= 59 1716
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9295 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
= 117 6
imp 9305 9307
imp 9306 943
imp 9309 89
imp 9308 9310
= 567 855
imp 9312 89
all 9313
imp 9314 89
+ 860 132
= 828 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
= 174 823
imp 9324 89
all 9325
imp 9326 89
+ 829 17
= 828 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9327 9333
imp 9334 89
= 798 804
imp 9336 89
all 9337
imp 9338 89
= 6917 811
imp 9340 89
all 9341
imp 9342 89
= 670 6430
imp 9344 89
all 9345
imp 9346 89
+ 6435 117
= 804 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9347 9353
imp 9354 89
* 1717 828
s 9356
= 7 9357
imp 9358 89
all 9359
imp 9360 89
* 1 9357
+ 9362 5
= 804 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
= 2006 5
imp 9371 89
all 9372
imp 9373 89
imp 9374 1659
imp 9375 89
= 59 1876
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9376 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
= 1 173
imp 9386 9387
imp 9386 89
imp 9389 1109
imp 9390 89
imp 9388 9391
imp 9392 89
imp 9370 9393
imp 9355 9394
imp 9343 9395
= 2119 1999
imp 9397 89
all 9398
imp 9399 89
= 7 6887
imp 9401 89
all 9402
imp 9403 89
+ 6892 5
= 811 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9404 9410
imp 9411 89
= 2314 5
imp 9413 89
all 9414
imp 9415 89
imp 9416 1659
imp 9417 89
= 59 1437
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9418 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 1391
imp 9428 89
imp 9430 1394
imp 9431 89
imp 9429 9432
imp 9433 89
imp 9412 9434
imp 6596 9435
imp 9400 9436
all 9437
= 670 2005
imp 9439 89
all 9440
imp 9441 89
* 288 811
s 9443
= 174 9444
imp 9445 89
all 9446
imp 9447 89
* 1 9444
+ 9449 17
= 1999 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9448 9455
imp 9456 89
* 1472 811
s 9458
= 7 9459
imp 9460 89
all 9461
imp 9462 89
* 1 9459
+ 9464 5
= 1999 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9463 9470
imp 9471 89
+ 2524 1
= 9473 5
imp 9474 89
all 9475
imp 9476 89
imp 9477 1659
imp 9478 89
imp 9479 1858
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 1391
imp 9484 89
imp 9486 1394
imp 9487 89
imp 9485 9488
imp 9489 89
imp 9472 9490
imp 9457 9491
imp 9442 9492
all 9493
all 9494
spec 9495 132 2683
spec 9438 5 9496
spec 9396 117 9497
mp 9339 9498 2683
mp 9335 9499 2683
mp 9323 9500 2683
mp 9309 2683 2683
intro 9502
intro 9503
mp 9311 9501 9504
intro 9505
dne 9506
mp 9306 9507 2683
subst 6558 117 5 9508 6560
= 133 17
imp 9510 89
all 9511
imp 9512 89
imp 113 640
imp 9513 9514
all 9515
spec 130 5 2683
spec 9516 1 9517
spec 128 17 9518
= 1671 804
imp 9520 89
all 9521
imp 9522 89
= 1847 811
imp 9524 89
all 9525
imp 9526 89
* 1716 695
s 9528
= 7 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 5
= 799 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
imp 9542 126
imp 9355 9543
imp 9527 9544
= 6612 1999
imp 9546 89
all 9547
imp 9548 89
* 1876 799
s 9550
= 7 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 5
= 821 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
imp 9564 113
imp 6596 9565
imp 9549 9566
all 9567
spec 9568 5 2683
spec 9545 1 9569
= 1671 568
imp 9571 89
all 9572
imp 9573 89
= 1847 1716
imp 9575 89
all 9576
imp 9577 89
= 6917 5
imp 9579 89
all 9580
imp 9581 89
imp 9582 1851
imp 9578 9583
= 6612 17
imp 9585 89
all 9586
imp 9587 89
= 6612 5
imp 9589 89
all 9590
imp 9591 89
imp 113 9592
imp 9588 9593
all 9594
spec 130 132 2683
spec 9595 566 9596
spec 9584 828 9597
spec 107 132 2683
mp 9574 9598 9599
mp 9339 9600 2683
mp 9523 9570 9601
mp 9335 9602 2683
mp 9255 9603 2683
mp 113 9519 9604
imp 9305 428
imp 9606 89
imp 269 9607
s 2000
* 9609 5
s 9610
= 798 9611
imp 9612 89
all 9613
imp 9614 89
* 1 9611
+ 9616 369
= 17 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9615 9622
imp 9623 89
= 670 2525
imp 9625 89
all 9626
imp 9627 89
= 2460 117
imp 9629 89
all 9630
imp 9631 89
imp 9632 1507
imp 9633 89
= 938 1982
imp 9635 89
imp 936 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 364 9641
imp 9642 89
imp 1511 9643
imp 9644 89
imp 9645 1524
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9634 9650
imp 9634 89
imp 9652 1394
imp 9653 89
imp 9651 9654
imp 9655 89
imp 1751 9656
imp 474 9657
imp 9628 9658
all 9659
all 9660
all 9661
imp 9662 89
imp 9624 9663
imp 9664 89
imp 9665 89
imp 1715 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
= 670 9611
imp 9675 89
all 9676
imp 9677 89
+ 9616 117
= 17 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9678 9684
imp 9685 89
= 938 828
imp 9687 89
imp 936 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 364 9693
imp 9694 89
imp 1511 9695
imp 9696 89
imp 9697 1524
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9634 9702
imp 9703 9654
imp 9704 89
imp 1751 9705
imp 474 9706
imp 9628 9707
all 9708
all 9709
all 9710
imp 9711 89
imp 9686 9712
imp 9713 89
imp 9714 89
imp 1715 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
= 567 3899
imp 9724 89
all 9725
imp 9726 89
+ 3904 132
= 17 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
= 938 804
imp 9736 89
imp 936 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 364 9742
imp 9743 89
imp 1511 9744
imp 9745 89
imp 9746 1524
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 3922 9751
imp 9752 3942
imp 9753 89
imp 1751 9754
imp 474 9755
imp 3916 9756
all 9757
all 9758
all 9759
imp 9760 89
imp 9735 9761
imp 9762 89
imp 9763 89
imp 1715 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
= 670 3899
imp 9773 89
all 9774
imp 9775 89
+ 3904 117
= 17 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9776 9782
imp 9783 89
= 938 2988
imp 9785 89
imp 936 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 364 9791
imp 9792 89
imp 1511 9793
imp 9794 89
imp 9795 1524
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 3922 9800
imp 9801 3942
imp 9802 89
imp 1751 9803
imp 474 9804
imp 3916 9805
all 9806
all 9807
all 9808
imp 9809 89
imp 9784 9810
imp 9811 89
imp 9812 89
imp 1715 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9386 191
imp 9822 89
imp 113 9823
imp 9824 89
imp 9821 9825
imp 9772 9826
imp 9343 9827
= 567 3972
imp 9829 89
all 9830
imp 9831 89
+ 3977 132
= 17 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
imp 3995 1529
imp 9841 4015
imp 9842 89
imp 1751 9843
imp 474 9844
imp 3989 9845
all 9846
all 9847
all 9848
imp 9849 89
imp 9840 9850
imp 9851 89
imp 9852 89
imp 1715 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 3995 1624
imp 9862 4015
imp 9863 89
imp 1751 9864
imp 474 9865
imp 3989 9866
all 9867
all 9868
all 9869
imp 9870 89
imp 3985 9871
imp 9872 89
imp 9873 89
imp 1715 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9428 191
imp 9883 89
imp 113 9884
imp 9885 89
imp 9882 9886
imp 9861 9887
imp 9400 9888
all 9889
= 567 2528
imp 9891 89
all 9892
imp 9893 89
+ 2533 132
= 17 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 2555 1773
imp 9903 2559
imp 9904 89
imp 1751 9905
imp 474 9906
imp 2547 9907
all 9908
all 9909
all 9910
imp 9911 89
imp 9902 9912
imp 9913 89
imp 9914 89
imp 1715 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 2555 1825
imp 9924 2559
imp 9925 89
imp 1751 9926
imp 474 9927
imp 2547 9928
all 9929
all 9930
all 9931
imp 9932 89
imp 2541 9933
imp 9934 89
imp 9935 89
imp 1715 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9484 191
imp 9945 89
imp 113 9946
imp 9947 89
imp 9944 9948
imp 9923 9949
imp 9442 9950
all 9951
all 9952
imp 2935 1773
imp 9954 2939
imp 9955 89
imp 1751 9956
imp 474 9957
imp 1736 9958
all 9959
all 9960
all 9961
imp 9962 89
imp 1732 9963
imp 9964 89
imp 9965 89
imp 1715 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 2935 1825
imp 9975 2939
imp 9976 89
imp 1751 9977
imp 474 9978
imp 1736 9979
all 9980
all 9981
all 9982
imp 9983 89
imp 1809 9984
imp 9985 89
imp 9986 89
imp 1715 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 2471 191
imp 9996 89
imp 113 9997
imp 9998 89
imp 9995 9999
imp 9974 10000
imp 1700 10001
all 10002
all 10003
all 10004
spec 1874 804 2683
spec 10005 828 10006
spec 9953 132 10007
spec 9890 1 10008
spec 9828 17 10009
mp 9339 10010 2683
imp 9784 9761
imp 10012 89
imp 10013 89
imp 1715 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 9542 10022
imp 9527 10023
= 25 1999
imp 10025 89
all 10026
imp 10027 89
* 173 799
s 10029
= 7 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 5
= 821 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
imp 3995 2028
imp 10044 4015
imp 10045 89
imp 1751 10046
imp 474 10047
imp 3989 10048
all 10049
all 10050
all 10051
imp 10052 89
imp 3985 10053
imp 10054 89
imp 10055 89
imp 1715 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10043 10064
imp 10028 10065
all 10066
spec 10067 132 2683
spec 10024 1 10068
mp 9523 10069 2683
mp 9255 10070 2683
intro 10071
mp 9523 10072 9601
mp 9723 10011 10073
* 838 524
s 10075
= 670 10076
imp 10077 89
all 10078
imp 10079 89
* 1 10076
+ 10081 117
= 695 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
* 1717 695
s 10090
= 7 10091
imp 10092 89
all 10093
imp 10094 89
* 1 10091
+ 10096 5
= 799 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10095 10102
imp 10103 89
imp 10104 9821
imp 9343 10105
spec 10067 566 2683
spec 10106 17 10107
mp 9339 10108 2683
mp 10089 10109 2683
mp 9674 10074 10110
mp 269 2683 2683
intro 10112
intro 10113
mp 9608 10111 10114
intro 10115
dne 10116
mp 269 9605 10117
subst 368 5 117 9509 10118
mp 137 2683 10119
intro 10120
mp 9308 2683 2683
intro 10122
intro 10123
mp 9311 9501 10124
intro 10125
dne 10126
mp 9305 10127 2683
subst 6558 117 6 10128 6560
= 670 173
imp 10130 89
all 10131
imp 10132 89
= 670 5
imp 10134 89
all 10135
imp 10136 89
imp 191 10137
imp 10133 10138
= 567 17
imp 10140 89
all 10141
imp 10142 89
= 567 5
imp 10144 89
all 10145
imp 10146 89
imp 113 10147
imp 10143 10148
all 10149
spec 130 6 2683
spec 10150 198 10151
spec 10139 17 10152
= 670 6
imp 10154 89
all 10155
imp 10156 89
imp 126 10157
spec 180 5 2683
spec 10158 1 10159
mp 113 10160 9604
mp 178 10153 10161
mp 9606 2683 2683
intro 10163
intro 10164
mp 9608 10111 10165
intro 10166
dne 10167
mp 9305 10168 2683
mp 428 10162 10169
subst 368 6 117 10129 10170
mp 137 2683 10171
intro 10172
mp 9306 10121 10173
intro 10174
dne 10175
mp 137 2683 10176
intro 10177
gen 10178
mp 9257 9289 10179
intro 10180
dne 10181
mp 122 2683 10182
intro 10183
gen 10184
mp 9223 9240 10185
intro 10186
dne 10187
intro 10188
intro 10189
intro 10190
gen 10191
gen 10192
intro 10193
gen 10194
mp 9093 9209 10195
spec 9074 517 10196
spec 9053 117 10197
spec 9015 1 10198
spec 97 517 2683
mp 8992 10199 10200
mp 1891 10201 2683
mp 1970 10202 2683
intro 10203
mp 2056 2683 2683
intro 10205
intro 10206
mp 2058 2683 10207
intro 10208
dne 10209
mp 2056 10204 10210
intro 10211
mp 1970 2683 2683
intro 10213
intro 10214
mp 2058 2683 10215
intro 10216
dne 10217
mp 1970 10212 10218
intro 10219
mp 2059 10220 2683
intro 10221
mp 1949 2683 2683
intro 10223
intro 10224
mp 1951 2683 10225
intro 10226
dne 10227
mp 1949 10222 10228
intro 10229
mp 1891 2683 2683
intro 10231
intro 10232
mp 1951 2683 10233
intro 10234
dne 10235
mp 1891 10230 10236
intro 10237
mp 1952 2683 2683
intro 10239
intro 10240
mp 1954 2683 10241
intro 10242
dne 10243
mp 1952 10238 10244
intro 10245
mp 767 2683 2683
intro 10247
intro 10248
mp 1954 2683 10249
intro 10250
dne 10251
mp 767 10246 10252
intro 10253
mp 1955 10254 2683
intro 10255
intro 10256
gen 10257
gen 10258
gen 10259
gen 10260
gen 10261
gen 10262
gen 10263
gen 10264
mp 2069 8988 10265
intro 10266
imp 9592 1659
imp 10268 89
= 59 568
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10269 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 905
imp 10280 89
imp 122 10281
imp 10282 89
imp 6816 1659
imp 10284 89
imp 10285 9300
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 725
imp 10291 89
imp 137 10292
imp 10293 89
* 6918 5
s 10295
= 798 10296
imp 10297 89
all 10298
imp 10299 89
* 1 10296
+ 10301 369
= 17 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 10300 10307
imp 10308 89
= 670 1982
imp 10310 89
all 10311
imp 10312 89
= 1926 117
imp 10314 89
all 10315
imp 10316 89
imp 10317 1507
imp 10318 89
imp 10319 9650
imp 10319 89
imp 10321 1394
imp 10322 89
imp 10320 10323
imp 10324 89
imp 1751 10325
imp 474 10326
imp 10313 10327
all 10328
all 10329
all 10330
imp 10331 89
imp 10309 10332
imp 10333 89
imp 10334 89
imp 1715 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
= 1671 132
imp 10343 89
all 10344
imp 10345 89
imp 6826 1659
imp 10347 89
imp 10348 9381
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
= 798 132
imp 10354 89
all 10355
imp 10356 89
imp 10353 10357
imp 10358 89
imp 10346 10359
imp 10360 89
= 1847 369
imp 10362 89
all 10363
imp 10364 89
imp 1661 9423
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
= 6917 369
imp 10371 89
all 10372
imp 10373 89
imp 10370 10374
imp 10375 89
imp 10365 10376
imp 10377 89
+ 6918 1
= 10379 1437
imp 10380 89
all 10381
imp 10382 89
imp 10383 10374
imp 10384 89
imp 10365 10385
= 6675 1437
imp 10387 89
all 10388
imp 10389 89
= 1494 1437
imp 10391 89
all 10392
imp 10393 89
= 1 1437
imp 1500 10395
imp 1666 10396
all 10397
imp 10398 89
imp 10394 10399
imp 10400 89
imp 10401 89
imp 10390 10402
imp 10403 89
* 1437 1
= 10405 1876
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10404 10410
imp 10411 89
imp 10383 10412
* 6918 117
s 10414
= 6917 10415
imp 10416 89
all 10417
imp 10418 89
* 1 10415
+ 10420 517
= 132 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 10419 10426
imp 10427 89
imp 10319 9702
imp 10429 10323
imp 10430 89
imp 1607 10431
imp 1592 10432
imp 10313 10433
all 10434
all 10435
all 10436
imp 10437 89
imp 10428 10438
imp 10439 89
imp 10440 89
imp 1562 10441
imp 10442 89
* 7019 132
s 10444
= 2119 10445
imp 10446 89
all 10447
imp 10448 89
* 1 10445
+ 10450 524
= 369 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10449 10456
imp 10457 89
= 670 2988
imp 10459 89
all 10460
imp 10461 89
imp 1509 9751
imp 10463 1533
imp 10464 89
imp 4626 10465
imp 4611 10466
imp 10462 10467
all 10468
all 10469
all 10470
imp 10471 89
imp 10458 10472
imp 10473 89
imp 10474 89
imp 4581 10475
imp 10476 89
* 7019 17
s 10478
= 6917 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 517
= 117 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
imp 1509 9800
imp 10493 1533
imp 10494 89
imp 4212 10495
imp 4197 10496
imp 10462 10497
all 10498
all 10499
all 10500
imp 10501 89
imp 10492 10502
imp 10503 89
imp 10504 89
imp 4169 10505
imp 10506 89
= 7 1662
imp 10508 89
all 10509
imp 10510 89
imp 10511 10367
= 6612 517
imp 10513 89
all 10514
imp 10515 89
= 2119 517
imp 10517 89
all 10518
imp 10519 89
imp 10511 10520
imp 10521 89
imp 10516 10522
imp 10523 89
imp 10512 10524
imp 10507 10525
imp 10477 10526
= 5815 2225
imp 10528 89
all 10529
imp 10530 89
+ 2230 695
= 517 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10531 10537
imp 10538 89
imp 2177 1529
imp 10540 2197
imp 10541 89
imp 1925 10542
imp 1910 10543
imp 2140 10544
all 10545
all 10546
all 10547
imp 10548 89
imp 10539 10549
imp 10550 89
imp 10551 89
imp 767 10552
imp 10553 89
= 174 2240
imp 10555 89
all 10556
imp 10557 89
+ 2245 17
= 132 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 2177 1624
imp 10567 2197
imp 10568 89
imp 1607 10569
imp 1592 10570
imp 2140 10571
all 10572
all 10573
all 10574
imp 10575 89
imp 10566 10576
imp 10577 89
imp 10578 89
imp 1562 10579
imp 10580 89
= 7 2120
imp 10582 89
all 10583
imp 10584 89
imp 2970 1659
imp 10586 89
imp 10587 1667
imp 10588 89
imp 10585 10589
= 6617 17
imp 10591 89
all 10592
imp 10593 89
= 5815 17
imp 10595 89
all 10596
imp 10597 89
imp 10585 10598
imp 10599 89
imp 10594 10600
imp 10601 89
imp 10590 10602
imp 10581 10603
imp 10554 10604
all 10605
= 3896 5832
imp 10607 89
all 10608
imp 10609 89
+ 5837 799
= 524 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10610 10616
imp 10617 89
imp 2012 2193
imp 10619 2032
imp 10620 89
imp 1487 10621
imp 1471 10622
imp 2004 10623
all 10624
all 10625
all 10626
imp 10627 89
imp 10618 10628
imp 10629 89
imp 10630 89
imp 1436 10631
imp 10632 89
= 369 1555
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 1553 10638
imp 10639 89
* 1983 117
s 10641
= 174 10642
imp 10643 89
all 10644
imp 10645 89
* 1 10642
+ 10647 17
= 369 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10646 10653
imp 10654 89
= 695 1585
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 1583 10660
imp 10661 89
= 695 1600
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 1598 10667
imp 10668 89
= 938 2000
imp 10670 89
imp 936 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 364 10676
imp 10677 89
imp 1511 10678
imp 10679 89
imp 10680 1524
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 2012 10685
imp 10686 2032
imp 10687 89
imp 10669 10688
imp 10662 10689
imp 2004 10690
all 10691
all 10692
all 10693
imp 10694 89
imp 10655 10695
imp 10696 89
imp 10697 89
imp 10640 10698
imp 10699 89
= 7 1982
imp 10701 89
all 10702
imp 10703 89
= 59 2120
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 1932 10709
imp 10710 89
imp 10704 10711
= 3896 17
imp 10713 89
all 10714
imp 10715 89
imp 10704 10716
imp 10717 89
imp 6822 10718
imp 10719 89
imp 10712 10720
imp 10700 10721
imp 10633 10722
all 10723
all 10724
= 2409 5891
imp 10726 89
all 10727
imp 10728 89
+ 5896 821
= 695 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
= 670 2254
imp 10738 89
all 10739
imp 10740 89
= 2314 117
imp 10742 89
all 10743
imp 10744 89
imp 10745 1507
imp 10746 89
= 938 2005
imp 10748 89
imp 936 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 364 10754
imp 10755 89
imp 1511 10756
imp 10757 89
imp 10758 1524
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10747 10763
imp 10747 89
imp 10765 1394
imp 10766 89
imp 10764 10767
imp 10768 89
imp 5160 10769
imp 5145 10770
imp 10741 10771
all 10772
all 10773
all 10774
imp 10775 89
imp 10737 10776
imp 10777 89
imp 10778 89
imp 752 10779
imp 10780 89
* 5874 117
s 10782
= 174 10783
imp 10784 89
all 10785
imp 10786 89
* 1 10783
+ 10788 17
= 132 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10787 10794
imp 10795 89
= 938 2254
imp 10797 89
imp 936 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 364 10803
imp 10804 89
imp 1511 10805
imp 10806 89
imp 10807 1524
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10747 10812
imp 10813 10767
imp 10814 89
imp 1607 10815
imp 1592 10816
imp 10741 10817
all 10818
all 10819
all 10820
imp 10821 89
imp 10796 10822
imp 10823 89
imp 10824 89
imp 1562 10825
imp 10826 89
= 7 2988
imp 10828 89
all 10829
imp 10830 89
imp 3336 1659
imp 10832 89
= 59 1982
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10833 10838
imp 10839 89
imp 10831 10840
= 2409 17
imp 10842 89
all 10843
imp 10844 89
imp 10831 10845
imp 10846 89
imp 7844 10847
imp 10848 89
imp 10841 10849
imp 10827 10850
imp 10781 10851
all 10852
all 10853
all 10854
= 798 5952
imp 10856 89
all 10857
imp 10858 89
+ 5957 369
= 799 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10859 10865
imp 10866 89
= 670 3175
imp 10868 89
all 10869
imp 10870 89
= 9473 117
imp 10872 89
all 10873
imp 10874 89
imp 10875 1507
imp 10876 89
= 938 2313
imp 10878 89
imp 936 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 364 10884
imp 10885 89
imp 1511 10886
imp 10887 89
imp 10888 1524
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10877 10893
imp 10877 89
imp 10895 1394
imp 10896 89
imp 10894 10897
imp 10898 89
imp 2170 10899
imp 2155 10900
imp 10871 10901
all 10902
all 10903
all 10904
imp 10905 89
imp 10867 10906
imp 10907 89
imp 10908 89
imp 2118 10909
imp 10910 89
= 174 2604
imp 10912 89
all 10913
imp 10914 89
+ 2609 17
= 132 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10915 10921
imp 10922 89
= 938 3175
imp 10924 89
imp 936 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 364 10930
imp 10931 89
imp 1511 10932
imp 10933 89
imp 10934 1524
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10877 10939
imp 10940 10897
imp 10941 89
imp 1607 10942
imp 1592 10943
imp 10871 10944
all 10945
all 10946
all 10947
imp 10948 89
imp 10923 10949
imp 10950 89
imp 10951 89
imp 1562 10952
imp 10953 89
= 7 1608
imp 10955 89
all 10956
imp 10957 89
= 59 2988
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 9295 10963
imp 10964 89
imp 10958 10965
imp 10958 1679
imp 10967 89
imp 1675 10968
imp 10969 89
imp 10966 10970
imp 10954 10971
imp 10911 10972
all 10973
all 10974
all 10975
all 10976
= 821 1429
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 1427 10982
imp 10983 89
* 9609 517
s 10985
= 798 10986
imp 10987 89
all 10988
imp 10989 89
* 1 10986
+ 10991 369
= 821 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 10990 10997
imp 10998 89
= 811 1464
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 1462 11004
imp 11005 89
= 811 1480
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 1478 11011
imp 11012 89
= 938 2524
imp 11014 89
imp 936 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 364 11020
imp 11021 89
imp 1511 11022
imp 11023 89
imp 11024 1524
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 9634 11029
imp 11030 9654
imp 11031 89
imp 11013 11032
imp 11006 11033
imp 9628 11034
all 11035
all 11036
all 11037
imp 11038 89
imp 10999 11039
imp 11040 89
imp 11041 89
imp 10984 11042
imp 11043 89
* 9609 117
s 11045
= 174 11046
imp 11047 89
all 11048
imp 11049 89
* 1 11046
+ 11051 17
= 132 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11050 11057
imp 11058 89
= 938 2525
imp 11060 89
imp 936 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 364 11066
imp 11067 89
imp 1511 11068
imp 11069 89
imp 11070 1524
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 9634 11075
imp 11076 9654
imp 11077 89
imp 1607 11078
imp 1592 11079
imp 9628 11080
all 11081
all 11082
all 11083
imp 11084 89
imp 11059 11085
imp 11086 89
imp 11087 89
imp 1562 11088
imp 11089 89
= 7 2000
imp 11091 89
all 11092
imp 11093 89
= 59 1608
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 9376 11099
imp 11100 89
imp 11094 11101
imp 11094 1679
imp 11103 89
imp 1675 11104
imp 11105 89
imp 11102 11106
imp 11090 11107
imp 11044 11108
all 11109
all 11110
all 11111
all 11112
all 11113
* 3897 517
s 11115
= 798 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 369
= 524 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
= 938 2459
imp 11130 89
imp 936 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 364 11136
imp 11137 89
imp 1511 11138
imp 11139 89
imp 11140 1524
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 3922 11145
imp 11146 3942
imp 11147 89
imp 1487 11148
imp 1471 11149
imp 3916 11150
all 11151
all 11152
all 11153
imp 11154 89
imp 11129 11155
imp 11156 89
imp 11157 89
imp 1436 11158
imp 11159 89
* 3897 117
s 11161
= 174 11162
imp 11163 89
all 11164
imp 11165 89
* 1 11162
+ 11167 17
= 132 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11166 11173
imp 11174 89
= 938 2618
imp 11176 89
imp 936 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 364 11182
imp 11183 89
imp 1511 11184
imp 11185 89
imp 11186 1524
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 3922 11191
imp 11192 3942
imp 11193 89
imp 1607 11194
imp 1592 11195
imp 3916 11196
all 11197
all 11198
all 11199
imp 11200 89
imp 11175 11201
imp 11202 89
imp 11203 89
imp 1562 11204
imp 11205 89
= 7 2254
imp 11207 89
all 11208
imp 11209 89
= 59 2000
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 9418 11215
imp 11216 89
imp 11210 11217
imp 11210 1679
imp 11219 89
imp 1675 11220
imp 11221 89
imp 11218 11222
imp 11206 11223
imp 11160 11224
all 11225
all 11226
all 11227
all 11228
all 11229
all 11230
imp 3995 3938
imp 11232 4015
imp 11233 89
imp 1487 11234
imp 1471 11235
imp 1456 11236
all 11237
all 11238
all 11239
imp 11240 89
imp 1452 11241
imp 11242 89
imp 11243 89
imp 1436 11244
imp 11245 89
= 938 3095
imp 11247 89
imp 936 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 364 11253
imp 11254 89
imp 1511 11255
imp 11256 89
imp 11257 1524
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 3995 11262
imp 11263 4015
imp 11264 89
imp 1607 11265
imp 1592 11266
imp 1456 11267
all 11268
all 11269
all 11270
imp 11271 89
imp 1577 11272
imp 11273 89
imp 11274 89
imp 1562 11275
imp 11276 89
= 59 2254
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 9479 11282
imp 11283 89
imp 1643 11284
imp 11285 1683
imp 11277 11286
imp 11246 11287
all 11288
all 11289
all 11290
all 11291
all 11292
all 11293
all 11294
imp 2555 1529
imp 11296 2559
imp 11297 89
imp 1487 11298
imp 1471 11299
imp 1456 11300
all 11301
all 11302
all 11303
imp 11304 89
imp 1452 11305
imp 11306 89
imp 11307 89
imp 1436 11308
imp 11309 89
imp 2555 1624
imp 11311 2559
imp 11312 89
imp 1607 11313
imp 1592 11314
imp 1456 11315
all 11316
all 11317
all 11318
imp 11319 89
imp 1577 11320
imp 11321 89
imp 11322 89
imp 1562 11323
imp 11324 89
imp 2466 1667
imp 11326 89
imp 1643 11327
imp 11328 1683
imp 11325 11329
imp 11310 11330
all 11331
all 11332
all 11333
all 11334
all 11335
all 11336
all 11337
all 11338
spec 1695 695 2683
spec 11339 517 11340
spec 11295 1876 11341
spec 11231 117 11342
spec 11114 17 11343
spec 10977 369 11344
spec 10855 5 11345
spec 10725 1 11346
spec 10606 132 11347
spec 10527 1876 11348
mp 10443 11349 2683
mp 10337 11350 2683
spec 186 1876 2683
mp 10383 11352 2683
intro 11353
dne 11354
intro 11355
mp 10413 11351 11356
mp 10365 2683 2683
intro 11358
intro 11359
mp 10386 11357 11360
intro 11361
dne 11362
mp 10365 2683 11363
= 2119 2240
imp 11365 89
all 11366
imp 11367 89
+ 2245 524
= 132 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
imp 11376 10576
imp 11377 89
imp 11378 89
imp 1562 11379
imp 11380 89
= 6617 524
imp 11382 89
all 11383
imp 11384 89
= 5815 524
imp 11386 89
all 11387
imp 11388 89
imp 10585 11389
imp 11390 89
imp 11385 11391
imp 11392 89
imp 10590 11393
imp 11381 11394
imp 10554 11395
= 174 5847
imp 11397 89
all 11398
imp 11399 89
+ 5852 17
= 369 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11400 11406
imp 11407 89
imp 4626 10688
imp 4611 11409
imp 2004 11410
all 11411
all 11412
all 11413
imp 11414 89
imp 11408 11415
imp 11416 89
imp 11417 89
imp 4581 11418
imp 11419 89
imp 11420 10721
imp 10633 11421
all 11422
= 517 1555
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 1553 11428
imp 11429 89
= 517 10789
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 10787 11435
imp 11436 89
= 799 1585
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 1583 11442
imp 11443 89
= 799 1600
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 1598 11449
imp 11450 89
imp 11451 10815
imp 11444 11452
imp 10741 11453
all 11454
all 11455
all 11456
imp 11457 89
imp 11437 11458
imp 11459 89
imp 11460 89
imp 11430 11461
imp 11462 89
imp 11463 10850
imp 10781 11464
all 11465
all 11466
= 2794 5952
imp 11468 89
all 11469
imp 11470 89
+ 5957 828
= 799 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11471 11477
imp 11478 89
imp 11479 10906
imp 11480 89
imp 11481 89
imp 2118 11482
imp 11483 89
= 2740 17
imp 11485 89
all 11486
imp 11487 89
= 2794 17
imp 11489 89
all 11490
imp 11491 89
imp 10958 11492
imp 11493 89
imp 11488 11494
imp 11495 89
imp 10966 11496
imp 10954 11497
imp 11484 11498
all 11499
all 11500
all 11501
= 221 4421
imp 11503 89
all 11504
imp 11505 89
+ 4426 0
= 821 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11506 11512
imp 11513 89
* 9609 799
s 11515
= 798 11516
imp 11517 89
all 11518
imp 11519 89
* 1 11516
+ 11521 369
= 821 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11520 11527
imp 11528 89
* 288 804
s 11530
= 174 11531
imp 11532 89
all 11533
imp 11534 89
* 1 11531
+ 11536 17
= 811 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11535 11542
imp 11543 89
* 1472 804
s 11545
= 7 11546
imp 11547 89
all 11548
imp 11549 89
* 1 11546
+ 11551 5
= 811 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11550 11557
imp 11558 89
imp 11559 11032
imp 11544 11560
imp 9628 11561
all 11562
all 11563
all 11564
imp 11565 89
imp 11529 11566
imp 11567 89
imp 11568 89
imp 11514 11569
imp 11570 89
imp 11571 11108
all 11572
all 11573
all 11574
all 11575
= 828 1429
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 1427 11581
imp 11582 89
= 828 11122
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11120 11588
imp 11589 89
= 1999 1464
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 1462 11595
imp 11596 89
= 1999 1480
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
imp 1478 11602
imp 11603 89
imp 11604 11148
imp 11597 11605
imp 3916 11606
all 11607
all 11608
all 11609
imp 11610 89
imp 11590 11611
imp 11612 89
imp 11613 89
imp 11583 11614
imp 11615 89
imp 11616 11224
all 11617
all 11618
all 11619
all 11620
all 11621
= 798 4253
imp 11623 89
all 11624
imp 11625 89
+ 4258 369
= 524 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11626 11632
imp 11633 89
imp 3989 11236
all 11635
all 11636
all 11637
imp 11638 89
imp 11634 11639
imp 11640 89
imp 11641 89
imp 1436 11642
imp 11643 89
* 3970 117
s 11645
= 174 11646
imp 11647 89
all 11648
imp 11649 89
* 1 11646
+ 11651 17
= 132 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11650 11657
imp 11658 89
imp 3989 11267
all 11660
all 11661
all 11662
imp 11663 89
imp 11659 11664
imp 11665 89
imp 11666 89
imp 1562 11667
imp 11668 89
= 7 3175
imp 11670 89
all 11671
imp 11672 89
imp 11673 11284
imp 11673 1679
imp 11675 89
imp 1675 11676
imp 11677 89
imp 11674 11678
imp 11669 11679
imp 11644 11680
all 11681
all 11682
all 11683
all 11684
all 11685
all 11686
imp 2555 4011
imp 11688 2559
imp 11689 89
imp 1487 11690
imp 1471 11691
imp 1456 11692
all 11693
all 11694
all 11695
imp 11696 89
imp 1452 11697
imp 11698 89
imp 11699 89
imp 1436 11700
imp 11701 89
= 938 2543
imp 11703 89
imp 936 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 364 11709
imp 11710 89
imp 1511 11711
imp 11712 89
imp 11713 1524
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 2555 11718
imp 11719 2559
imp 11720 89
imp 1607 11721
imp 1592 11722
imp 1456 11723
all 11724
all 11725
all 11726
imp 11727 89
imp 1577 11728
imp 11729 89
imp 11730 89
imp 1562 11731
imp 11732 89
= 59 3175
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 2466 11738
imp 11739 89
imp 1643 11740
imp 11741 1683
imp 11733 11742
imp 11702 11743
all 11744
all 11745
all 11746
all 11747
all 11748
all 11749
all 11750
imp 2935 1529
imp 11752 2939
imp 11753 89
imp 1487 11754
imp 1471 11755
imp 1456 11756
all 11757
all 11758
all 11759
imp 11760 89
imp 1452 11761
imp 11762 89
imp 11763 89
imp 1436 11764
imp 11765 89
imp 2935 1624
imp 11767 2939
imp 11768 89
imp 1607 11769
imp 1592 11770
imp 1456 11771
all 11772
all 11773
all 11774
imp 11775 89
imp 1577 11776
imp 11777 89
imp 11778 89
imp 1562 11779
imp 11780 89
imp 2849 1667
imp 11782 89
imp 1643 11783
imp 11784 1683
imp 11781 11785
imp 11766 11786
all 11787
all 11788
all 11789
all 11790
all 11791
all 11792
all 11793
all 11794
spec 1695 799 2683
spec 11795 524 11796
spec 11751 1437 11797
spec 11687 132 11798
spec 11622 117 11799
spec 11576 517 11800
spec 11502 17 11801
spec 11467 5 11802
spec 11423 369 11803
spec 11396 1 11804
mp 10477 11805 2683
mp 10507 11806 2683
mp 1661 2683 2683
mp 9422 11808 2683
intro 11809
intro 11810
mp 10512 11807 11811
mp 10521 2683 2683
intro 11813
intro 11814
mp 10523 11812 11815
intro 11816
dne 11817
= 3896 1662
imp 11819 89
all 11820
imp 11821 89
= 174 2120
imp 11823 89
all 11824
imp 11825 89
= 2409 5
imp 11827 89
all 11828
imp 11829 89
imp 11830 191
imp 11826 11831
imp 113 10137
imp 905 11833
all 11834
spec 130 198 2683
spec 11835 1437 11836
spec 11832 1437 11837
= 8 799
imp 11839 89
all 11840
imp 11841 89
spec 180 1 2683
spec 179 695 11843
= 5815 799
imp 11845 89
all 11846
imp 11847 89
= 8 1437
imp 11849 89
all 11850
imp 11851 89
= 25 1662
imp 11853 89
all 11854
imp 11855 89
imp 7838 113
imp 11856 11857
spec 130 1 2683
spec 129 1876 11859
spec 11858 695 11860
= 1876 0
imp 11862 89
spec 1147 1 2683
spec 1146 1876 11864
mp 9422 11865 2683
= 0 1876
= 221 1437
imp 11868 89
all 11869
imp 11870 89
= 0 1
imp 11872 89
imp 234 11873
spec 194 0 2683
spec 11874 1876 11875
spec 225 524 2683
mp 11871 11876 11877
refl 1876
law 11879
subst 10395 1876 0 2683 11880
mp 11867 11878 11881
intro 11882
mp 11863 11866 11883
mp 11852 11861 11884
mp 11848 11885 2683
mp 11842 11844 11886
mp 10511 11838 11887
spec 97 1437 2683
mp 11822 11888 11889
mp 10511 11818 11890
intro 11891
mp 9422 2683 2683
intro 11893
intro 11894
mp 10366 2683 11895
intro 11896
dne 11897
mp 9422 11892 11898
intro 11899
intro 11808
intro 11901
mp 10366 2683 11902
intro 11903
dne 11904
mp 1661 11900 11905
intro 11906
mp 10367 11907 2683
mp 10520 2683 11908
intro 11909
gen 11910
mp 10369 2683 11911
intro 11912
dne 11913
intro 11914
mp 10375 11364 11915
intro 11916
mp 10378 2683 11917
intro 11918
gen 11919
mp 10339 2683 11920
intro 11921
dne 11922
mp 10361 2683 11923
intro 11924
gen 11925
mp 10342 2683 11926
intro 11927
dne 11928
mp 10294 2683 11929
intro 11930
gen 11931
mp 1793 2683 11932
intro 11933
dne 11934
mp 10283 2683 11935
intro 11936
gen 11937
mp 1796 2683 11938
intro 11939
dne 11940
intro 11941
intro 11942
intro 11943
gen 11944
gen 11945
gen 11946
gen 11947
gen 11948
mp 1875 10267 11949
intro 11950
= 798 811
imp 11952 89
all 11953
imp 11954 89
= 567 4287
imp 11956 89
all 11957
imp 11958 89
+ 4292 132
= 804 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 11959 11965
imp 11966 89
= 174 4317
imp 11968 89
all 11969
imp 11970 89
+ 4322 17
= 804 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11971 11977
imp 11978 89
imp 2312 887
imp 11979 11980
imp 2285 11981
imp 11967 11982
imp 11955 11983
all 11984
all 11985
all 11986
all 11987
all 11988
= 6917 9021
imp 11990 89
all 11991
imp 11992 89
+ 9026 517
= 695 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11993 11999
imp 12000 89
= 670 9036
imp 12002 89
all 12003
imp 12004 89
+ 9041 117
= 369 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
= 798 1999
imp 12014 89
all 12015
imp 12016 89
* 568 799
s 12018
= 670 12019
imp 12020 89
all 12021
imp 12022 89
* 1 12019
+ 12024 117
= 821 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12023 12030
imp 12031 89
* 838 799
s 12033
= 7 12034
imp 12035 89
all 12036
imp 12037 89
* 1 12034
+ 12039 5
= 821 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12038 12045
imp 12046 89
imp 12047 887
imp 853 12048
imp 12032 12049
imp 820 12050
imp 12017 12051
all 12052
all 12053
all 12054
all 12055
all 12056
= 1847 117
imp 12058 89
all 12059
imp 12060 89
= 6917 117
imp 12062 89
all 12063
imp 12064 89
imp 7391 12065
imp 12066 89
imp 12061 12067
imp 12068 89
imp 12057 12069
imp 12013 12070
imp 12001 12071
imp 4581 12072
imp 752 12073
* 2120 695
s 12075
= 2119 12076
imp 12077 89
all 12078
imp 12079 89
* 1 12076
+ 12081 524
= 799 12082
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 12080 12087
imp 12088 89
* 2120 369
s 12090
= 174 12091
imp 12092 89
all 12093
imp 12094 89
* 1 12091
+ 12096 17
= 517 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12095 12102
imp 12103 89
= 798 2005
imp 12105 89
all 12106
imp 12107 89
imp 4315 888
imp 837 12109
imp 4285 12110
imp 12108 12111
all 12112
all 12113
all 12114
all 12115
all 12116
= 2119 17
imp 12118 89
all 12119
imp 12120 89
imp 7454 12121
imp 12122 89
imp 9588 12123
imp 12124 89
imp 12117 12125
imp 12104 12126
imp 12089 12127
imp 767 12128
imp 2118 12129
all 12130
* 1982 799
s 12132
= 670 12133
imp 12134 89
all 12135
imp 12136 89
* 1 12133
+ 12138 117
= 821 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12137 12144
imp 12145 89
* 1982 517
s 12147
= 174 12148
imp 12149 89
all 12150
imp 12151 89
* 1 12148
+ 12153 17
= 524 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12152 12159
imp 12160 89
= 798 2313
imp 12162 89
all 12163
imp 12164 89
imp 4330 887
imp 4510 12166
imp 4300 12167
imp 4483 12168
imp 12165 12169
all 12170
all 12171
all 12172
all 12173
all 12174
imp 7518 905
imp 12176 89
imp 122 12177
imp 12178 89
imp 12175 12179
imp 12161 12180
imp 12146 12181
imp 1436 12182
imp 11514 12183
all 12184
all 12185
= 221 4659
imp 12187 89
all 12188
imp 12189 89
+ 4664 0
= 828 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
* 566 821
s 12199
= 670 12200
imp 12201 89
all 12202
imp 12203 89
* 1 12200
+ 12205 117
= 828 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12204 12211
imp 12212 89
= 174 769
imp 12214 89
all 12215
imp 12216 89
+ 774 17
= 695 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12217 12223
imp 12224 89
imp 4522 887
imp 4750 12226
imp 4495 12227
imp 4728 12228
imp 803 12229
all 12230
all 12231
all 12232
all 12233
all 12234
imp 12235 909
imp 12225 12236
imp 12213 12237
imp 752 12238
imp 12198 12239
all 12240
all 12241
all 12242
= 799 760
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 758 12248
imp 12249 89
* 566 828
s 12251
= 670 12252
imp 12253 89
all 12254
imp 12255 89
* 1 12252
+ 12257 117
= 804 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12256 12263
imp 12264 89
= 799 790
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 788 12270
imp 12271 89
= 1999 830
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 827 12277
imp 12278 89
= 1999 861
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 859 12284
imp 12285 89
imp 12286 887
imp 4922 12287
imp 12279 12288
imp 4907 12289
imp 803 12290
all 12291
all 12292
all 12293
all 12294
all 12295
imp 12296 909
imp 12272 12297
imp 12265 12298
imp 12250 12299
imp 2408 12300
all 12301
all 12302
all 12303
all 12304
imp 7341 888
imp 837 12306
imp 7314 12307
imp 803 12308
all 12309
all 12310
all 12311
all 12312
all 12313
imp 12314 909
imp 797 12315
imp 6009 12316
imp 767 12317
imp 2793 12318
all 12319
all 12320
all 12321
all 12322
all 12323
= 1999 745
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 743 12329
imp 12330 89
= 1999 775
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 773 12336
imp 12337 89
= 2623 813
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 810 12343
imp 12344 89
= 2623 846
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 844 12350
imp 12351 89
imp 12352 888
imp 837 12353
imp 12345 12354
imp 803 12355
all 12356
all 12357
all 12358
all 12359
all 12360
imp 12361 909
imp 797 12362
imp 12338 12363
imp 767 12364
imp 12331 12365
all 12366
all 12367
all 12368
all 12369
all 12370
all 12371
spec 921 517 2683
spec 12372 369 12373
spec 12324 117 12374
spec 12305 17 12375
spec 12243 524 12376
spec 12186 132 12377
spec 12131 5 12378
spec 12074 1 12379
mp 1436 12380 2683
mp 1562 12381 2683
mp 1452 12382 2683
mp 1577 12383 2683
= 2006 369
imp 12385 89
all 12386
imp 12387 89
imp 12388 2334
imp 12389 89
imp 12390 89
+ 132 0
= 17 12392
= 5 118
= 369 517
imp 12395 234
imp 12396 89
imp 102 12397
imp 12398 89
imp 12399 89
imp 12394 12400
imp 12401 89
imp 12402 89
imp 12393 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
spec 885 0 2683
+ 117 0
= 5 12410
+ 17 0
= 1 12412
= 2 0
imp 12414 89
all 12415
imp 12416 89
= 132 369
= 221 0
imp 12419 89
all 12420
imp 12421 89
imp 12418 12422
imp 12423 89
imp 12417 12424
imp 12425 89
imp 12426 89
imp 12413 12427
imp 12428 89
imp 12429 89
imp 12411 12430
imp 12431 89
spec 12406 0 2683
= 1 12392
add0 117
law 12435
refl 12410
law 12437
subst 12434 12410 117 12436 12438
= 369 0
imp 12440 196
= 221 517
imp 12442 89
all 12443
imp 12444 89
= 7 524
imp 12446 89
all 12447
imp 12448 89
+ 1312 1
= 12450 2005
imp 12451 89
imp 12449 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12445 12457
imp 12458 89
imp 12441 12459
imp 12460 89
imp 870 89
imp 12461 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12390 12467
imp 12391 1281
imp 12469 89
imp 12468 12470
= 6917 1999
imp 12472 89
all 12473
imp 12474 89
* 1716 804
s 12476
= 798 12477
imp 12478 89
all 12479
imp 12480 89
* 1 12477
+ 12482 369
= 811 12483
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 12481 12488
imp 12489 89
* 1717 804
s 12491
= 7 12492
imp 12493 89
all 12494
imp 12495 89
* 1 12492
+ 12497 5
= 811 12498
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 12496 12503
imp 12504 89
= 2314 517
imp 12506 89
all 12507
imp 12508 89
= 1494 517
imp 12510 89
all 12511
imp 12512 89
= 59 524
imp 12514 89
all 12515
imp 12516 89
imp 1500 6578
imp 12517 12518
all 12519
imp 12520 89
imp 12513 12521
imp 12522 89
imp 12523 89
imp 12509 12524
imp 12525 89
= 517 0
imp 12527 196
= 221 524
imp 12529 89
all 12530
imp 12531 89
= 6563 2313
imp 12533 89
imp 1643 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12532 12539
imp 12540 89
imp 12528 12541
imp 12542 89
= 5 1671
imp 12544 89
imp 12543 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12526 12550
imp 12526 89
imp 12552 6558
imp 12553 89
imp 12551 12554
imp 12555 89
imp 12505 12556
imp 12490 12557
imp 12475 12558
= 2119 2005
imp 12560 89
all 12561
imp 12562 89
* 1876 811
s 12564
= 174 12565
imp 12566 89
all 12567
imp 12568 89
* 1 12565
+ 12570 17
= 1999 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12569 12576
imp 12577 89
* 6870 811
s 12579
= 7 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 5
= 1999 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
= 9473 524
imp 12594 89
all 12595
imp 12596 89
imp 12597 6543
imp 12598 89
= 7392 2524
imp 12600 89
imp 7391 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 7387 12606
imp 12607 89
imp 7383 12608
imp 12609 89
imp 12610 1524
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12599 12615
imp 12599 89
imp 12617 1394
imp 12618 89
imp 12616 12619
imp 12620 89
imp 12593 12621
imp 12578 12622
imp 12563 12623
all 12624
imp 9634 11145
imp 12626 9654
imp 12627 89
imp 2458 12628
imp 2443 12629
imp 2428 12630
all 12631
all 12632
spec 12633 132 2683
spec 12625 117 12634
spec 12559 5 12635
mp 11955 12636 2683
mp 11967 12637 2683
mp 11979 12638 2683
mp 12469 2683 2683
intro 12640
intro 12641
mp 12471 12639 12642
intro 12643
dne 12644
mp 12391 12645 2683
subst 944 117 12410 12439 12646
mp 12411 2683 12647
= 1 12410
add0 17
law 12650
refl 12412
law 12652
subst 12649 12412 17 12651 12653
= 12450 2254
imp 12655 89
imp 12449 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12445 12661
imp 12662 89
imp 12441 12663
imp 12664 89
imp 12394 89
imp 12665 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12390 12671
imp 12391 1109
imp 12673 89
imp 12672 12674
* 1716 799
s 12676
= 567 12677
imp 12678 89
all 12679
imp 12680 89
* 1 12677
+ 12682 132
= 821 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12681 12688
imp 12689 89
* 1717 799
s 12691
= 7 12692
imp 12693 89
all 12694
imp 12695 89
* 1 12692
+ 12697 5
= 821 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12696 12703
imp 12704 89
= 6563 3175
imp 12706 89
imp 1643 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12532 12712
imp 12713 89
imp 12528 12714
imp 12715 89
imp 12716 7468
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12526 12721
imp 12552 1082
imp 12723 89
imp 12722 12724
imp 12725 89
imp 12705 12726
imp 12690 12727
imp 12475 12728
= 174 6484
imp 12730 89
all 12731
imp 12732 89
+ 6489 17
= 828 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12733 12739
imp 12740 89
= 7 6872
imp 12742 89
all 12743
imp 12744 89
+ 6877 5
= 828 12746
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 12745 12751
imp 12752 89
= 7392 2525
imp 12754 89
imp 7391 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 7387 12760
imp 12761 89
imp 7383 12762
imp 12763 89
imp 12764 1524
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12599 12769
imp 12770 12619
imp 12771 89
imp 12753 12772
imp 12741 12773
imp 12563 12774
all 12775
imp 9634 11191
imp 12777 9654
imp 12778 89
imp 2170 12779
imp 2155 12780
imp 2428 12781
all 12782
all 12783
spec 12784 132 2683
spec 12776 17 12785
spec 12729 1 12786
mp 11955 12787 2683
mp 2285 12788 2683
mp 2312 12789 2683
mp 12673 2683 2683
intro 12791
intro 12792
mp 12675 12790 12793
intro 12794
dne 12795
mp 12391 12796 2683
subst 109 17 12412 12654 12797
mp 12413 2683 12798
spec 97 0 2683
mp 12417 2683 12800
subst 2327 132 369 2683 6570
= 2006 517
imp 12803 89
all 12804
imp 12805 89
imp 12806 12524
imp 12807 89
= 1314 2000
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12808 12813
= 7 1999
imp 12815 89
all 12816
imp 12817 89
subst 12818 132 369 2683 2683
mp 9343 2683 12819
mp 12808 2683 2683
intro 12821
intro 12822
mp 12814 12820 12823
intro 12824
dne 12825
subst 9418 369 132 12802 12826
mp 12390 2683 12827
intro 12828
dne 12829
intro 12830
mp 12423 12801 12831
intro 12832
mp 12426 12799 12833
intro 12834
mp 12429 12648 12835
intro 12836
mp 12432 12433 12837
intro 12838
mp 12408 12409 12839
intro 12840
mp 887 2683 12841
intro 12842
mp 12468 2683 2683
intro 12844
intro 12845
mp 12471 12639 12846
intro 12847
dne 12848
mp 12390 12849 2683
+ 517 5
= 132 12851
= 117 1671
= 524 695
imp 12854 191
imp 12855 89
imp 113 12856
imp 12857 89
imp 12858 89
imp 12853 12859
imp 12860 89
imp 12861 89
imp 12852 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12716 12462
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12526 12875
imp 12552 1281
imp 12877 89
imp 12876 12878
= 174 12692
imp 12880 89
all 12881
imp 12882 89
+ 12697 17
= 821 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 12883 12889
imp 12890 89
= 798 6484
imp 12892 89
all 12893
imp 12894 89
+ 6489 369
= 828 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12895 12901
imp 12902 89
imp 12764 12545
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12599 12908
imp 12617 6558
imp 12910 89
imp 12909 12911
imp 12912 89
imp 12753 12913
imp 12903 12914
imp 12563 12915
= 5815 2313
imp 12917 89
all 12918
imp 12919 89
= 2460 695
imp 12921 89
all 12922
imp 12923 89
imp 12924 6968
imp 12925 89
= 7455 2618
imp 12927 89
imp 7454 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 7450 12933
imp 12934 89
imp 7446 12935
imp 12936 89
imp 12937 1524
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12926 12942
imp 12926 89
imp 12944 1394
imp 12945 89
imp 12943 12946
imp 12947 89
imp 6948 12948
imp 6916 12949
imp 12920 12950
all 12951
imp 3922 11262
imp 12953 3942
imp 12954 89
imp 11559 12955
imp 11544 12956
imp 2813 12957
all 12958
all 12959
spec 12960 369 2683
spec 12952 117 12961
spec 12916 5 12962
mp 12475 12963 2683
mp 12690 12964 2683
mp 12891 12965 2683
mp 12876 2683 2683
intro 12967
intro 12968
mp 12879 12966 12969
intro 12970
dne 12971
mp 12526 12972 2683
+ 524 5
= 369 12974
= 132 1847
= 695 799
imp 12977 191
imp 12978 89
imp 113 12979
imp 12980 89
imp 12981 89
imp 12976 12982
imp 12983 89
imp 12984 89
imp 12975 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
+ 517 17
= 132 12994
imp 12854 10137
imp 12996 89
imp 126 12997
imp 12998 89
imp 12999 89
imp 12853 13000
imp 13001 89
imp 13002 89
imp 12995 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
spec 12991 5 2683
spec 13006 1 2683
mp 869 2683 2683
mp 870 2683 2683
= 8768 3175
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 944 126
spec 115 5 2683
spec 13018 1 13019
imp 13016 1391
imp 13017 1394
imp 13022 89
imp 13021 13023
imp 12527 957
= 2375 2313
imp 13026 89
imp 1643 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 12532 13032
imp 13033 89
imp 13025 13034
imp 13035 89
imp 7382 956
= 2703 2524
imp 13038 89
imp 7391 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 7387 13044
imp 13045 89
imp 13037 13046
imp 13047 89
* 695 1
= 13049 2525
imp 13050 89
all 13051
imp 13052 89
imp 13053 9387
imp 13053 89
imp 13055 1109
imp 13056 89
imp 13054 13057
imp 13058 89
imp 12764 13059
imp 13048 13060
imp 7445 957
= 5921 2459
imp 13063 89
imp 7454 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 7450 13069
imp 13070 89
imp 13062 13071
imp 13072 89
* 799 1
= 13074 2618
imp 13075 89
all 13076
imp 13077 89
imp 13078 1391
imp 13078 89
imp 13080 1394
imp 13081 89
imp 13079 13082
imp 13083 89
imp 12937 13084
imp 13073 13085
all 13086
= 959 2623
imp 13088 89
imp 901 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 498 13094
imp 13095 89
imp 958 13096
imp 13097 89
= 972 3095
imp 13099 89
imp 901 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 498 13105
imp 13106 89
imp 971 13107
imp 13108 89
= 243 3095
imp 13110 89
all 13111
imp 13112 89
imp 13113 1391
imp 13113 89
imp 13115 1394
imp 13116 89
imp 13114 13117
imp 13118 89
imp 13109 13119
imp 13098 13120
all 13121
all 13122
spec 1420 2005 2683
spec 13123 517 13124
spec 13087 5 13125
spec 13061 1 13126
mp 13036 13127 2683
mp 12716 13128 2683
mp 13022 2683 2683
intro 13130
intro 13131
mp 13024 13129 13132
intro 13133
dne 13134
mp 13017 13135 2683
subst 1394 1 5 13136 6256
mp 109 13020 13137
mp 113 2683 13138
intro 13139
mp 13021 2683 2683
intro 13141
intro 13142
mp 13024 13129 13143
intro 13144
dne 13145
mp 13016 13146 2683
subst 1394 1 6 13147 6256
spec 107 5 2683
subst 126 6 1 13148 13149
mp 113 2683 13150
intro 13151
mp 13017 13140 13152
intro 13153
dne 13154
mp 113 2683 13155
= 59 2525
imp 13157 89
all 13158
imp 13159 89
subst 6536 517 524 2683 7607
= 9473 695
imp 13162 89
all 13163
imp 13164 89
imp 13165 6968
imp 13166 89
= 13049 3175
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 13167 13172
= 5815 2005
imp 13174 89
all 13175
imp 13176 89
= 7 2313
imp 13178 89
all 13179
imp 13180 89
subst 13181 517 524 2683 2683
mp 13177 2683 13182
mp 13171 2683 2683
intro 13184
intro 13185
mp 13173 13183 13186
intro 13187
dne 13188
subst 13160 524 517 13161 13189
mp 13016 13146 13190
subst 1394 1 6 13191 6256
spec 97 6 2683
subst 10137 6 1 13192 13193
intro 13194
mp 872 13156 13195
intro 13196
mp 875 13012 13197
intro 13198
mp 878 13011 13199
intro 13200
mp 881 13010 13201
intro 13202
mp 13008 13009 13203
intro 13204
intro 13205
intro 13012
intro 13207
mp 12871 2683 13208
intro 13209
dne 13210
mp 870 13206 13211
intro 13212
mp 12716 2683 2683
intro 13214
intro 13215
mp 12871 2683 13216
intro 13217
dne 13218
mp 12716 13213 13219
intro 13220
mp 12872 13221 2683
mp 12993 2683 13222
intro 13223
gen 13224
mp 12874 12973 13225
intro 13226
dne 13227
intro 13228
mp 12463 2683 13208
intro 13230
dne 13231
mp 870 13229 13232
intro 13233
mp 12461 2683 2683
intro 13235
intro 13236
mp 12463 2683 13237
intro 13238
dne 13239
mp 12461 13234 13240
intro 13241
mp 12464 13242 2683
mp 12870 2683 13243
intro 13244
gen 13245
mp 12466 12850 13246
intro 13247
dne 13248
mp 887 2683 13249
intro 13250
mp 12391 12843 13251
intro 13252
dne 13253
intro 13254
intro 13255
intro 13256
intro 13257
intro 13258
gen 13259
gen 13260
gen 13261
gen 13262
gen 13263
mp 11989 12384 13264
intro 13265
mp 1633 2683 2683
intro 13267
intro 13268
mp 1635 2683 13269
intro 13270
dne 13271
mp 1633 13266 13272
intro 13273
mp 1577 2683 2683
intro 13275
intro 13276
mp 1635 2683 13277
intro 13278
dne 13279
mp 1577 13274 13280
intro 13281
mp 1636 2683 2683
intro 13283
intro 13284
mp 1638 2683 13285
intro 13286
dne 13287
mp 1636 13282 13288
intro 13289
mp 1638 2683 8285
intro 13291
dne 13292
mp 1562 13290 13293
intro 13294
mp 1639 13295 2683
intro 13296
mp 1541 2683 2683
intro 13298
intro 13299
mp 1543 2683 13300
intro 13301
dne 13302
mp 1541 13297 13303
intro 13304
mp 1452 2683 2683
intro 13306
intro 13307
mp 1543 2683 13308
intro 13309
dne 13310
mp 1452 13305 13311
intro 13312
mp 1544 2683 2683
intro 13314
intro 13315
mp 1546 2683 13316
intro 13317
dne 13318
mp 1544 13313 13319
intro 13320
mp 1436 2683 2683
intro 13322
intro 13323
mp 1546 2683 13324
intro 13325
dne 13326
mp 1436 13321 13327
intro 13328
mp 1547 13329 2683
intro 13330
intro 13331
intro 13332
gen 13333
gen 13334
gen 13335
gen 13336
gen 13337
gen 13338
gen 13339
gen 13340
gen 13341
gen 13342
mp 1696 11951 13343
intro 13344
= 6 0
imp 956 13346
* 117 173
+ 13348 1
= 13349 566
imp 13350 89
imp 901 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 498 13356
imp 13357 89
imp 13347 13358
imp 13359 89
imp 1510 957
= 152 568
imp 13362 89
imp 936 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 364 13368
imp 13369 89
imp 13361 13370
imp 13371 89
= 938 568
imp 13373 89
imp 936 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 364 13379
imp 13380 89
imp 1511 13381
imp 13382 89
imp 13383 109
imp 13372 13384
= 6725 1716
imp 13386 89
imp 8410 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 1286 13392
imp 13393 89
imp 8406 13394
imp 13395 89
imp 1280 196
+ 1150 1
= 13398 1716
imp 13399 89
imp 8410 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 1286 13405
imp 13406 89
imp 13397 13407
imp 13408 89
imp 13409 109
imp 13396 13410
all 13411
= 959 1876
imp 13413 89
imp 901 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 498 13419
imp 13420 89
imp 958 13421
imp 13422 89
= 972 1876
imp 13424 89
imp 901 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 498 13430
imp 13431 89
imp 971 13432
imp 13433 89
imp 13434 109
imp 13423 13435
all 13436
all 13437
spec 988 288 2683
spec 13438 17 13439
spec 13412 1 13440
spec 13385 6 13441
mp 1409 13442 2683
= 6 6
imp 1390 13444
= 6 5
imp 1393 13446
imp 13447 89
imp 13445 13448
imp 13449 89
= 1031 568
imp 13451 89
all 13452
imp 13453 89
imp 13454 9387
imp 13454 89
imp 13456 1109
imp 13457 89
imp 13455 13458
imp 13459 89
imp 13460 13383
imp 8390 13461
= 1153 1716
imp 13463 89
all 13464
imp 13465 89
imp 13466 1391
imp 13466 89
imp 13468 1394
imp 13469 89
imp 13467 13470
imp 13471 89
imp 13472 13409
imp 8421 13473
all 13474
= 243 1876
imp 13476 89
all 13477
imp 13478 89
imp 13479 1391
imp 13479 89
imp 13481 1394
imp 13482 89
imp 13480 13483
imp 13484 89
imp 13485 13434
imp 8447 13486
all 13487
all 13488
spec 1414 117 2683
spec 13489 17 13490
spec 13475 5 13491
spec 13462 6 13492
mp 970 13493 2683
refl 6
law 13495
intro 13496
mp 13445 2683 13497
mp 1390 2683 2683
intro 13499
dne 13500
intro 13501
mp 13447 13498 13502
intro 13503
mp 13450 13494 13504
mp 13360 13443 13505
intro 13506
mp 1392 2683 13507
= 959 566
imp 13509 89
imp 901 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 498 13515
imp 13516 89
imp 958 13517
imp 13518 89
spec 13385 5 13441
mp 1409 13520 2683
= 5 6
imp 1390 13522
= 5 5
imp 1393 13524
imp 13525 89
imp 13523 13526
imp 13527 89
spec 13462 5 13492
mp 970 13529 2683
mp 13523 2683 13502
intro 9200
mp 13525 13531 13532
intro 13533
mp 13528 13530 13534
mp 13519 13521 13535
intro 13536
mp 1395 13508 13537
intro 13538
intro 13539
intro 13540
gen 13541
gen 13542
gen 13543
gen 13544
mp 1421 13345 13545
intro 13546
imp 956 89
mp 967 2683 2683
intro 13549
intro 13550
mp 969 2683 13551
intro 13552
dne 13553
= 0 17
imp 13555 89
= 2 117
imp 13557 89
all 13558
imp 13559 89
imp 11873 234
imp 102 13561
spec 215 0 2683
spec 13562 17 13563
spec 102 17 2683
mp 13560 13564 13565
refl 0
law 13567
subst 196 0 17 2683 13568
mp 956 2683 13569
intro 13570
mp 13556 13566 13571
mp 498 13554 13572
= 198 117
imp 13574 89
= 5 173
imp 13454 13576
= 5 17
imp 13456 13578
imp 13579 89
imp 13577 13580
mp 13579 2683 2683
intro 13582
intro 13583
mp 13581 2683 13584
intro 13585
dne 13586
= 0 198
spec 11874 198 11875
spec 225 1 2683
mp 225 13589 13590
= 198 0
imp 13592 13454
imp 13454 13592
imp 13594 89
imp 13593 13595
= 198 566
imp 1510 13597
s 6
+ 13599 1
= 13600 132
imp 13601 89
all 13602
imp 13603 89
+ 1031 6
= 13605 568
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13604 13610
imp 13611 89
imp 364 13612
imp 13613 89
imp 13598 13614
imp 13615 89
= 1 568
imp 1280 13617
= 1300 1716
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 936 13623
imp 13624 89
imp 1286 13625
imp 13626 89
imp 13618 13627
imp 13628 89
imp 196 13466
imp 13466 196
imp 13631 89
imp 13630 13632
imp 13633 89
imp 13629 13634
= 1 1716
imp 957 13636
= 1111 1876
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 384 13642
imp 13643 89
imp 230 13644
imp 13645 89
imp 13637 13646
imp 13647 89
= 70 1876
imp 13649 89
all 13650
imp 13651 89
imp 196 13652
imp 13652 196
imp 13654 89
imp 13653 13655
imp 13656 89
imp 13648 13657
all 13658
spec 1379 566 2683
spec 13659 117 13660
spec 13635 198 13661
+ 353 198
= 13663 566
imp 13664 89
imp 13604 13665
imp 13666 89
= 6158 568
imp 13668 89
imp 936 13669
imp 13670 89
imp 13671 13629
imp 12440 13636
+ 1314 5
= 13674 1876
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 8410 13679
imp 13680 89
imp 12445 13681
imp 13682 89
imp 13673 13683
imp 13684 89
imp 13402 13685
all 13686
= 1053 1876
imp 13688 89
imp 428 13689
imp 13690 89
= 1 1876
imp 956 13692
= 1084 1437
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 428 13698
imp 13699 89
imp 498 13700
imp 13701 89
imp 13693 13702
imp 13703 89
imp 13691 13704
all 13705
all 13706
spec 1138 566 2683
spec 13707 117 13708
spec 13687 17 13709
spec 13672 198 13710
= 6 1
imp 13712 89
s 173
+ 13714 1
= 13715 5
imp 13716 89
all 13717
imp 13718 89
imp 13713 13719
imp 191 13720
spec 215 198 2683
spec 13721 117 13722
mp 901 13723 2683
mp 13575 13724 2683
mp 13604 2683 13725
+ 927 6
= 13727 1
s 959
+ 927 5
s 13730
= 13731 198
refl 13729
law 13733
subst 13732 959 132 2683 13734
+ 1 8570
+ 51 13736
= 1 13731
= 13731 1
+ 13736 51
+ 5 8501
+ 13741 51
= 13742 1
+ 51 8570
+ 1 13744
+ 5 221
+ 51 8
= 13746 13747
spec 34 1 2683
spec 33 51 13749
spec 13748 8570 13750
+ 8570 51
+ 1 13752
+ 8501 51
+ 5 13754
= 13755 8
+ 8501 1
+ 1 8501
= 13757 13758
spec 15 8570 2683
spec 13759 51 13760
refl 13753
law 13762
subst 13756 13752 13744 13761 13763
+ 13741 1
+ 5 13757
= 13765 13766
spec 23 1 2683
spec 22 8570 13768
spec 13767 51 13769
subst 13743 13753 13745 13764 13770
subst 13743 13745 13737 13751 13771
s 13736
= 1 13742
+ 13736 0
s 13775
+ 13741 0
s 13777
= 13778 198
add0 13736
law 13780
refl 13776
law 13782
subst 13779 13775 13736 13781 13783
addS 13736 0
law 13785
subst 13743 13776 13773 13784 13786
refl 13740
law 13788
subst 13774 13740 13773 13787 13789
= 13730 1
+ 8570 1
spec 13759 1 13760
= 13730 13
spec 8542 17 8543
refl 959
law 13796
subst 13794 353 8570 13795 13797
subst 13791 13792 13736 13793 13798
subst 13732 959 13736 13799 13734
subst 13739 13773 13740 13790 13800
subst 13739 13740 13737 13772 13801
subst 13738 13729 13737 13802 13734
+ 8570 221
+ 51 5
+ 8501 13805
= 13806 1
+ 51 13792
+ 8501 5
+ 51 13809
= 13810 221
refl 13808
law 13812
subst 13811 13792 13736 13793 13813
+ 8501 221
+ 51 13757
= 13815 13816
+ 8632 8
+ 8632 1
+ 5 13819
= 13818 13820
all 13821
spec 34 8570 2683
spec 13822 51 13823
spec 13817 1 13824
subst 13807 13808 13737 13814 13825
+ 8570 198
+ 8501 6
= 13828 13757
+ 1 51
spec 15 1 2683
spec 14 51 13831
+ 5 51
= 1 13833
= 13833 1
+ 1 0
s 13836
+ 5 0
s 13838
= 13839 198
add0 1
law 13841
refl 13837
law 13843
subst 13840 13836 1 13842 13844
addS 1 0
law 13846
subst 13835 13837 198 13845 13847
refl 13830
law 13849
subst 13834 13830 198 13848 13850
subst 13712 13830 221 13832 13851
refl 13827
law 13853
subst 13829 198 221 13852 13854
+ 1 6
= 13727 13856
refl 13663
law 13858
subst 13857 353 8570 13795 13859
subst 13728 13827 13804 13855 13860
subst 13728 13804 13737 13826 13861
subst 13728 13737 13729 13803 13862
subst 13728 13729 566 13735 13863
mp 13664 13726 13864
intro 13865
mp 13667 13711 13866
mp 13616 13662 13867
mp 13594 2683 2683
intro 13869
intro 13870
mp 13596 13868 13871
intro 13872
dne 13873
mp 13454 13874 2683
refl 198
law 13876
subst 1391 198 0 13875 13877
mp 13588 13591 13878
intro 13879
dne 13880
intro 13881
mp 13456 13587 13882
subst 1109 5 17 13883 9200
imp 1280 1510
= 2071 1716
imp 13886 89
imp 8410 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 1286 13892
imp 13893 89
imp 13885 13894
imp 13895 89
imp 13671 13896
imp 12440 957
= 7650 1876
imp 13899 89
imp 12449 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 12445 13905
imp 13906 89
imp 13898 13907
imp 13908 89
imp 13402 13909
all 13910
= 959 1437
imp 13912 89
imp 901 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 498 13918
imp 13919 89
imp 958 13920
imp 13921 89
imp 13691 13922
all 13923
all 13924
spec 1070 566 2683
spec 13925 117 13926
spec 13911 17 13927
spec 13897 198 13928
mp 13667 13929 13866
subst 13409 17 5 13884 13930
mp 13372 2683 13931
intro 13932
mp 13577 2683 2683
intro 13934
intro 13935
mp 13581 2683 13936
intro 13937
dne 13938
= 13348 566
spec 13452 173 2683
* 132 288
= 13942 1
+ 13348 0
= 13944 566
imp 13945 89
imp 364 13946
= 0 117
imp 13948 89
= 2 132
imp 13950 89
all 13951
imp 13952 89
spec 13562 117 13563
spec 102 117 2683
mp 13953 13954 13955
subst 196 0 117 2683 13568
mp 1510 2683 13957
intro 13958
mp 13949 13956 13959
mp 364 2683 13960
+ 13942 0
= 13962 1
+ 353 117
+ 927 132
= 13965 1
= 13965 6158
subst 1391 198 117 2683 13877
refl 13964
law 13969
subst 13967 117 198 13968 13970
subst 13966 13663 566 13864 13971
+ 8570 117
= 1 13965
= 13965 7611
subst 13975 353 8570 13795 13970
subst 13974 13964 13973 13976 13970
+ 51 17
* 117 13978
+ 51 117
* 132 13980
= 13981 1
+ 117 8570
spec 7612 8570 7613
* 117 51
+ 13985 353
* 132 51
+ 13987 927
= 13988 1
+ 117 353
+ 132 927
= 13991 133
refl 13990
law 13993
subst 13992 353 8570 13795 13994
+ 1 927
= 13988 13996
spec 53 117 2683
refl 13986
law 13999
subst 13997 13985 117 13998 14000
subst 13989 13990 13983 13995 14001
* 132 221
+ 13987 1031
= 14003 14004
* 369 8
+ 1150 1153
= 14006 14007
all 14008
spec 74 117 2683
spec 14009 51 14010
spec 14005 17 14011
subst 13982 13986 13983 14002 14012
subst 13982 13983 13973 13984 14013
= 13942 1031
= 288 1
+ 17 51
= 118 7603
spec 15 17 2683
spec 14018 51 14019
+ 117 51
= 1 14021
= 14021 1
s 12412
s 12410
= 14025 198
refl 14024
law 14027
subst 14026 12412 17 12651 14028
addS 17 0
law 14030
subst 14023 14024 173 14029 14031
refl 14017
law 14033
subst 14022 14017 173 14032 14034
subst 14016 14017 13978 14020 14035
refl 13348
law 14037
subst 14015 173 13978 14036 14038
subst 13943 13979 13973 14014 14039
subst 13943 13973 13964 13977 14040
subst 13943 13964 566 13972 14041
= 1 13942
subst 14043 13348 13973 14040 14038
+ 13973 0
add0 13973
law 14046
= 13962 13836
refl 13944
law 14049
subst 14048 13348 13973 14040 14050
subst 13963 14045 13973 14047 14051
subst 13963 13973 13348 14044 14052
subst 13963 13348 566 14042 14053
mp 13945 13961 14054
intro 14055
mp 13945 2683 2683
intro 14057
intro 14058
mp 13947 14056 14059
intro 14060
dne 14061
= 1 13962
subst 14063 13944 13973 14052 14050
subst 13943 13973 13944 14064 14040
subst 13943 13944 566 14062 14065
mp 13940 13941 14066
intro 14067
mp 13454 13939 14068
subst 1109 5 173 14069 9200
imp 13947 89
+ 13942 1
= 14072 568
imp 14073 89
imp 936 14074
imp 14075 89
= 288 0
imp 1280 14077
* 369 566
+ 14079 1
= 14080 1716
imp 14081 89
imp 8410 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 1286 14087
imp 14088 89
imp 14078 14089
imp 14090 89
imp 14076 14091
spec 13911 173 13927
spec 14092 0 14093
mp 14071 14094 14056
subst 13409 173 5 14070 14095
mp 13372 2683 14096
intro 14097
mp 13575 13933 14098
intro 14099
dne 14100
intro 14101
mp 960 2683 2683
intro 14103
intro 14104
mp 962 2683 14105
intro 14106
dne 14107
mp 960 14102 14108
intro 14109
mp 901 2683 2683
intro 14111
intro 14112
mp 962 2683 14113
intro 14114
dne 14115
mp 901 14110 14116
intro 14117
mp 963 14118 2683
mp 13372 2683 14119
intro 14120
gen 14121
mp 965 13573 14122
intro 14123
dne 14124
mp 1409 2683 14125
intro 14126
mp 958 2683 2683
intro 14128
intro 14129
mp 969 2683 14130
intro 14131
dne 14132
mp 956 14133 2683
mp 1395 2683 2683
intro 14135
intro 14136
mp 1397 2683 14137
intro 14138
dne 14139
= 0 288
= 221 566
imp 14142 89
all 14143
imp 14144 89
spec 11874 288 11875
spec 225 117 2683
mp 14145 14146 14147
= 1 566
= 48 566
imp 14150 89
all 14151
imp 14152 89
spec 1385 288 2683
subst 10273 17 0 2683 2683
mp 14153 14154 14155
refl 288
law 14157
subst 14149 288 0 14156 14158
mp 14141 14148 14159
intro 14160
dne 14161
intro 14162
mp 1393 14140 14163
subst 109 5 0 14134 14164
intro 14165
mp 971 2683 14166
spec 11874 17 11875
mp 498 14168 2683
refl 17
law 14170
subst 1082 17 0 2683 14171
mp 13555 14169 14172
intro 14173
dne 14174
intro 14175
mp 1406 14167 14176
intro 14177
mp 1409 2683 14178
intro 14179
mp 13548 14127 14180
intro 14181
dne 14182
intro 14183
intro 14184
gen 14185
gen 14186
gen 14187
gen 14188
mp 1415 13547 14189
intro 14190
spec 49 1 2683
= 1 1263
refl 48
law 14194
subst 14193 48 5 2683 14195
subst 944 48 0 14192 14196
mp 957 2683 14197
intro 14198
gen 14199
mp 1383 2683 14200
intro 14201
dne 14202
intro 14203
gen 14204
mp 1386 14191 14205
intro 14206
+ 132 153
= 14208 1015
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
+ 0 1031
= 1040 14216
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 1003
spec 1028 5 2683
spec 14224 17 14225
+ 369 937
= 14227 1032
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
= 2084 1163
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 1239 14241
all 14242
spec 1051 5 2683
spec 14243 1 14244
spec 1049 17 14245
+ 369 1031
= 1040 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 1095 14254
+ 517 243
= 1014 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 8370 14263
all 14264
spec 1133 17 2683
spec 14265 5 14266
spec 14255 1 14267
mp 1122 14268 2683
mp 1130 14246 14269
subst 14234 1 0 2683 14270
mp 14215 14226 14271
intro 14272
mp 1372 2683 14273
= 1084 0
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 428 14279
imp 14280 89
imp 498 14281
imp 14282 89
imp 971 14283
imp 14284 89
imp 14285 89
all 14286
imp 1364 89
all 14288
imp 14289 89
spec 1143 0 2683
spec 14290 5 14291
= 8392 0
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 901 14297
imp 14298 89
imp 364 14299
imp 14300 89
imp 1511 14301
imp 14302 89
imp 14303 196
spec 1366 17 2683
spec 14304 1 14305
mp 14285 14306 2683
= 14227 14216
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
imp 14314 109
imp 109 14314
imp 14316 89
imp 14315 14317
= 17 132
imp 1510 14319
+ 1031 117
= 14321 369
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 1700 14326
imp 14327 89
imp 364 14328
imp 14329 89
imp 14320 14330
imp 14331 89
+ 517 1150
+ 0 1153
= 14333 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 944
imp 944 14341
imp 14343 89
imp 14342 14344
imp 14345 89
imp 14303 14346
imp 14332 14347
imp 1280 7975
= 1287 517
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 516 14354
imp 14355 89
imp 1286 14356
imp 14357 89
imp 14349 14358
imp 14359 89
= 1300 0
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 936 14365
imp 14366 89
imp 1286 14367
imp 14368 89
imp 13397 14369
imp 14370 89
+ 524 1312
+ 0 1314
= 14372 14373
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 109
imp 109 14380
imp 14382 89
imp 14381 14383
imp 14384 89
imp 14371 14385
imp 14360 14386
all 14387
= 5 517
imp 12440 14389
+ 1314 17
= 14391 524
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 688 14396
imp 14397 89
imp 12445 14398
imp 14399 89
imp 14390 14400
imp 14401 89
imp 12440 1109
= 13674 117
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 8410 14408
imp 14409 89
imp 12445 14410
imp 14411 89
imp 14403 14412
imp 14413 89
+ 695 6562
+ 132 8768
= 14415 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 109
imp 109 14423
imp 14425 89
imp 14424 14426
imp 14427 89
imp 14414 14428
imp 14402 14429
all 14430
all 14431
imp 12527 1281
= 174 524
imp 14434 89
all 14435
imp 14436 89
+ 8768 17
= 14438 132
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 14437 14443
imp 14444 89
imp 12532 14445
imp 14446 89
imp 14433 14447
imp 14448 89
imp 12527 1109
+ 8768 5
= 14451 117
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 12449 14456
imp 14457 89
imp 12532 14458
imp 14459 89
imp 14450 14460
imp 14461 89
+ 369 2745
+ 132 13049
= 14463 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 109
imp 109 14471
imp 14473 89
imp 14472 14474
imp 14475 89
imp 14462 14476
imp 14449 14477
all 14478
all 14479
all 14480
spec 1333 17 2683
spec 14481 117 14482
spec 14432 0 14483
spec 14388 5 14484
spec 14348 1 14485
mp 1347 14486 2683
mp 14285 14487 2683
mp 14315 2683 2683
intro 14489
intro 14490
mp 14318 14488 14491
intro 14492
dne 14493
= 243 132
imp 14495 89
all 14496
imp 14497 89
= 1031 5
imp 14499 89
all 14500
imp 14501 89
= 2084 14334
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14502 14509
spec 1182 17 2683
spec 14510 117 14511
mp 14498 14512 2683
mp 14314 14494 14513
subst 944 1 0 14307 14514
mp 957 2683 14515
intro 14516
gen 14517
mp 14287 14292 14518
intro 14519
dne 14520
intro 14521
mp 1373 14274 14522
intro 14523
intro 14524
gen 14525
gen 14526
gen 14527
mp 1380 14207 14528
intro 14529
= 0 0
imp 957 14531
+ 70 0
= 14533 0
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 230 14538
imp 14539 89
imp 230 14540
imp 14541 89
imp 14532 14542
imp 14543 89
= 1336 0
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 1224 14549
imp 14550 89
imp 498 14551
imp 14552 89
imp 958 14553
imp 14554 89
imp 14285 109
imp 14555 14556
= 174 132
imp 14558 89
all 14559
imp 14560 89
+ 1031 17
= 14562 0
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
imp 364 14569
imp 14570 89
imp 13361 14571
imp 14572 89
imp 14303 109
imp 14573 14574
all 14575
all 14557
all 14577
spec 1352 0 2683
spec 14578 5 14579
spec 14576 1 14580
spec 14557 0 14581
mp 1364 14582 2683
intro 13568
mp 14532 2683 14584
mp 230 2683 2683
* 5 0
+ 14587 0
= 14588 0
spec 14535 0 2683
* 17 0
+ 14591 0
= 14592 1
+ 0 0
add0 0
law 14595
= 14592 13836
mul0 5
law 14598
refl 14588
law 14600
subst 14597 14587 0 14599 14601
subst 14593 14594 0 14596 14602
mp 14589 14590 14603
intro 14604
mp 14537 14586 14605
intro 14606
intro 14607
mp 14541 14585 14608
intro 14609
mp 14544 14583 14610
intro 14611
gen 14612
gen 14613
mp 1367 14530 14614
intro 14615
imp 1700 1338
imp 14617 89
= 14562 369
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14561 14623
imp 14624 89
= 117 17
imp 926 14620
imp 14627 89
imp 14626 89
imp 109 14629
= 567 369
imp 14631 89
all 14632
imp 14633 89
+ 937 117
= 14635 369
imp 14636 89
imp 14634 14637
imp 14638 89
= 798 517
imp 14640 89
all 14641
imp 14642 89
+ 2081 132
= 14644 517
imp 14645 89
imp 14643 14646
imp 14647 89
= 13398 517
imp 14649 89
imp 8410 14650
imp 14651 89
= 132 1
imp 14653 89
imp 37 14654
imp 14655 89
imp 14652 14656
imp 14648 14657
= 6917 524
imp 14659 89
all 14660
imp 14661 89
* 517 117
+ 14663 369
= 14664 524
imp 14665 89
imp 14662 14666
imp 14667 89
= 12450 524
imp 14669 89
imp 12449 14670
imp 14671 89
= 369 1
imp 14673 89
imp 943 14674
imp 14675 89
imp 14672 14676
imp 14668 14677
all 14678
= 670 695
imp 14680 89
all 14681
imp 14682 89
* 524 132
+ 14684 17
= 14685 695
imp 14686 89
imp 14683 14687
imp 14688 89
= 6563 695
imp 14690 89
imp 1643 14691
imp 14692 89
imp 6548 945
imp 14694 89
imp 14693 14695
imp 14689 14696
all 14697
all 14698
= 670 799
imp 14700 89
all 14701
imp 14702 89
+ 2698 17
= 14704 799
imp 14705 89
imp 14703 14706
imp 14707 89
= 7392 799
imp 14709 89
imp 7391 14710
imp 14711 89
imp 14712 947
imp 14708 14713
all 14714
all 14715
all 14716
= 928 821
imp 14718 89
imp 926 14719
imp 14720 89
= 938 821
imp 14722 89
imp 936 14723
imp 14724 89
imp 14725 947
imp 14721 14726
all 14727
all 14728
all 14729
all 14730
spec 954 369 2683
spec 14731 132 14732
spec 14717 5 14733
spec 14699 117 14734
spec 14679 1 14735
spec 14658 17 14736
mp 14639 14737 2683
mp 14628 14738 2683
mp 14626 2683 2683
intro 14740
intro 14741
mp 14630 14739 14742
intro 14743
dne 14744
intro 14745
mp 926 2683 2683
mp 14619 14747 2683
intro 14748
mp 14628 14746 14749
mp 14626 2683 14750
intro 14751
gen 14752
mp 14621 2683 14753
intro 14754
dne 14755
intro 14756
mp 14622 2683 2683
intro 14758
intro 14759
mp 14624 2683 14760
intro 14761
dne 14762
mp 14622 14757 14763
intro 14764
mp 14561 2683 2683
intro 14766
intro 14767
mp 14624 2683 14768
intro 14769
dne 14770
mp 14561 14765 14771
intro 14772
imp 1510 7179
imp 364 14625
imp 14775 89
imp 14774 14776
mp 14775 2683 2683
intro 14778
intro 14779
mp 14777 2683 14780
intro 14781
dne 14782
mp 364 14783 13960
mp 14625 14773 14784
intro 14785
mp 1700 2683 2683
mp 1337 14787 2683
intro 14788
mp 14618 14786 14789
mp 37 2683 14790
intro 14791
gen 14792
mp 1339 2683 14793
intro 14794
dne 14795
intro 14796
mp 1340 2683 2683
intro 14798
intro 14799
mp 1342 2683 14800
intro 14801
dne 14802
mp 1340 14797 14803
intro 14804
mp 1224 2683 2683
intro 14806
intro 14807
mp 1342 2683 14808
intro 14809
dne 14810
mp 1224 14805 14811
intro 14812
mp 1344 2683 2683
intro 14814
intro 14815
mp 1346 2683 14816
intro 14817
dne 14818
mp 498 14819 13572
mp 1343 14813 14820
mp 109 2683 14821
intro 14822
mp 1083 2683 2683
intro 14824
intro 14825
mp 1094 2683 14826
intro 14827
dne 14828
mp 956 14829 2683
subst 1394 1 117 14830 6256
mp 1335 2683 2683
intro 14832
intro 14833
mp 1346 2683 14834
intro 14835
dne 14836
mp 956 14837 2683
subst 944 117 1 14831 14838
mp 109 2683 14839
intro 14840
mp 13548 14823 14841
intro 14842
dne 14843
intro 14844
intro 14845
gen 14846
gen 14847
gen 14848
gen 14849
mp 1353 14616 14850
intro 14851
imp 1280 89
+ 117 1312
+ 17 1314
= 14854 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
+ 132 6562
+ 17 8768
= 14863 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
= 670 517
imp 14872 89
all 14873
imp 14874 89
imp 8410 944
imp 14875 14876
imp 14871 14877
+ 117 2745
+ 17 13049
= 14879 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 12449 109
imp 14437 14888
imp 14887 14889
all 14890
spec 1229 132 2683
spec 14891 5 14892
spec 14878 1 14893
= 1313 14855
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
+ 369 1314
= 14854 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
+ 517 8768
= 14863 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
+ 517 6562
= 14918 14864
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 14871
imp 14917 14926
+ 117 13049
= 14463 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
= 14463 14880
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14887 14942
imp 14935 14943
all 14944
+ 117 13074
= 7636 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
+ 117 2728
+ 17 13074
= 14954 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
= 7636 14955
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14962 14969
imp 14953 14970
all 14971
all 14972
spec 1251 132 2683
spec 14973 5 14974
spec 14945 117 14975
spec 14927 1 14976
imp 12440 6558
= 13674 369
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 8410 14983
imp 14984 89
imp 12445 14985
imp 14986 89
imp 14978 14987
imp 14988 89
= 6972 14910
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14989 14996
imp 957 2327
= 1111 517
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 384 15003
imp 15004 89
imp 230 15005
imp 15006 89
imp 14998 15007
imp 15008 89
+ 524 243
= 1014 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15009 15017
all 15018
spec 1133 117 2683
spec 15019 132 15020
spec 14997 5 15021
mp 1298 15022 2683
mp 14909 14977 15023
+ 132 1312
= 15025 14855
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
+ 369 8768
= 14918 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
+ 369 6562
= 15041 14864
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 14925
imp 15040 15049
+ 524 2745
= 15051 14928
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
= 15051 14880
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 14887 15065
imp 15058 15066
all 15067
spec 14973 117 14974
spec 15068 17 15069
spec 15050 1 15070
mp 1322 15071 2683
+ 17 1312
= 15073 1315
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
+ 117 6562
= 15081 14864
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
+ 117 8768
= 6972 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15088 15096
+ 17 2745
= 15098 14928
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 14887 15105
all 15106
spec 1051 132 2683
spec 15107 1 15108
spec 15097 17 15109
imp 12440 1082
= 13674 132
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 8410 15116
imp 15117 89
imp 12445 15118
imp 15119 89
imp 15111 15120
imp 15121 89
= 6972 15033
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15122 15129
spec 14265 132 14266
spec 15130 1 15131
mp 1311 15132 2683
mp 15080 15110 15133
mp 15032 15072 15134
mp 14901 15024 15135
mp 14862 14894 15136
mp 1295 2683 2683
intro 15138
intro 15139
mp 1297 2683 15140
intro 15141
dne 15142
= 0 132
imp 15144 89
= 2 369
imp 15146 89
all 15147
imp 15148 89
spec 13562 132 13563
spec 102 132 2683
mp 15149 15150 15151
subst 196 0 132 2683 13568
mp 1280 2683 15153
intro 15154
mp 15145 15152 15155
mp 1286 15143 15156
mp 516 2683 2683
intro 15158
intro 15159
mp 1293 15157 15160
intro 15161
dne 15162
mp 516 15137 15163
mp 1308 2683 2683
intro 15165
intro 15166
mp 1310 2683 15167
intro 15168
dne 15169
mp 1286 15170 15156
mp 936 2683 2683
intro 15172
intro 15173
mp 1306 15171 15174
intro 15175
dne 15176
mp 936 15164 15177
mp 109 2683 15178
intro 15179
mp 1299 2683 2683
intro 15181
intro 15182
mp 1310 2683 15183
intro 15184
dne 15185
mp 1280 15186 2683
subst 1394 1 17 15187 6256
+ 369 1263
+ 132 48
= 15189 15190
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 14626
imp 14626 15197
imp 15199 89
imp 15198 15200
+ 517 1263
= 15202 1265
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 14653
imp 14653 15209
imp 15211 89
imp 15210 15212
imp 15213 89
spec 1278 117 2683
spec 15214 17 15215
mp 15198 2683 2683
intro 15217
intro 15218
mp 15201 15216 15219
intro 15220
dne 15221
+ 517 69
+ 369 70
= 15223 15224
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
subst 15231 132 0 2683 2683
mp 15197 15222 15232
subst 14653 17 1 15188 15233
mp 1282 2683 2683
intro 15235
intro 15236
mp 1297 2683 15237
intro 15238
dne 15239
mp 1280 15240 2683
subst 944 117 1 15234 15241
mp 109 2683 15242
intro 15243
mp 14853 15180 15244
intro 15245
dne 15246
intro 15247
mp 1323 2683 15248
= 14854 1315
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
+ 117 1314
= 1313 15257
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
= 14918 14416
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 14871 14925
imp 15271 15272
spec 15068 5 15069
spec 15273 17 15274
= 6972 14416
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 14871 15282
spec 15107 5 15108
spec 15283 117 15284
mp 14909 15285 15023
mp 15264 15275 15286
subst 1109 5 1 2683 9200
subst 15129 1 5 15288 15133
mp 15256 15287 15289
intro 15290
mp 1324 15249 15291
intro 15292
intro 15293
intro 15294
gen 15295
gen 15296
gen 15297
gen 15298
gen 15299
mp 1334 14852 15300
intro 15301
+ 132 6166
= 15303 1
= 1264 1
= 1264 118
refl 1265
law 15307
subst 15306 48 0 14192 15308
subst 15305 12412 17 12651 15309
subst 15304 1265 17 15310 2683
= 1 15303
= 15303 133
refl 1264
law 15314
subst 15313 1263 0 6265 15315
subst 15304 12410 117 12436 15316
subst 15312 1264 117 15317 15315
subst 14653 1264 17 15311 15318
mp 14626 2683 15319
intro 15320
gen 15321
mp 1268 2683 15322
intro 15323
dne 15324
mp 37 2683 15325
intro 15326
gen 15327
mp 1271 2683 15328
intro 15329
dne 15330
intro 15331
mp 1273 2683 15332
+ 132 1263
= 15334 1265
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
+ 17 1263
= 15342 1265
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
spec 1261 0 2683
spec 15349 5 15350
subst 15341 5 1 2683 15351
intro 15352
mp 1274 15333 15353
intro 15354
gen 15355
gen 15356
mp 1279 15302 15357
intro 15358
+ 5 14591
+ 5 70
= 15360 15361
imp 15362 89
all 15363
imp 15364 89
spec 1258 0 2683
+ 1 14587
= 15367 15367
spec 15363 0 2683
refl 15367
law 15370
mp 15368 15369 15371
intro 15372
mp 15365 15366 15373
intro 15374
gen 15375
gen 15376
mp 1262 15359 15377
intro 15378
= 15041 14416
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
+ 369 13049
= 15051 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
+ 695 2728
+ 517 13074
= 15394 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
* 695 138
+ 524 15403
= 15404 15386
imp 15405 89
all 15406
imp 15407 89
spec 15400 140 2683
* 524 140
+ 517 15410
* 524 25
+ 132 15412
= 15411 15413
spec 15406 25 2683
= 15404 1
+ 517 8830
+ 15417 6562
+ 524 8849
+ 15419 7073
= 15420 1
+ 369 2374
+ 15422 6562
+ 517 2698
+ 15424 7073
= 15425 1
+ 15041 2374
+ 517 7073
+ 15428 2698
= 15429 1
+ 14416 2374
+ 14463 2698
= 15432 1
* 1 524
* 17 524
+ 15435 132
+ 15434 15436
* 695 140
+ 369 15438
= 1 15439
= 15439 1
+ 15434 15435
+ 132 15442
* 5 695
* 117 695
+ 15444 15445
+ 369 15446
= 15447 1
+ 132 15435
+ 15434 15449
+ 369 15445
+ 15444 15451
+ 15444 1
= 15452 15453
+ 1 369
= 1671 15455
spec 15 132 2683
spec 15456 15435 15457
refl 15450
law 15459
subst 15454 15449 15436 15458 15460
+ 369 15453
+ 15444 1671
= 15462 15463
+ 517 8
+ 5 1847
= 15465 15466
all 15467
spec 34 132 2683
spec 15468 15434 15469
spec 15464 15435 15470
subst 15448 15450 15437 15461 15471
= 15439 1671
= 15438 1
* 524 42
* 695 1211
= 15476 1
+ 8768 2374
+ 2745 2698
= 15479 1
+ 15434 2374
+ 15444 2698
= 15482 15453
* 1 695
= 13049 15484
spec 66 524 2683
spec 15485 17 15486
refl 15481
law 15488
subst 15483 2374 15435 15487 15489
+ 1 2698
= 15479 15491
spec 15485 1 15486
refl 15478
law 15494
subst 15492 8768 15434 15493 15495
subst 15480 15481 15442 15490 15496
* 695 8
+ 2745 13049
= 15498 15499
* 799 8
+ 2728 13074
= 15501 15502
all 15503
spec 74 524 2683
spec 15504 1 15505
spec 15500 17 15506
subst 15477 15478 15442 15497 15507
= 15438 13049
spec 14018 1 14019
refl 15412
law 15511
subst 15509 25 42 15510 15512
subst 15474 15475 15442 15508 15513
refl 15413
law 15515
subst 15473 15412 15442 15514 15516
subst 15441 15443 15437 15472 15517
subst 15440 15413 15437 15518 15516
+ 15434 132
+ 15520 15435
+ 15444 369
+ 15522 15445
= 15523 1
+ 15522 1
= 15525 15463
* 17 799
+ 15527 5
+ 15528 1
+ 15527 8
= 15529 15530
all 15531
spec 23 15434 2683
spec 15532 132 15533
spec 15526 15435 15534
subst 15524 15450 15437 15461 15535
+ 15520 2374
+ 15522 2698
= 15538 15525
refl 15537
law 15540
subst 15539 2374 15435 15487 15541
= 15432 15491
= 14463 1
+ 132 15434
spec 15456 15434 15457
= 14463 1671
refl 14416
law 15548
subst 15547 8768 15434 15493 15549
subst 15544 15545 15520 15546 15550
refl 15431
law 15552
subst 15543 14416 15520 15551 15553
subst 15433 15537 15521 15542 15554
subst 15433 15521 15437 15536 15555
subst 15433 15437 15413 15519 15556
= 15429 15491
refl 15427
law 15559
subst 15558 15041 14416 2683 15560
subst 15430 15431 15413 15557 15561
* 5 524
+ 15435 369
+ 15563 15564
= 1 15429
+ 15563 369
+ 15567 15435
* 17 695
+ 15569 517
+ 15570 15445
= 15571 1
+ 369 15435
+ 15563 15573
+ 517 15445
+ 15569 15575
+ 15569 1
= 15576 15577
+ 1 517
= 1847 15579
spec 15 369 2683
spec 15580 15435 15581
refl 15574
law 15583
subst 15578 15573 15564 15582 15584
+ 15570 1
+ 15569 1847
= 15586 15587
* 117 799
+ 15589 5
+ 15590 1
+ 15589 8
= 15591 15592
all 15593
spec 23 15563 2683
spec 15594 369 15595
spec 15588 15435 15596
subst 15572 15574 15565 15585 15597
+ 15567 2374
+ 15570 2698
= 15600 15586
refl 15599
law 15602
subst 15601 2374 15435 15487 15603
= 15428 1
+ 369 15563
spec 15580 15563 15581
= 15428 1847
spec 15485 5 15486
refl 15041
law 15610
subst 15608 6562 15563 15609 15611
subst 15605 15606 15567 15607 15612
subst 15558 15041 15567 15613 15560
subst 15430 15599 15568 15604 15614
subst 15430 15568 15565 15598 15615
subst 15566 15427 15565 15616 15560
+ 15564 15563
+ 15445 517
+ 15619 15569
= 15620 1
+ 15435 15567
+ 15445 15577
+ 15445 1
+ 15569 15624
= 15623 15625
* 132 799
+ 15627 8
+ 15627 1
+ 5 15629
= 15628 15630
all 15631
spec 34 15435 2683
spec 15632 15563 15633
spec 15626 369 15634
+ 15435 15606
+ 517 15569
+ 15445 15637
= 15638 15624
refl 15636
law 15640
subst 15639 15606 15567 15607 15641
+ 15619 1
+ 15445 1847
= 15643 15644
+ 15627 5
+ 15646 1
= 15647 15628
all 15648
spec 23 15435 2683
spec 15649 369 15650
spec 15645 15563 15651
subst 15621 15636 15622 15642 15652
subst 15621 15622 15565 15635 15653
+ 15564 6562
+ 15619 7073
= 15656 15643
refl 15655
law 15658
subst 15657 6562 15563 15609 15659
+ 1 7073
= 15425 15661
= 15424 1
= 15424 1847
refl 15422
law 15665
subst 15664 2374 15435 15487 15666
subst 15663 15573 15564 15582 15667
refl 15423
law 15669
subst 15662 15422 15564 15668 15670
subst 15426 15655 15618 15660 15671
subst 15426 15618 15565 15654 15672
subst 15426 15565 15427 15617 15673
subst 15426 15427 15413 15562 15674
= 15420 15661
refl 15418
law 15677
subst 15676 15417 15422 2683 15678
subst 15421 15423 15413 15675 15679
* 117 524
+ 15681 517
+ 15563 15682
= 1 15420
+ 15682 15563
* 132 695
+ 15686 524
+ 15687 15569
= 15688 1
+ 15563 517
+ 15681 15690
+ 15686 15577
+ 15686 1
+ 15569 15693
= 15692 15694
* 369 799
+ 15696 8
+ 15696 1
+ 5 15698
= 15697 15699
all 15700
spec 34 15681 2683
spec 15701 15563 15702
spec 15695 517 15703
+ 517 15563
+ 15681 15705
+ 524 15569
+ 15686 15707
= 15708 15693
+ 1 524
= 6612 15710
spec 15 517 2683
spec 15711 15563 15712
refl 15706
law 15714
subst 15709 15705 15690 15713 15715
+ 15687 1
+ 15686 6612
= 15717 15718
+ 15696 5
+ 15720 1
= 15721 15697
all 15722
spec 23 15681 2683
spec 15723 517 15724
spec 15719 15563 15725
subst 15689 15706 15691 15716 15726
subst 15689 15691 15683 15704 15727
+ 15682 6562
+ 15687 7073
= 15730 15717
refl 15729
law 15732
subst 15731 6562 15563 15609 15733
= 15419 1
+ 517 15681
spec 15711 15681 15712
= 15419 6612
spec 15485 117 15486
refl 15417
law 15740
subst 15738 8830 15681 15739 15741
subst 15735 15736 15682 15737 15742
subst 15676 15417 15682 15743 15678
subst 15421 15729 15685 15734 15744
subst 15421 15685 15683 15728 15745
subst 15684 15418 15683 15746 15678
+ 15563 15681
+ 517 15748
+ 15569 15686
+ 524 15750
= 15751 1
+ 15563 15736
+ 524 15686
+ 15569 15754
= 15755 15577
refl 15753
law 15757
subst 15756 15736 15682 15737 15758
+ 524 15577
+ 15569 6612
= 15760 15761
+ 695 8
+ 5 6617
= 15763 15764
all 15765
spec 34 517 2683
spec 15766 15563 15767
spec 15762 15681 15768
subst 15752 15753 15683 15759 15769
= 15404 6612
= 15403 1
* 524 1211
* 695 1149
= 15774 1
+ 6562 8830
+ 7073 8849
= 15777 1
+ 15563 8830
+ 15569 8849
= 15780 15577
refl 15779
law 15782
subst 15781 8830 15681 15739 15783
+ 1 8849
= 15777 15785
refl 15776
law 15787
subst 15786 6562 15563 15609 15788
subst 15778 15779 15748 15784 15789
* 695 25
+ 7073 13049
= 15791 15792
spec 15504 5 15505
spec 15793 117 15794
subst 15775 15776 15748 15790 15795
= 15403 13049
spec 7612 5 7613
refl 15410
law 15799
subst 15797 140 1211 15798 15800
subst 15772 15773 15748 15796 15801
refl 15411
law 15803
subst 15771 15410 15748 15802 15804
subst 15416 15749 15683 15770 15805
subst 15416 15683 15418 15747 15806
subst 15416 15418 15413 15680 15807
mp 15414 15415 15808
intro 15809
mp 15408 15409 15810
intro 15811
mp 15402 2683 15812
intro 15813
gen 15814
mp 15382 2683 15815
intro 15816
dne 15817
mp 15393 2683 15818
intro 15819
gen 15820
mp 15385 2683 15821
intro 15822
dne 15823
mp 15271 2683 15824
intro 15825
gen 15826
mp 1166 2683 15827
intro 15828
dne 15829
mp 15264 2683 15830
intro 15831
gen 15832
mp 1169 2683 15833
intro 15834
dne 15835
intro 15836
intro 15837
gen 15838
gen 15839
gen 15840
gen 15841
mp 1252 15379 15842
intro 15843
imp 269 944
imp 126 15845
spec 219 5 2683
spec 15846 1 15847
= 670 7604
imp 15849 89
all 15850
imp 15851 89
imp 15852 126
imp 1246 15853
+ 5 369
= 174 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 113
imp 14862 15860
all 15861
spec 1219 17 2683
spec 15862 5 15863
spec 15854 1 15864
mp 1039 15865 2683
= 118 1211
imp 15867 89
all 15868
imp 15869 89
imp 640 10137
imp 1700 15871
spec 10150 17 10151
spec 15872 42 15873
mp 1224 15874 2683
spec 15868 1 2683
mp 8779 15876 15510
intro 15877
mp 15870 15875 15878
mp 1215 15866 15879
mp 113 15848 15880
= 7 1152
imp 15882 89
all 15883
imp 15884 89
= 174 7604
imp 15886 89
all 15887
imp 15888 89
imp 15889 113
imp 1239 15890
spec 15862 1 15863
spec 15891 5 15892
+ 132 1153
= 2084 15894
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 1246 15901
= 15073 15257
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 14862 15909
all 15910
spec 1051 17 2683
spec 15911 5 15912
spec 15902 1 15913
mp 1039 15914 2683
mp 1048 15893 15915
= 118 1152
imp 15917 89
all 15918
imp 15919 89
imp 640 191
imp 14561 15921
+ 5 17
spec 11835 17 11836
spec 15922 15923 15924
mp 428 15925 2683
= 18 15923
spec 15918 5 2683
spec 14018 5 14019
mp 15927 15928 15929
intro 15930
mp 15920 15926 15931
mp 15885 15916 15932
mp 209 15881 15933
intro 15934
intro 15935
intro 15936
gen 15937
gen 15938
gen 15939
mp 1230 15844 15940
intro 15941
= 174 17
imp 15943 89
all 15944
imp 15945 89
spec 186 5 2683
+ 1211 1
= 15948 17
imp 15949 89
all 15950
imp 15951 89
= 670 1149
imp 15953 89
all 15954
imp 15955 89
+ 1149 1
= 15957 5
imp 15958 89
all 15959
imp 15960 89
imp 15961 10137
imp 15956 15962
spec 10150 42 10151
spec 15963 5 15964
mp 1215 15965 2683
imp 191 15961
imp 1239 15967
+ 7633 1
= 15969 5
imp 15970 89
all 15971
imp 15972 89
imp 191 15973
imp 14862 15974
all 15975
spec 1209 17 2683
spec 15976 1 15977
spec 15968 5 15978
mp 1048 15979 15915
imp 277 428
spec 564 5 2683
spec 15981 1 15982
mp 205 15983 2683
mp 384 15980 15984
mp 15952 15966 15985
mp 15946 15947 15986
intro 15987
dne 15988
intro 15989
intro 15990
gen 15991
gen 15992
gen 15993
mp 1220 15942 15994
intro 15995
= 25 173
imp 15997 89
all 15998
imp 15999 89
= 118 288
imp 16001 89
all 16002
imp 16003 89
imp 10137 126
imp 16004 16005
spec 9516 6 9517
spec 16006 1 16007
mp 16000 16008 13149
mp 191 16009 2683
+ 8508 1
= 16011 17
imp 16012 89
all 16013
imp 16014 89
= 164 17
imp 16016 89
all 16017
imp 16018 89
= 16011 140
imp 16020 89
all 16021
imp 16022 89
+ 132 369
+ 16024 1
= 16025 138
imp 16026 89
all 16027
imp 16028 89
= 139 5
imp 16030 89
all 16031
imp 16032 89
= 16025 5
imp 16034 89
all 16035
imp 16036 89
imp 16033 16037
imp 16029 16038
+ 369 517
+ 16040 1
= 16041 17
imp 16042 89
all 16043
imp 16044 89
= 16041 5
imp 16046 89
all 16047
imp 16048 89
imp 113 16049
imp 16045 16050
all 16051
spec 130 1152 2683
spec 16052 25 16053
spec 16039 5 16054
= 118 117
imp 16056 89
all 16057
imp 16058 89
= 133 132
imp 16060 89
all 16061
imp 16062 89
= 16025 7609
imp 16064 89
all 16065
imp 16066 89
imp 9012 16067
imp 16063 16068
+ 369 17
+ 16070 1
= 16071 480
imp 16072 89
all 16073
imp 16074 89
imp 113 16075
imp 8931 16076
all 16077
+ 12994 1
= 16079 140
imp 16080 89
all 16081
imp 16082 89
imp 113 16083
imp 12061 16084
all 16085
all 16086
spec 149 17 2683
spec 16087 17 16088
spec 16078 117 16089
spec 16069 1 16090
spec 97 17 2683
mp 16059 16091 16092
= 1153 5
imp 16094 89
all 16095
imp 16096 89
imp 197 9012
imp 16097 16098
spec 1147 117 2683
spec 16099 1 16100
+ 138 1153
= 1162 16102
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
imp 16109 14502
imp 14502 16109
imp 16111 89
imp 16110 16112
+ 16070 1314
= 1313 16114
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 16097
imp 16097 16121
imp 16123 89
imp 16122 16124
imp 16125 89
+ 1184 8768
= 15081 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
= 1314 5
imp 16135 89
all 16136
imp 16137 89
imp 16134 16138
imp 16138 16134
imp 16140 89
imp 16139 16141
imp 16142 89
all 16143
spec 1199 117 2683
spec 16144 17 16145
spec 16126 1 16146
mp 16110 2683 2683
intro 16148
intro 16149
mp 16113 16147 16150
intro 16151
dne 16152
= 1 140
refl 25
law 16155
subst 16154 25 5 2683 16156
subst 14901 5 25 16157 2683
mp 16109 16153 16158
mp 14502 16101 16159
mp 197 16160 2683
mp 640 16093 16161
mp 16023 16055 16162
= 140 1
imp 16164 16033
spec 115 25 2683
spec 16165 5 16166
mp 110 16167 2683
mp 16019 16163 16168
intro 16169
imp 10147 6549
spec 194 17 2683
spec 16171 5 16172
mp 905 16173 2683
= 12410 1
= 12410 118
subst 1394 1 0 2683 6256
subst 16176 0 1 16177 12653
subst 16175 25 5 2683 16178
subst 6294 12412 5 16179 12654
mp 37 16174 16180
intro 16181
mp 197 16170 16182
mp 16015 2683 16183
intro 16184
gen 16185
mp 112 16010 16186
intro 16187
dne 16188
intro 16189
intro 16190
gen 16191
gen 16192
gen 16193
mp 1210 15996 16194
intro 16195
imp 14509 14502
spec 1028 17 2683
spec 16197 1 16198
+ 1184 937
+ 12410 1031
= 16200 16201
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
+ 1152 1150
+ 12412 1153
= 16209 16210
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
= 1231 14334
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16217 16224
+ 1149 1312
+ 1152 1314
= 16226 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
= 15025 15257
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16234 16241
all 16242
+ 1149 6562
+ 1152 8768
= 16244 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
= 14863 15089
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16252 16259
all 16260
all 16261
spec 1174 17 2683
spec 16262 1 16263
spec 16243 0 16264
spec 16225 5 16265
+ 2080 1150
= 16267 1232
imp 16268 89
all 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
add0 5
law 16275
refl 13838
law 16277
subst 12413 13838 5 16276 16278
refl 8
law 16280
spec 15902 8 15913
mp 1192 16282 2683
subst 15901 8 8 16281 16283
subst 16274 5 13838 16279 16284
mp 16208 16266 16285
mp 14223 16199 16286
intro 16287
mp 1193 2683 16288
= 16200 1041
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
+ 2080 1153
= 2084 16297
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16274 16304
spec 15911 8 15912
spec 16305 5 16306
+ 12392 1153
= 2084 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16224 16217
imp 16241 16234
all 16317
imp 16259 16252
all 16319
all 16320
spec 1179 17 2683
spec 16321 1 16322
spec 16318 0 16323
spec 16316 5 16324
spec 14510 1 14511
mp 1003 16326 2683
mp 14223 16325 16327
subst 16315 8 8 16281 16328
subst 16274 13838 5 16276 16329
mp 16296 16307 16330
intro 16331
mp 1194 16289 16332
intro 16333
gen 16334
gen 16335
gen 16336
mp 1200 16196 16337
intro 16338
= 1030 14216
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
* 117 0
+ 17 16347
= 16348 1015
imp 16349 89
all 16350
imp 16351 89
spec 16344 0 2683
+ 0 70
= 15360 16354
spec 16350 1 2683
= 16348 1
= 153 1
+ 0 153
= 1 16359
= 16359 1
+ 0 6268
spec 3 6268 2683
= 16359 2
spec 8578 1 8579
refl 16354
law 16366
subst 16364 70 6268 16365 16367
subst 16361 16362 6268 16363 16368
subst 16360 16354 6268 16369 16367
subst 16358 6268 16354 16370 16365
= 1 153
refl 70
law 16373
subst 16372 70 5 2683 16374
subst 944 70 16354 16371 16375
= 16348 25
mul0 17
law 16378
refl 15360
law 16380
subst 16377 14591 0 16379 16381
subst 16357 13838 5 16276 16382
subst 16357 5 16354 16376 16383
mp 16355 16356 16384
intro 16385
mp 16352 16353 16386
intro 16387
mp 16346 2683 16388
intro 16389
gen 16390
mp 1025 2683 16391
intro 16392
dne 16393
intro 16394
gen 16395
gen 16396
mp 1183 16339 16397
intro 16398
+ 117 369
+ 16400 1312
+ 8508 1314
= 16401 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
+ 132 517
+ 16410 6562
+ 16024 8768
= 16411 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
+ 16400 7649
= 16420 16402
imp 16421 89
all 16422
imp 16423 89
spec 16417 5 2683
spec 16422 1 2683
= 16420 1
+ 17 1162
+ 369 7649
+ 117 16429
= 16430 1
+ 17 1163
+ 117 15025
= 16433 1
+ 8539 1152
+ 8508 1312
= 1 16436
= 16436 1
+ 1152 8539
+ 8508 8732
= 16440 1
+ 8539 117
+ 17 16442
+ 8732 1
+ 117 16444
+ 8732 118
= 16445 16446
+ 132 8
+ 5 133
= 16448 16449
all 16450
spec 34 17 2683
spec 16451 8539 16452
spec 16447 117 16453
+ 117 8539
+ 17 16455
+ 132 8732
+ 117 16457
= 16458 118
spec 7612 8539 7613
refl 16456
law 16461
subst 16459 16455 16442 16460 16462
+ 117 133
= 16011 16464
+ 7609 1
= 16466 16448
all 16467
spec 23 17 2683
spec 16468 117 16469
spec 16465 8539 16470
subst 16441 16456 16443 16463 16471
subst 16441 16443 16435 16454 16472
= 16436 16011
refl 1154
law 16475
subst 16474 1153 8539 8740 16476
subst 16438 16439 16435 16473 16477
subst 16437 1154 16435 16478 16476
= 16433 118
= 15025 1
= 15025 133
refl 1163
law 16483
subst 16482 1153 8539 8740 16484
subst 16481 16455 16442 16460 16485
refl 16432
law 16487
subst 16480 1163 16442 16486 16488
subst 16434 16443 16435 16454 16489
subst 16434 16435 1154 16479 16490
= 16430 118
refl 16428
law 16493
subst 16492 1162 1163 2683 16494
subst 16431 16432 1154 16491 16495
+ 8694 1149
= 1 16430
+ 8694 132
+ 17 16499
+ 117 8795
+ 8794 118
= 16501 16502
spec 16451 8694 16452
spec 16503 132 16504
= 16429 1
+ 132 8694
spec 15456 8694 15457
= 16429 1671
refl 1162
law 16510
subst 16509 1150 8694 8717 16511
subst 16506 16507 16499 16508 16512
subst 16492 1162 16499 16513 16494
subst 16431 16500 16497 16505 16514
subst 16498 16428 16497 16515 16494
+ 1149 8694
+ 16400 8794
= 16518 1
+ 17 16507
+ 369 8794
+ 117 16521
= 16522 118
refl 16520
law 16524
subst 16523 16507 16499 16508 16525
+ 16400 1
+ 117 1671
= 16527 16528
spec 16468 132 16469
spec 16529 8694 16530
subst 16519 16520 16500 16526 16531
subst 16519 16500 16497 16505 16532
= 16420 16527
refl 1151
law 16535
subst 16534 1150 8694 8717 16536
subst 16427 16517 16497 16533 16537
subst 16427 16497 16428 16516 16538
subst 16427 16428 1154 16496 16539
mp 1155 16426 16540
intro 16541
mp 16424 16425 16542
intro 16543
mp 16419 2683 16544
intro 16545
gen 16546
mp 1166 2683 16547
intro 16548
dne 16549
mp 16409 2683 16550
intro 16551
gen 16552
mp 1169 2683 16553
intro 16554
dne 16555
intro 16556
gen 16557
gen 16558
gen 16559
gen 16560
mp 1180 16399 16561
intro 16562
= 16429 1315
imp 16564 89
all 16565
imp 16566 89
spec 15038 5 2683
spec 16565 1 2683
= 16428 16432
+ 1 16429
+ 1 15025
= 16571 16572
= 16429 15025
imp 16573 16574
+ 1 15417
= 16576 13
= 15417 5
imp 16577 16578
all 16579
spec 46 1162 2683
spec 16580 1163 16581
spec 16575 17 16582
= 1 16433
subst 16584 16432 16435 16490 16488
subst 16438 16435 16432 16585 16478
subst 16427 1154 16432 16586 2683
= 1 16420
subst 16588 1151 16497 16538 16536
subst 16431 16497 1151 16589 16515
subst 16431 1151 16432 16587 16590
mp 16570 16583 16591
mp 1164 16569 16592
intro 16593
mp 16567 16568 16594
intro 16595
mp 15040 2683 16596
intro 16597
gen 16598
mp 1157 2683 16599
intro 16600
dne 16601
mp 1322 2683 16602
intro 16603
gen 16604
mp 1160 2683 16605
intro 16606
dne 16607
intro 16608
gen 16609
gen 16610
gen 16611
gen 16612
mp 1175 16563 16613
intro 16614
= 972 17
imp 16616 89
all 16617
imp 16618 89
= 118 153
imp 16620 89
all 16621
imp 16622 89
= 133 151
imp 16624 89
all 16625
imp 16626 89
= 152 5
imp 16628 89
all 16629
imp 16630 89
imp 16631 640
imp 16627 16632
imp 113 9012
imp 1675 16634
all 16635
spec 130 17 2683
spec 16636 70 16637
spec 16633 5 16638
= 133 937
imp 16640 89
all 16641
imp 16642 89
imp 234 16643
spec 264 17 2683
spec 16644 1 16645
spec 13562 1 13563
mp 102 16647 9202
subst 196 0 1 2683 13568
mp 196 2683 16649
intro 16650
mp 11873 16648 16651
mp 234 16646 16652
mp 16623 16639 16653
imp 16358 16631
spec 115 70 2683
spec 16655 5 16656
mp 1023 16657 2683
mp 16619 16654 16658
intro 16659
= 153 243
subst 16661 1 0 2683 16374
subst 16358 14591 0 16379 16662
subst 944 70 0 16663 16375
mp 957 2683 16664
intro 16665
mp 197 16660 16666
mp 122 2683 16667
intro 16668
gen 16669
mp 1025 2683 16670
intro 16671
dne 16672
intro 16673
intro 16674
gen 16675
gen 16676
mp 1148 16615 16677
intro 16678
= 1053 132
imp 16680 89
imp 428 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 234 16689
spec 1065 5 2683
spec 16690 1 16691
mp 234 16692 16652
imp 8358 89
imp 8403 89
all 16695
imp 16696 89
spec 16695 1 2683
imp 963 8403
imp 942 8433
all 16700
imp 8460 89
imp 428 16702
imp 16703 89
imp 16704 8459
all 16705
all 16706
spec 1138 117 2683
spec 16707 17 16708
spec 16701 5 16709
spec 16699 1 16710
mp 1057 16711 2683
mp 1095 16698 16712
intro 16713
mp 16697 2683 16714
intro 16715
gen 16716
mp 1059 2683 16717
intro 16718
dne 16719
mp 16694 2683 16720
intro 16721
gen 16722
mp 1062 16693 16723
intro 16724
dne 16725
mp 1142 2683 16726
intro 16727
imp 196 13524
+ 59 17
= 16730 17
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
imp 191 16735
imp 16736 89
imp 234 16737
imp 16738 89
imp 16729 16739
imp 16740 89
spec 1140 5 2683
mp 16729 2683 13532
spec 11874 1 11875
mp 234 16744 2683
mp 11872 16745 16177
intro 16746
dne 16747
intro 16748
mp 16738 16743 16749
intro 16750
mp 16741 16742 16751
intro 16752
mp 1142 2683 16753
intro 16754
mp 197 16728 16755
intro 16756
dne 16757
gen 16758
gen 16759
mp 1144 16679 16760
intro 16761
= 221 173
imp 16763 89
all 16764
imp 16765 89
imp 191 234
imp 16766 16767
imp 113 234
imp 230 16769
all 16770
spec 130 51 2683
spec 16771 198 16772
spec 16768 17 16773
imp 102 225
spec 180 0 2683
spec 16775 1 16776
mp 102 16777 9202
mp 225 16774 16778
mp 428 2683 2683
intro 16780
intro 16781
mp 1056 2683 16782
intro 16783
dne 16784
mp 428 16779 16785
mp 498 14168 16786
mp 13555 16787 14172
intro 16788
dne 16789
intro 16790
mp 1083 2683 16791
mp 428 2683 16785
spec 1086 5 2683
mp 1054 2683 2683
intro 16795
intro 16796
mp 1056 2683 16797
intro 16798
dne 16799
mp 1054 16794 16800
intro 16801
mp 1088 16793 16802
intro 16803
intro 16804
mp 1092 16792 16805
intro 16806
intro 16807
gen 16808
gen 16809
gen 16810
gen 16811
mp 1139 16762 16812
intro 16813
imp 983 89
all 16815
= 1053 369
imp 16817 89
imp 428 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 230 16823
imp 16824 89
imp 1072 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
spec 1080 17 2683
spec 16830 5 16831
= 1030 14247
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
spec 16837 1 2683
+ 117 14591
= 15361 16841
spec 1125 0 2683
= 1014 1
+ 153 17
= 16845 1
+ 132 16347
= 1 16847
= 16847 1
= 16847 133
refl 16841
law 16851
subst 16850 14591 0 16379 16852
subst 16849 12410 117 12436 16853
subst 16848 16841 117 16854 16852
= 152 369
imp 16856 89
imp 936 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 364 16862
imp 16863 89
imp 13361 16864
imp 16865 89
imp 8403 973
imp 16866 16867
spec 8436 1 8466
spec 16868 5 16869
mp 983 16870 2683
mp 1347 16871 2683
subst 16846 117 16841 16855 16872
+ 6268 5
= 1 16845
= 16845 42
refl 1111
law 16877
subst 16876 70 6268 16365 16878
subst 16875 1111 16874 16879 16878
+ 5 6268
spec 8779 6268 8780
= 1014 25
refl 15361
law 16884
subst 16883 70 6268 16365 16885
subst 16844 16881 16874 16882 16886
subst 16844 16874 1111 16880 16887
subst 16844 1111 16841 16873 16888
mp 16842 16843 16889
intro 16890
mp 1127 16840 16891
intro 16892
mp 16839 2683 16893
intro 16894
gen 16895
mp 16816 16832 16896
intro 16897
dne 16898
intro 16899
gen 16900
gen 16901
gen 16902
mp 1134 16814 16903
intro 16904
imp 8403 963
imp 8390 16906
imp 364 16907
imp 8433 942
imp 8421 16909
imp 1286 16910
all 16911
imp 8459 16704
imp 8447 16913
imp 498 16914
all 16915
all 16916
spec 1101 117 2683
spec 16917 17 16918
spec 16912 5 16919
spec 16908 1 16920
mp 498 16921 13572
mp 970 16922 2683
mp 1095 16923 2683
mp 1056 16924 16797
intro 16925
dne 16926
mp 1054 2683 16927
intro 16928
= 450 1
spec 3 1 2683
= 450 13
subst 6269 17 0 2683 6367
subst 6157 1263 0 6265 16933
refl 1053
law 16935
subst 16932 69 0 16934 16936
subst 16930 2 1 16931 16937
subst 16930 1 117 14830 16938
mp 1054 2683 16939
intro 16940
mp 13548 16929 16941
intro 16942
dne 16943
intro 16944
intro 16945
gen 16946
gen 16947
gen 16948
gen 16949
mp 1108 16905 16950
intro 16951
mp 498 13554 2683
= 450 132
imp 16954 89
imp 14561 16955
imp 16956 89
imp 8410 2073
imp 16958 89
imp 13578 89
imp 6294 16960
= 13730 369
imp 16962 89
imp 516 16963
imp 16964 89
+ 2070 17
= 16966 517
imp 16967 89
imp 14875 16968
imp 16969 89
imp 14652 14695
imp 16970 16971
= 567 524
imp 16973 89
all 16974
imp 16975 89
+ 6517 117
= 16977 524
imp 16978 89
imp 16976 16979
imp 16980 89
= 369 5
imp 16982 6549
imp 16983 89
imp 14672 16984
imp 16981 16985
all 16986
+ 6552 17
= 16988 695
imp 16989 89
imp 14683 16990
imp 16991 89
= 517 5
imp 16993 945
imp 16994 89
imp 14693 16995
imp 16992 16996
all 16997
all 16998
spec 14717 117 14733
spec 16999 5 17000
spec 16987 1 17001
spec 16972 17 17002
mp 16965 17003 2683
mp 14628 17004 2683
mp 13578 2683 2683
intro 17006
intro 17007
mp 16961 17005 17008
intro 17009
dne 17010
subst 16959 5 17 17011 2683
intro 17012
mp 14628 17013 14749
mp 932 2683 17014
intro 17015
gen 17016
mp 14621 2683 17017
intro 17018
dne 17019
intro 17020
mp 14622 17021 14763
intro 17022
mp 14561 17023 14771
intro 17024
mp 364 14783 2683
mp 14625 17025 17026
intro 17027
mp 960 17028 14108
intro 17029
mp 901 17030 14116
intro 17031
mp 963 17032 2683
mp 16957 2683 17033
intro 17034
gen 17035
mp 965 16953 17036
intro 17037
dne 17038
intro 17039
intro 17040
intro 17041
gen 17042
gen 17043
gen 17044
gen 17045
mp 1102 16952 17046
intro 17047
imp 16816 89
imp 942 89
all 17050
imp 17051 89
imp 364 17052
imp 17053 89
imp 1511 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
spec 17057 5 2683
imp 963 8390
imp 942 8421
all 17062
imp 16704 8447
all 17064
all 17065
spec 1070 117 2683
spec 17066 17 17067
spec 17063 5 17068
spec 17061 1 17069
mp 1057 17070 2683
mp 970 17060 17071
intro 17072
mp 17059 2683 17073
intro 17074
gen 17075
mp 1059 2683 17076
intro 17077
dne 17078
mp 17049 2683 17079
intro 17080
gen 17081
mp 1062 16693 17082
intro 17083
dne 17084
mp 1079 2683 17085
intro 17086
imp 196 14531
+ 14587 1
= 17089 17
imp 17090 89
imp 384 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 234 17096
imp 17097 89
imp 17088 17098
imp 17099 89
spec 1077 0 2683
mp 17088 2683 14584
mp 17097 17102 16749
intro 17103
mp 17100 17101 17104
intro 17105
mp 1079 2683 17106
intro 17107
mp 197 17087 17108
intro 17109
dne 17110
gen 17111
gen 17112
mp 1081 17048 17113
intro 17114
mp 958 2683 16791
spec 964 1 2683
mp 1057 17117 2683
intro 17118
intro 17119
mp 967 17116 17120
intro 17121
intro 17122
gen 17123
gen 17124
gen 17125
gen 17126
mp 1071 17115 17127
intro 17128
spec 342 1 2683
mp 234 17130 2683
imp 979 89
all 17132
imp 17133 89
imp 16823 89
all 17135
imp 17136 89
subst 1109 5 198 2683 9200
= 7 173
imp 17139 89
all 17140
imp 17141 89
* 173 1
+ 17143 5
= 17144 132
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 17142 17149
imp 17150 89
imp 17151 89
all 17152
spec 305 1 2683
spec 304 17 17154
= 7 566
imp 17156 89
all 17157
imp 17158 89
* 288 5
+ 17160 1
= 17161 369
imp 17162 89
imp 17159 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
= 7 568
imp 17172 89
all 17173
imp 17174 89
+ 573 1
= 17176 517
imp 17177 89
imp 17175 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
spec 17184 1 2683
imp 591 17146
imp 17188 89
spec 17166 5 2683
mp 591 2683 2683
mp 17145 17191 2683
intro 17192
mp 17189 17190 17193
intro 17194
mp 17168 17187 17195
intro 17196
mp 17186 2683 17197
intro 17198
gen 17199
mp 17147 2683 17200
intro 17201
dne 17202
intro 17203
mp 17148 2683 2683
intro 17205
intro 17206
mp 17150 2683 17207
intro 17208
dne 17209
mp 17148 17204 17210
intro 17211
mp 17142 2683 2683
intro 17213
intro 17214
mp 17150 2683 17215
intro 17216
dne 17217
mp 17142 17212 17218
intro 17219
mp 17151 17220 2683
mp 17171 2683 17221
intro 17222
gen 17223
mp 17153 17155 17224
intro 17225
dne 17226
subst 17137 198 5 17138 17227
mp 17134 2683 17228
intro 17229
gen 17230
mp 201 17131 17231
intro 17232
dne 17233
intro 17234
gen 17235
gen 17236
mp 1066 17129 17237
intro 17238
= 1231 15894
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
= 15025 14902
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
spec 17251 1 2683
= 1032 1030
spec 17241 5 2683
+ 132 2081
= 1 17257
refl 1030
law 17259
subst 17258 1030 1032 2683 17260
mp 17255 17256 17261
intro 17262
mp 17243 17254 17263
intro 17264
mp 17253 2683 17265
intro 17266
gen 17267
mp 1035 2683 17268
intro 17269
dne 17270
mp 17246 2683 17271
intro 17272
gen 17273
mp 1038 2683 17274
intro 17275
dne 17276
intro 17277
gen 17278
gen 17279
gen 17280
mp 1052 17239 17281
intro 17282
= 1031 117
imp 17284 89
all 17285
imp 17286 89
= 1031 2338
imp 17288 89
all 17289
imp 17290 89
= 1031 151
imp 17292 89
all 17293
imp 17294 89
= 1153 7609
imp 17296 89
all 17297
imp 17298 89
= 1153 132
imp 17300 89
all 17301
imp 17302 89
imp 17299 17303
imp 16097 17304
= 1314 18
imp 17306 89
all 17307
imp 17308 89
= 1314 17
imp 17310 89
all 17311
imp 17312 89
imp 17309 17313
imp 16138 17314
all 17315
spec 1012 117 2683
spec 17316 17 17317
spec 17305 153 17318
= 153 153
spec 17293 5 2683
refl 153
law 17322
mp 17320 17321 17323
intro 17324
mp 17295 17319 17325
= 243 1014
spec 17289 1 2683
= 937 1
refl 1014
law 17330
subst 2339 1014 1015 2683 17331
+ 0 937
= 1 17333
= 17333 1
+ 0 8577
spec 3 8577 2683
= 17333 2
spec 8542 1 8543
refl 1015
law 17340
subst 17338 243 8577 17339 17341
subst 17335 17336 8577 17337 17342
subst 17334 1015 8577 17343 17341
subst 17329 8577 1015 17344 17339
subst 17329 1015 1014 17332 17345
mp 17327 17328 17346
intro 17347
mp 17291 17326 17348
mp 17287 2683 17349
intro 17350
gen 17351
mp 1018 2683 17352
intro 17353
dne 17354
mp 247 2683 17355
intro 17356
gen 17357
mp 1021 2683 17358
intro 17359
dne 17360
intro 17361
gen 17362
gen 17363
mp 1029 17283 17364
intro 17365
= 243 15923
imp 17367 89
all 17368
imp 17369 89
= 1031 17
imp 17371 89
all 17372
imp 17373 89
= 1031 18
imp 17375 89
all 17376
imp 17377 89
imp 17378 14502
imp 17374 17379
= 1153 17
imp 17381 89
all 17382
imp 17383 89
= 1153 18
imp 17385 89
all 17386
imp 17387 89
imp 17388 16097
imp 17384 17389
all 17390
spec 1007 17 2683
spec 17391 1 17392
spec 17380 5 17393
mp 1003 17394 2683
spec 8779 1 8780
subst 14502 8 13 17396 2683
mp 17370 17395 17397
intro 17398
intro 17399
gen 17400
gen 17401
gen 17402
mp 1013 17366 17403
intro 17404
= 1031 1184
imp 17406 89
all 17407
= 1153 117
imp 17409 89
all 17410
imp 17411 89
+ 2080 1
= 17413 132
imp 17414 89
all 17415
imp 17416 89
spec 92 132 2683
subst 16138 0 17 14172 17418
intro 17419
= 118 0
imp 17421 89
all 17422
imp 17423 89
spec 994 17 2683
+ 0 132
= 16011 17426
imp 17427 89
all 17428
imp 17429 89
+ 0 5
= 16466 17431
imp 17432 89
all 17433
imp 17434 89
= 133 0
imp 17436 89
all 17437
imp 17438 89
imp 17435 17439
+ 480 1
= 17441 18
imp 17442 89
all 17443
imp 17444 89
imp 17445 1675
all 17446
spec 171 17 2683
spec 17447 0 17448
spec 17440 117 17449
= 17413 17426
imp 17451 89
all 17452
imp 17453 89
= 16011 2080
imp 17455 89
all 17456
imp 17457 89
+ 369 132
= 16025 17459
imp 17460 89
all 17461
imp 17462 89
+ 17459 1
= 17464 5
imp 17465 89
all 17466
imp 17467 89
imp 17468 16037
imp 17463 17469
+ 0 117
spec 16052 1184 16053
spec 17470 17471 17472
= 1152 1184
= 8508 1
imp 17475 16037
spec 115 1152 2683
spec 17476 1184 17477
= 1 2080
refl 1184
law 17480
subst 17479 1184 1152 8624 17481
mp 17474 17478 17482
mp 17458 17473 17483
= 133 17426
imp 17485 89
all 17486
imp 17487 89
= 17464 369
imp 17489 89
all 17490
imp 17491 89
imp 9012 17468
imp 17492 17493
+ 517 369
+ 17495 1
= 17496 17
imp 17497 89
all 17498
imp 17499 89
= 17496 5
imp 17501 89
all 17502
imp 17503 89
imp 113 17504
imp 17500 17505
all 17506
spec 130 1184 2683
spec 17507 117 17508
spec 17494 17471 17509
mp 17417 17510 2683
= 117 17471
imp 14653 9012
spec 115 117 2683
spec 17513 17471 17514
= 1 17426
spec 3 117 2683
refl 17471
law 17518
subst 17516 17471 117 17517 17519
mp 17512 17515 17520
mp 17488 17511 17521
mp 17454 17484 17522
mp 17430 17450 17523
mp 17424 17425 17524
mp 956 17420 17525
intro 17526
= 13398 132
imp 17528 89
all 17529
imp 17530 89
= 17413 1150
imp 17532 89
all 17533
imp 17534 89
= 17464 7649
imp 17536 89
all 17537
imp 17538 89
= 7650 5
imp 17540 89
all 17541
imp 17542 89
imp 17543 17468
imp 17539 17544
spec 17507 1031 17508
spec 17545 117 17546
= 1184 1031
= 2080 1
imp 17549 17468
spec 115 1184 2683
spec 17550 1031 17551
= 1 1150
refl 1031
law 17554
subst 17553 1031 1184 2683 17555
mp 17548 17552 17556
mp 17535 17547 17557
= 6725 132
imp 17559 89
all 17560
imp 17561 89
= 13398 2081
imp 17563 89
all 17564
imp 17565 89
= 7650 14663
imp 17567 89
all 17568
imp 17569 89
+ 14663 1
= 17571 5
imp 17572 89
all 17573
imp 17574 89
imp 17575 17543
imp 17570 17576
+ 8830 1
= 17578 17
imp 17579 89
all 17580
imp 17581 89
= 17578 5
imp 17583 89
all 17584
imp 17585 89
imp 113 17586
imp 17582 17587
all 17588
spec 130 1031 2683
spec 17589 937 17590
spec 17577 117 17591
= 1847 517
imp 17593 89
all 17594
imp 17595 89
= 7650 1312
imp 17597 89
all 17598
imp 17599 89
imp 113 17600
imp 17596 17601
= 2375 6562
imp 17603 89
all 17604
imp 17605 89
imp 113 17606
imp 8992 17607
all 17608
= 6617 117
imp 17610 89
all 17611
imp 17612 89
+ 7073 1
= 17614 153
imp 17615 89
all 17616
imp 17617 89
imp 113 17618
imp 17613 17619
all 17620
all 17621
spec 162 132 2683
spec 17622 132 17623
spec 17609 1 17624
spec 17602 5 17625
mp 8931 17626 8974
imp 277 269
spec 211 5 2683
spec 17628 1 17629
mp 205 17630 2683
mp 209 17627 17631
mp 17566 17592 17632
= 937 117
= 2081 1
imp 17635 17575
spec 115 937 2683
spec 17636 117 17637
mp 17634 17638 2683
mp 17562 17633 17639
mp 17531 17558 17640
mp 17417 17527 17641
mp 17412 2683 17642
intro 17643
= 1314 132
imp 17645 89
all 17646
imp 17647 89
spec 17646 1 2683
= 15894 2080
+ 1 1312
= 17651 7611
= 1312 132
imp 17652 17653
+ 1 2374
= 17655 13
= 2374 5
imp 17656 17657
all 17658
spec 46 1153 2683
spec 17659 117 17660
spec 17654 132 17661
= 1313 1
+ 2081 1153
+ 14663 1312
= 17665 1
* 369 25
* 517 140
= 17668 1
= 17668 1314
refl 17667
law 17671
subst 17670 25 5 2683 17672
subst 17669 1150 2080 2683 17673
= 1 17668
* 517 118
+ 14663 1314
= 17676 17677
spec 8771 17 8772
spec 17678 1 17679
subst 17675 17667 17664 17680 17672
subst 17666 17667 2080 17674 17681
= 1313 17651
= 1 14663
refl 2081
law 17685
subst 17684 2081 132 2683 17686
refl 15894
law 17688
subst 17683 132 2081 17687 17689
subst 17663 17664 2080 17682 17690
mp 17650 17662 17691
mp 17409 17649 17692
intro 17693
mp 17648 2683 17694
intro 17695
gen 17696
mp 112 2683 17697
intro 17698
dne 17699
mp 17412 2683 17700
intro 17701
mp 205 17644 17702
intro 17703
dne 17704
mp 17412 2683 17705
intro 17706
gen 17707
mp 17408 2683 17708
intro 17709
dne 17710
mp 17374 2683 17711
intro 17712
gen 17713
mp 246 2683 17714
intro 17715
dne 17716
intro 17717
intro 17718
gen 17719
gen 17720
gen 17721
mp 1008 17405 17722
intro 17723
spec 219 1 2683
spec 218 0 17725
mp 993 17726 2683
mp 102 17727 9202
intro 17728
gen 17729
mp 995 17724 17730
intro 17731
mp 16863 2683 2683
intro 17733
intro 17734
mp 16865 2683 17735
intro 17736
dne 17737
mp 364 17738 13960
imp 14626 192
* 369 117
+ 17741 1
= 17742 517
imp 17743 89
imp 8410 17744
imp 17745 89
= 132 117
imp 17747 945
imp 17748 89
imp 17746 17749
imp 16970 17750
spec 16987 17 17001
spec 17751 1 17752
mp 16965 17753 2683
mp 16859 17754 2683
mp 17740 17755 14742
intro 17756
dne 17757
intro 17758
mp 16856 2683 2683
intro 17760
intro 17761
mp 16858 2683 17762
intro 17763
dne 17764
mp 16856 17759 17765
intro 17766
mp 16858 2683 15174
intro 17768
dne 17769
mp 936 17767 17770
intro 17771
mp 16859 17772 2683
mp 14626 2683 17773
intro 17774
gen 17775
mp 16861 17739 17776
intro 17777
dne 17778
intro 17779
mp 960 17780 14108
intro 17781
mp 901 17782 14116
intro 17783
mp 963 17784 2683
mp 37 2683 17785
intro 17786
gen 17787
mp 965 13573 17788
intro 17789
dne 17790
mp 109 2683 17791
intro 17792
mp 971 2683 2683
intro 17794
intro 17795
mp 982 2683 17796
intro 17797
dne 17798
mp 956 17799 2683
subst 1394 1 0 17800 6256
subst 944 0 1 17801 14134
mp 109 2683 17802
intro 17803
mp 13548 17793 17804
intro 17805
dne 17806
intro 17807
intro 17808
gen 17809
gen 17810
gen 17811
gen 17812
mp 989 17732 17813
intro 17814
= 369 198
imp 17816 89
all 17817
spec 342 132 2683
= 221 288
imp 17820 89
all 17821
imp 17822 89
imp 10147 234
imp 14145 17824
spec 16771 173 16772
spec 17825 132 17826
spec 16775 17 16776
mp 13560 17828 13565
mp 17823 17827 17829
intro 14747
intro 17831
mp 931 2683 17832
intro 17833
dne 17834
mp 926 17830 17835
mp 1286 17819 17836
= 132 17
imp 943 89
imp 17838 17839
imp 17840 89
= 567 6
imp 17842 89
all 17843
imp 17844 89
* 198 132
+ 17846 117
= 17847 517
imp 17848 89
imp 17845 17849
imp 17850 89
* 198 17
+ 17852 5
= 17853 517
imp 17854 89
imp 178 17855
imp 17856 89
= 118 369
imp 17858 89
all 17859
imp 17860 89
= 1671 117
imp 17862 89
all 17863
imp 17864 89
= 8 517
imp 17866 89
all 17867
imp 17868 89
imp 17869 14673
imp 1851 17870
spec 219 132 2683
spec 17871 17 17872
* 6 117
+ 17874 17
= 17875 524
+ 58 132
= 17877 524
imp 17878 368
imp 17876 17879
imp 10133 17880
= 567 288
imp 17882 89
all 17883
imp 17884 89
* 173 5
+ 17886 117
= 17887 695
+ 17143 369
= 17889 695
imp 17890 209
imp 17888 17891
imp 17885 17892
all 17893
= 798 566
imp 17895 89
all 17896
imp 17897 89
+ 17160 132
= 17899 799
= 592 799
imp 17901 209
imp 17900 17902
imp 17898 17903
all 17904
all 17905
= 574 821
= 577 821
imp 17908 209
imp 17907 17909
imp 572 17910
all 17911
all 17912
all 17913
= 574 828
= 577 828
imp 17916 209
imp 17915 17917
imp 572 17918
all 17919
all 17920
all 17921
all 17922
spec 586 517 2683
spec 17923 1 17924
spec 17914 5 17925
spec 17906 117 17926
spec 17894 17 17927
spec 17881 132 17928
mp 178 17929 2683
mp 17854 17930 2683
mp 17848 17931 2683
mp 17865 17873 17932
= 798 173
imp 17934 89
all 17935
imp 17936 89
* 6 369
+ 17938 132
= 17939 524
+ 58 17
= 17941 524
imp 17942 17869
imp 17940 17943
imp 17937 17944
= 6917 288
imp 17946 89
all 17947
imp 17948 89
+ 17886 369
= 17950 695
+ 17143 117
= 17952 695
imp 17953 209
imp 17951 17954
imp 17949 17955
all 17956
= 2119 566
imp 17958 89
all 17959
imp 17960 89
+ 17160 517
= 17962 799
imp 17963 17902
imp 17961 17964
all 17965
all 17966
spec 17914 117 17925
spec 17967 5 17968
spec 17957 132 17969
spec 17945 17 17970
mp 17845 17971 2683
mp 17848 17972 2683
mp 17854 17973 2683
mp 17861 17933 17974
mp 17838 2683 17975
+ 17846 5
= 17847 17977
= 7611 42
imp 17979 17838
= 15455 13
imp 17981 16982
all 17982
spec 46 117 2683
spec 17983 5 17984
spec 17980 17846 17985
= 17939 1
= 524 1
= 17875 17941
subst 2327 132 17 17975 6570
refl 17853
law 17991
subst 17989 17 132 17990 17992
= 1 17875
subst 17994 17853 517 2683 17992
subst 17988 17853 17977 17993 17995
subst 17987 517 17977 17996 2683
mp 17978 17986 17997
mp 943 17976 17998
intro 17999
intro 18000
mp 17854 2683 2683
intro 18002
intro 18003
mp 17856 2683 18004
intro 18005
dne 18006
mp 17854 18001 18007
intro 18008
mp 178 2683 2683
intro 18010
intro 18011
mp 17856 2683 18012
intro 18013
dne 18014
mp 178 18009 18015
intro 18016
+ 8577 17
= 18018 524
imp 18019 89
imp 10137 18020
imp 18021 89
subst 18022 369 198 2683 2683
mp 17857 18017 18023
intro 18024
mp 17848 2683 2683
intro 18026
intro 18027
mp 17850 2683 18028
intro 18029
dne 18030
mp 17848 18025 18031
intro 18032
mp 17845 2683 2683
intro 18034
intro 18035
mp 17850 2683 18036
intro 18037
dne 18038
mp 17845 18033 18039
intro 18040
= 798 5
imp 18042 89
all 18043
imp 18044 89
+ 8539 132
= 18046 524
imp 18047 89
imp 18045 18048
imp 18049 89
subst 18050 369 198 2683 2683
mp 17851 18041 18051
mp 17841 2683 18052
intro 18053
gen 18054
mp 17818 17837 18055
intro 18056
dne 18057
intro 18058
intro 18059
gen 18060
gen 18061
gen 18062
gen 18063
gen 18064
gen 18065
mp 955 17815 18066
intro 18067
= 567 2272
imp 18069 89
all 18070
imp 18071 89
+ 2277 132
= 799 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18072 18078
imp 18079 89
* 568 517
s 18081
= 7 18082
imp 18083 89
all 18084
imp 18085 89
* 1 18082
+ 18087 5
= 524 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18086 18093
imp 18094 89
imp 516 10147
imp 18096 89
imp 640 18097
imp 18098 89
imp 18095 18099
imp 18080 18100
imp 8931 18101
= 174 12677
imp 18103 89
all 18104
imp 18105 89
+ 12682 17
= 821 18107
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 18106 18112
imp 18113 89
* 1716 524
s 18115
= 7 18116
imp 18117 89
all 18118
imp 18119 89
* 1 18116
+ 18121 5
= 695 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18120 18127
imp 18128 89
imp 14875 191
imp 18130 89
imp 113 18131
imp 18132 89
imp 18129 18133
imp 18114 18134
imp 17596 18135
all 18136
= 118 524
imp 18138 89
all 18139
imp 18140 89
= 7 1897
imp 18142 89
all 18143
imp 18144 89
+ 1902 5
= 799 18146
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 18145 18151
imp 18152 89
imp 725 191
imp 18154 89
imp 113 18155
imp 18156 89
imp 18153 18157
imp 5145 18158
imp 18141 18159
all 18160
all 18161
= 670 524
imp 18163 89
all 18164
imp 18165 89
= 174 5147
imp 18167 89
all 18168
imp 18169 89
+ 5152 17
= 828 18171
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
imp 18170 18176
imp 18177 89
imp 17885 191
imp 18179 89
imp 113 18180
imp 18181 89
imp 1925 18182
imp 18178 18183
imp 18166 18184
all 18185
all 18186
imp 18162 18187
all 18188
= 2 517
imp 18190 89
all 18191
imp 18192 89
= 670 0
imp 18194 89
all 18195
imp 18196 89
imp 18197 191
imp 18198 89
imp 113 18199
imp 18200 89
imp 6195 18201
imp 9141 18202
imp 18193 18203
all 18204
all 18205
ind 18162
spec 9156 1 9194
spec 6211 0 18208
mp 6195 18209 2683
mp 752 18210 2683
subst 1394 1 0 18211 6256
= 670 4659
imp 18213 89
all 18214
imp 18215 89
+ 4664 117
= 828 18217
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 18216 18222
imp 18223 89
= 7 4659
imp 18225 89
all 18226
imp 18227 89
+ 4664 5
= 828 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18228 18234
imp 18235 89
imp 18236 944
imp 18224 18237
= 174 2395
imp 18239 89
all 18240
imp 18241 89
+ 2400 17
= 804 18243
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 18242 18248
imp 18249 89
= 7 2395
imp 18251 89
all 18252
imp 18253 89
+ 2400 5
= 804 18255
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 18254 18260
imp 18261 89
imp 18262 109
imp 18250 18263
all 18264
= 7 11531
imp 18266 89
all 18267
imp 18268 89
+ 11536 5
= 811 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18269 18275
imp 18276 89
imp 18277 109
imp 11544 18278
all 18279
all 18280
= 1999 467
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
imp 465 18286
imp 18287 89
= 1999 622
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 621 18293
imp 18294 89
imp 18295 109
imp 18288 18296
all 18297
all 18298
all 18299
spec 635 799 2683
spec 18300 695 18301
spec 18281 0 18302
spec 18265 5 18303
spec 18238 0 18304
mp 9141 18305 2683
mp 11514 18306 2683
subst 944 0 1 18212 18307
mp 109 13020 18308
mp 113 2683 18309
= 670 117
imp 18311 89
all 18312
imp 18313 89
spec 186 17 2683
= 567 0
imp 18316 89
all 18317
imp 18318 89
imp 102 10147
imp 18319 18320
imp 113 18045
imp 1679 18322
all 18323
spec 130 173 2683
spec 18324 0 18325
spec 18321 17 18326
mp 18197 18327 2683
mp 13560 18328 13565
mp 18314 18315 18329
intro 18330
dne 18331
intro 18332
mp 18198 18310 18333
intro 18334
intro 18335
intro 18336
intro 18337
gen 18338
gen 18339
mp 18206 18207 18340
= 7 12252
imp 18342 89
all 18343
imp 18344 89
+ 12257 5
= 804 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18345 18351
imp 18352 89
imp 18353 89
all 18354
spec 6463 17 6476
imp 17898 905
imp 18357 89
imp 122 18358
imp 18359 89
= 7 823
imp 18361 89
all 18362
imp 18363 89
+ 829 5
= 828 18365
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 18364 18370
imp 18371 89
imp 18372 89
all 18373
spec 6502 117 6515
= 6917 568
imp 18376 89
all 18377
imp 18378 89
imp 18379 725
imp 18380 89
imp 137 18381
imp 18382 89
= 369 140
= 132 25
imp 18385 876
imp 18386 89
imp 18387 89
imp 18384 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
= 670 855
imp 18396 89
all 18397
imp 18398 89
+ 860 117
= 828 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18399 18405
imp 18406 89
= 567 840
imp 18408 89
all 18409
imp 18410 89
+ 845 132
= 811 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18411 18417
imp 18418 89
= 174 806
imp 18420 89
all 18421
imp 18422 89
+ 812 17
= 811 18424
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 18423 18429
imp 18430 89
= 6917 821
imp 18432 89
all 18433
imp 18434 89
* 1716 811
s 18436
= 670 18437
imp 18438 89
all 18439
imp 18440 89
* 1 18437
+ 18442 117
= 1999 18443
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
imp 18441 18448
imp 18449 89
= 174 6430
imp 18451 89
all 18452
imp 18453 89
+ 6435 17
= 804 18455
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
imp 18454 18460
imp 18461 89
* 1717 811
s 18463
= 798 18464
imp 18465 89
all 18466
imp 18467 89
* 1 18464
+ 18469 369
= 1999 18470
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
imp 18468 18475
imp 18476 89
= 517 7609
= 17 118
imp 18479 12859
imp 18480 89
imp 18481 89
imp 18478 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 9370 18490
imp 18477 18491
imp 18462 18492
imp 18450 18493
imp 18435 18494
= 2119 828
imp 18496 89
all 18497
imp 18498 89
* 1876 1999
s 18500
= 567 18501
imp 18502 89
all 18503
imp 18504 89
* 1 18501
+ 18506 132
= 2005 18507
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18505 18512
imp 18513 89
= 670 6583
imp 18515 89
all 18516
imp 18517 89
+ 6588 117
= 811 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18518 18524
imp 18525 89
* 6870 1999
s 18527
= 174 18528
imp 18529 89
all 18530
imp 18531 89
* 1 18528
+ 18533 17
= 2005 18534
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
imp 18532 18539
imp 18540 89
imp 870 12982
imp 18542 89
imp 18543 89
imp 869 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 9412 18552
imp 18541 18553
imp 18526 18554
imp 18514 18555
imp 18499 18556
all 18557
= 5815 804
imp 18559 89
all 18560
imp 18561 89
* 1437 2005
s 18563
= 798 18564
imp 18565 89
all 18566
imp 18567 89
* 1 18564
+ 18569 369
= 2313 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 18568 18575
imp 18576 89
* 6918 2005
s 18578
= 174 18579
imp 18580 89
all 18581
imp 18582 89
* 1 18579
+ 18584 17
= 2313 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
imp 18583 18590
imp 18591 89
= 7 6920
imp 18593 89
all 18594
imp 18595 89
+ 6925 5
= 1999 18597
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
imp 18596 18602
imp 18603 89
= 117 12851
= 799 821
imp 18606 191
imp 18607 89
imp 113 18608
imp 18609 89
imp 18610 89
imp 870 18611
imp 18612 89
imp 18613 89
imp 18605 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18604 18622
imp 18592 18623
imp 6651 18624
imp 18577 18625
imp 18562 18626
all 18627
all 18628
= 3896 811
imp 18630 89
all 18631
imp 18632 89
* 1662 2313
s 18634
= 567 18635
imp 18636 89
all 18637
imp 18638 89
* 1 18635
+ 18640 132
= 2524 18641
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 18639 18646
imp 18647 89
= 670 6696
imp 18649 89
all 18650
imp 18651 89
+ 6701 117
= 2005 18653
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
imp 18652 18658
imp 18659 89
* 7019 2313
s 18661
= 174 18662
imp 18663 89
all 18664
imp 18665 89
* 1 18662
+ 18667 17
= 2524 18668
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 18666 18673
imp 18674 89
= 7 7021
imp 18676 89
all 18677
imp 18678 89
+ 7026 5
= 2005 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
imp 18679 18685
imp 18686 89
= 821 828
imp 18688 191
imp 18689 89
imp 113 18690
imp 18691 89
imp 18692 89
imp 870 18693
imp 18694 89
imp 18695 89
imp 869 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18687 18704
imp 18675 18705
imp 18660 18706
imp 18648 18707
imp 18633 18708
all 18709
all 18710
all 18711
= 517 804
imp 18713 191
imp 18714 89
imp 113 18715
imp 18716 89
imp 18717 89
imp 870 18718
imp 18719 89
imp 18720 89
imp 869 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 7353 18729
imp 7341 18730
imp 7326 18731
imp 7314 18732
imp 12017 18733
all 18734
all 18735
all 18736
all 18737
spec 18738 132 2683
spec 18712 5 18739
spec 18629 1 18740
spec 18558 117 18741
spec 18495 17 18742
mp 803 18743 2683
mp 18431 18744 2683
mp 18372 18745 2683
mp 18419 18746 2683
mp 18407 18747 2683
= 2119 1716
imp 18749 89
all 18750
imp 18751 89
imp 18752 10357
imp 18753 89
imp 10346 18754
imp 18755 89
= 5815 1876
imp 18757 89
all 18758
imp 18759 89
imp 18760 10374
imp 18761 89
imp 10365 18762
imp 18763 89
subst 6578 369 140 2683 6580
+ 369 117
+ 18766 1
= 18767 5
imp 18768 89
all 18769
imp 18770 89
subst 2327 132 25 2683 6570
= 18767 7609
imp 18773 89
all 18774
imp 18775 89
imp 126 18776
imp 10346 18777
= 16079 480
imp 18779 89
all 18780
imp 18781 89
imp 113 18782
imp 10365 18783
all 18784
= 6612 117
imp 18786 89
all 18787
imp 18788 89
+ 524 17
+ 18790 1
= 18791 140
imp 18792 89
all 18793
imp 18794 89
imp 113 18795
imp 18789 18796
all 18797
all 18798
spec 149 117 2683
spec 18799 17 18800
spec 18785 5 18801
spec 18778 1 18802
imp 11389 725
imp 18804 89
imp 137 18805
= 6612 828
imp 18807 89
all 18808
imp 18809 89
= 6617 804
imp 18811 89
all 18812
imp 18813 89
= 7 6638
imp 18815 89
all 18816
imp 18817 89
+ 6643 5
= 1999 18819
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18818 18824
imp 18825 89
= 3896 695
imp 18827 89
all 18828
imp 18829 89
imp 18830 18045
imp 18831 89
imp 9012 18832
imp 18833 89
imp 18826 18834
imp 18577 18835
imp 18814 18836
= 6675 811
imp 18838 89
all 18839
imp 18840 89
= 174 18635
imp 18842 89
all 18843
imp 18844 89
+ 18640 17
= 2524 18846
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
imp 18845 18851
imp 18852 89
= 7 6696
imp 18854 89
all 18855
imp 18856 89
+ 6701 5
= 2005 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 18857 18863
imp 18864 89
= 2409 799
imp 18866 89
all 18867
imp 18868 89
imp 18869 191
imp 18870 89
imp 113 18871
imp 18872 89
imp 18865 18873
imp 18853 18874
imp 18841 18875
all 18876
spec 18877 117 2683
spec 18837 17 18878
spec 6818 821 6831
mp 6804 18880 6833
mp 18499 18881 2683
mp 18810 18879 18882
mp 18514 18883 2683
mp 18526 18884 2683
mp 137 2683 2683
intro 18886
intro 18887
mp 18806 18885 18888
intro 18889
dne 18890
mp 137 18803 18891
mp 113 18892 2683
subst 18771 25 132 18772 18893
subst 17869 140 369 18765 18894
mp 10365 2683 18895
s 18766
+ 18897 1
= 18898 5
imp 18899 89
all 18900
imp 18901 89
= 524 517
imp 18903 89
= 18898 7609
imp 18905 89
all 18906
imp 18907 89
imp 126 18908
imp 10357 18909
s 12994
+ 18911 1
= 18912 480
imp 18913 89
all 18914
imp 18915 89
imp 113 18916
imp 10374 18917
all 18918
= 2119 117
imp 18920 89
all 18921
imp 18922 89
s 18790
+ 18924 1
= 18925 140
imp 18926 89
all 18927
imp 18928 89
imp 113 18929
imp 18923 18930
all 18931
all 18932
spec 736 117 2683
spec 18933 17 18934
spec 18919 5 18935
spec 18910 1 18936
mp 18804 2683 2683
intro 18938
intro 18939
mp 18806 18885 18940
intro 18941
dne 18942
= 695 1
imp 18944 89
imp 18945 7838
imp 6826 18946
spec 215 524 2683
spec 18947 517 18948
= 3896 6
imp 18950 89
all 18951
imp 18952 89
imp 18953 6826
spec 257 524 2683
spec 18954 517 18955
mp 18760 18956 2683
mp 11385 18949 18957
mp 18904 18958 2683
mp 11389 18943 18959
mp 725 18937 18960
mp 113 18961 2683
mp 731 2683 18962
intro 18963
= 7 138
imp 18965 89
all 18966
imp 18967 89
= 1 138
refl 140
law 18970
subst 18969 140 1211 15798 18971
s 16400
+ 18973 1
= 18974 5
imp 18975 89
all 18976
imp 18977 89
subst 16154 25 42 15510 16156
= 18974 18
imp 18980 89
all 18981
imp 18982 89
imp 9012 18983
imp 905 18984
= 798 117
imp 18986 89
all 18987
imp 18988 89
s 16070
+ 18990 1
= 18991 140
imp 18992 89
all 18993
imp 18994 89
imp 113 18995
imp 18989 18996
all 18997
all 18998
spec 736 5 2683
spec 18999 1 19000
spec 734 117 19001
spec 18985 17 19002
refl 524
law 19004
subst 6961 524 517 2683 19005
mp 871 2683 19006
mp 191 19003 19007
mp 137 19008 18891
subst 18978 42 25 18979 19009
subst 18968 1211 140 18972 19010
mp 731 2683 19011
intro 19012
mp 18904 18964 19013
intro 19014
dne 19015
subst 18902 25 132 18772 19016
subst 8410 140 369 18765 19017
intro 19018
mp 18761 18896 19019
intro 19020
intro 19021
mp 872 2683 2683
intro 19023
intro 19024
mp 874 2683 19025
intro 19026
dne 19027
mp 872 19022 19028
intro 19029
mp 113 2683 2683
intro 19031
intro 19032
mp 874 2683 19033
intro 19034
dne 19035
mp 113 19030 19036
intro 19037
mp 875 2683 2683
intro 19039
intro 19040
mp 18386 2683 19041
intro 19042
dne 19043
mp 875 19038 19044
intro 19045
mp 18385 2683 2683
intro 19047
intro 19048
mp 18386 2683 19049
intro 19050
dne 19051
mp 18385 19046 19052
intro 19053
mp 18387 2683 2683
intro 19055
intro 19056
mp 18389 2683 19057
intro 19058
dne 19059
mp 18387 19054 19060
intro 19061
mp 18384 2683 2683
intro 19063
intro 19064
mp 18389 2683 19065
intro 19066
dne 19067
mp 18384 19062 19068
intro 19069
mp 18390 19070 2683
mp 18764 2683 19071
intro 19072
gen 19073
mp 18392 2683 19074
intro 19075
dne 19076
mp 18756 2683 19077
intro 19078
gen 19079
mp 18395 18748 19080
intro 19081
dne 19082
mp 18383 2683 19083
intro 19084
gen 19085
mp 18374 18375 19086
intro 19087
dne 19088
mp 18360 2683 19089
intro 19090
gen 19091
mp 18355 18356 19092
intro 19093
dne 19094
intro 19095
intro 19096
intro 19097
gen 19098
gen 19099
intro 19100
gen 19101
mp 18189 18341 19102
spec 18162 117 19103
spec 18137 17 19104
spec 18102 5 19105
spec 97 117 2683
mp 16063 19106 19107
mp 782 19108 2683
mp 797 19109 2683
intro 19110
intro 19111
intro 19112
intro 19113
intro 19114
gen 19115
gen 19116
gen 19117
gen 19118
gen 19119
gen 19120
gen 19121
gen 19122
mp 922 18068 19123
intro 19124
+ 566 17
+ 19126 1
= 19127 140
imp 19128 89
all 19129
imp 19130 89
= 727 19126
imp 19132 89
all 19133
imp 19134 89
+ 568 117
= 18898 19136
imp 19137 89
all 19138
imp 19139 89
+ 19136 1
= 19141 5
imp 19142 89
all 19143
imp 19144 89
imp 19145 18902
imp 19140 19146
+ 517 132
s 19148
+ 19149 1
= 19150 17
imp 19151 89
all 19152
imp 19153 89
= 19150 5
imp 19155 89
all 19156
imp 19157 89
imp 113 19158
imp 19154 19159
all 19160
+ 288 5
s 140
spec 130 19163 2683
spec 19161 19162 19164
spec 19147 25 19165
= 19163 19162
= 726 1
imp 19168 18902
spec 115 19163 2683
spec 19169 19162 19170
= 1 19126
s 133
= 567 19173
spec 11 117 2683
spec 19174 5 19175
refl 19162
law 19177
subst 19172 19162 19163 19176 19178
mp 19167 19171 19179
mp 19135 19166 19180
= 19141 7609
imp 19182 89
all 19183
imp 19184 89
imp 126 19185
imp 10357 19186
+ 1716 17
+ 19188 1
= 19189 480
imp 19190 89
all 19191
imp 19192 89
imp 113 19193
imp 10374 19194
all 19195
+ 1876 17
+ 19197 1
= 19198 140
imp 19199 89
all 19200
imp 19201 89
imp 113 19202
imp 18923 19203
all 19204
all 19205
spec 149 288 2683
spec 19206 17 19207
spec 19196 5 19208
spec 19187 1 19209
mp 725 19210 2683
mp 113 19211 2683
mp 19131 19181 19212
intro 19213
intro 19214
gen 19215
gen 19216
gen 19217
gen 19218
mp 737 19125 19219
intro 19220
imp 368 273
imp 234 19222
all 19223
= 16071 5
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 19224 19229
imp 19230 89
imp 19231 89
imp 234 19232
imp 19233 89
imp 19234 89
all 19235
+ 517 117
+ 19237 1
= 19238 5
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
imp 276 19243
imp 19244 89
imp 19245 89
imp 234 19246
imp 19247 89
imp 19248 89
all 19249
imp 19250 89
spec 286 118 2683
spec 19251 5 19252
* 568 5
s 19254
= 567 19255
imp 19256 89
all 19257
imp 19258 89
* 1 19255
+ 19260 132
= 17 19261
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
imp 19259 19266
imp 19267 89
imp 9272 330
imp 14437 19269
all 19270
all 19271
imp 19272 89
imp 19268 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 704 655
imp 688 19282
all 19283
all 19284
imp 19285 89
all 19286
= 8 369
imp 19288 89
all 19289
imp 19290 89
imp 19291 273
imp 234 19292
all 19293
imp 9272 655
imp 14437 19295
all 19296
all 19297
imp 19298 89
all 19299
imp 19300 89
imp 1851 19301
imp 19294 19302
imp 234 19303
imp 10043 655
imp 516 19305
all 19306
all 19307
imp 19308 89
all 19309
imp 19310 89
imp 9592 19311
imp 276 19312
imp 234 19313
all 19314
= 828 526
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
imp 523 19320
imp 19321 89
imp 19322 655
imp 516 19323
all 19324
all 19325
imp 19326 89
all 19327
imp 19328 89
imp 6816 19329
imp 276 19330
imp 234 19331
all 19332
all 19333
spec 668 132 2683
spec 19334 117 19335
spec 19315 17 19336
spec 19304 1 19337
mp 234 19338 2683
mp 19224 19339 2683
= 1671 16070
imp 19341 89
all 19342
imp 19343 89
= 1847 19237
imp 19345 89
all 19346
imp 19347 89
imp 19242 1851
imp 19348 19349
spec 9595 7609 9596
spec 19350 1 19351
= 7609 7609
spec 19342 5 2683
refl 7609
law 19355
mp 19353 19354 19356
intro 19357
mp 19344 19352 19358
mp 19228 19359 2683
mp 9012 19340 19360
* 1716 5
s 19362
= 798 19363
imp 19364 89
all 19365
imp 19366 89
* 1 19363
+ 19368 369
= 17 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19367 19374
imp 19375 89
= 174 695
imp 19377 89
all 19378
imp 19379 89
imp 10043 330
imp 19380 19381
all 19382
all 19383
imp 19384 89
imp 19376 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
* 568 117
s 19394
= 567 19395
imp 19396 89
all 19397
imp 19398 89
* 1 19395
+ 19400 132
= 5 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 19399 19406
imp 19407 89
= 7 386
imp 19409 89
all 19410
imp 19411 89
* 1 386
+ 19413 5
= 132 19414
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19412 19419
imp 19420 89
= 117 19414
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
imp 19412 19426
imp 19427 89
imp 19421 19428
imp 14437 19429
all 19430
all 19431
imp 19432 89
imp 19408 19433
imp 19434 89
imp 19435 89
all 19436
imp 19291 421
imp 234 19438
all 19439
imp 17869 502
imp 234 19441
all 19442
* 1716 132
s 19444
= 174 19445
imp 19446 89
all 19447
imp 19448 89
* 1 19445
+ 19450 17
= 5 19451
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 19449 19456
imp 19457 89
= 369 526
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
imp 523 19463
imp 19464 89
imp 19465 540
imp 19380 19466
all 19467
all 19468
imp 19469 89
imp 19458 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 269 19475
imp 19443 19476
imp 498 19477
imp 269 373
imp 234 19479
all 19480
= 5 4190
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 4188 19486
imp 19487 89
= 517 697
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
imp 694 19493
imp 19494 89
= 117 697
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 694 19500
imp 19501 89
imp 19495 19502
imp 516 19503
all 19504
all 19505
imp 19506 89
imp 19488 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 368 19512
imp 19481 19513
imp 364 19514
all 19515
spec 556 1 2683
spec 555 5 19517
spec 19516 117 19518
spec 19478 17 19519
mp 230 19520 2683
mp 19440 19521 2683
= 19238 17
imp 19523 89
all 19524
imp 19525 89
= 118 19237
imp 19527 89
all 19528
imp 19529 89
+ 524 132
= 133 19531
imp 19532 89
all 19533
imp 19534 89
+ 19531 1
= 19536 5
imp 19537 89
all 19538
imp 19539 89
imp 19540 640
imp 19535 19541
spec 16636 16070 16637
spec 19542 5 19543
= 7633 16070
spec 19528 369 2683
spec 14018 369 14019
mp 19545 19546 19547
intro 19548
mp 19530 19544 19549
mp 19526 19550 2683
mp 122 19522 19551
* 1876 5
s 19553
= 6917 19554
imp 19555 89
all 19556
imp 19557 89
* 1 19554
+ 19559 517
= 17 19560
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
imp 19558 19565
imp 19566 89
= 174 799
imp 19568 89
all 19569
imp 19570 89
imp 2523 330
imp 19571 19572
all 19573
all 19574
imp 19575 89
imp 19567 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
spec 19582 1 2683
imp 9272 19428
imp 14437 19586
all 19587
all 19588
imp 19589 89
imp 19408 19590
imp 19591 89
spec 19388 17 2683
mp 19408 2683 2683
= 7 1579
imp 19595 89
all 19596
imp 19597 89
+ 1584 5
= 369 19599
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 19598 19604
imp 19605 89
= 132 19599
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 19598 19611
imp 19612 89
imp 19606 19613
imp 14683 19614
= 369 697
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 694 19620
imp 19621 89
imp 19495 19622
imp 19571 19623
all 19624
spec 19625 5 2683
spec 19615 1 19626
mp 14437 19627 2683
imp 6224 19606
imp 14683 19629
imp 2523 19495
imp 19571 19631
all 19632
spec 19633 5 2683
spec 19630 1 19634
mp 14437 19635 2683
mp 9272 19636 2683
mp 19421 19628 19637
intro 19638
intro 19639
gen 19640
gen 19641
mp 19589 19594 19642
intro 19643
mp 19592 19593 19644
intro 19645
mp 19390 19585 19646
intro 19647
intro 19648
mp 19432 2683 2683
intro 19650
intro 19651
mp 19434 2683 19652
intro 19653
dne 19654
mp 19432 19649 19655
intro 19656
intro 19594
intro 19658
mp 19434 2683 19659
intro 19660
dne 19661
mp 19408 19657 19662
intro 19663
mp 19435 19664 2683
mp 19584 2683 19665
intro 19666
gen 19667
mp 19437 19552 19668
intro 19669
dne 19670
mp 19393 2683 19671
intro 19672
gen 19673
mp 19287 19361 19674
intro 19675
dne 19676
intro 19677
mp 19228 2683 2683
intro 19679
intro 19680
mp 19230 2683 19681
intro 19682
dne 19683
mp 19228 19678 19684
intro 19685
mp 19224 2683 2683
intro 19687
intro 19688
mp 19230 2683 19689
intro 19690
dne 19691
mp 19224 19686 19692
intro 19693
mp 19231 2683 2683
intro 19695
intro 19696
mp 19233 2683 19697
intro 19698
dne 19699
mp 19231 19694 19700
intro 19701
mp 234 2683 2683
intro 19703
intro 19704
mp 19233 2683 19705
intro 19706
dne 19707
mp 234 19702 19708
intro 19709
mp 19234 19710 2683
mp 19281 2683 19711
intro 19712
gen 19713
mp 19236 19253 19714
intro 19715
dne 19716
gen 19717
gen 19718
gen 19719
gen 19720
mp 721 19221 19721
intro 19722
imp 704 19428
imp 14561 19724
all 19725
all 19726
imp 19727 89
all 19728
imp 19729 89
imp 269 19730
all 19731
spec 19731 5 2683
mp 2735 19733 3893
intro 19734
= 174 566
imp 19736 89
all 19737
imp 19738 89
imp 19739 19724
all 19740
all 19741
imp 19742 89
all 19743
imp 19744 89
imp 428 19745
imp 19731 19746
all 19747
= 2 17
imp 19749 89
all 19750
imp 19751 89
= 174 0
imp 19753 89
all 19754
imp 19755 89
imp 19756 656
all 19757
all 19758
imp 19759 89
all 19760
imp 19761 89
imp 19752 19762
ind 19731
= 517 19414
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 19412 19769
imp 19770 89
= 0 323
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 312 19776
imp 19777 89
imp 19771 19778
imp 19756 19779
all 19780
all 19781
spec 19760 0 2683
imp 102 10137
imp 18197 19784
spec 10150 0 10151
spec 19785 5 19786
mp 19756 19787 2683
spec 102 5 2683
mp 19752 19788 19789
mp 15946 15947 19790
intro 19791
dne 19792
intro 19793
intro 19794
gen 19795
gen 19796
mp 19782 19783 19797
intro 19798
intro 19799
mp 19763 19764 19800
= 174 568
imp 19802 89
all 19803
imp 19804 89
imp 9272 540
imp 19805 19806
all 19807
all 19808
imp 19809 89
all 19810
imp 19811 89
= 524 19599
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 19598 19817
imp 19818 89
imp 19819 89
all 19820
imp 704 89
all 19822
imp 19823 89
= 799 323
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 312 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
all 19834
spec 340 369 2683
spec 19835 132 19836
spec 19824 5 19837
= 174 1716
imp 19839 89
all 19840
imp 19841 89
imp 10043 19502
imp 19842 19843
all 19844
all 19845
imp 19846 89
all 19847
imp 19848 89
= 5 790
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 788 19854
imp 19855 89
imp 19622 19502
imp 688 19857
all 19858
all 19859
imp 19860 89
imp 19856 19861
imp 19862 89
imp 19863 89
all 19864
imp 19291 2326
imp 234 19866
all 19867
= 174 18082
imp 19869 89
all 19870
imp 19871 89
+ 18087 17
= 5 19873
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 19872 19878
imp 19879 89
= 517 9265
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 9263 19885
imp 19886 89
= 117 9265
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 9263 19892
imp 19893 89
imp 19887 19894
imp 14437 19895
all 19896
all 19897
imp 19898 89
imp 19880 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 19291 19904
imp 19868 19905
imp 1286 19906
imp 269 12517
imp 234 19908
all 19909
= 5 4604
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 4602 19915
imp 19916 89
= 524 10036
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 10034 19922
imp 19923 89
= 117 10036
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 10034 19929
imp 19930 89
imp 19924 19931
imp 516 19932
all 19933
all 19934
imp 19935 89
imp 19917 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 17869 19941
imp 19910 19942
imp 12445 19943
all 19944
= 695 526
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
imp 523 19950
imp 19951 89
imp 19952 540
imp 516 19953
all 19954
all 19955
imp 19956 89
imp 512 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 269 19962
imp 505 19963
imp 498 19964
all 19965
all 19966
spec 556 5 2683
spec 19967 117 19968
spec 19945 17 19969
spec 19907 1 19970
mp 364 19971 2683
= 8 524
imp 19973 89
all 19974
imp 19975 89
imp 19976 2326
imp 234 19977
spec 19978 1 2683
mp 234 19979 2683
= 133 517
imp 19981 89
all 19982
imp 19983 89
= 25 369
imp 19985 89
all 19986
imp 19987 89
imp 9012 113
imp 19988 19989
spec 129 117 11859
spec 19990 369 19991
mp 368 19992 2683
mp 19984 19993 2683
mp 17869 19980 19994
intro 19995
intro 19996
gen 19997
mp 376 19972 19998
= 6612 132
imp 20000 89
all 20001
imp 20002 89
= 25 695
imp 20004 89
all 20005
imp 20006 89
imp 6816 113
imp 20007 20008
spec 129 517 11859
spec 20009 117 20010
= 8 695
imp 20012 89
all 20013
imp 20014 89
imp 6036 20015
imp 9272 11842
all 20017
= 8 821
imp 20019 89
all 20020
imp 20021 89
imp 9282 20022
all 20023
all 20024
spec 561 517 2683
spec 20025 369 20026
spec 20018 17 20027
spec 20016 1 20028
mp 19819 20029 2683
mp 19976 20011 20030
mp 20003 20031 2683
mp 368 19999 20032
= 174 1876
imp 20034 89
all 20035
imp 20036 89
imp 2523 19894
imp 20037 20038
all 20039
all 20040
imp 20041 89
all 20042
imp 20043 89
spec 20042 1 2683
imp 7975 89
= 517 18146
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
imp 18145 20051
imp 20052 89
= 132 18146
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 18145 20058
imp 20059 89
imp 20053 20060
imp 18166 20061
= 369 10036
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 10034 20067
imp 20068 89
imp 19924 20069
imp 19380 20070
all 20071
spec 20072 5 2683
spec 20062 1 20073
mp 688 20074 2683
imp 9168 20053
imp 18166 20076
imp 2906 19924
imp 19380 20078
all 20079
spec 20080 5 2683
spec 20077 1 20081
mp 688 20082 2683
mp 10043 20083 2683
mp 19622 20075 20084
intro 20085
= 25 517
imp 20087 89
all 20088
imp 20089 89
imp 945 10137
imp 126 20091
spec 215 5 2683
spec 20092 369 20093
imp 10157 126
spec 257 5 2683
spec 20095 369 20096
mp 19842 20097 2683
mp 20090 20094 20098
mp 20046 20099 2683
mp 688 20086 20100
mp 19502 2683 20101
intro 20102
* 6 695
s 20104
= 174 20105
imp 20106 89
all 20107
imp 20108 89
* 1 20105
+ 20110 17
= 132 20111
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
imp 20109 20116
imp 20117 89
subst 1109 5 369 2683 9200
= 7 12677
imp 20120 89
all 20121
imp 20122 89
+ 12682 5
= 821 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20123 20129
imp 20130 89
* 1876 695
s 20132
= 7 20133
imp 20134 89
all 20135
imp 20136 89
* 1 20133
+ 20138 5
= 132 20139
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
imp 20137 20144
imp 20145 89
imp 6497 14653
imp 12903 20147
imp 6666 109
imp 6916 20149
all 20150
spec 18281 369 18302
spec 20151 117 20152
spec 20148 1 20153
mp 12690 20154 2683
mp 20131 20155 2683
subst 20146 117 1 20156 2683
intro 20157
* 6 821
s 20159
= 174 20160
imp 20161 89
all 20162
imp 20163 89
* 1 20160
+ 20165 17
= 828 20166
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 20164 20171
imp 20172 89
subst 6578 369 5 20119 6580
subst 20173 5 369 20174 2683
mp 20131 20158 20175
subst 20118 369 5 20119 20176
mp 19502 2683 20177
intro 20178
mp 20046 20103 20179
intro 20180
dne 20181
intro 20182
intro 20183
gen 20184
gen 20185
mp 19846 20045 20186
intro 20187
intro 20188
mp 19860 2683 2683
intro 20190
intro 20191
mp 19862 2683 20192
intro 20193
dne 20194
mp 19860 20189 20195
intro 20196
mp 19856 2683 2683
intro 20198
intro 20199
mp 19862 2683 20200
intro 20201
dne 20202
mp 19856 20197 20203
intro 20204
mp 19863 20205 2683
mp 20044 2683 20206
intro 20207
gen 20208
mp 19865 20033 20209
intro 20210
dne 20211
mp 19849 2683 20212
intro 20213
gen 20214
mp 19821 19838 20215
intro 20216
dne 20217
mp 19812 2683 20218
intro 20219
gen 20220
mp 19729 10112 20221
intro 20222
dne 20223
intro 20224
imp 191 113
imp 16000 20226
spec 129 198 11859
spec 20227 17 20228
spec 107 1 2683
mp 107 20229 20230
mp 428 20231 2683
mp 269 20225 20232
intro 20233
intro 20234
gen 20235
mp 19748 19801 20236
mp 19732 19735 20237
intro 20238
intro 20239
intro 20240
gen 20241
gen 20242
gen 20243
gen 20244
mp 669 19723 20245
intro 20246
+ 475 5
= 20248 369
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
imp 621 20253
imp 20254 89
+ 475 17
= 20256 369
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 465 20261
imp 20262 89
= 670 784
imp 20264 89
all 20265
imp 20266 89
* 784 1
+ 20268 117
= 20269 517
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 20267 20274
imp 20275 89
= 7 784
imp 20277 89
all 20278
imp 20279 89
+ 20268 5
= 20281 517
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
imp 20280 20286
imp 20287 89
imp 20288 944
imp 20276 20289
* 18082 1
+ 20291 17
= 20292 524
imp 20293 89
all 20294
imp 20295 89
imp 20296 89
imp 19872 20297
imp 20298 89
+ 20291 5
= 20300 524
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 18086 20305
imp 20306 89
imp 20307 109
imp 20299 20308
all 20309
= 592 695
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
imp 591 20315
imp 20316 89
= 294 695
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
imp 292 20322
imp 20323 89
imp 20324 109
imp 20317 20325
all 20326
all 20327
spec 611 132 2683
spec 20328 307 20329
spec 20310 5 20330
spec 20290 1 20331
+ 789 5
= 517 20333
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 20280 20338
imp 20339 89
imp 20340 20288
* 519 1
+ 20342 5
= 20343 524
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 523 20348
imp 20349 89
imp 533 20350
all 20351
= 695 323
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
imp 312 20357
imp 20358 89
= 314 695
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 312 20364
imp 20365 89
imp 20359 20366
all 20367
all 20368
spec 616 132 2683
spec 20369 117 20370
spec 20352 17 20371
spec 20341 5 20372
mp 474 20373 2683
mp 20263 20332 20374
spec 20341 1 20372
mp 629 20376 2683
mp 20255 20375 20377
intro 20378
intro 20379
gen 20380
gen 20381
gen 20382
gen 20383
gen 20384
mp 636 20247 20385
intro 20386
mp 312 2683 2683
intro 20388
intro 20389
mp 329 2683 20390
intro 20391
dne 20392
mp 312 2683 20393
mp 327 2683 2683
intro 20395
intro 20396
mp 329 2683 20397
intro 20398
dne 20399
spec 20258 1 2683
* 433 5
+ 20402 17
= 20403 1
subst 2327 132 323 2683 6570
= 20403 42
= 475 466
spec 66 308 2683
spec 20407 1 20408
refl 314
law 20410
subst 20406 313 322 20409 20411
subst 20404 323 132 20405 20412
mp 315 20401 20413
intro 20414
mp 20260 2683 20415
intro 20416
gen 20417
mp 326 20400 20418
intro 20419
dne 20420
mp 318 20394 20421
intro 20422
intro 20423
gen 20424
gen 20425
gen 20426
gen 20427
mp 617 20387 20428
intro 20429
imp 578 89
all 20431
+ 573 17
= 574 20433
= 7611 7603
imp 20435 17747
spec 17983 17 17984
spec 20436 573 20437
* 568 17
+ 20439 132
= 20440 1
= 517 1
* 568 1
+ 20443 117
+ 20439 117
= 20444 20445
= 670 568
imp 20447 89
all 20448
imp 20449 89
= 567 1716
imp 20451 89
all 20452
imp 20453 89
+ 19254 117
= 20455 517
+ 20443 132
= 20457 517
imp 20458 209
imp 20456 20459
imp 20454 20460
= 798 1876
imp 20462 89
all 20463
imp 20464 89
+ 19362 132
= 20466 524
* 1716 1
+ 20468 369
= 20469 524
imp 20470 209
imp 20467 20471
imp 20465 20472
all 20473
= 6917 1437
imp 20475 89
all 20476
imp 20477 89
+ 19553 369
= 20479 695
* 1876 1
+ 20481 17
= 20482 695
imp 20483 209
imp 20480 20484
imp 20478 20485
all 20486
all 20487
= 567 1662
imp 20489 89
all 20490
imp 20491 89
* 1437 5
+ 20493 117
= 20494 799
+ 10405 17
= 20496 799
imp 20497 209
imp 20495 20498
imp 20492 20499
all 20500
all 20501
all 20502
all 17914
spec 586 369 2683
spec 20504 132 20505
spec 20503 17 20506
spec 20488 117 20507
spec 20474 1 20508
spec 20461 5 20509
mp 20450 20510 2683
mp 578 20511 2683
mp 575 20512 2683
mp 113 15848 20513
= 798 1716
imp 20515 89
all 20516
imp 20517 89
= 20440 517
= 20444 517
imp 20520 269
imp 20519 20521
imp 20518 20522
= 6917 1876
imp 20524 89
all 20525
imp 20526 89
+ 19362 369
= 20528 524
+ 20468 132
= 20530 524
imp 20531 209
imp 20529 20532
imp 20527 20533
all 20534
= 2119 1437
imp 20536 89
all 20537
imp 20538 89
+ 19553 517
= 20540 695
imp 20541 20484
imp 20539 20542
all 20543
all 20544
spec 20503 117 20506
spec 20545 17 20546
spec 20535 5 20547
spec 20523 1 20548
mp 572 20549 2683
mp 575 20550 2683
mp 578 20551 2683
mp 209 20514 20552
subst 1109 5 1 20553 9200
subst 1394 1 5 20554 6256
refl 20433
law 20556
subst 20446 5 1 20555 20557
= 1 20455
refl 577
law 20560
subst 20559 577 369 2683 20561
subst 20442 577 20433 20558 20562
subst 20441 369 20433 20563 2683
mp 20434 20438 20564
mp 14626 2683 20565
intro 20566
gen 20567
mp 20432 2683 20568
intro 20569
dne 20570
mp 37 2683 20571
intro 20572
gen 20573
mp 595 2683 20574
intro 20575
dne 20576
intro 20577
mp 603 2683 2683
intro 20579
intro 20580
mp 605 2683 20581
intro 20582
dne 20583
mp 603 20578 20584
intro 20585
mp 292 2683 2683
intro 20587
intro 20588
mp 605 2683 20589
intro 20590
dne 20591
mp 292 20586 20592
intro 20593
mp 606 20594 2683
intro 20595
mp 596 2683 2683
intro 20597
intro 20598
mp 598 2683 20599
intro 20600
dne 20601
mp 596 20596 20602
intro 20603
intro 17191
intro 20605
mp 598 2683 20606
intro 20607
dne 20608
mp 591 20604 20609
intro 20610
mp 599 20611 2683
intro 20612
intro 20613
gen 20614
gen 20615
gen 20616
gen 20617
mp 612 20430 20618
intro 20619
s 20440
+ 20621 1
= 20622 20440
imp 20623 89
all 20624
imp 20625 89
spec 186 574 2683
+ 20455 1
= 20628 20440
imp 20629 89
all 20630
imp 20631 89
= 20622 20455
imp 20633 89
all 20634
imp 20635 89
* 1716 117
+ 20637 369
s 20638
+ 20639 1
* 1716 17
+ 20641 132
= 20640 20642
imp 20643 89
all 20644
imp 20645 89
+ 20642 1
= 20647 5
imp 20648 89
all 20649
imp 20650 89
= 20640 5
imp 20652 89
all 20653
imp 20654 89
imp 20651 20655
imp 20646 20656
* 1876 132
+ 20658 517
s 20659
+ 20660 1
= 20661 17
imp 20662 89
all 20663
imp 20664 89
= 20661 5
imp 20666 89
all 20667
imp 20668 89
imp 113 20669
imp 20665 20670
all 20671
s 574
spec 130 20673 2683
spec 20672 577 20674
spec 20657 574 20675
+ 20439 568
+ 20677 1
= 20678 20455
imp 20679 89
all 20680
imp 20681 89
= 20622 20677
imp 20683 89
all 20684
imp 20685 89
+ 20637 1716
= 20640 20687
imp 20688 89
all 20689
imp 20690 89
+ 20687 1
= 20692 5
imp 20693 89
all 20694
imp 20695 89
imp 20696 20655
imp 20691 20697
+ 573 566
spec 20672 20699 20674
spec 20698 577 20700
+ 20439 566
+ 20702 1
= 20703 20677
imp 20704 89
all 20705
imp 20706 89
= 20622 20702
imp 20708 89
all 20709
imp 20710 89
+ 20637 568
= 20640 20712
imp 20713 89
all 20714
imp 20715 89
+ 20712 1
= 20717 5
imp 20718 89
all 20719
imp 20720 89
imp 20721 20655
imp 20716 20722
+ 573 288
spec 20672 20724 20674
spec 20723 20699 20725
= 20673 20724
= 20621 1
imp 20728 20655
spec 115 20673 2683
spec 20729 20724 20730
= 1 20702
addS 573 117
law 20733
refl 20724
law 20735
subst 20732 20724 20673 20734 20736
mp 20727 20731 20737
mp 20711 20726 20738
+ 20439 1
= 20740 20439
imp 20741 89
all 20742
imp 20743 89
+ 20637 1
= 20745 20637
imp 20746 89
all 20747
imp 20748 89
+ 20637 5
= 20717 20750
imp 20751 89
all 20752
imp 20753 89
imp 18045 20754
imp 20749 20755
+ 20658 1
= 20757 20658
imp 20758 89
all 20759
imp 20760 89
+ 20658 17
+ 20762 1
+ 20658 5
= 20763 20764
imp 20765 89
all 20766
imp 20767 89
imp 113 20768
imp 20761 20769
all 20770
* 1437 369
+ 20772 1
= 20773 117
imp 20774 89
all 20775
imp 20776 89
+ 20772 17
+ 20778 1
= 20779 140
imp 20780 89
all 20781
imp 20782 89
imp 113 20783
imp 20777 20784
all 20785
all 20786
spec 149 573 2683
spec 20787 573 20788
spec 20771 288 20789
spec 20756 566 20790
spec 97 573 2683
mp 20744 20791 20792
mp 572 20793 2683
mp 20707 20739 20794
mp 20686 20701 20795
+ 19254 1
= 20797 20455
imp 20798 89
all 20799
imp 20800 89
= 20678 19254
imp 20802 89
all 20803
imp 20804 89
= 20692 20641
imp 20806 89
all 20807
imp 20808 89
+ 20641 1
= 20810 5
imp 20811 89
all 20812
imp 20813 89
imp 20814 20696
imp 20809 20815
+ 20658 1876
+ 20817 1
= 20818 17
imp 20819 89
all 20820
imp 20821 89
= 20818 5
imp 20823 89
all 20824
imp 20825 89
imp 113 20826
imp 20822 20827
all 20828
spec 130 20699 2683
spec 20829 576 20830
spec 20816 577 20831
* 568 173
+ 20833 1
= 20834 19254
imp 20835 89
all 20836
imp 20837 89
= 20678 20833
imp 20839 89
all 20840
imp 20841 89
* 1716 288
= 20692 20843
imp 20844 89
all 20845
imp 20846 89
+ 20843 1
= 20848 5
imp 20849 89
all 20850
imp 20851 89
imp 20852 20696
imp 20847 20853
* 566 6
spec 20829 20855 20830
spec 20854 576 20856
= 20699 20855
= 20677 1
imp 20859 20696
spec 115 20699 2683
spec 20860 20855 20861
= 1 20833
mulS 566 5
law 20864
refl 20855
law 20866
subst 20863 20855 20699 20865 20867
mp 20858 20862 20868
mp 20842 20857 20869
= 798 568
imp 20871 89
all 20872
imp 20873 89
= 6917 1716
imp 20875 89
all 20876
imp 20877 89
= 20848 19362
imp 20879 89
all 20880
imp 20881 89
imp 10137 20882
imp 20878 20883
= 2119 1876
imp 20885 89
all 20886
imp 20887 89
+ 1956 1
= 20889 19553
imp 20890 89
all 20891
imp 20892 89
imp 113 20893
imp 20888 20894
all 20895
= 5815 117
imp 20897 89
all 20898
imp 20899 89
* 1437 17
+ 20901 1
= 20902 153
imp 20903 89
all 20904
imp 20905 89
imp 113 20906
imp 20900 20907
all 20908
all 20909
spec 162 566 2683
spec 20910 566 20911
spec 20896 6 20912
spec 20884 1 20913
spec 97 566 2683
mp 20874 20914 20915
mp 191 20916 2683
mp 20838 20870 20917
mp 20805 20832 20918
= 577 577
spec 20799 17 2683
mp 20920 20921 20561
intro 20922
mp 20801 20919 20923
mp 20682 20796 20924
mp 20636 20676 20925
= 577 574
= 20455 1
imp 20928 20651
spec 115 577 2683
spec 20929 574 20930
= 1 20440
refl 574
law 20933
subst 20932 574 369 2683 20934
subst 20928 369 574 20935 2683
mp 20927 20931 20936
mp 20632 20926 20937
mp 20626 20627 20938
intro 20939
imp 209 89
spec 564 1 2683
spec 563 5 20942
mp 20941 20943 2683
mp 191 20940 20944
intro 20945
dne 20946
intro 20947
intro 20948
intro 20949
gen 20950
gen 20951
gen 20952
gen 20953
gen 20954
gen 20955
mp 587 20620 20956
intro 20957
spec 215 1 2683
spec 214 5 20959
mp 209 20960 17631
subst 1394 1 5 2683 6256
mp 109 13020 20962
mp 113 2683 20963
intro 20964
mp 6979 20961 20965
intro 20966
gen 20967
gen 20968
mp 565 20958 20969
intro 20970
+ 5 322
= 20972 132
spec 19986 322 2683
* 5 433
+ 17 20975
= 20976 1
spec 8779 322 8780
subst 20977 323 132 20405 20978
mp 20973 20974 20979
intro 20980
mp 19988 2683 20981
intro 20982
gen 20983
mp 326 20400 20984
intro 20985
dne 20986
intro 20987
gen 20988
gen 20989
gen 20990
gen 20991
mp 562 20971 20992
intro 20993
s 17938
* 20995 1
* 784 17
s 20997
= 20996 20998
imp 20999 89
all 21000
imp 21001 89
imp 901 21002
all 21003
imp 21004 89
all 21005
imp 209 373
imp 234 21007
all 21008
* 6 517
s 21010
* 21011 1
* 1579 17
s 21013
= 21012 21014
imp 21015 89
all 21016
imp 21017 89
imp 428 21018
all 21019
imp 21020 89
all 21021
imp 21022 89
imp 21009 21023
imp 364 21024
spec 447 17 2683
spec 21025 5 21026
mp 498 21027 2683
mp 505 21028 2683
+ 789 117
= 5 21030
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
imp 20267 21035
imp 21036 89
imp 704 19502
imp 688 21038
all 21039
all 21040
imp 21041 89
imp 21037 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
s 20402
* 432 369
+ 21049 17
* 21048 21050
+ 369 21051
= 21052 467
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 465 21057
imp 21058 89
* 18082 117
s 21060
* 18081 524
+ 21062 132
* 21061 21063
+ 524 21064
= 21065 526
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
imp 523 21070
imp 21071 89
imp 533 21072
imp 516 21073
all 21074
all 21075
imp 21076 89
imp 21059 21077
imp 21078 89
s 313
* 307 132
+ 21081 5
* 21080 21082
+ 132 21083
spec 21045 21084 2683
= 25 432
imp 21086 89
all 21087
imp 21088 89
spec 10158 307 10159
= 133 432
imp 21091 89
all 21092
imp 21093 89
= 25 132
imp 21095 89
all 21096
imp 21097 89
imp 9012 126
imp 17861 21099
spec 9516 117 9517
spec 21100 307 21101
mp 21098 21102 2683
+ 4567 1
= 21104 432
imp 21105 89
all 21106
imp 21107 89
= 133 4567
imp 21109 89
all 21110
imp 21111 89
= 1671 753
imp 21113 89
all 21114
imp 21115 89
+ 753 1
= 21117 5
imp 21118 89
all 21119
imp 21120 89
imp 21121 9012
imp 21116 21122
= 1847 17
imp 21124 89
all 21125
imp 21126 89
imp 113 1851
imp 21127 21128
all 21129
spec 130 117 2683
spec 21130 1548 21131
spec 21123 307 21132
= 117 1548
spec 17513 1548 17514
= 1 4567
spec 56 117 2683
refl 1548
law 21138
subst 21136 1548 117 21137 21139
mp 21134 21135 21140
mp 21112 21133 21141
= 21117 573
imp 21143 89
all 21144
imp 21145 89
imp 9012 21146
imp 14145 21147
= 221 568
imp 21149 89
all 21150
imp 21151 89
+ 4155 1
= 21153 19254
imp 21154 89
all 21155
imp 21156 89
imp 113 21157
imp 21152 21158
all 21159
= 21153 153
imp 21161 89
all 21162
imp 21163 89
imp 113 21164
imp 498 21165
all 21166
all 21167
spec 162 51 2683
spec 21168 173 21169
spec 21160 117 21170
spec 21148 117 21171
spec 225 17 2683
mp 17823 21172 21173
mp 16063 21174 19107
mp 21108 21142 21175
mp 21094 21103 21176
mp 21089 21090 21177
mp 465 2683 21178
* 1 21082
+ 21180 132
* 21181 308
+ 21182 5
= 21084 21183
spec 21054 21181 2683
s 475
* 21186 21050
+ 369 21187
* 1 21050
+ 21189 369
* 21190 433
+ 21191 17
= 21188 21192
s 20268
* 783 517
+ 21195 5
* 21194 21196
+ 517 21197
* 1 21196
+ 21199 517
* 21200 784
+ 21201 5
= 21198 21202
all 21203
s 20291
* 18081 17
+ 21206 5
* 21205 21207
+ 17 21208
* 1 21207
+ 21210 17
* 21211 18082
+ 21212 5
= 21209 21213
all 21214
all 21215
spec 460 307 2683
spec 21216 132 21217
spec 21204 5 21218
spec 21193 1 21219
mp 21184 21185 21220
intro 21221
mp 21056 21179 21222
intro 21223
mp 21059 2683 21224
= 20342 21064
imp 21226 89
all 21227
imp 21228 89
* 4598 1
= 21230 5
imp 21231 89
all 21232
imp 21233 89
+ 695 5
= 21235 4604
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 4602 21240
imp 21241 89
imp 21234 21242
imp 4611 21243
+ 21195 117
* 20998 21245
* 566 695
s 21247
= 174 21248
imp 21249 89
all 21250
imp 21251 89
* 1 21248
+ 21253 17
= 799 21254
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
imp 21252 21259
imp 21260 89
* 21248 1
= 21262 5
imp 21263 89
all 21264
imp 21265 89
+ 799 5
= 21267 21254
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
imp 21252 21272
imp 21273 89
imp 21266 21274
imp 21261 21275
all 21276
* 1458 1
= 21278 5
imp 21279 89
all 21280
imp 21281 89
+ 821 5
= 21283 1464
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 1462 21288
imp 21289 89
imp 21282 21290
imp 1471 21291
all 21292
all 21293
+ 828 5
= 21295 467
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
imp 465 21300
imp 21301 89
imp 479 21302
imp 6235 21303
all 21304
all 21305
all 21306
spec 493 517 2683
spec 21307 369 21308
spec 21294 5 21309
spec 21277 1 21310
spec 21244 21246 21311
mp 533 21312 2683
= 20342 21061
imp 21314 89
all 21315
imp 21316 89
* 18116 132
s 21318
= 21230 21319
imp 21320 89
all 21321
imp 21322 89
* 21319 5
= 21230 21324
imp 21325 89
all 21326
imp 21327 89
imp 21323 21328
= 21262 17
imp 21330 89
all 21331
imp 21332 89
= 21262 69
imp 21334 89
all 21335
imp 21336 89
imp 21333 21337
all 21338
spec 254 20995 2683
spec 21339 20998 21340
spec 21329 21245 21341
* 6 524
s 21343
* 21344 1
= 21345 21319
imp 21346 89
all 21347
imp 21348 89
imp 8410 21349
spec 21350 5 2683
mp 516 21351 2683
mp 21317 21342 21352
mp 21229 21313 21353
intro 21354
intro 21355
gen 21356
gen 21357
mp 21076 21225 21358
intro 21359
mp 21079 21085 21360
intro 21361
mp 21047 2683 21362
intro 21363
gen 21364
mp 21006 21029 21365
intro 21366
dne 21367
intro 21368
intro 21369
intro 21370
gen 21371
gen 21372
gen 21373
gen 21374
mp 557 20994 21375
intro 21376
mp 465 2683 2683
intro 21378
intro 21379
mp 473 2683 21380
intro 21381
dne 21382
mp 465 2683 21383
mp 471 2683 2683
intro 21385
intro 21386
mp 473 2683 21387
intro 21388
dne 21389
= 12994 21030
imp 21391 89
all 21392
imp 21393 89
= 20268 17
imp 21395 89
all 21396
+ 524 117
+ 18087 132
= 21398 21399
imp 21400 89
all 21401
imp 21402 89
* 8 784
+ 21404 117
= 12994 21405
spec 21401 8 2683
* 18 18082
+ 21408 132
= 7603 21409
* 5 784
+ 21411 117
subst 6536 517 21412 2683 7607
* 17 18082
+ 21414 132
+ 21415 1
= 21416 21409
* 18082 5
= 1 21418
refl 20268
law 21420
subst 21419 20268 17 2683 21421
subst 1082 17 20268 21422 14171
+ 21415 21418
= 21424 1
* 5 8632
+ 8694 117
+ 21426 21427
+ 5 21428
+ 8539 21429
+ 8693 21430
+ 1 21431
= 1 21409
= 21409 1
+ 21426 8694
+ 5 21435
+ 8539 21436
+ 8693 21437
+ 1 21438
+ 21439 117
* 17 8709
+ 21441 8794
+ 17 21442
+ 8732 21443
+ 8710 21444
+ 5 21445
+ 21446 132
= 21447 1
+ 21438 117
+ 1 21449
+ 21445 132
+ 5 21451
= 21452 8
= 21451 1
+ 21437 117
+ 8693 21455
+ 21444 132
+ 8710 21457
= 21458 8712
= 21457 1
+ 21436 117
+ 8539 21461
+ 21443 132
+ 8732 21463
= 21464 16444
= 21463 1
+ 21435 117
+ 5 21467
+ 21442 132
+ 17 21469
= 21470 25
+ 21442 1
+ 21441 8795
= 21472 21473
* 517 524
* 117 21475
+ 21476 5
+ 21477 1
+ 21476 8
= 21478 21479
all 21480
spec 23 21426 2683
spec 21481 8694 21482
spec 21474 117 21483
refl 21468
law 21485
subst 21471 21467 21428 21484 21486
+ 21443 1
+ 17 21472
= 21488 21489
+ 117 8
= 164 21491
all 21492
spec 23 5 2683
spec 21493 21435 21494
spec 21490 117 21495
subst 21466 21468 21429 21487 21496
refl 21462
law 21498
subst 21465 21461 21429 21497 21499
+ 21444 1
+ 8732 21488
= 21501 21502
+ 15435 5
+ 21504 1
+ 15435 8
= 21505 21506
all 21507
spec 23 8539 2683
spec 21508 21436 21509
spec 21503 117 21510
subst 21460 21462 21430 21500 21511
refl 21456
law 21513
subst 21459 21455 21430 21512 21514
+ 21445 1
+ 8710 21501
= 21516 21517
* 17 21475
+ 21519 5
+ 21520 1
+ 21519 8
= 21521 21522
all 21523
spec 23 8693 2683
spec 21524 21437 21525
spec 21518 117 21526
subst 21454 21456 21431 21515 21527
refl 21450
law 21529
subst 21453 21449 21431 21528 21530
+ 21446 1
+ 5 21516
= 21532 21533
spec 22 21438 13768
spec 21534 117 21535
subst 21448 21450 21432 21531 21536
= 21409 7611
= 21408 1
+ 8632 369
+ 51 21540
* 13 21541
+ 8709 517
+ 51 21543
* 15923 21544
= 21545 1
+ 8693 8539
+ 1 21547
+ 21548 21436
+ 8710 8732
+ 5 21550
+ 21551 21443
= 21552 1
+ 21547 21436
+ 1 21554
+ 21550 21443
+ 5 21556
= 21557 8
+ 21550 1
+ 8710 16444
= 21559 21560
spec 21524 8539 21525
spec 21561 21436 21562
refl 21555
law 21564
subst 21558 21554 21438 21563 21565
+ 21551 1
+ 5 21559
= 21567 21568
spec 22 21547 13768
spec 21569 21436 21570
subst 21553 21555 21439 21566 21571
* 1 21541
* 5 21541
+ 21573 21574
* 5 21544
* 17 21544
+ 21576 21577
= 21578 1
+ 21548 21574
+ 21551 21577
= 21581 21567
= 21577 1
* 5 51
* 5 21540
+ 21584 21585
* 17 51
* 17 21543
+ 21587 21588
= 21589 1
+ 5 21585
+ 17 21588
= 21592 25
+ 8709 1
* 17 21594
+ 21441 70
= 21595 21596
* 117 8
+ 153 243
= 21598 21599
all 21600
spec 74 5 2683
spec 21601 8632 21602
spec 21597 369 21603
refl 21591
law 21605
subst 21593 21585 21435 21604 21606
+ 1 21588
= 21589 21608
spec 53 5 2683
refl 21586
law 21611
subst 21609 21584 5 21610 21612
subst 21590 21591 21436 21607 21613
* 17 221
+ 21587 70
= 21615 21616
spec 21601 51 21602
spec 21617 21540 21618
subst 21583 21586 21436 21614 21619
refl 21580
law 21621
subst 21582 21574 21436 21620 21622
+ 1 21577
= 21578 21624
= 21576 1
* 1 21540
+ 52 21627
* 5 21543
+ 21584 21629
= 21630 1
+ 1 21627
+ 5 21629
= 21633 8
* 5 21594
+ 8710 59
= 21635 21636
spec 74 1 2683
spec 73 8632 21638
spec 21637 369 21639
refl 21632
law 21641
subst 21634 21627 21547 21640 21642
+ 1 21629
= 21630 21644
spec 53 1 2683
refl 21628
law 21647
subst 21645 52 1 21646 21648
subst 21631 21632 21548 21643 21649
* 5 221
+ 21584 59
= 21651 21652
spec 73 51 21638
spec 21653 21540 21654
subst 21626 21628 21548 21650 21655
refl 21575
law 21657
subst 21625 21573 21548 21656 21658
subst 21579 21580 21549 21623 21659
* 15923 1
+ 59 70
= 21661 21662
spec 80 1 2683
spec 79 5 21664
spec 21663 21541 21665
subst 21546 21575 21549 21660 21666
subst 21546 21549 21439 21572 21667
* 13 784
* 15923 18082
= 21670 21661
= 18082 1
+ 21540 51
+ 21543 51
= 21674 1
+ 51 369
+ 8632 21676
+ 8709 221
+ 51 21594
= 21678 21679
+ 21475 8
+ 21475 1
+ 5 21682
= 21681 21683
all 21684
spec 34 8632 2683
spec 21685 51 21686
spec 21680 369 21687
+ 369 51
+ 8632 21689
+ 517 51
+ 8709 21691
= 21692 21594
spec 15580 51 15581
refl 21690
law 21695
subst 21693 21689 21676 21694 21696
+ 21543 1
+ 8709 1847
= 21698 21699
+ 21475 5
+ 21701 1
= 21702 21681
all 21703
spec 23 8632 2683
spec 21704 369 21705
spec 21700 51 21706
subst 21675 21690 21677 21697 21707
subst 21675 21677 21541 21688 21708
s 21540
= 1 21674
+ 21540 0
s 21712
+ 21543 0
s 21714
= 21715 198
add0 21540
law 21717
refl 21713
law 21719
subst 21716 21712 21540 21718 21720
addS 21540 0
law 21722
subst 21675 21713 21710 21721 21723
refl 21673
law 21725
subst 21711 21673 21710 21724 21726
= 18082 198
= 18081 1
+ 51 132
* 21730 369
* 21676 517
= 21732 1
+ 369 8632
spec 15580 8632 15581
+ 753 8632
+ 1422 8709
+ 1 8709
= 21737 21738
spec 56 369 2683
refl 21736
law 21741
subst 21739 753 369 21740 21742
* 21676 1
+ 55 1153
= 21744 21745
* 13805 1
+ 55 59
= 21747 21748
all 21749
spec 80 51 2683
spec 21750 132 21751
spec 21746 369 21752
subst 21733 21736 21734 21743 21753
subst 21733 21734 21540 21735 21754
= 18081 8714
= 568 1
+ 132 51
spec 15456 51 15457
= 1 21689
= 21689 1
s 12392
+ 369 0
s 21763
= 21764 198
add0 132
law 21766
refl 21762
law 21768
subst 21765 12392 132 21767 21769
addS 132 0
law 21771
subst 21761 21762 566 21770 21772
refl 21758
law 21774
subst 21760 21758 566 21773 21775
subst 21757 21758 21730 21759 21776
refl 783
law 21778
subst 21756 566 21730 21777 21779
subst 21729 21731 21540 21755 21780
refl 784
law 21782
subst 21728 783 21540 21781 21783
subst 21672 21710 21673 21727 21784
subst 21672 21673 21541 21709 21785
refl 21669
law 21787
subst 21671 784 21541 21786 21788
= 21408 18087
refl 21404
law 21791
subst 21790 8 13 17396 21792
subst 21539 21669 21542 21789 21793
subst 21539 21542 21439 21668 21794
refl 21405
law 21796
subst 21538 21404 21439 21795 21797
subst 21434 21440 21432 21537 21798
subst 21433 21405 21432 21799 21797
+ 21429 21548
+ 8794 132
+ 21441 21802
+ 17 21803
+ 21804 21551
= 21805 1
+ 8539 21428
+ 8693 21807
+ 1 21808
+ 5 21809
+ 8732 21803
+ 8710 21811
+ 5 21812
+ 17 21813
= 21814 1
+ 5 21808
+ 1 21816
+ 17 21812
+ 5 21818
= 21819 8
= 21818 1
+ 5 21807
+ 8693 21822
+ 17 21811
+ 8710 21824
= 21825 8712
+ 17 16444
+ 8732 25
= 21827 21828
+ 5 118
= 21491 21830
all 21831
spec 34 5 2683
spec 21832 8539 21833
spec 21829 21428 21834
refl 21823
law 21836
subst 21826 21822 21430 21835 21837
+ 17 8712
+ 8710 25
= 21839 21840
spec 21832 8693 21833
spec 21841 21807 21842
subst 21821 21823 21431 21838 21843
refl 21817
law 21845
subst 21820 21816 21431 21844 21846
spec 21832 1 21833
spec 32 21808 21848
subst 21815 21817 21432 21847 21849
+ 21428 21548
+ 5 21851
+ 21803 21551
+ 17 21853
= 21854 25
= 21853 1
+ 8539 21427
+ 8693 21857
+ 1 21858
+ 21426 21859
+ 8732 21802
+ 8710 21861
+ 5 21862
+ 21441 21863
= 21864 1
+ 21426 21858
+ 1 21866
+ 21441 21862
+ 5 21868
= 21869 8
= 21868 1
+ 21426 21857
+ 8693 21872
+ 21441 21861
+ 8710 21874
= 21875 8712
+ 21441 16444
+ 21441 1
+ 8732 21878
= 21877 21879
+ 21476 1
+ 5 21881
= 21479 21882
all 21883
spec 34 21426 2683
spec 21884 8539 21885
spec 21880 21427 21886
refl 21873
law 21888
subst 21876 21872 21807 21887 21889
+ 21441 8712
+ 8710 21878
= 21891 21892
spec 21884 8693 21885
spec 21893 21857 21894
subst 21871 21873 21808 21890 21895
refl 21867
law 21897
subst 21870 21866 21808 21896 21898
+ 21441 8
+ 5 21878
= 21900 21901
spec 21884 1 21885
spec 21902 21858 21903
subst 21865 21867 21809 21899 21904
+ 21427 21548
+ 21426 21906
+ 21802 21551
+ 21441 21908
= 21909 21878
= 21908 1
+ 8693 16442
+ 1 21912
+ 8694 21913
+ 8732 132
+ 8710 21915
+ 5 21916
+ 8794 21917
= 21918 1
+ 8694 21912
+ 1 21920
+ 8794 21916
+ 5 21922
= 21923 8
= 21922 1
+ 8694 16442
+ 8693 21926
+ 8794 21915
+ 8710 21928
= 21929 8712
+ 8794 16444
+ 8732 8795
= 21931 21932
+ 15681 8
+ 15681 1
+ 5 21935
= 21934 21936
all 21937
spec 34 8694 2683
spec 21938 8539 21939
spec 21933 117 21940
refl 21927
law 21942
subst 21930 21926 21857 21941 21943
+ 8794 8712
+ 8710 8795
= 21945 21946
spec 21938 8693 21939
spec 21947 16442 21948
subst 21925 21927 21858 21944 21949
refl 21921
law 21951
subst 21924 21920 21858 21950 21952
+ 8794 8
+ 5 8795
= 21954 21955
spec 21938 1 21939
spec 21956 21912 21957
subst 21919 21921 21859 21953 21958
+ 117 21548
+ 8694 21960
+ 132 21551
+ 8794 21962
= 21963 8795
= 21962 1
+ 117 21547
+ 1 21966
+ 132 21550
+ 5 21968
= 21969 8
= 21968 1
+ 8693 16455
+ 8710 16457
= 21973 8712
refl 21972
law 21975
subst 21974 16455 16442 16460 21976
+ 132 8712
+ 8710 133
= 21978 21979
+ 369 8
+ 5 1671
= 21981 21982
all 21983
spec 34 117 2683
spec 21984 8693 21985
spec 21980 8539 21986
subst 21971 21972 21912 21977 21987
refl 21967
law 21989
subst 21970 21966 21912 21988 21990
spec 21984 1 21985
spec 16450 21547 21992
subst 21965 21967 21913 21991 21993
refl 21961
law 21995
subst 21964 21960 21913 21994 21996
+ 21802 1
+ 8794 133
= 21998 21999
+ 15681 5
+ 22001 1
= 22002 21934
all 22003
spec 23 8694 2683
spec 22004 117 22005
spec 22000 21548 22006
subst 21911 21961 21914 21997 22007
subst 21911 21914 21859 21959 22008
refl 21907
law 22010
subst 21910 21906 21859 22009 22011
+ 21803 1
+ 21441 21998
= 22013 22014
spec 21481 21427 21482
spec 22015 21548 22016
subst 21856 21907 21860 22012 22017
subst 21856 21860 21809 21905 22018
refl 21852
law 22020
subst 21855 21851 21809 22019 22021
+ 21804 1
+ 17 22013
= 22023 22024
spec 21493 21428 21494
spec 22025 21548 22026
subst 21806 21852 21810 22022 22027
subst 21806 21810 21432 21850 22028
+ 21429 20268
+ 21804 21418
= 22031 22023
= 21418 1
* 21541 1
* 21544 5
= 22035 1
* 21540 1
+ 55 22037
* 21543 5
+ 1701 22039
= 22040 1
+ 1 22037
+ 5 22039
= 22043 8
= 22039 1
+ 8659 1153
* 8709 5
+ 22047 1312
= 22048 1
+ 8693 1153
+ 8710 1312
= 22051 8712
refl 22050
law 22053
subst 22052 1153 8539 8740 22054
= 22048 17651
= 22047 1
* 132 8539
* 369 8732
= 22059 1
* 8541 369
* 8694 1
* 5 1153
= 22062 22063
spec 85 132 8736
spec 22064 369 22065
* 1031 369
* 1150 517
= 22068 8714
refl 22067
law 22070
subst 22069 1031 8541 8783 22071
= 1 22068
all 8747
spec 86 132 2683
spec 22074 1 22075
spec 8554 369 22076
subst 22073 22067 22058 22077 22071
subst 22060 22067 22061 22072 22078
subst 22060 22061 8693 22066 22079
* 369 1312
= 22081 1153
refl 8660
law 22083
subst 22082 1153 8539 8740 22084
* 8709 1
* 369 1314
= 22086 22087
spec 22074 369 22075
spec 22088 1 22089
subst 22057 8660 22058 22085 22090
subst 22057 22058 8693 22080 22091
refl 22046
law 22093
subst 22056 8659 8693 22092 22094
subst 22049 22050 21547 22055 22095
* 21543 1
+ 22086 1314
= 22097 22098
* 21701 1
* 21475 1
+ 22101 59
= 22100 22102
all 22103
spec 80 8632 2683
spec 22104 369 22105
spec 22099 1 22106
subst 22045 22046 21547 22096 22107
refl 22042
law 22109
subst 22044 22037 21547 22108 22110
+ 1 22039
= 22040 22112
spec 56 1 2683
refl 22038
law 22115
subst 22113 55 1 22114 22116
subst 22041 22042 21548 22111 22117
* 21544 1
+ 55 22097
= 22119 22120
spec 21750 21540 21751
spec 22121 1 22122
subst 22036 22038 21548 22118 22123
= 21418 64
subst 22125 784 21541 21786 21421
subst 22033 22034 21548 22124 22126
refl 22030
law 22128
subst 22032 20268 21548 22127 22129
+ 1 21418
= 21424 22131
= 21415 1
= 21415 7611
= 21414 1
= 21414 70
refl 21411
law 22137
subst 22136 784 21541 21786 22138
subst 22135 21574 21436 21620 22139
refl 21412
law 22141
subst 22134 21411 21436 22140 22142
subst 22133 21461 21429 21497 22143
+ 21412 20268
refl 22145
law 22146
subst 22132 21412 21429 22144 22147
subst 21425 22030 21801 22130 22148
subst 21425 21801 21432 22029 22149
subst 21425 21432 21405 21800 22150
subst 21417 20268 17 21423 22151
subst 21410 21412 517 21413 22152
mp 21406 21407 22153
intro 22154
mp 21403 2683 22155
intro 22156
gen 22157
mp 21397 2683 22158
intro 22159
dne 22160
mp 21394 2683 22161
intro 22162
gen 22163
mp 470 21390 22164
intro 22165
dne 22166
mp 484 21384 22167
intro 22168
intro 22169
intro 22170
gen 22171
gen 22172
gen 22173
gen 22174
gen 22175
mp 494 21377 22176
intro 22177
* 671 928
+ 117 22179
= 22180 1
* 1 6572
* 1 8570
* 117 117
* 17 22184
* 1 22185
+ 17 8570
+ 5 22187
+ 22186 22188
+ 22183 22189
+ 22182 22190
+ 64 22191
* 5 928
+ 22193 117
* 22194 566
+ 22195 17
= 1 22196
= 22196 1
+ 22186 22187
+ 22183 22199
+ 22182 22200
+ 64 22201
+ 22202 5
* 132 132
* 117 22204
* 5 22205
+ 117 8501
+ 22206 22207
+ 8502 22208
+ 8500 22209
+ 8568 22210
+ 22211 17
= 22212 1
+ 22201 5
+ 64 22214
+ 22210 17
+ 8568 22216
+ 8568 1
= 22217 22218
= 22216 1
+ 22200 5
+ 22182 22221
+ 22209 17
+ 8500 22223
+ 8500 1
= 22224 22225
= 22223 1
+ 22199 5
+ 22183 22228
+ 22208 17
+ 8502 22230
+ 8502 1
= 22231 22232
= 22230 1
+ 22187 5
+ 22186 22235
+ 22207 17
+ 22206 22237
+ 22206 1
= 22238 22239
= 22237 1
+ 5 8570
+ 17 22242
+ 117 25
+ 17 118
= 22244 22245
spec 16451 5 16452
spec 22246 8570 22247
+ 8570 5
+ 17 22249
+ 8501 17
+ 117 22251
= 22252 118
spec 13759 5 13760
refl 22250
law 22255
subst 22253 22249 22242 22254 22256
+ 22207 1
+ 117 13757
= 22258 22259
spec 16468 8570 16469
spec 22260 5 22261
subst 22241 22250 22243 22257 22262
subst 22241 22243 22188 22248 22263
refl 22236
law 22265
subst 22240 22235 22188 22264 22266
+ 22208 1
+ 22206 22258
= 22268 22269
* 369 369
* 132 22271
* 17 22272
+ 22273 5
+ 22274 1
+ 22273 8
= 22275 22276
all 22277
spec 23 22186 2683
spec 22278 22187 22279
spec 22270 5 22280
subst 22234 22236 22189 22267 22281
refl 22229
law 22283
subst 22233 22228 22189 22282 22284
+ 22209 1
+ 8502 22268
= 22286 22287
+ 8633 5
+ 22289 1
+ 8633 8
= 22290 22291
all 22292
spec 23 22183 2683
spec 22293 22199 22294
spec 22288 5 22295
subst 22227 22229 22190 22285 22296
refl 22222
law 22298
subst 22226 22221 22190 22297 22299
+ 22210 1
+ 8500 22286
= 22301 22302
+ 8521 5
+ 22304 1
+ 8521 8
= 22305 22306
all 22307
spec 23 22182 2683
spec 22308 22200 22309
spec 22303 5 22310
subst 22220 22222 22191 22300 22311
refl 22215
law 22313
subst 22219 22214 22191 22312 22314
+ 22211 1
+ 8568 22301
= 22316 22317
+ 22249 1
+ 8570 8
= 22319 22320
all 22321
spec 23 64 2683
spec 22322 22201 22323
spec 22318 5 22324
subst 22213 22215 22192 22315 22325
= 22196 42
= 22195 1
+ 22183 17
+ 64 22329
* 22330 13980
+ 8502 117
+ 8568 22332
* 22333 21730
= 22334 1
+ 64 22182
+ 22336 22200
+ 8568 8500
+ 22338 1
+ 8568 22225
= 22339 22340
spec 22322 22182 22323
spec 22341 22200 22342
* 64 13980
* 22329 13980
+ 22344 22345
* 8568 21730
* 22332 21730
+ 22347 22348
= 22349 1
+ 22336 22345
+ 22338 22348
= 22352 22339
= 22348 1
+ 22183 22186
+ 22355 22187
+ 8502 22206
+ 22357 1
+ 8502 22239
= 22358 22359
spec 22293 22186 22294
spec 22360 22187 22361
* 22183 13980
* 17 13980
+ 22363 22364
* 8502 21730
* 117 21730
+ 22366 22367
= 22368 1
+ 22355 22364
+ 22357 22367
= 22371 22358
= 22367 1
+ 21587 8570
+ 13985 8501
= 22375 13758
spec 53 17 2683
refl 22374
law 22378
subst 22376 21587 17 22377 22379
* 117 221
+ 13985 243
= 22381 22382
* 132 8
+ 937 1031
= 22384 22385
all 22386
spec 74 17 2683
spec 22387 51 22388
spec 22383 117 22389
subst 22373 22374 22187 22380 22390
refl 22370
law 22392
subst 22372 22364 22187 22391 22393
+ 1 22367
= 22368 22395
= 22366 1
* 22183 51
* 22183 117
+ 22398 22399
* 8502 51
* 8502 132
+ 22401 22402
= 22403 1
+ 22183 22399
+ 8502 22402
= 22406 22232
= 22402 1
* 8570 117
* 1 22409
* 8501 132
* 5 22411
= 22412 59
* 8501 1
* 117 1031
= 22414 22415
spec 8591 117 8592
spec 22416 117 22417
refl 22410
law 22419
subst 22413 22409 22185 22418 22420
* 8502 1
* 5 22414
= 22422 22423
spec 85 8570 8736
spec 22424 117 22425
subst 22408 22410 22186 22421 22426
refl 22405
law 22428
subst 22407 22399 22186 22427 22429
+ 1 22402
= 22403 22431
spec 53 22183 2683
refl 22400
law 22434
subst 22432 22398 22183 22433 22435
subst 22404 22405 22355 22430 22436
* 8502 221
+ 22401 22422
= 22438 22439
* 8633 8
* 8633 5
* 8633 1
+ 22442 22443
= 22441 22444
all 22445
spec 74 22183 2683
spec 22446 51 22447
spec 22440 117 22448
subst 22397 22400 22355 22437 22449
refl 22365
law 22451
subst 22396 22363 22355 22450 22452
subst 22369 22370 22356 22394 22453
* 22332 1
+ 22422 243
= 22455 22456
* 22289 1
+ 22443 59
= 22458 22459
all 22460
spec 80 22183 2683
spec 22461 17 22462
spec 22457 13980 22463
subst 22354 22365 22356 22454 22464
subst 22354 22356 22200 22362 22465
refl 22351
law 22467
subst 22353 22345 22200 22466 22468
+ 1 22348
= 22349 22470
= 22347 1
* 64 51
* 64 117
+ 22473 22474
* 8568 51
+ 22476 8569
= 22477 1
+ 64 22474
+ 8568 8569
= 22480 22218
* 8568 1
* 5 70
= 22482 22483
spec 85 5 8736
spec 22484 117 22485
refl 22479
law 22487
subst 22481 22474 22182 22486 22488
+ 1 8569
= 22477 22490
spec 53 64 2683
refl 22475
law 22493
subst 22491 22473 64 22492 22494
subst 22478 22479 22336 22489 22495
* 8568 221
+ 22476 22482
= 22497 22498
* 8570 8
* 8570 5
+ 22501 8571
= 22500 22502
all 22503
spec 74 64 2683
spec 22504 51 22505
spec 22499 117 22506
subst 22472 22475 22336 22496 22507
refl 22346
law 22509
subst 22471 22344 22336 22508 22510
subst 22350 22351 22337 22469 22511
* 22333 1
+ 22482 22455
= 22513 22514
* 22249 1
+ 8571 59
= 22516 22517
all 22518
spec 80 64 2683
spec 22519 22329 22520
spec 22515 13980 22521
subst 22335 22346 22337 22512 22522
subst 22335 22337 22202 22343 22523
* 22330 288
* 22333 566
= 22526 22513
= 566 1
spec 7612 51 7613
= 1 21758
= 21758 1
= 21762 198
refl 14025
law 22533
subst 22532 12410 117 12436 22534
addS 117 0
law 22536
subst 22531 14025 288 22535 22537
refl 14021
law 22539
subst 22530 14021 288 22538 22540
subst 22528 14021 13980 22529 22541
refl 22525
law 22543
subst 22527 288 13980 22542 22544
* 1 566
= 22195 22546
= 22194 1
+ 64 22183
+ 22549 17
+ 8568 8502
+ 22551 1
+ 8568 22232
= 22552 22553
spec 22322 22183 22323
spec 22554 17 22555
= 22194 7603
= 22193 1
* 1 22242
* 5 25
+ 8568 59
= 22560 22561
spec 73 5 21638
spec 22562 8570 22563
= 22193 59
= 928 1
= 928 42
refl 450
law 22568
subst 22567 353 8570 13795 22569
subst 22566 22249 22242 22254 22570
refl 453
law 22572
subst 22565 450 22242 22571 22573
subst 22558 22559 22549 22564 22574
refl 454
law 22576
subst 22557 453 22549 22575 22577
subst 22548 22550 22330 22556 22578
refl 455
law 22580
subst 22547 454 22330 22579 22581
subst 22328 22525 22331 22545 22582
subst 22328 22331 22202 22524 22583
refl 456
law 22585
subst 22327 455 22202 22584 22586
subst 22198 22203 22192 22326 22587
subst 22197 456 22192 22588 22586
+ 22186 22242
+ 22183 22590
+ 22182 22591
+ 64 22592
+ 17 22593
+ 17 8501
+ 22206 22595
+ 8502 22596
+ 8500 22597
+ 8568 22598
+ 117 22599
= 22600 1
+ 17 22592
+ 64 22602
+ 117 22598
+ 8568 22604
= 22605 22218
= 22604 1
+ 17 22591
+ 22182 22608
+ 117 22597
+ 8500 22610
= 22611 22225
= 22610 1
+ 17 22590
+ 22183 22614
+ 117 22596
+ 8502 22616
= 22617 22232
= 22616 1
+ 22186 22243
+ 117 22595
+ 22206 22621
= 22622 22239
refl 22620
law 22624
subst 22623 22243 22188 22248 22625
+ 117 22239
+ 22206 118
= 22627 22628
spec 16451 22186 16452
spec 22629 22242 22630
subst 22619 22620 22189 22626 22631
refl 22615
law 22633
subst 22618 22614 22189 22632 22634
+ 117 22232
+ 8502 118
= 22636 22637
spec 16451 22183 16452
spec 22638 22590 22639
subst 22613 22615 22190 22635 22640
refl 22609
law 22642
subst 22612 22608 22190 22641 22643
+ 117 22225
+ 8500 118
= 22645 22646
spec 16451 22182 16452
spec 22647 22591 22648
subst 22607 22609 22191 22644 22649
refl 22603
law 22651
subst 22606 22602 22191 22650 22652
+ 117 22218
+ 8568 118
= 22654 22655
spec 16451 64 16452
spec 22656 22592 22657
subst 22601 22603 22192 22653 22658
= 22180 118
= 22179 1
+ 1 8577
+ 51 22662
* 22663 22242
+ 5 8506
+ 51 22665
* 22666 22595
= 22667 1
+ 22182 22355
+ 64 22669
+ 22242 22670
+ 8500 22357
+ 8568 22672
+ 22595 22673
= 22674 1
+ 22186 8570
+ 22183 22676
+ 22182 22677
+ 64 22678
+ 5 22679
+ 22206 8501
+ 8502 22681
+ 8500 22682
+ 8568 22683
+ 17 22684
= 22685 1
+ 5 22678
+ 64 22687
+ 17 22683
+ 8568 22689
= 22690 22218
= 22689 1
+ 5 22677
+ 22182 22693
+ 17 22682
+ 8500 22695
= 22696 22225
= 22695 1
+ 5 22676
+ 22183 22699
+ 17 22681
+ 8502 22701
= 22702 22232
+ 17 22239
+ 22206 25
= 22704 22705
spec 21832 22186 21833
spec 22706 8570 22707
refl 22700
law 22709
subst 22703 22699 22590 22708 22710
+ 17 22232
+ 8502 25
= 22712 22713
spec 21832 22183 21833
spec 22714 22676 22715
subst 22698 22700 22591 22711 22716
refl 22694
law 22718
subst 22697 22693 22591 22717 22719
+ 17 22225
+ 8500 25
= 22721 22722
spec 21832 22182 21833
spec 22723 22677 22724
subst 22692 22694 22592 22720 22725
refl 22688
law 22727
subst 22691 22687 22592 22726 22728
+ 17 22218
+ 8568 25
= 22730 22731
spec 21832 64 21833
spec 22732 22678 22733
subst 22686 22688 22593 22729 22734
+ 8570 22670
+ 5 22736
+ 8501 22673
+ 17 22738
= 22739 25
= 22738 1
+ 8570 22669
+ 64 22742
+ 8501 22672
+ 8568 22744
= 22745 22218
= 22744 1
+ 8570 22355
+ 22182 22748
+ 8501 22357
+ 8500 22750
= 22751 22225
= 22750 1
+ 8570 22186
+ 22183 22754
+ 8501 22206
+ 8502 22756
= 22757 22232
spec 13759 22186 13760
refl 22755
law 22760
subst 22758 22754 22676 22759 22761
+ 8501 22232
+ 8502 13757
= 22763 22764
spec 13822 22183 13823
spec 22765 22186 22766
subst 22753 22755 22677 22762 22767
refl 22749
law 22769
subst 22752 22748 22677 22768 22770
+ 8501 22225
+ 8500 13757
= 22772 22773
spec 13822 22182 13823
spec 22774 22355 22775
subst 22747 22749 22678 22771 22776
refl 22743
law 22778
subst 22746 22742 22678 22777 22779
+ 8501 22218
+ 8568 13757
= 22781 22782
spec 13822 64 13823
spec 22783 22669 22784
subst 22741 22743 22679 22780 22785
refl 22737
law 22787
subst 22740 22736 22679 22786 22788
+ 22595 1
+ 17 13757
= 22790 22791
spec 21493 8570 21494
spec 22792 22670 22793
subst 22675 22737 22680 22789 22794
subst 22675 22680 22593 22735 22795
* 51 22242
* 22662 22242
+ 22797 22798
* 51 22595
* 22665 22595
+ 22800 22801
= 22802 1
+ 22242 22798
+ 22595 22801
= 22805 22790
= 22801 1
+ 22182 22186
+ 22549 22808
+ 8500 22206
+ 22551 22810
= 22811 1
+ 22183 22808
+ 64 22813
+ 8502 22810
+ 8568 22815
= 22816 22218
+ 8502 22225
+ 8500 22232
= 22818 22819
+ 5 8634
= 22291 22821
all 22822
spec 34 22183 2683
spec 22823 22182 22824
spec 22820 22186 22825
refl 22814
law 22827
subst 22817 22813 22669 22826 22828
spec 22554 22808 22555
subst 22812 22814 22670 22829 22830
* 8577 22242
+ 22559 22832
* 5 22595
* 8506 22595
+ 22834 22835
= 22836 1
+ 22549 22832
+ 22551 22835
= 22839 22552
= 22835 1
* 8577 5
* 8577 8570
+ 22842 22843
* 8506 17
* 8506 8501
+ 22845 22846
= 22847 1
+ 22182 22843
+ 8500 22846
= 22850 22225
= 22846 1
* 117 8570
* 1 22853
* 132 8501
* 5 22855
= 22856 59
= 22855 1
* 353 117
* 927 132
= 22860 8541
refl 22859
law 22862
subst 22861 353 8570 13795 22863
= 1 22860
* 927 1
* 132 243
= 22866 22867
spec 8555 17 8556
spec 22868 117 22869
subst 22865 22859 22853 22870 22863
subst 22858 22859 22409 22864 22871
subst 22858 22409 22185 22418 22872
refl 22854
law 22874
subst 22857 22853 22185 22873 22875
* 8506 1
* 5 1031
= 22877 22878
spec 85 117 8736
spec 22879 8570 22880
subst 22852 22854 22186 22876 22881
refl 22849
law 22883
subst 22851 22843 22186 22882 22884
+ 1 22846
= 22847 22886
= 22845 1
* 1 153
* 5 151
= 22890 59
refl 22889
law 22892
subst 22891 153 6572 8544 22893
spec 22879 5 22880
subst 22888 22889 22182 22894 22895
refl 22844
law 22897
subst 22887 22842 22182 22896 22898
subst 22848 22849 22808 22885 22899
* 8506 25
+ 22845 22877
= 22901 22902
* 8509 8
* 8509 5
* 8509 1
+ 22905 22906
= 22904 22907
all 22908
spec 74 8577 2683
spec 22909 5 22910
spec 22903 8570 22911
subst 22841 22844 22808 22900 22912
refl 22838
law 22914
subst 22840 22832 22808 22913 22915
+ 1 22835
= 22836 22917
refl 22833
law 22919
subst 22918 22559 22549 22564 22920
subst 22837 22838 22809 22916 22921
* 22665 1
+ 59 22877
= 22923 22924
spec 79 8577 21664
spec 22925 22242 22926
subst 22807 22833 22809 22922 22927
subst 22807 22809 22670 22831 22928
refl 22804
law 22930
subst 22806 22798 22670 22929 22931
+ 1 22801
= 22802 22933
= 22800 1
* 51 8570
+ 1701 22936
* 51 8501
+ 4155 22938
= 22939 1
+ 5 22936
+ 17 22938
= 22942 25
spec 56 8570 2683
refl 22941
law 22945
subst 22943 22936 8570 22944 22946
+ 1 22938
= 22939 22948
spec 56 5 2683
refl 22937
law 22951
subst 22949 1701 5 22950 22952
subst 22940 22941 22242 22947 22953
* 51 25
+ 4155 55
= 22955 22956
* 51 8
+ 1701 55
= 22958 22959
all 22960
spec 74 51 2683
spec 22961 5 22962
spec 22957 8570 22963
subst 22935 22937 22242 22954 22964
refl 22799
law 22966
subst 22934 22797 22242 22965 22967
subst 22803 22804 22671 22932 22968
* 22666 1
+ 55 22923
= 22970 22971
spec 21750 22662 21751
spec 22972 22242 22973
subst 22668 22799 22671 22969 22974
subst 22668 22671 22593 22796 22975
* 22663 450
* 22666 928
= 22978 22970
refl 22977
law 22980
subst 22979 450 22242 22571 22981
* 1 928
= 22179 22983
= 671 1
+ 22662 51
+ 22665 51
= 22987 1
+ 51 8577
+ 1 22989
spec 13748 8577 13750
+ 8577 51
+ 1 22992
+ 8506 51
+ 5 22994
= 22995 8
+ 8506 1
+ 1 8506
= 22997 22998
spec 15 8577 2683
spec 22999 51 23000
refl 22993
law 23002
subst 22996 22992 22989 23001 23003
+ 22665 1
+ 5 22997
= 23005 23006
spec 22 8577 13768
spec 23007 51 23008
subst 22988 22993 22990 23004 23009
subst 22988 22990 22663 22991 23010
s 22662
= 1 22987
+ 22662 0
s 23014
+ 22665 0
s 23016
= 23017 198
add0 22662
law 23019
refl 23015
law 23021
subst 23018 23014 22662 23020 23022
addS 22662 0
law 23024
subst 22988 23015 23012 23023 23025
refl 22986
law 23027
subst 23013 22986 23012 23026 23028
= 671 198
= 573 1
* 13980 1
* 21730 5
= 23033 1
+ 55 243
+ 1701 937
= 23036 1
+ 1 243
+ 5 937
= 23039 8
refl 23038
law 23041
subst 23040 243 8577 17339 23042
+ 1 937
= 23036 23044
refl 23035
law 23046
subst 23045 55 1 22114 23047
subst 23037 23038 22662 23043 23048
* 21730 1
+ 55 1031
= 23050 23051
spec 21750 117 21751
spec 23052 1 23053
subst 23034 23035 22662 23049 23054
= 573 64
refl 293
law 23057
subst 23056 288 13980 22542 23058
subst 23031 23032 22662 23055 23059
refl 449
law 23061
subst 23030 293 22662 23060 23062
subst 22985 23012 22986 23029 23063
subst 22985 22986 22663 23011 23064
refl 451
law 23066
subst 22984 449 22663 23065 23067
subst 22661 22977 22664 22982 23068
subst 22661 22664 22593 22976 23069
refl 452
law 23071
subst 22660 451 22593 23070 23072
subst 22181 22594 22192 22659 23073
subst 22181 22192 456 22589 23074
gen 23075
gen 23076
gen 23077
gen 23078
mp 461 22178 23079
intro 23080
imp 428 21002
all 23082
imp 23083 89
all 23084
imp 23085 89
imp 209 23086
all 23087
spec 23087 1 2683
spec 97 1 2683
mp 97 23089 23090
intro 23091
imp 292 21002
all 23093
imp 23094 89
all 23095
imp 23096 89
imp 384 23097
imp 23087 23098
all 23099
= 7 0
imp 23101 89
all 23102
imp 23103 89
imp 23104 439
all 23105
imp 23106 89
all 23107
imp 23108 89
imp 102 23109
ind 23087
s 17874
* 23112 1
* 308 0
s 23114
= 23113 23115
imp 23116 89
all 23117
imp 23118 89
imp 23104 23119
all 23120
spec 23107 0 2683
spec 186 1 2683
imp 102 191
imp 19756 23124
spec 11835 0 11836
spec 23125 1 23126
mp 23104 23127 2683
mp 102 23128 9202
mp 185 23123 23129
intro 23130
dne 23131
intro 23132
gen 23133
mp 23121 23122 23134
intro 23135
intro 23136
mp 23110 23111 23137
spec 20227 5 20228
mp 107 23139 20230
mp 384 23140 2683
mp 209 2683 23141
* 18082 17
s 23143
= 21012 23144
imp 23145 89
all 23146
imp 23147 89
imp 17159 23148
all 23149
imp 23150 89
all 23151
imp 23152 89
* 389 5
= 23154 21194
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
all 23159
* 519 5
= 23161 21205
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 901 23168
imp 16063 23169
imp 19868 23170
imp 1286 23171
imp 17869 12517
imp 234 23173
all 23174
* 690 5
s 21230
= 23176 23177
imp 23178 89
all 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 384 23184
imp 19988 23185
imp 23175 23186
imp 12445 23187
all 23188
imp 368 6535
imp 234 23190
all 23191
* 9259 5
* 1897 1
s 23194
= 23193 23195
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 384 23202
imp 380 23203
imp 23192 23204
imp 12532 23205
all 23206
all 23207
spec 405 117 2683
spec 23208 17 23209
spec 23189 17 23210
spec 23172 5 23211
mp 364 23212 2683
mp 376 23213 2683
mp 16059 23214 16092
mp 1224 23215 2683
* 18116 17
s 23217
= 21345 23218
imp 23219 89
all 23220
imp 23221 89
imp 17175 23222
all 23223
imp 23224 89
all 23225
imp 23226 89
= 7 1716
imp 23228 89
all 23229
imp 23230 89
* 20105 1
* 20133 17
s 23233
= 23232 23234
imp 23235 89
all 23236
imp 23237 89
imp 23231 23238
all 23239
imp 23240 89
all 23241
imp 23242 89
* 132 23218
+ 23244 17
* 18116 23245
s 23246
= 21345 23247
imp 23248 89
all 23249
imp 23250 89
imp 17175 23251
all 23252
* 17 21194
+ 23254 1
spec 23241 23255 2683
* 9259 1
= 23257 5
imp 23258 89
all 23259
imp 23260 89
s 21418
* 21061 23262
* 117 23262
+ 23264 5
* 18082 23265
s 23266
= 1 23247
* 18116 1
s 23269
* 132 23270
+ 23271 1
* 18116 23272
s 23273
* 21319 23270
= 23274 23275
* 20133 1
s 23277
* 5 23278
+ 23279 1
* 20133 23280
s 23281
* 20133 5
s 23283
* 23284 23278
= 23282 23285
all 23286
spec 416 18082 2683
spec 23287 117 23288
spec 23276 5 23289
refl 23267
law 23291
subst 23268 23267 23263 23290 23292
imp 6558 89
* 21319 23218
= 21345 23295
imp 23296 89
all 23297
imp 23298 89
* 20133 369
s 23300
= 23257 23301
imp 23302 89
all 23303
imp 23304 89
* 23301 5
= 23257 23306
imp 23307 89
all 23308
imp 23309 89
imp 23305 23310
= 21278 17
imp 23312 89
all 23313
imp 23314 89
= 21278 69
imp 23316 89
all 23317
imp 23318 89
imp 23315 23319
all 23320
* 198 517
s 23322
spec 254 23323 2683
spec 23321 21061 23324
spec 23311 23262 23325
= 23232 23301
imp 23327 89
all 23328
imp 23329 89
imp 8410 23330
spec 23331 1 2683
spec 214 132 20959
spec 257 1 2683
spec 256 132 23334
mp 17175 23335 2683
mp 19291 23333 23336
mp 23294 23337 2683
mp 936 23332 23338
mp 21349 23326 23339
mp 23299 2683 23340
intro 23341
* 20133 117
s 23343
* 23301 23344
= 23232 23345
imp 23346 89
all 23347
imp 23348 89
subst 1394 1 132 2683 6256
* 9529 1
= 23351 5
imp 23352 89
all 23353
imp 23354 89
* 23262 21061
= 1 23295
* 21319 1
* 1 21319
= 23358 23359
spec 66 21061 2683
spec 23360 23262 23361
refl 23263
law 23363
subst 23357 23263 23356 23362 23364
* 9242 1
= 23366 23218
imp 23367 89
all 23368
imp 23369 89
= 23351 23344
imp 23371 89
all 23372
imp 23373 89
* 23344 5
= 23351 23375
imp 23376 89
all 23377
imp 23378 89
imp 23374 23379
* 9551 1
= 23381 17
imp 23382 89
all 23383
imp 23384 89
= 23381 69
imp 23386 89
all 23387
imp 23388 89
imp 23385 23389
all 23390
* 566 517
s 23392
spec 254 23393 2683
spec 23391 23262 23394
spec 23380 21061 23395
* 23393 17
= 23397 23262
spec 23368 17 2683
mp 23398 23399 2683
intro 23400
mp 23370 23396 23401
subst 23355 23356 23263 23365 23402
subst 23349 132 1 23350 23403
mp 23299 2683 23404
intro 23405
mp 23294 23342 23406
intro 23407
dne 23408
subst 23261 23263 23267 23293 23409
intro 23410
gen 23411
mp 23253 23256 23412
intro 23413
mp 23243 2683 23414
intro 23415
gen 23416
mp 23157 2683 23417
intro 23418
dne 23419
mp 23227 2683 23420
intro 23421
gen 23422
mp 23160 23216 23423
intro 23424
dne 23425
mp 23153 2683 23426
intro 23427
gen 23428
mp 23085 23142 23429
intro 23430
dne 23431
intro 23432
intro 23433
gen 23434
mp 23100 23138 23435
mp 23088 23092 23436
intro 23437
intro 23438
gen 23439
gen 23440
mp 448 23081 23441
intro 23442
s 153
* 17 23444
+ 23445 5
* 117 23446
s 23447
= 23448 1
* 17 17
* 5 23450
* 1 23451
+ 6268 8568
+ 23452 23453
+ 51 23454
s 353
* 23456 23444
= 1 23457
= 23457 1
+ 51 8568
+ 51 6268
* 23460 23461
+ 51 6572
* 13744 23463
= 23464 1
+ 23452 8568
+ 23461 23466
* 5 22185
+ 23468 8570
+ 23463 23469
= 23470 1
+ 6268 23466
+ 51 23472
+ 6572 23469
+ 51 23474
= 23475 221
+ 23468 1
+ 6572 23477
+ 23468 6573
= 23478 23479
+ 8499 8
+ 8499 1
+ 5 23482
= 23481 23483
all 23484
spec 34 6268 2683
spec 23485 23452 23486
spec 23480 8568 23487
refl 23473
law 23489
subst 23476 23472 23454 23488 23490
+ 23463 1
+ 51 6573
= 23492 23493
+ 13805 1
= 23495 13747
all 23496
spec 23 51 2683
spec 23497 6268 23498
spec 23494 23466 23499
subst 23471 23473 23455 23491 23500
* 51 23461
* 8568 23461
+ 23502 23503
* 51 23463
* 8570 23463
+ 23505 23506
= 23507 1
+ 23461 23503
+ 23463 23506
= 23510 23492
= 23506 1
+ 8568 23452
= 13792 13736
spec 15 8568 2683
spec 23514 23452 23515
* 8568 6268
+ 22476 23517
* 8570 51
* 8570 6572
+ 23519 23520
= 23521 1
+ 8568 23517
+ 8570 23520
= 23524 13792
= 23520 1
* 1 23450
* 5 23527
* 5 22184
* 17 23529
= 23530 1
* 64 23450
spec 22484 23450 22485
* 59 23450
* 69 22184
* 1 22184
= 23535 23536
= 70 6268
spec 66 5 2683
spec 23538 1 23539
refl 23534
law 23541
subst 23537 59 64 23540 23542
= 1 23535
spec 8533 1 8534
spec 84 23450 23545
subst 23544 23534 23528 23546 23542
subst 23531 23534 23532 23543 23547
subst 23531 23532 23452 23533 23548
* 17 6268
* 5 23550
* 117 6572
* 17 23552
= 23553 70
= 23552 1
* 6268 17
* 6572 1
* 5 243
= 23557 23558
spec 85 17 8736
spec 23559 17 23560
* 70 17
* 153 117
= 23563 8577
refl 23562
law 23565
subst 23564 70 6268 16365 23566
= 1 23563
spec 8591 1 8592
spec 8532 17 23569
subst 23568 23562 23550 23570 23566
subst 23555 23562 23556 23567 23571
subst 23555 23556 23527 23561 23572
refl 23551
law 23574
subst 23554 23550 23527 23573 23575
spec 8573 6268 8574
subst 23526 23551 23528 23576 23577
subst 23526 23528 23452 23549 23578
refl 23523
law 23580
subst 23525 23517 23452 23579 23581
+ 1 23520
= 23521 23583
spec 53 8568 2683
refl 23518
law 23586
subst 23584 22476 8568 23585 23587
subst 23522 23523 23513 23582 23588
* 8570 221
+ 23519 8571
= 23590 23591
* 8501 8
+ 8650 22414
= 23593 23594
all 23595
spec 74 8568 2683
spec 23596 51 23597
spec 23592 6268 23598
subst 23512 23518 23513 23589 23599
subst 23512 23513 23466 23516 23600
refl 23509
law 23602
subst 23511 23503 23466 23601 23603
+ 1 23506
= 23507 23605
= 23505 1
* 51 51
* 51 6268
+ 23608 23609
* 51 6572
+ 23608 23611
= 23612 1
+ 51 23609
+ 51 23611
= 23615 221
spec 56 6268 2683
refl 23614
law 23618
subst 23616 23609 6268 23617 23619
+ 1 23611
= 23612 23621
spec 56 51 2683
refl 23610
law 23624
subst 23622 23608 51 23623 23625
subst 23613 23614 23461 23620 23626
* 51 221
+ 23608 55
= 23628 23629
spec 22961 51 22962
spec 23630 6268 23631
subst 23607 23610 23461 23627 23632
refl 23504
law 23634
subst 23606 23502 23461 23633 23635
subst 23508 23509 23467 23604 23636
* 13744 1
+ 55 8571
= 23638 23639
spec 21750 8568 21751
spec 23640 23461 23641
subst 23465 23504 23467 23637 23642
subst 23465 23467 23455 23501 23643
* 23460 407
* 13744 23444
= 23646 23638
= 23444 1
+ 6268 51
+ 1 6572
= 6573 23650
spec 15 6268 2683
spec 23651 51 23652
s 6268
+ 6572 51
= 1 23655
= 23655 1
+ 6268 0
s 23658
+ 6572 0
s 23660
= 23661 198
add0 6268
law 23663
refl 23659
law 23665
subst 23662 23658 6268 23664 23666
addS 6268 0
law 23668
subst 23657 23659 23654 23667 23669
refl 23649
law 23671
subst 23656 23649 23654 23670 23672
= 23444 198
refl 407
law 23675
subst 23674 70 6268 16365 23676
subst 23648 23654 23649 23673 23677
subst 23648 23649 23461 23653 23678
refl 23645
law 23680
subst 23647 407 23461 23679 23681
* 1 23444
= 23457 23683
= 23456 1
+ 8568 51
spec 23514 51 23515
s 8568
= 1 13752
= 13752 1
+ 8568 0
s 23691
+ 8570 0
s 23693
= 23694 198
add0 8568
law 23696
refl 23692
law 23698
subst 23695 23691 8568 23697 23699
addS 8568 0
law 23701
subst 23690 23692 23688 23700 23702
refl 23686
law 23704
subst 23689 23686 23688 23703 23705
= 23456 198
refl 412
law 23708
subst 23707 69 8568 8580 23709
subst 23685 23688 23686 23706 23710
subst 23685 23686 23460 23687 23711
refl 413
law 23713
subst 23684 412 23460 23712 23714
subst 23459 23645 23462 23682 23715
subst 23459 23462 23455 23644 23716
subst 23458 413 23455 23717 23714
+ 23454 51
+ 6572 8570
+ 23468 23720
+ 23721 51
= 23722 1
+ 51 23453
+ 23452 23724
+ 23468 221
+ 51 23477
= 23726 23727
* 17 22205
+ 23729 8
+ 23729 1
+ 5 23731
= 23730 23732
all 23733
spec 34 23452 2683
spec 23734 51 23735
spec 23728 23453 23736
+ 23453 51
+ 23452 23738
+ 23720 51
+ 23468 23740
= 23741 23477
= 23740 1
+ 6268 23460
+ 6572 221
= 23745 23493
spec 23485 51 23486
spec 23746 8568 23747
+ 6268 23686
+ 6572 13752
= 23750 6573
refl 23749
law 23752
subst 23751 23686 23460 23687 23753
+ 23720 1
+ 6572 13792
= 23755 23756
+ 8499 5
+ 23758 1
= 23759 23481
all 23760
spec 23 6268 2683
spec 23761 8568 23762
spec 23757 51 23763
subst 23743 23749 23744 23754 23764
subst 23743 23744 23724 23748 23765
refl 23739
law 23767
subst 23742 23738 23724 23766 23768
+ 23721 1
+ 23468 23755
= 23770 23771
+ 23729 5
+ 23773 1
= 23774 23730
all 23775
spec 23 23452 2683
spec 23776 23453 23777
spec 23772 51 23778
subst 23723 23739 23725 23769 23779
subst 23723 23725 23455 23737 23780
s 23454
= 1 23722
+ 23454 0
s 23784
+ 23721 0
s 23786
= 23787 198
add0 23454
law 23789
refl 23785
law 23791
subst 23788 23784 23454 23790 23792
addS 23454 0
law 23794
subst 23723 23785 23782 23793 23795
refl 23719
law 23797
subst 23783 23719 23782 23796 23798
= 23448 198
= 23447 1
* 1 8568
+ 23802 5
+ 1 23803
* 17 23804
* 5 8570
+ 23806 17
+ 5 23807
* 117 23808
= 23809 1
* 17 23803
+ 70 23811
* 117 23807
+ 153 23813
= 23814 1
+ 6268 23811
+ 6572 23813
= 23817 6573
= 23813 1
* 17 23802
+ 23820 69
* 117 23806
+ 23822 353
= 23823 1
+ 23452 69
+ 23468 353
= 23826 23477
refl 23825
law 23828
subst 23827 69 8568 8580 23829
+ 1 353
= 23823 23831
= 23822 1
* 17 8568
* 1 23834
* 5 22853
= 23836 59
= 22853 1
* 8568 17
spec 8573 17 8574
* 69 17
= 22859 8577
refl 23841
law 23843
subst 23842 69 8568 8580 23844
= 1 22859
spec 8587 17 8593
subst 23846 23841 23834 23847 23844
subst 23838 23841 23839 23845 23848
subst 23838 23839 23451 23840 23849
refl 23835
law 23851
subst 23837 23834 23451 23850 23852
* 6268 8568
spec 23559 8568 23560
* 70 8568
* 153 8570
= 23857 22183
refl 23856
law 23859
subst 23858 70 6268 16365 23860
= 1 23857
spec 8532 8568 23569
subst 23862 23856 23820 23863 23860
subst 23833 23856 23854 23861 23864
subst 23833 23854 23835 23855 23865
subst 23833 23835 23452 23853 23866
refl 23821
law 23868
subst 23832 23820 23452 23867 23869
subst 23824 23825 23466 23830 23870
+ 23806 1
* 117 23872
+ 23822 243
= 23873 23874
spec 22387 23802 22388
spec 23875 5 23876
subst 23819 23821 23466 23871 23877
refl 23816
law 23879
subst 23818 23811 23466 23878 23880
+ 1 23813
= 23814 23882
refl 23812
law 23884
subst 23883 70 6268 16365 23885
subst 23815 23816 23472 23881 23886
spec 22387 1 22388
spec 21600 23803 23888
subst 23810 23812 23472 23887 23889
subst 23810 23472 23454 23488 23890
= 23447 243
= 23446 1
+ 23803 1
+ 23807 5
= 23895 1
+ 23802 13
+ 23806 8
+ 5 23872
= 23898 23899
* 17 8501
+ 23901 8
+ 23901 1
+ 5 23903
= 23902 23904
all 23905
spec 34 23802 2683
spec 23906 1 23907
spec 23900 5 23908
+ 23802 8
+ 23806 18
= 23911 23872
refl 23910
law 23913
subst 23912 8 13 17396 23914
+ 23807 1
+ 23806 25
= 23916 23917
+ 23901 5
+ 23919 1
= 23920 23902
all 23921
spec 23 23802 2683
spec 23922 5 23923
spec 23918 1 23924
subst 23896 23910 23897 23915 23925
subst 23896 23897 23804 23909 23926
= 23446 13
= 23445 1
* 5 23461
* 17 23463
= 23931 1
+ 5 23802
spec 8779 23802 8780
* 5 6268
+ 21584 23935
* 17 6572
+ 21587 23937
= 23938 1
+ 5 23935
+ 17 23937
= 23941 25
= 23937 1
* 64 17
spec 22484 17 22485
* 59 17
* 69 117
= 23947 8577
refl 23946
law 23949
subst 23948 59 64 23540 23950
= 1 23947
spec 84 17 23545
subst 23952 23946 23935 23953 23950
subst 23943 23946 23944 23951 23954
subst 23943 23944 23802 23945 23955
refl 23940
law 23957
subst 23942 23935 23802 23956 23958
+ 1 23937
= 23938 23960
refl 23936
law 23962
subst 23961 21584 5 21610 23963
subst 23939 23940 23933 23959 23964
spec 21617 6268 21618
subst 23932 23936 23933 23965 23966
subst 23932 23933 23803 23934 23967
= 23445 70
refl 408
law 23970
subst 23969 407 23461 23679 23971
subst 23929 23930 23803 23968 23972
refl 409
law 23974
subst 23928 408 23803 23973 23975
subst 23893 23894 23804 23927 23976
refl 410
law 23978
subst 23892 409 23804 23977 23979
subst 23801 23805 23454 23891 23980
refl 411
law 23982
subst 23800 410 23454 23981 23983
subst 23449 23782 23719 23799 23984
subst 23449 23719 23455 23781 23985
subst 23449 23455 413 23718 23986
gen 23987
gen 23988
gen 23989
mp 417 23443 23990
intro 23991
* 1579 5
* 23393 1
s 23994
= 23993 23995
imp 23996 89
all 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
= 58 369
imp 24003 89
all 24004
spec 19867 198 2683
mp 225 24006 13590
= 118 132
imp 24008 89
all 24009
imp 24010 89
spec 15922 117 15924
+ 198 5
= 24013 17
spec 426 5 2683
+ 6 17
= 24016 1
+ 51 13
+ 173 5
= 1 24019
= 24019 1
+ 13978 5
= 24022 1
+ 51 18
= 24024 221
refl 13747
law 24026
subst 24025 8 13 17396 24027
+ 13978 1
+ 51 25
= 24029 24030
spec 23497 5 23498
spec 24031 1 24032
subst 24023 13747 24018 24028 24033
= 24019 13
= 173 1
spec 8779 51 8780
= 1 14017
= 14017 1
= 14024 198
refl 13839
law 24041
subst 24040 13838 5 16276 24042
addS 5 0
law 24044
subst 24039 13839 6 24043 24045
refl 13833
law 24047
subst 24038 13833 6 24046 24048
subst 24036 13833 13805 24037 24049
refl 7
law 24051
subst 24035 6 13805 24050 24052
subst 24021 23495 24018 24034 24053
subst 24020 7 24018 24054 24052
+ 221 5
spec 23497 1 23498
spec 23496 5 24057
= 24016 42
refl 24013
law 24060
subst 24059 198 221 13852 24061
subst 24017 24056 24018 24058 24062
subst 24017 24018 7 24055 24063
subst 24017 7 17 2683 24064
mp 24014 24015 24065
intro 24066
mp 428 24012 24067
mp 24011 24068 2683
mp 901 24007 24069
* 769 5
s 23366
= 24071 24072
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
* 1579 1
* 1578 1578
* 1578 24081
s 24082
= 24080 24083
imp 24084 89
all 24085
= 221 1578
imp 24087 89
all 24088
imp 24089 89
spec 351 385 2683
= 221 573
imp 24092 89
all 24093
imp 24094 89
imp 234 24095
imp 14145 24096
spec 241 173 2683
spec 24097 369 24098
mp 17823 24099 21173
mp 12445 24100 2683
mp 24090 24091 24101
* 2272 5
s 23351
= 24103 24104
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
all 24109
imp 24110 89
* 566 17
* 566 768
* 24112 24113
+ 24114 5
* 769 24115
= 24116 24072
imp 24117 89
all 24118
imp 24119 89
* 288 1578
* 17160 24121
+ 24122 1
spec 24109 24123 2683
* 1579 24123
* 23393 24122
s 24126
= 24125 24127
spec 24118 24122 2683
= 24116 1
* 1579 24122
+ 24131 24080
* 769 24114
+ 24133 24071
= 24134 1
+ 24131 24083
* 768 768
* 768 24137
s 24138
+ 24133 24139
= 24140 1
* 518 24122
s 24142
+ 24131 24143
* 4597 24114
s 24145
+ 24133 24146
= 24147 1
+ 1579 518
* 24149 24122
s 24150
+ 769 4597
* 24152 24114
s 24153
* 1 24114
s 24155
= 24154 24156
= 1 9242
= 9242 1
+ 288 173
* 24160 517
s 24161
+ 566 288
* 24163 524
s 24164
= 24165 1
+ 1578 518
s 24167
= 1 24152
+ 769 1
+ 768 1
s 24171
= 24170 24172
spec 11 1578 2683
spec 24173 518 24174
refl 24149
law 24176
subst 24169 24149 24168 24175 24177
= 24165 198
* 24163 1
+ 576 293
= 24180 24181
+ 568 5
* 24183 1
+ 20443 59
= 24184 24185
all 24186
spec 80 288 2683
spec 24187 173 24188
spec 24182 517 24189
refl 24162
law 24191
subst 24179 24161 24167 24190 24192
subst 24166 24168 24149 24178 24193
s 15434
= 9242 24195
+ 288 17
s 24197
= 1 24163
addS 288 17
law 24200
refl 24160
law 24202
subst 24199 24160 24198 24201 24203
= 568 198
+ 566 117
= 1 24206
refl 24197
law 24208
subst 24207 24197 132 2683 24209
refl 566
law 24211
subst 24205 132 24197 24210 24212
subst 21757 24198 24160 24204 24213
refl 23393
law 24215
subst 24196 566 24160 24214 24216
subst 24159 24162 24149 24194 24217
subst 24158 23393 24149 24218 24216
refl 24151
law 24220
subst 24157 24149 23393 24219 24221
+ 24131 24142
s 24223
+ 24133 24145
s 24225
= 24226 198
= 1 24153
* 24152 1
* 769 1
* 4597 1
+ 24230 24231
= 24229 24232
+ 2272 5
* 24234 1
* 2272 1
+ 24236 59
= 24235 24237
all 24238
spec 80 1579 2683
spec 24239 518 24240
spec 24233 24122 24241
refl 24150
law 24243
subst 24228 24150 24223 24242 24244
refl 24224
law 24246
subst 24227 24223 24150 24245 24247
addS 24131 24142
law 24249
subst 24148 24224 24151 24248 24250
subst 24148 24151 24127 24222 24251
+ 24133 198
= 24140 24253
= 1 24145
= 24145 1
* 173 17160
* 517 24121
* 24257 24258
* 524 24113
* 1 24260
= 24261 24138
* 288 24112
= 1 24263
= 24263 1
* 288 17886
* 288 17
* 566 24267
= 24268 576
refl 24266
law 24270
subst 24269 17886 517 2683 24271
+ 23806 6572
+ 8568 24273
+ 5 24274
= 1 24268
= 24268 1
+ 5 8568
* 13980 24278
* 21730 22187
= 24280 1
+ 24278 24273
+ 22187 1
+ 17 13792
= 24283 24284
spec 21493 8568 21494
spec 24285 24273 24286
* 51 24278
* 117 24278
+ 24288 24289
* 51 22187
* 132 22187
+ 24291 24292
= 24293 1
+ 24278 24289
+ 22187 24292
= 24296 24283
= 24292 1
+ 6572 23806
+ 1 8499
= 23482 24300
spec 15 6572 2683
spec 24301 23806 24302
* 117 8568
+ 153 24304
* 132 8570
+ 151 24306
= 24307 1
+ 6572 24304
+ 8499 24306
= 24310 23482
= 24306 1
* 5 353
* 17 927
= 24314 70
refl 24313
law 24316
subst 24315 353 8570 13795 24317
* 6572 17
spec 8529 17 8535
* 153 17
* 151 117
= 24322 8577
refl 24321
law 24324
subst 24323 153 6572 8544 24325
= 1 24322
spec 8551 17 8557
subst 24327 24321 24304 24328 24325
subst 24312 24321 24319 24326 24329
subst 24312 24319 24313 24320 24330
subst 24312 24313 23806 24318 24331
refl 24309
law 24333
subst 24311 24304 23806 24332 24334
+ 1 24306
= 24307 24336
refl 24305
law 24338
subst 24337 153 6572 8544 24339
subst 24308 24309 24299 24335 24340
* 132 25
+ 151 1031
= 24342 24343
spec 14009 5 14010
spec 24344 8568 24345
subst 24298 24305 24299 24341 24346
subst 24298 24299 24273 24303 24347
refl 24295
law 24349
subst 24297 24289 24273 24348 24350
+ 1 24292
= 24293 24352
= 24291 1
* 51 8568
+ 1701 24355
+ 4155 22936
= 24357 1
+ 5 24355
+ 17 22936
= 24360 25
spec 56 8568 2683
refl 24359
law 24363
subst 24361 24355 8568 24362 24364
+ 1 22936
= 24357 24366
refl 24356
law 24368
subst 24367 1701 5 22950 24369
subst 24358 24359 24278 24365 24370
spec 22957 8568 22963
subst 24354 24356 24278 24371 24372
refl 24290
law 24374
subst 24353 24288 24278 24373 24375
subst 24294 24295 24282 24351 24376
spec 23052 24278 23053
subst 24281 24290 24282 24377 24378
subst 24281 24282 24275 24287 24379
* 13980 17886
* 21730 24267
= 24382 23050
= 24267 1
* 13978 5
* 13980 17
= 24386 1
+ 1701 69
+ 4155 353
= 24389 1
+ 5 69
+ 17 353
= 24392 25
refl 24391
law 24394
subst 24393 69 8568 8580 24395
= 24389 23831
refl 24388
law 24398
subst 24397 1701 5 22950 24399
subst 24390 24391 24278 24396 24400
= 23032 23035
spec 21750 17 21751
spec 24402 5 24403
subst 24387 24388 24278 24401 24404
= 24267 6268
refl 17886
law 24407
subst 24406 173 13978 14036 24408
subst 24384 24385 24278 24405 24409
refl 24381
law 24411
subst 24383 17886 24278 24410 24412
* 1 24267
= 24268 24414
subst 24415 288 13980 22542 24271
subst 24277 24381 24279 24413 24416
subst 24277 24279 24275 24380 24417
subst 24276 24266 24275 24418 24271
+ 5 6572
* 13978 24420
+ 17 8499
* 13980 24422
= 24423 1
+ 8568 23806
+ 24420 24425
+ 8570 23901
+ 24422 24427
= 24428 1
+ 6572 24425
+ 5 24430
+ 8499 24427
+ 17 24432
= 24433 25
= 24432 1
+ 8568 24299
+ 8499 23901
+ 8570 24437
= 24438 13792
refl 24436
law 24440
subst 24439 24299 24273 24303 24441
+ 8499 13792
+ 8570 23482
= 24443 24444
+ 8520 8
+ 8520 1
+ 5 24447
= 24446 24448
all 24449
spec 34 6572 2683
spec 24450 8568 24451
spec 24445 23806 24452
subst 24435 24436 24274 24442 24453
refl 24431
law 24455
subst 24434 24430 24274 24454 24456
+ 24422 1
+ 17 23482
= 24458 24459
spec 21493 6572 21494
spec 24460 24425 24461
subst 24429 24431 24275 24457 24462
* 51 24420
* 17 24420
+ 24464 24465
* 51 24422
* 117 24422
+ 24467 24468
= 24469 1
+ 24420 24465
+ 24422 24468
= 24472 24458
= 24468 1
+ 69 23937
* 117 8499
+ 353 24476
= 24477 1
+ 8568 23937
+ 8570 24476
= 24480 13792
= 24476 1
* 8568 117
spec 8573 117 8574
* 353 132
= 24485 8541
refl 23947
law 24487
subst 24486 69 8568 8580 24488
= 1 24485
spec 8587 117 8593
subst 24490 23947 23937 24491 24488
subst 24482 23947 24483 24489 24492
subst 24482 24483 23806 24484 24493
refl 24479
law 24495
subst 24481 23937 23806 24494 24496
+ 1 24476
= 24477 24498
refl 24475
law 24500
subst 24499 69 8568 8580 24501
subst 24478 24479 24425 24497 24502
* 117 25
+ 353 243
= 24504 24505
spec 22387 5 22388
spec 24506 6572 24507
subst 24474 24475 24425 24503 24508
refl 24471
law 24510
subst 24473 24465 24425 24509 24511
+ 1 24468
= 24469 24513
= 24467 1
+ 1701 23611
* 51 8499
+ 4155 24517
= 24518 1
+ 5 23611
+ 17 24517
= 24521 25
spec 56 6572 2683
refl 24520
law 24524
subst 24522 23611 6572 24523 24525
+ 1 24517
= 24518 24527
refl 24516
law 24529
subst 24528 1701 5 22950 24530
subst 24519 24520 24420 24526 24531
spec 22957 6572 22963
subst 24515 24516 24420 24532 24533
refl 24466
law 24535
subst 24514 24464 24420 24534 24536
subst 24470 24471 24426 24512 24537
spec 24402 24420 24403
subst 24424 24466 24426 24538 24539
subst 24424 24426 24275 24463 24540
* 13978 17160
* 13980 24112
= 24543 23032
= 24112 1
* 13980 5
* 21730 17
= 24547 1
+ 1701 153
+ 4155 151
= 24550 1
+ 5 153
+ 17 151
= 24553 25
refl 24552
law 24555
subst 24554 153 6572 8544 24556
+ 1 151
= 24550 24558
refl 24549
law 24560
subst 24559 1701 5 22950 24561
subst 24551 24552 24420 24557 24562
spec 23052 5 23053
subst 24548 24549 24420 24563 24564
= 24112 6268
refl 17160
law 24567
subst 24566 288 13980 22542 24568
subst 24545 24546 24420 24565 24569
refl 24542
law 24571
subst 24544 17160 24420 24570 24572
* 1 24112
= 24263 24574
refl 24257
law 24576
subst 24575 173 13978 14036 24577
subst 24265 24542 24421 24573 24578
subst 24265 24421 24275 24541 24579
subst 24265 24275 24266 24419 24580
subst 24265 24266 1578 24272 24581
subst 24264 24257 1578 24582 24577
* 768 1
= 24584 24138
= 1 24260
= 24260 1
* 517 288
* 24588 1578
* 524 566
* 24590 768
* 1 768
= 24591 24592
= 8768 15434
spec 66 517 2683
spec 24594 288 24595
refl 24589
law 24597
subst 24593 24588 1578 24596 24598
= 1 24591
* 24590 1
* 524 576
= 24601 24602
* 2745 1
* 695 59
= 24604 24605
all 24606
spec 86 517 2683
spec 24607 288 24608
spec 24603 1578 24609
subst 24600 24589 24258 24610 24598
subst 24587 24589 24081 24599 24611
refl 24258
law 24613
subst 24586 24258 24081 24612 24614
refl 24082
law 24616
subst 24585 24081 24258 24615 24617
subst 24262 1578 24257 24583 24618
* 24112 1
* 4597 24620
* 24263 8768
= 24621 24622
* 21247 59
* 573 13049
= 24624 24625
all 24626
* 20439 59
* 19254 70
= 24628 24629
all 24630
all 24631
spec 359 173 2683
spec 24632 517 24633
spec 24627 17160 24634
spec 24623 24121 24635
subst 24256 24259 24082 24619 24636
refl 24142
law 24638
subst 24255 24142 24082 24637 24639
refl 24136
law 24641
subst 24254 24082 24142 24640 24642
subst 24141 24144 24127 24252 24643
+ 24133 1
= 24134 24645
refl 24132
law 24647
subst 24646 24080 24083 2683 24648
subst 24135 24136 24127 24644 24649
+ 24114 1
* 769 24651
+ 24133 24230
= 24652 24653
* 2272 8
+ 24103 24236
= 24655 24656
all 24657
spec 74 1579 2683
spec 24658 24122 24659
spec 24654 1 24660
subst 24130 24132 24127 24650 24661
mp 24128 24129 24662
intro 24663
mp 24120 24124 24664
intro 24665
mp 24111 2683 24666
intro 24667
gen 24668
mp 24086 24102 24669
intro 24670
dne 24671
mp 24079 2683 24672
intro 24673
gen 24674
mp 24005 24070 24675
intro 24676
dne 24677
mp 24002 2683 24678
intro 24679
gen 24680
mp 383 2683 24681
intro 24682
dne 24683
intro 24684
intro 24685
intro 24686
intro 24687
gen 24688
gen 24689
gen 24690
gen 24691
mp 406 23992 24692
intro 24693
* 927 69
= 24695 1
* 117 83
* 117 69
* 132 24698
= 24699 1
* 117 22483
* 151 153
= 1 24702
spec 8551 70 8557
refl 355
law 24705
subst 24703 355 24701 24704 24706
= 24699 1031
= 24698 1
* 17 153
= 1 24710
= 24710 1
= 24710 70
refl 22483
law 24714
subst 24713 70 6268 16365 24715
subst 24712 23935 23802 23956 24716
subst 24711 22483 23802 24717 24715
* 17 64
= 24304 1
* 1 69
= 24313 59
refl 24721
law 24723
subst 24722 69 8568 8580 24724
* 6268 5
spec 23559 5 23560
* 70 5
= 24321 6268
refl 24728
law 24730
subst 24729 70 6268 16365 24731
= 1 24321
spec 8532 5 23569
subst 24733 24728 24719 24734 24731
subst 24720 24728 24726 24732 24735
subst 24720 24726 24721 24727 24736
subst 24720 24721 23802 24725 24737
= 24698 243
refl 83
law 24740
subst 24739 59 64 23540 24741
subst 24709 24719 23802 24738 24742
subst 24709 23802 22483 24718 24743
refl 24697
law 24745
subst 24708 83 22483 24744 24746
subst 24700 24701 355 24707 24747
spec 22868 59 22869
subst 24696 24697 355 24748 24749
gen 24750
gen 24751
gen 24752
gen 24753
mp 360 24694 24754
intro 24755
* 17 23450
s 24757
= 17143 24758
imp 24759 89
all 24760
imp 24761 89
s 59
* 6 24763
= 24764 346
spec 24760 24763 2683
s 64
* 198 24767
* 1 1
* 1 24769
s 24770
= 24768 24771
* 6 5
s 24773
* 13599 24774
= 24775 1
+ 24769 24770
+ 24769 24777
+ 24769 24778
+ 1 24779
+ 1 24780
+ 1 24781
+ 51 24782
+ 51 24783
* 198 198
* 198 24785
s 24786
* 6 6
* 6 24788
s 24789
= 1 24790
= 24790 1
+ 24783 51
+ 344 345
+ 344 24794
+ 344 24795
+ 5 24796
+ 5 24797
+ 5 24798
+ 51 24799
+ 24800 51
= 24801 1
+ 24782 51
+ 51 24803
+ 24799 51
+ 51 24805
= 24806 221
= 24805 1
+ 51 24781
+ 1 24809
spec 13748 24781 13750
+ 24781 51
+ 1 24812
+ 24798 51
+ 5 24814
= 24815 8
= 24814 1
+ 51 24780
+ 1 24818
spec 13748 24780 13750
+ 24780 51
+ 1 24821
+ 24797 51
+ 5 24823
= 24824 8
= 24823 1
+ 51 24779
+ 1 24827
spec 13748 24779 13750
+ 24779 51
+ 1 24830
+ 24796 51
+ 5 24832
= 24833 8
= 24832 1
+ 51 24778
+ 24769 24836
+ 344 221
+ 344 1
+ 51 24839
= 24838 24840
+ 23450 8
+ 23450 1
+ 5 24843
= 24842 24844
all 24845
spec 34 24769 2683
spec 24846 51 24847
spec 24841 24778 24848
+ 24778 51
+ 24769 24850
+ 24795 51
+ 344 24852
= 24853 24839
= 24852 1
+ 51 24777
+ 24769 24856
spec 24841 24777 24848
+ 24777 51
+ 24769 24859
+ 24794 51
+ 344 24861
= 24862 24839
= 24861 1
+ 51 24770
+ 24769 24865
spec 24841 24770 24848
+ 24770 51
+ 24769 24868
+ 345 51
+ 344 24870
= 24871 24839
+ 345 1
+ 1 345
= 24873 24874
spec 15 24770 2683
spec 24875 51 24876
refl 24869
law 24878
subst 24872 24868 24865 24877 24879
+ 24794 1
+ 344 24873
= 24881 24882
+ 23450 5
+ 24884 1
= 24885 24842
all 24886
spec 23 24769 2683
spec 24887 24770 24888
spec 24883 51 24889
subst 24864 24869 24866 24880 24890
subst 24864 24866 24856 24867 24891
refl 24860
law 24893
subst 24863 24859 24856 24892 24894
+ 24795 1
+ 344 24881
= 24896 24897
spec 24887 24777 24888
spec 24898 51 24899
subst 24855 24860 24857 24895 24900
subst 24855 24857 24836 24858 24901
refl 24851
law 24903
subst 24854 24850 24836 24902 24904
+ 24796 1
+ 344 24896
= 24906 24907
spec 24887 24778 24888
spec 24908 51 24909
subst 24835 24851 24837 24905 24910
subst 24835 24837 24827 24849 24911
refl 24831
law 24913
subst 24834 24830 24827 24912 24914
+ 24797 1
+ 5 24906
= 24916 24917
spec 22 24779 13768
spec 24918 51 24919
subst 24826 24831 24828 24915 24920
subst 24826 24828 24818 24829 24921
refl 24822
law 24923
subst 24825 24821 24818 24922 24924
+ 24798 1
+ 5 24916
= 24926 24927
spec 22 24780 13768
spec 24928 51 24929
subst 24817 24822 24819 24925 24930
subst 24817 24819 24809 24820 24931
refl 24813
law 24933
subst 24816 24812 24809 24932 24934
+ 24799 1
+ 5 24926
= 24936 24937
spec 22 24781 13768
spec 24938 51 24939
subst 24808 24813 24810 24935 24940
subst 24808 24810 24783 24811 24941
refl 24804
law 24943
subst 24807 24803 24783 24942 24944
+ 24800 1
+ 51 24936
= 24946 24947
spec 23497 24782 23498
spec 24948 51 24949
subst 24802 24804 24784 24945 24950
s 24783
= 1 24801
+ 24783 0
s 24954
+ 24800 0
s 24956
= 24957 198
add0 24783
law 24959
refl 24955
law 24961
subst 24958 24954 24783 24960 24962
addS 24783 0
law 24964
subst 24802 24955 24952 24963 24965
refl 24793
law 24967
subst 24953 24793 24952 24966 24968
= 24790 198
= 24789 1
+ 1 24769
+ 1 24972
+ 51 24973
* 221 24974
+ 5 344
+ 5 24976
+ 51 24977
* 13805 24978
= 24979 1
+ 1 24778
+ 24974 24981
+ 5 24795
+ 24978 24983
= 24984 1
+ 24973 24981
+ 51 24986
+ 24977 24983
+ 51 24988
= 24989 221
= 24988 1
+ 24972 24981
+ 1 24992
+ 24976 24983
+ 5 24994
= 24995 8
= 24994 1
+ 24769 24981
+ 1 24998
+ 344 24983
+ 5 25000
= 25001 8
+ 344 8
+ 5 24839
= 25003 25004
spec 24846 1 24847
spec 25005 24778 25006
refl 24999
law 25008
subst 25002 24998 24780 25007 25009
+ 24976 1
= 25011 25004
spec 22 24769 13768
spec 25012 24981 25013
subst 24997 24999 24781 25010 25014
refl 24993
law 25016
subst 24996 24992 24781 25015 25017
+ 24977 1
+ 5 25011
= 25019 25020
spec 22 24972 13768
spec 25021 24981 25022
subst 24991 24993 24782 25018 25023
refl 24987
law 25025
subst 24990 24986 24782 25024 25026
+ 24978 1
+ 51 25019
= 25028 25029
spec 23497 24973 23498
spec 25030 24981 25031
subst 24985 24987 24783 25027 25032
* 51 24974
* 1 24974
+ 25034 25035
* 51 24978
* 5 24978
+ 25037 25038
= 25039 1
+ 24974 25035
+ 24978 25038
= 25042 25028
= 25038 1
* 1 24973
+ 52 25045
* 5 24977
+ 21584 25047
= 25048 1
+ 1 25045
+ 5 25047
= 25051 8
= 25047 1
* 1 24972
+ 24769 25054
* 5 24976
+ 344 25056
= 25057 24839
* 5 8
+ 344 59
= 25059 25060
spec 73 1 21638
spec 25061 24769 25062
refl 25055
law 25064
subst 25058 25054 24777 25063 25065
spec 25061 24972 25062
subst 25053 25055 24778 25066 25067
refl 25050
law 25069
subst 25052 25045 24778 25068 25070
+ 1 25047
= 25048 25072
refl 25046
law 25074
subst 25073 52 1 21646 25075
subst 25049 25050 24981 25071 25076
spec 21653 24973 21654
subst 25044 25046 24981 25077 25078
refl 25041
law 25080
subst 25043 25035 24981 25079 25081
+ 1 25038
= 25039 25083
= 25037 1
* 51 24973
+ 23608 25086
* 51 24977
+ 23608 25088
= 25089 1
+ 51 25086
+ 51 25088
= 25092 221
= 25088 1
* 51 24972
+ 55 25095
* 51 24976
+ 1701 25097
= 25098 1
+ 1 25095
+ 5 25097
= 25101 8
= 25097 1
* 51 24769
+ 55 25104
* 51 344
+ 1701 25106
= 25107 1
+ 1 25104
+ 5 25106
= 25110 8
spec 56 24769 2683
refl 25109
law 25113
subst 25111 25104 24769 25112 25114
+ 1 25106
= 25107 25116
refl 25105
law 25118
subst 25117 55 1 22114 25119
subst 25108 25109 24972 25115 25120
spec 22961 1 22962
spec 22960 24769 25122
subst 25103 25105 24972 25121 25123
refl 25100
law 25125
subst 25102 25095 24972 25124 25126
+ 1 25097
= 25098 25128
refl 25096
law 25130
subst 25129 55 1 22114 25131
subst 25099 25100 24973 25127 25132
spec 22960 24972 25122
subst 25094 25096 24973 25133 25134
refl 25091
law 25136
subst 25093 25086 24973 25135 25137
+ 1 25088
= 25089 25139
refl 25087
law 25141
subst 25140 23608 51 23623 25142
subst 25090 25091 24974 25138 25143
spec 23630 24973 23631
subst 25085 25087 24974 25144 25145
refl 25036
law 25147
subst 25084 25034 24974 25146 25148
subst 25040 25041 24982 25082 25149
spec 21750 1 21751
spec 21749 24974 25151
subst 24980 25036 24982 25150 25152
subst 24980 24982 24783 25033 25153
* 221 24785
* 13805 24788
= 25156 21747
= 24788 1
* 221 221
* 13805 13805
= 25160 1
+ 221 24972
spec 23496 24972 24057
* 1 221
+ 23628 25164
* 51 13805
* 5 13805
+ 25166 25167
= 25168 1
+ 221 25164
+ 13805 25167
= 25171 23495
= 25167 1
+ 52 24769
+ 21584 344
+ 1 344
= 25175 25176
refl 25174
law 25178
subst 25177 52 1 21646 25179
spec 21653 1 21654
subst 25173 25174 24972 25180 25181
refl 25170
law 25183
subst 25172 25164 24972 25182 25184
+ 1 25167
= 25168 25186
= 25166 1
+ 23608 1701
= 25189 1
+ 51 55
+ 51 1701
= 25192 221
refl 25191
law 25194
subst 25193 55 1 22114 25195
+ 1 1701
= 25189 25197
refl 23629
law 25199
subst 25198 23608 51 23623 25200
subst 25190 25191 221 25196 25201
spec 23630 1 23631
subst 25188 23629 221 25202 25203
refl 25165
law 25205
subst 25187 23628 221 25204 25206
subst 25169 25170 25162 25185 25207
spec 21749 221 25151
subst 25161 25165 25162 25208 25209
subst 25161 25162 24974 25163 25210
* 221 198
* 13805 6
= 25213 21747
refl 25212
law 25215
subst 25214 198 221 13852 25216
* 1 6
= 24788 25218
refl 24785
law 25220
subst 25219 198 221 13852 25221
subst 25158 25212 25159 25217 25222
subst 25158 25159 24974 25211 25223
refl 25155
law 25225
subst 25157 24785 24974 25224 25226
* 1 24788
= 24789 25228
refl 24786
law 25230
subst 25229 198 221 13852 25231
subst 24971 25155 24975 25227 25232
subst 24971 24975 24783 25154 25233
refl 24787
law 25235
subst 24970 24786 24783 25234 25236
subst 24792 24952 24793 24969 25237
subst 24792 24793 24784 24951 25238
subst 24791 24787 24784 25239 25236
+ 51 221
+ 51 24972
* 25241 25242
+ 51 13805
+ 51 24976
* 25244 25245
= 25246 1
+ 1 24981
+ 51 25248
+ 25242 25249
+ 5 24983
+ 51 25251
+ 25245 25252
= 25253 1
+ 24972 25249
+ 51 25255
+ 24976 25252
+ 51 25257
= 25258 221
= 25257 1
+ 24769 25249
+ 1 25261
+ 344 25252
+ 5 25263
= 25264 8
= 25263 1
+ 24769 25248
+ 51 25267
+ 344 25251
+ 51 25269
= 25270 221
= 25269 1
spec 25005 24981 25006
subst 25272 24999 24781 25010 25273
refl 25268
law 25275
subst 25271 25267 24781 25274 25276
spec 24841 25248 24848
subst 25266 25268 24809 25277 25278
refl 25262
law 25280
subst 25265 25261 24809 25279 25281
spec 25012 25249 25013
subst 25260 25262 24810 25282 25283
subst 25260 24810 24783 24811 25284
refl 25256
law 25286
subst 25259 25255 24783 25285 25287
+ 25245 1
+ 51 25011
= 25289 25290
spec 23497 24972 23498
spec 25291 25249 25292
subst 25254 25256 24784 25288 25293
* 51 25242
* 221 25242
+ 25295 25296
* 51 25245
* 13805 25245
+ 25298 25299
= 25300 1
+ 25242 25296
+ 25245 25299
= 25303 25289
= 25299 1
+ 1 24777
+ 25242 25306
+ 5 24794
+ 25245 25308
= 25309 1
+ 24972 25306
+ 51 25311
+ 24976 25308
+ 51 25313
= 25314 221
= 25313 1
+ 24769 25306
+ 1 25317
+ 344 25308
+ 5 25319
= 25320 8
spec 25005 24777 25006
refl 25318
law 25323
subst 25321 25317 24981 25322 25324
spec 25012 25306 25013
subst 25316 25318 25248 25325 25326
refl 25312
law 25328
subst 25315 25311 25248 25327 25329
spec 25291 25306 25292
subst 25310 25312 25249 25330 25331
* 1 25242
+ 25295 25333
* 5 25245
+ 25298 25335
= 25336 1
+ 25242 25333
+ 25245 25335
= 25339 25289
= 25335 1
+ 52 25054
+ 21584 25056
= 25343 1
+ 1 25054
+ 5 25056
= 25346 8
refl 25345
law 25348
subst 25347 25054 24777 25063 25349
+ 1 25056
= 25343 25351
refl 25342
law 25353
subst 25352 52 1 21646 25354
subst 25344 25345 25306 25350 25355
spec 21653 24972 21654
subst 25341 25342 25306 25356 25357
refl 25338
law 25359
subst 25340 25333 25306 25358 25360
+ 1 25335
= 25336 25362
= 25298 1
+ 23608 25095
+ 23608 25097
= 25366 1
+ 51 25095
+ 51 25097
= 25369 221
refl 25368
law 25371
subst 25370 25095 24972 25124 25372
= 25366 25128
refl 25365
law 25375
subst 25374 23608 51 23623 25376
subst 25367 25368 25242 25373 25377
spec 23630 24972 23631
subst 25364 25365 25242 25378 25379
refl 25334
law 25381
subst 25363 25295 25242 25380 25382
subst 25337 25338 25307 25361 25383
spec 21749 25242 25151
subst 25305 25334 25307 25384 25385
subst 25305 25307 25249 25332 25386
refl 25302
law 25388
subst 25304 25296 25249 25387 25389
+ 1 25299
= 25300 25391
refl 25297
law 25393
subst 25392 25295 25242 25380 25394
subst 25301 25302 25250 25390 25395
* 25244 1
+ 55 21747
= 25397 25398
spec 21750 221 21751
spec 25399 25242 25400
subst 25247 25297 25250 25396 25401
subst 25247 25250 24784 25294 25402
* 198 1
s 25404
* 25241 25405
* 25244 24774
= 25407 25397
= 24774 1
+ 24972 51
+ 24976 51
= 25411 1
+ 51 24769
+ 1 25413
spec 13748 24769 13750
+ 24769 51
+ 1 25416
+ 344 51
+ 5 25418
= 25419 8
= 24839 25176
spec 15 24769 2683
spec 25421 51 25422
refl 25417
law 25424
subst 25420 25416 25413 25423 25425
spec 25012 51 25013
subst 25412 25417 25414 25426 25427
subst 25412 25414 25242 25415 25428
s 24972
= 1 25411
+ 24972 0
s 25432
+ 24976 0
s 25434
= 25435 198
add0 24972
law 25437
refl 25433
law 25439
subst 25436 25432 24972 25438 25440
addS 24972 0
law 25442
subst 25412 25433 25430 25441 25443
refl 25410
law 25445
subst 25431 25410 25430 25444 25446
= 24774 198
= 24773 1
* 221 1
* 13805 5
= 25451 1
+ 55 24769
+ 1701 344
= 25454 25176
refl 25453
law 25456
subst 25455 55 1 22114 25457
spec 21749 1 25151
subst 25452 25453 24972 25458 25459
= 24773 64
refl 25404
law 25462
subst 25461 198 221 13852 25463
subst 25449 25450 24972 25460 25464
refl 25405
law 25466
subst 25448 25404 24972 25465 25467
subst 25409 25430 25410 25447 25468
subst 25409 25410 25242 25429 25469
refl 25406
law 25471
subst 25408 25405 25242 25470 25472
* 1 24774
= 24775 25474
s 198
= 13599 1
+ 221 51
+ 13805 51
= 25479 1
+ 51 13830
+ 51 13833
= 25482 221
refl 25481
law 25484
subst 25483 13830 221 13832 25485
spec 23496 51 24057
subst 25480 25481 25241 25486 25487
s 221
= 1 25479
+ 221 0
s 25491
+ 13805 0
s 25493
= 25494 198
add0 221
law 25496
refl 25492
law 25498
subst 25495 25491 221 25497 25499
addS 221 0
law 25501
subst 25480 25492 25489 25500 25502
refl 25478
law 25504
subst 25490 25478 25489 25503 25505
= 13599 198
refl 25476
law 25508
subst 25507 198 221 13852 25509
subst 25477 25489 25478 25506 25510
subst 25477 25478 25241 25488 25511
* 25476 25405
refl 25513
law 25514
subst 25475 25476 25241 25512 25515
subst 24776 25406 25243 25473 25516
subst 24776 25243 24784 25403 25517
subst 24776 24784 24787 25240 25518
subst 24772 198 5 17138 25519
mp 24765 24766 25520
intro 25521
mp 24762 2683 25522
intro 25523
gen 25524
mp 201 17131 25525
intro 25526
dne 25527
intro 25528
gen 25529
mp 352 24756 25530
intro 25531
spec 203 1 2683
mp 197 25533 16747
intro 25534
gen 25535
mp 343 25532 25536
intro 25537
imp 321 89
all 25539
= 20248 17
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
imp 621 25545
imp 25546 89
imp 25547 89
all 25548
imp 25549 89
* 198 5
spec 305 25551 2683
spec 25550 17 25552
imp 629 89
all 25554
imp 25555 89
spec 25554 1 2683
imp 20255 629
* 386 1
+ 25559 5
= 25560 517
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 19412 25565
imp 25566 89
imp 25567 19771
all 25568
= 314 524
imp 25570 89
all 25571
imp 25572 89
imp 25573 89
imp 312 25574
imp 25575 89
= 524 323
imp 25577 89
all 25578
imp 25579 89
imp 25580 89
imp 312 25581
imp 25582 89
imp 25576 25583
all 25584
all 25585
spec 334 117 2683
spec 25586 17 25587
spec 25569 5 25588
spec 25558 1 25589
mp 321 25590 2683
mp 330 25557 25591
intro 25592
mp 25556 2683 25593
intro 25594
gen 25595
mp 25540 25553 25596
intro 25597
dne 25598
gen 25599
gen 25600
gen 25601
mp 341 25538 25602
intro 25603
mp 320 2683 20390
intro 25605
dne 25606
mp 312 2683 25607
mp 318 2683 2683
intro 25609
intro 25610
mp 320 2683 25611
intro 25612
dne 25613
spec 469 1 2683
= 1 20403
subst 25616 314 132 2683 20411
subst 14673 314 323 20412 25617
mp 324 25615 25618
intro 25619
mp 471 2683 25620
intro 25621
gen 25622
mp 317 25614 25623
intro 25624
dne 25625
mp 327 25608 25626
intro 25627
intro 25628
gen 25629
gen 25630
gen 25631
gen 25632
mp 335 25604 25633
intro 25634
= 294 173
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
imp 292 25640
imp 25641 89
imp 25642 89
all 25643
imp 25644 89
imp 304 25645
all 25646
= 17144 0
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
imp 17142 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
ind 304
+ 58 0
= 25659 0
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 225 25664
imp 25665 89
spec 25655 0 2683
mp 225 2683 13590
* 198 0
+ 25669 0
= 25670 0
spec 25661 0 2683
* 6 0
+ 25673 0
= 25674 1
mul0 198
law 25676
add0 25669
law 25678
subst 25675 25669 0 25677 25679
mp 25671 25672 25680
intro 25681
mp 25663 25668 25682
intro 25683
mp 25666 25667 25684
intro 25685
mp 25657 25658 25686
+ 576 5
= 25688 288
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
imp 17159 25693
imp 25694 89
imp 25695 89
all 25696
imp 25697 89
mp 298 2683 2683
intro 25699
intro 25700
mp 300 2683 25701
intro 25702
dne 25703
+ 20443 5
= 25705 566
imp 25706 89
all 25707
imp 25708 89
imp 25709 89
imp 17175 25710
imp 25711 89
imp 25712 89
all 25713
imp 25714 89
= 6 288
imp 25716 89
= 13715 566
imp 25718 89
all 25719
imp 25720 89
+ 576 173
= 25722 288
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
imp 25721 25727
imp 25728 89
spec 25713 6 2683
imp 24036 89
+ 1472 1
= 25732 5
imp 25733 89
all 25734
imp 25735 89
imp 25731 25736
imp 10137 25737
spec 215 6 2683
spec 25738 288 25739
mp 19739 25740 2683
mp 25717 25741 2683
mp 25721 2683 25742
+ 293 6
= 25744 173
spec 25724 1 2683
+ 573 173
= 25747 1
s 294
s 20433
= 25750 198
refl 25749
law 25752
subst 25751 294 17 2683 25753
addS 293 5
law 25755
subst 25748 25749 173 25754 25756
mp 25745 25746 25757
intro 25758
mp 25726 25743 25759
intro 25760
mp 25729 25730 25761
intro 25762
mp 25715 2683 25763
intro 25764
+ 576 0
= 25766 288
imp 25767 89
all 25768
imp 25769 89
imp 25770 89
imp 14145 25771
imp 25772 89
spec 25713 0 2683
mp 14145 2683 14147
* 288 198
+ 25776 0
= 25777 173
spec 25768 198 2683
+ 20855 0
= 25780 1
+ 293 288
= 20699 1
+ 64 1
+ 64 173
= 25784 25785
subst 9387 6 288 2683 13496
subst 14149 288 6 25787 14158
+ 58 6
refl 25789
law 25790
subst 25786 6 288 25788 25791
subst 25783 25744 173 25757 25792
mulS 288 1
law 25794
add0 25776
law 25796
subst 25781 25776 25782 25795 25797
subst 25781 25782 173 25793 25798
mp 25778 25779 25799
intro 25800
mp 25770 25775 25801
intro 25802
mp 25773 25774 25803
intro 25804
mp 25715 2683 25805
intro 25806
mp 25717 25765 25807
intro 25808
dne 25809
mp 25715 2683 25810
intro 25811
gen 25812
mp 297 25704 25813
intro 25814
dne 25815
intro 25816
mp 300 2683 20589
intro 25818
dne 25819
mp 292 25817 25820
mp 25698 2683 25821
intro 25822
gen 25823
mp 303 2683 25824
intro 25825
dne 25826
intro 25827
gen 25828
mp 25647 25687 25829
gen 25830
mp 306 25635 25831
intro 25832
= 8 288
imp 25834 89
all 25835
imp 25836 89
imp 25837 273
imp 234 25838
all 25839
imp 25840 277
imp 25841 89
imp 25842 89
imp 234 25843
imp 25844 89
imp 25845 89
all 25846
imp 25847 89
imp 285 25848
all 25849
imp 993 273
imp 234 25851
all 25852
imp 25853 205
imp 25854 89
imp 25855 89
imp 234 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
ind 285
= 59 173
imp 25863 89
all 25864
imp 25865 89
imp 993 25866
imp 234 25867
all 25868
imp 107 89
imp 25869 25870
imp 25871 89
imp 25872 89
imp 225 25873
imp 25874 89
spec 25859 198 2683
spec 186 0 2683
spec 16771 1 16772
spec 16770 0 25878
mp 234 25879 2683
mp 993 25880 2683
mp 12422 25877 25881
intro 25882
dne 25883
intro 25884
intro 25885
gen 25886
mp 25869 2683 25887
mp 107 25888 20230
intro 25889
mp 25872 25668 25890
intro 25891
mp 25875 25876 25892
intro 25893
mp 25861 25862 25894
= 8 566
imp 25896 89
all 25897
imp 25898 89
imp 25899 273
imp 234 25900
all 25901
imp 640 89
imp 25902 25903
imp 25904 89
imp 25905 89
imp 234 25906
imp 25907 89
imp 25908 89
all 25909
imp 25910 89
* 5 173
= 221 25912
imp 25913 89
all 25914
imp 25915 89
* 17 288
= 59 25917
imp 25918 89
all 25919
imp 25920 89
imp 25837 25921
imp 234 25922
all 25923
= 118 25912
imp 25925 89
all 25926
imp 25927 89
imp 25928 89
imp 25924 25929
imp 25930 89
imp 25931 89
imp 25916 25932
imp 25933 89
spec 25909 25218 2683
spec 241 1 2683
spec 240 6 25936
mp 234 25937 2683
spec 225 5 2683
mp 16766 25938 25939
mp 25916 2683 25940
imp 9387 89
= 70 153
imp 25943 89
all 25944
imp 25945 89
imp 1371 25946
spec 254 1 2683
spec 253 5 25948
spec 25947 173 25949
imp 368 421
imp 234 25951
spec 25952 1 2683
mp 234 25953 2683
spec 256 17 23334
spec 214 173 20959
mp 25837 25956 2683
mp 25942 25957 2683
mp 292 25955 25958
mp 269 25954 25959
mp 273 25950 25960
mp 25921 2683 25961
intro 25962
= 64 25912
spec 25919 5 2683
= 6268 25917
subst 1394 1 173 2683 6256
* 1 288
= 293 25968
spec 66 173 2683
spec 25969 5 25970
subst 25966 173 1 25967 25971
mp 25964 25965 25972
intro 25973
mp 25921 2683 25974
intro 25975
mp 25942 25963 25976
intro 25977
dne 25978
intro 25979
intro 25980
gen 25981
mp 25924 2683 25982
= 8 25912
imp 25984 89
all 25985
imp 25986 89
spec 16636 1 16637
spec 9515 25218 25988
mp 126 25989 2683
spec 264 1 2683
spec 263 6 25991
mp 16766 25992 25939
mp 25987 25990 25993
mp 25928 25983 25994
intro 25995
mp 25931 25941 25996
intro 25997
mp 25934 25935 25998
intro 25999
intro 26000
mp 126 2683 2683
intro 26002
intro 26003
mp 278 2683 26004
intro 26005
dne 26006
mp 126 26001 26007
intro 26008
mp 276 2683 2683
intro 26010
intro 26011
mp 278 2683 26012
intro 26013
dne 26014
mp 276 26009 26015
intro 26016
mp 279 2683 2683
intro 26018
intro 26019
mp 281 2683 26020
intro 26021
dne 26022
mp 279 26017 26023
intro 26024
mp 281 2683 19705
intro 26026
dne 26027
mp 234 26025 26028
intro 26029
mp 282 26030 2683
mp 25911 2683 26031
intro 26032
gen 26033
mp 284 2683 26034
intro 26035
dne 26036
intro 26037
gen 26038
mp 25850 25895 26039
gen 26040
mp 287 25833 26041
intro 26042
+ 21587 1
= 26044 69
imp 26045 89
all 26046
imp 26047 89
= 25 21587
imp 26049 89
all 26050
imp 26051 89
= 118 13985
imp 26053 89
all 26054
imp 26055 89
+ 13985 1
= 26057 5
imp 26058 89
all 26059
imp 26060 89
imp 26061 126
imp 26056 26062
spec 9516 21584 9517
spec 26063 59 26064
= 5 21584
spec 13018 21584 13019
= 1 21587
refl 21584
law 26069
subst 26068 21584 5 21610 26070
mp 26066 26067 26071
mp 26052 26065 26072
= 26057 153
imp 26074 89
all 26075
imp 26076 89
imp 234 26077
imp 16059 26078
= 152 937
imp 26080 89
all 26081
imp 26082 89
imp 113 26083
imp 16063 26084
all 26085
= 6725 153
imp 26087 89
all 26088
imp 26089 89
imp 113 26090
imp 17865 26091
all 26092
all 26093
spec 162 5 2683
spec 26094 5 26095
spec 26086 51 26096
spec 26079 1 26097
mp 2735 26098 3893
mp 234 26099 2683
mp 26048 26073 26100
intro 26101
gen 26102
gen 26103
mp 265 26043 26104
intro 26105
+ 14017 1
= 26107 13833
imp 26108 89
all 26109
imp 26110 89
= 16466 18
imp 26112 89
all 26113
imp 26114 89
imp 26115 9513
all 26116
spec 171 5 2683
spec 26117 1 26118
spec 169 51 26119
= 174 13833
imp 26121 89
all 26122
imp 26123 89
= 26107 173
imp 26125 89
all 26126
imp 26127 89
+ 14021 1
= 26129 288
imp 26130 89
all 26131
imp 26132 89
= 26129 5
imp 26134 89
all 26135
imp 26136 89
imp 10137 26137
imp 26133 26138
+ 21758 1
= 26140 17
imp 26141 89
all 26142
imp 26143 89
= 26140 5
imp 26145 89
all 26146
imp 26147 89
imp 113 26148
imp 26144 26149
all 26150
spec 130 13833 2683
spec 26151 6 26152
spec 26139 13830 26153
= 13833 6
imp 24039 26137
spec 115 13833 2683
spec 26156 6 26157
subst 9387 6 13805 24050 13496
subst 24039 13805 6 26159 24037
mp 26155 26158 26160
mp 26128 26154 26161
= 7 13833
imp 26163 89
all 26164
imp 26165 89
spec 10139 13830 10152
mp 178 26167 2683
= 198 13830
imp 13712 191
spec 115 198 2683
spec 26170 13830 26171
subst 13834 13830 221 13832 13850
subst 13712 221 13830 26173 13852
mp 26169 26172 26174
mp 26166 26168 26175
mp 26124 26162 26176
mp 26111 26120 26177
intro 26178
gen 26179
gen 26180
mp 258 26106 26181
intro 26182
= 1031 353
imp 26184 89
all 26185
imp 26186 89
* 117 64
= 26188 69
spec 26185 64 2683
* 132 8568
= 26191 1
* 243 5
* 937 17
= 26194 6268
refl 26193
law 26196
subst 26195 243 17 2683 26197
= 1 26194
spec 8555 1 8556
spec 8590 5 26200
subst 26199 26193 26188 26201 26197
subst 26192 26193 69 26198 26202
mp 26189 26190 26203
intro 26204
mp 26187 2683 26205
intro 26206
gen 26207
mp 246 2683 26208
intro 26209
dne 26210
intro 26211
gen 26212
gen 26213
gen 26214
mp 255 26183 26215
intro 26216
+ 23608 1
= 26218 69
imp 26219 89
all 26220
imp 26221 89
= 221 23608
imp 26223 89
all 26224
imp 26225 89
= 26218 5
imp 26227 89
all 26228
imp 26229 89
imp 26230 234
imp 26226 26231
spec 16771 23608 16772
spec 26232 59 26233
= 51 23608
= 51 1
imp 26236 234
spec 115 51 2683
spec 26237 23608 26238
= 1 23608
refl 23608
law 26241
subst 26240 23608 51 23623 26242
mp 26235 26239 26243
mp 26226 26234 26244
= 26218 153
imp 26246 89
all 26247
imp 26248 89
imp 234 26249
imp 498 26250
= 21153 937
imp 26252 89
all 26253
imp 26254 89
imp 113 26255
imp 364 26256
all 26257
spec 21168 5 21169
spec 26258 51 26259
spec 26251 1 26260
mp 230 26261 2683
mp 234 26262 2683
mp 26222 26245 26263
intro 26264
intro 26265
gen 26266
gen 26267
mp 242 26217 26268
intro 26269
gen 16778
mp 226 26270 26271
intro 26272
spec 10150 1 10151
spec 11834 5 26274
spec 20092 1 20093
mp 113 26276 2683
mp 192 26277 2683
mp 191 26275 26278
mp 209 26279 2683
mp 15946 15947 26280
intro 26281
dne 26282
intro 26283
intro 26284
gen 26285
gen 26286
mp 220 26273 26287
intro 26288
mp 197 25533 2683
spec 723 1 2683
+ 566 5
= 26292 1
subst 18969 140 17 2683 18971
subst 1082 17 140 26294 14171
= 26292 133
+ 51 7603
+ 117 198
+ 132 6
= 1 26299
= 26299 1
+ 117 221
+ 132 13805
= 26303 1
+ 51 118
+ 51 7609
= 26306 221
refl 26305
law 26308
subst 26307 118 7603 7614 26309
+ 132 221
+ 51 133
= 26311 26312
spec 21984 51 21985
spec 26313 1 26314
subst 26304 26305 26297 26310 26315
= 26299 133
refl 26298
law 26318
subst 26317 198 221 13852 26319
subst 26301 26302 26297 26316 26320
subst 26300 26298 26297 26321 26319
+ 13980 1
+ 21730 5
= 26324 1
+ 21730 1
= 26326 26312
spec 23497 117 23498
spec 26327 1 26328
subst 26325 26305 26297 26310 26329
= 26292 13
refl 670
law 26332
subst 26331 288 13980 22542 26333
subst 26293 26323 26297 26330 26334
subst 26293 26297 26298 26322 26335
subst 26296 198 5 17138 26336
subst 26293 140 17 26295 26337
mp 902 26291 26338
intro 26339
mp 725 2683 26340
intro 26341
gen 26342
mp 201 26290 26343
intro 26344
dne 26345
mp 905 2683 26346
intro 26347
= 117 118
subst 26349 0 1 16177 12654
subst 6294 25 5 2683 26350
mp 37 2683 26351
intro 26352
dne 26353
mp 905 2683 26354
intro 26355
mp 197 26348 26356
intro 26357
dne 26358
mp 905 2683 26359
intro 26360
gen 26361
mp 112 2683 26362
intro 26363
dne 26364
intro 26365
intro 26366
gen 26367
gen 26368
mp 216 26289 26369
intro 26370
imp 191 89
= 8 173
imp 26373 89
all 26374
imp 26375 89
imp 26372 26376
all 26377
imp 211 26378
all 26379
imp 102 89
imp 26381 993
all 26382
ind 211
mp 102 2683 9202
intro 26385
dne 26386
intro 26387
gen 26388
mp 26383 26384 26389
= 25 288
imp 26391 89
all 26392
imp 26393 89
spec 179 17 11843
imp 25903 368
spec 26396 1 2683
imp 640 17845
spec 180 17 2683
spec 26398 1 26399
mp 126 26400 2683
subst 10147 198 5 17138 26401
mp 905 2683 26402
intro 26403
mp 277 26397 26404
mp 269 26395 26405
subst 25899 198 5 17138 26406
mp 26394 2683 26407
intro 26408
gen 26409
mp 201 26290 26410
intro 26411
dne 26412
mp 26376 2683 26413
intro 26414
spec 102 6 2683
subst 25837 0 1 16177 26416
mp 26376 2683 26417
intro 26418
mp 197 26415 26419
intro 26420
dne 26421
intro 26422
gen 26423
intro 26424
gen 26425
mp 26380 26390 26426
mp 212 26371 26427
intro 26428
imp 13592 89
= 6 198
imp 26431 89
all 26432
imp 26433 89
imp 26430 26434
imp 203 26435
all 26436
imp 14531 89
imp 13588 89
all 26439
imp 26440 89
imp 26438 26441
ind 203
mp 14531 2683 13568
intro 26444
dne 26445
intro 26446
mp 26442 26443 26447
= 198 198
spec 26432 1 2683
mp 26449 26450 13877
intro 26451
intro 26452
intro 26453
gen 26454
mp 26437 26448 26455
mp 204 26429 26456
intro 26457
mp 191 26275 2683
spec 115 1 2683
spec 114 5 26460
mp 1394 26461 15288
mp 209 26459 26462
mp 15946 15947 26463
intro 26464
intro 26465
gen 26466
gen 26467
mp 195 26458 26468
intro 26469
nz 1
law 26471
+ 5 198
= 26473 13838
= 13856 13836
imp 26475 13346
+ 1 173
= 26477 13
= 173 5
imp 26478 26479
all 26480
spec 46 198 2683
spec 26481 0 26482
spec 26476 5 26483
+ 17 6
= 26485 1
subst 24021 5 13838 16279 2683
+ 17 13805
= 26488 1
+ 17 221
= 26490 24030
spec 21832 51 21833
spec 26491 1 26492
subst 26489 13747 24018 24028 26493
= 26485 25
refl 26473
law 26496
subst 26495 198 221 13852 26497
subst 26486 13746 24018 26494 26498
subst 26486 24018 7 24055 26499
subst 26486 7 13838 26487 26500
mp 26474 26484 26501
mp 13592 26472 26502
mp 89 2683 26503
intro 26504
gen 26505
mp 184 2683 26506
intro 26507
dne 26508
intro 26509
gen 26510
mp 187 26470 26511
intro 26512
spec 10131 1 2683
= 19162 198
subst 1109 5 25 16157 9200
= 19162 1
+ 51 42
s 25
= 1 19163
= 19163 1
+ 42 51
+ 1211 51
= 26523 1
+ 1 13978
spec 13748 17 13750
+ 1 14017
+ 5 14021
= 26528 8
refl 26527
law 26530
subst 26529 14017 13978 14020 26531
= 15948 21830
spec 22 17 13768
spec 26533 51 26534
subst 26524 26527 26525 26532 26535
subst 26524 26525 26518 26526 26536
s 42
= 1 26523
+ 42 0
s 26540
+ 1211 0
s 26542
= 26543 198
add0 42
law 26545
refl 26541
law 26547
subst 26544 26540 42 26546 26548
addS 42 0
law 26550
subst 26524 26541 26538 26549 26551
refl 26522
law 26553
subst 26539 26522 26538 26552 26554
= 19163 198
refl 26519
law 26557
subst 26556 25 42 15510 26558
subst 26521 26538 26522 26555 26559
subst 26521 26522 26518 26537 26560
subst 26520 26519 26518 26561 26558
+ 13980 5
= 26563 1
+ 51 140
= 26565 221
refl 24030
law 26567
subst 26566 25 42 15510 26568
= 26323 26305
spec 23497 17 23498
spec 26570 1 26571
subst 26564 24030 26518 26569 26572
= 19162 13
refl 174
law 26575
subst 26574 173 13978 14036 26576
subst 26517 24029 26518 26573 26577
subst 26517 26518 26519 26562 26578
subst 26515 25 5 26516 26579
mp 175 26514 26580
intro 26581
mp 10133 2683 26582
intro 26583
gen 26584
mp 112 2683 26585
intro 26586
dne 26587
intro 26588
gen 26589
gen 26590
mp 181 26513 26591
intro 26592
spec 135 1 2683
+ 118 5
= 26595 18
= 16466 118
= 7609 117
imp 26597 26598
= 16071 8
= 16070 5
imp 26600 26601
all 26602
spec 40 118 2683
spec 26603 17 26604
spec 26599 5 26605
+ 7609 17
= 26607 1
+ 1 1211
+ 138 5
= 1 26610
= 26610 1
+ 1149 5
= 26613 1
+ 5 7603
spec 32 117 21848
+ 17 7609
= 26617 25
refl 21830
law 26619
subst 26618 118 7603 7614 26620
+ 17 133
= 15957 26622
spec 21493 117 21494
spec 26623 1 26624
subst 26614 21830 26615 26621 26625
subst 26614 26615 26609 26616 26626
= 26610 13
refl 164
law 26629
subst 26628 140 1211 15798 26630
subst 26612 15948 26609 26627 26631
subst 26611 164 26609 26632 26630
+ 7603 5
+ 7604 17
= 26635 1
+ 1 140
+ 5 138
= 26638 8
refl 26637
law 26640
subst 26639 140 1211 15798 26641
+ 7604 1
= 26643 16449
spec 22 117 13768
spec 26644 5 26645
subst 26636 26637 26609 26642 26646
= 26607 42
refl 26595
law 26649
subst 26648 118 7603 7614 26650
subst 26608 26634 26609 26647 26651
subst 26608 26609 164 26633 26652
subst 26608 164 18 2683 26653
mp 26596 26606 26654
mp 119 26594 26655
intro 26656
mp 137 2683 26657
intro 26658
gen 26659
mp 167 2683 26660
intro 26661
dne 26662
intro 26663
gen 26664
gen 26665
gen 26666
mp 172 26593 26667
intro 26668
= 17742 151
imp 26670 89
all 26671
imp 26672 89
* 517 132
+ 26674 1
= 26675 17741
imp 26676 89
all 26677
imp 26678 89
+ 6572 1031
+ 17741 26680
= 26681 151
spec 26677 26680 2683
+ 8499 64
+ 26674 26684
= 26685 8577
= 1 12994
refl 480
law 26688
subst 26687 480 132 2683 26689
subst 2327 132 480 26690 6570
* 12994 5
+ 8499 26692
+ 26674 26693
* 12994 1
= 26694 26695
subst 7610 118 17 2683 7616
subst 1082 17 118 26697 14171
= 26694 1
+ 6572 8520
+ 8539 26700
+ 64 26701
* 480 118
* 12994 7609
= 1 26704
= 26704 1
* 15855 7603
+ 17 517
* 26708 7604
= 26709 1
+ 64 6572
+ 8539 8520
+ 26711 26712
+ 8568 8499
* 132 517
+ 8732 26715
+ 26714 26716
= 26717 1
+ 6572 26712
+ 64 26719
+ 8499 26716
+ 8568 26721
= 26722 22218
+ 8499 16444
+ 8732 23482
= 26724 26725
spec 24450 8539 24451
spec 26726 8520 26727
refl 26720
law 26729
subst 26723 26719 26701 26728 26730
+ 26714 1
+ 8568 23482
= 26732 26733
spec 22322 6572 22323
spec 26734 26712 26735
subst 26718 26720 26702 26731 26736
* 5 7603
* 369 7603
+ 26738 26739
* 17 7604
* 517 7604
+ 26741 26742
= 26743 1
+ 26711 26739
+ 26714 26742
= 26746 26732
= 26742 1
+ 1153 17741
+ 1312 26674
= 26750 1
+ 8539 17741
+ 8732 26674
= 26753 16444
spec 8715 117 8716
refl 26752
law 26756
subst 26754 17741 8520 26755 26757
+ 1 26674
= 26750 26759
refl 26749
law 26761
subst 26760 1153 8539 8740 26762
subst 26751 26752 26712 26758 26763
* 517 8
+ 1312 1314
= 26765 26766
spec 8771 1 8772
spec 26767 117 26768
subst 26748 26749 26712 26764 26769
refl 26745
law 26771
subst 26747 26739 26712 26770 26772
+ 1 26742
= 26743 26774
= 26741 1
+ 59 6572
+ 69 8499
= 26778 24300
refl 26777
law 26780
subst 26779 59 64 23540 26781
spec 21601 1 21602
spec 72 117 26783
subst 26776 26777 26711 26782 26784
refl 26740
law 26786
subst 26775 26738 26711 26785 26787
subst 26744 26745 26713 26773 26788
* 26708 1
+ 70 1314
= 26790 26791
* 140 1
+ 243 59
= 26793 26794
all 26795
spec 80 5 2683
spec 26796 369 26797
spec 26792 7603 26798
subst 26710 26740 26713 26789 26799
subst 26710 26713 26702 26737 26800
* 15855 118
* 26708 7609
= 26803 26790
refl 26802
law 26805
subst 26804 118 7603 7614 26806
* 1 7609
= 26704 26808
spec 15580 5 15581
refl 26703
law 26811
subst 26809 480 15855 26810 26812
subst 26706 26802 26707 26807 26813
subst 26706 26707 26702 26801 26814
subst 26705 26703 26702 26815 26812
+ 8539 6572
+ 64 26817
+ 8520 26818
+ 8732 8499
+ 8568 26820
+ 26715 26821
= 26822 1
+ 8520 26817
+ 64 26824
+ 26715 26820
+ 8568 26826
= 26827 22218
= 26826 1
+ 8520 6572
+ 8539 26830
+ 26715 8499
+ 8732 26832
= 26833 16444
+ 26715 1
+ 1 26715
= 26835 26836
spec 15 8520 2683
spec 26837 6572 26838
refl 26831
law 26840
subst 26834 26830 26700 26839 26841
+ 26715 16444
+ 8732 26835
= 26843 26844
* 369 524
+ 26846 8
+ 26846 1
+ 5 26848
= 26847 26849
all 26850
spec 34 8520 2683
spec 26851 8539 26852
spec 26845 6572 26853
subst 26829 26831 26701 26842 26854
refl 26825
law 26856
subst 26828 26824 26701 26855 26857
+ 26715 22218
+ 8568 26835
= 26859 26860
spec 26851 64 26852
spec 26861 26817 26862
subst 26823 26825 26702 26858 26863
* 480 1
+ 6572 26865
+ 8520 26866
+ 26715 26693
= 26868 26835
= 26693 1
+ 64 8539
+ 6572 26871
+ 8568 8732
+ 8499 26873
= 26874 1
+ 6572 8539
+ 64 26876
+ 8499 8732
+ 8568 26878
= 26879 22218
spec 24301 8539 24302
refl 26877
law 26882
subst 26880 26876 26817 26881 26883
+ 8499 22218
= 26885 26733
spec 24450 64 24451
spec 26886 8539 26887
subst 26875 26877 26818 26884 26888
= 26693 23482
= 26692 1
* 15855 1
* 26708 5
= 26893 1
+ 59 1153
+ 69 1312
= 26896 1
+ 64 1153
+ 8568 1312
= 26899 22218
refl 26898
law 26901
subst 26900 1153 8539 8740 26902
= 26896 17651
refl 26895
law 26905
subst 26904 59 64 23540 26906
subst 26897 26898 26871 26903 26907
spec 26792 1 26798
subst 26894 26895 26871 26908 26909
= 26692 64
refl 26865
law 26912
subst 26911 480 15855 26810 26913
subst 26891 26892 26871 26910 26914
refl 26866
law 26916
subst 26890 26865 26871 26915 26917
subst 26870 26872 26818 26889 26918
refl 26867
law 26920
subst 26869 26866 26818 26919 26921
+ 1 26693
= 26694 26923
+ 17741 26866
refl 26925
law 26926
subst 26924 17741 8520 26755 26927
subst 26699 26867 26819 26922 26928
subst 26699 26819 26702 26864 26929
subst 26699 26702 26703 26816 26930
subst 26696 118 17 26698 26931
subst 26686 480 132 26691 26932
mp 26682 26683 26933
intro 26934
mp 26679 2683 26935
intro 26936
gen 26937
mp 121 2683 26938
intro 26939
dne 26940
mp 26673 2683 26941
intro 26942
gen 26943
mp 136 2683 26944
intro 26945
dne 26946
intro 26947
intro 26948
gen 26949
gen 26950
gen 26951
gen 26952
mp 163 26669 26953
intro 26954
= 18767 138
imp 26956 89
all 26957
imp 26958 89
+ 19148 1
= 26960 18766
imp 26961 89
all 26962
imp 26963 89
+ 18766 8
= 26965 138
spec 26962 8 2683
+ 19148 18
= 26968 7603
= 26968 16079
= 26968 1
+ 5 16400
+ 1 26972
+ 480 118
+ 12994 7609
= 1 26975
= 26975 1
+ 15855 7603
+ 26708 7604
= 26979 1
+ 1 16400
+ 5 26981
spec 32 16400 21848
+ 369 7603
+ 5 26984
+ 517 7604
+ 17 26986
= 26987 25
= 26986 1
+ 1 18766
+ 5 19148
= 26991 8
spec 15580 117 15581
refl 26990
law 26994
subst 26992 18766 16400 26993 26995
+ 524 8
+ 5 6612
= 26997 26998
all 26999
spec 34 369 2683
spec 27000 1 27001
spec 15467 117 27002
subst 26989 26990 26981 26996 27003
refl 26985
law 27005
subst 26988 26984 26981 27004 27006
+ 26708 1
+ 17 1847
= 27008 27009
spec 21493 369 21494
spec 27010 7603 27011
subst 26980 26985 26982 27007 27012
subst 26980 26982 26973 26983 27013
+ 15855 118
+ 26708 7609
= 27016 27008
refl 27015
law 27018
subst 27017 118 7603 7614 27019
+ 1 7609
= 26975 27021
refl 26974
law 27023
subst 27022 480 15855 26810 27024
subst 26977 27015 26978 27020 27025
subst 26977 26978 26973 27014 27026
subst 26976 26974 26973 27027 27024
+ 16400 13
+ 16410 15923
= 27030 1
+ 1 15855
+ 117 27032
+ 5 26708
+ 132 27034
= 27035 1
+ 117 15855
+ 1 27037
+ 132 26708
+ 5 27039
= 27040 8
+ 132 25
= 27042 26622
spec 21984 5 21985
spec 27043 369 27044
refl 27038
law 27046
subst 27041 27037 26972 27045 27047
spec 16450 15855 21992
subst 27036 27038 26973 27048 27049
+ 369 13
+ 117 27051
+ 517 15923
+ 132 27053
= 27054 133
= 27053 1
+ 1 480
+ 5 12994
= 27058 8
refl 27057
law 27060
subst 27059 480 15855 26810 27061
spec 15467 5 27002
subst 27056 27057 27032 27062 27063
refl 27052
law 27065
subst 27055 27051 27032 27064 27066
+ 16410 1
+ 132 1847
= 27068 27069
= 17441 21981
all 27071
spec 23 117 2683
spec 27072 369 27073
spec 27070 13 27074
subst 27031 27052 27033 27067 27075
subst 27031 27033 26973 27050 27076
+ 16400 8
+ 16410 18
= 27079 27068
refl 27078
law 27081
subst 27080 8 13 17396 27082
+ 1 18
= 26968 27084
refl 26965
law 27086
subst 27085 18766 16400 26993 27087
subst 26971 27078 27029 27083 27088
subst 26971 27029 26973 27077 27089
subst 26971 26973 26974 27028 27090
subst 26970 118 17 26698 27091
subst 26969 480 132 26691 27092
mp 26966 26967 27093
intro 27094
mp 26964 2683 27095
intro 27096
gen 27097
mp 121 2683 27098
intro 27099
dne 27100
mp 26959 2683 27101
intro 27102
gen 27103
mp 136 2683 27104
intro 27105
dne 27106
intro 27107
intro 27108
gen 27109
gen 27110
gen 27111
gen 27112
mp 150 26955 27113
intro 27114
= 16448 17
spec 17863 8 2683
+ 369 18
= 27118 1
= 27118 13
= 1 16070
subst 27121 7609 117 2683 19356
subst 6558 117 7609 27122 6560
+ 1 7604
+ 16070 5
= 1 27125
= 27125 1
+ 7633 5
= 27128 1
+ 5 7611
spec 32 132 21848
+ 17 480
= 27132 25
spec 15456 1 15457
refl 16449
law 27135
subst 27133 133 7611 27134 27136
+ 17 1671
= 15969 27138
spec 21493 132 21494
spec 27139 1 27140
subst 27129 16449 27130 27137 27141
subst 27129 27130 27124 27131 27142
= 27125 13
spec 15456 5 15457
refl 16466
law 27146
subst 27144 7609 7604 27145 27147
subst 27127 26643 27124 27143 27148
subst 27126 16466 27124 27149 27147
+ 132 13
+ 369 15923
= 27152 1
+ 5 16070
= 27154 8
refl 27021
law 27156
subst 27155 7609 7604 27145 27157
spec 15468 1 15469
spec 21983 5 27159
subst 27153 27021 27124 27158 27160
= 27118 1671
refl 16448
law 27163
subst 27162 8 13 17396 27164
subst 27119 27151 27124 27161 27165
subst 27119 27124 16466 27150 27166
subst 27120 7609 117 27123 27167
subst 27119 118 17 26698 27168
mp 27116 27117 27169
intro 27170
mp 17865 2683 27171
intro 27172
gen 27173
mp 121 2683 27174
intro 27175
dne 27176
mp 9513 2683 27177
intro 27178
gen 27179
mp 121 2683 27180
intro 27181
dne 27182
intro 27183
intro 27184
gen 27185
gen 27186
gen 27187
mp 131 27115 27188
intro 27189
= 13838 1
spec 111 0 2683
= 12412 1
subst 27193 5 1 2683 16276
mp 27191 27192 27194
intro 27195
intro 27196
gen 27197
gen 27198
mp 116 27190 27199
intro 27200
= 13830 198
spec 105 51 2683
subst 1391 198 221 13852 13877
subst 13835 221 198 27204 13832
mp 27202 27203 27205
intro 27206
gen 27207
mp 108 27201 27208
intro 27209
spec 100 1 2683
mp 3 27211 16931
intro 27212
gen 27213
mp 103 27210 27214
intro 27215
= 13836 1
spec 95 0 2683
mp 27217 27218 13842
intro 27219
gen 27220
mp 98 27216 27221
intro 27222
* 1 0
= 27224 0
spec 90 0 2683
mul0 1
law 27227
mp 27225 27226 27228
intro 27229
gen 27230
mp 93 27223 27231
intro 27232
* 69 198
* 5 198
* 17 27235
= 27234 27236
imp 84 27237
all 27238
* 59 0
* 5 27224
= 27240 27241
ind 84
* 69 0
= 27244 1
= 14591 70
= 1 14587
refl 27224
law 27248
subst 27247 27224 0 27228 27249
refl 14587
law 27251
subst 27246 0 27224 27250 27252
= 1 14591
subst 27254 14587 0 14599 27252
subst 11872 14587 27241 27253 27255
mul0 59
law 27257
subst 27245 0 27241 27256 27258
mp 27242 27243 27259
* 353 6
= 27261 1
+ 82 69
* 353 5
+ 27264 353
= 27265 1
+ 83 69
+ 24698 353
= 27268 1
+ 59 5
* 17 27270
+ 69 17
* 117 27272
= 27273 243
* 17 6
= 1 27275
mulS 5 1
law 27277
refl 27235
law 27279
subst 27276 27235 27270 27278 27280
refl 27271
law 27282
subst 27274 27270 27235 27281 27283
= 1 27273
* 117 1053
+ 24698 243
= 27286 27287
spec 22387 59 22388
spec 27288 5 27289
subst 27285 27271 27267 27290 27283
subst 27269 27271 27236 27284 27291
= 27265 23831
refl 27263
law 27294
subst 27293 82 83 2683 27295
subst 27266 27267 27236 27292 27296
mulS 69 1
law 27298
subst 27262 27263 27236 27297 27299
intro 27300
gen 27301
mp 27239 27260 27302
gen 27303
gen 27304
mp 87 27233 27305
intro 27306
* 1184 5
= 27308 1
* 1 18
* 5 1184
= 27311 1
+ 6268 64
+ 6572 8568
= 27314 1
+ 70 64
+ 153 8568
= 27317 972
spec 66 1 2683
spec 65 5 27319
refl 27316
law 27321
subst 27318 64 59 27320 27322
+ 1 8568
= 27314 27324
spec 65 17 27319
refl 27313
law 27327
subst 27325 6268 70 27326 27328
subst 27315 27316 77 27323 27329
* 5 118
+ 6572 59
= 27331 27332
spec 73 17 21638
spec 27333 5 27334
subst 27312 27313 77 27330 27335
* 1184 1
* 1 1184
= 27337 27338
spec 66 18 2683
spec 27339 1 27340
subst 27309 27310 77 27336 27341
gen 27342
gen 27343
gen 27344
mp 81 27307 27345
intro 27346
* 17 26473
* 17 198
+ 69 27349
= 27348 27350
imp 72 27351
all 27352
* 5 13836
+ 59 14587
= 27354 27355
ind 72
* 17 13838
= 27358 1
= 69 1
+ 59 0
+ 69 0
= 27362 1053
refl 27361
law 27364
subst 27363 0 14587 27255 27365
= 1 27362
add0 59
law 27368
subst 27367 27361 59 27369 27365
subst 27360 27361 27355 27366 27370
= 27358 70
refl 27354
law 27373
subst 27372 13836 1 13842 27374
subst 27359 59 27355 27371 27375
mp 27356 27357 27376
* 117 26485
= 27378 1
* 17 9
s 18
* 117 27381
= 27382 1
+ 68 17
* 117 18
+ 27385 117
= 27386 1
+ 71 17
+ 353 153
+ 27389 117
= 27390 1
+ 70 17
+ 69 27392
+ 153 117
+ 353 27394
= 27395 959
* 117 6
= 1 27397
mulS 17 1
law 27399
refl 27349
law 27401
subst 27398 27349 27392 27400 27402
refl 27393
law 27404
subst 27396 27392 27349 27403 27405
+ 27389 1
+ 353 972
= 27407 27408
+ 13730 1
+ 927 8
= 27410 27411
all 27412
spec 23 69 2683
spec 27413 70 27414
spec 27409 17 27415
subst 27391 27393 27350 27406 27416
= 27386 7603
refl 27384
law 27419
subst 27418 68 71 2683 27420
subst 27387 27388 27350 27417 27421
mulS 17 8
law 27423
subst 27383 27384 27350 27422 27424
= 27378 243
addS 5 1
law 27427
refl 27348
law 27429
subst 27426 26473 9 27428 27430
subst 27379 27380 27350 27425 27431
intro 27432
gen 27433
mp 27353 27377 27434
gen 27435
gen 27436
mp 75 27347 27437
intro 27438
= 27235 25551
imp 65 27440
all 27441
= 27224 48
ind 65
= 14587 1
subst 14193 48 0 14192 14195
subst 27445 0 48 27446 27228
mp 27443 27444 27447
= 27275 1
= 27272 1
+ 64 5
* 6 17
= 1 27452
spec 62 1 2683
spec 61 5 27454
refl 25551
law 27456
subst 27453 25551 27451 27455 27457
= 27272 42
refl 27270
law 27460
subst 27459 59 64 2683 27461
subst 27450 27451 25551 27458 27462
subst 27449 27270 25551 27463 27278
intro 27464
gen 27465
mp 27442 27448 27466
gen 27467
mp 67 27439 27468
intro 27469
* 6 198
+ 27235 198
= 27471 27472
imp 61 27473
all 27474
+ 27224 0
= 25669 27476
ind 61
= 25673 1
= 1 14588
add0 27224
law 27481
refl 27476
law 27483
subst 27480 27476 27224 27482 27484
subst 11872 27224 27476 27485 27250
subst 27479 0 27476 27486 25677
mp 27477 27478 27487
* 173 6
= 27489 1
+ 17886 173
= 27491 1
+ 60 6
+ 69 5
+ 27494 173
= 27495 1
+ 60 5
s 27497
+ 27494 17
s 27499
= 27500 1
+ 27270 1
s 27502
+ 27272 5
s 27504
= 27505 1
+ 27270 198
+ 27272 6
= 27508 13856
refl 27507
law 27510
subst 27509 27270 27235 27281 27511
= 1 27508
addS 27270 1
law 27514
subst 27513 27507 27503 27515 27511
subst 27506 27507 27472 27512 27516
= 27500 198
+ 27494 1
+ 1053 5
= 27519 27520
+ 450 1
+ 959 5
= 27522 27523
all 27524
spec 29 59 2683
spec 27525 1 27526
spec 27521 5 27527
refl 27498
law 27529
subst 27518 27497 27502 27528 27530
subst 27501 27503 27472 27517 27531
addS 60 5
law 27533
subst 27496 27498 27472 27532 27534
= 27491 26477
subst 27536 58 60 2683 25791
subst 27492 27493 27472 27535 27537
mulS 6 1
law 27539
subst 27490 25789 27472 27538 27540
intro 27541
gen 27542
mp 27475 27488 27543
gen 27544
mp 63 27470 27545
intro 27546
* 51 198
= 27548 198
imp 56 27549
all 27550
* 51 0
= 27552 0
ind 56
mul0 51
law 27555
mp 27553 27554 27556
* 51 6
= 27558 1
+ 55 51
+ 1701 51
= 27561 1
+ 55 0
s 27563
+ 1701 0
s 27565
= 27566 1
s 55
= 1702 198
refl 27568
law 27570
subst 27569 55 1 2683 27571
= 27566 198
add0 55
law 27574
refl 27564
law 27576
subst 27573 27563 55 27575 27577
subst 27567 27568 198 27572 27578
addS 55 0
law 27580
subst 27562 27564 198 27579 27581
mulS 51 1
law 27583
subst 27559 27560 198 27582 27584
intro 27585
gen 27586
mp 27551 27557 27587
mp 57 27547 27588
intro 27589
= 21584 1
+ 27224 1
+ 14587 5
= 27593 1
= 27593 13
refl 27592
law 27596
subst 27595 27224 0 27228 27597
subst 27594 2 1 16931 27598
mulS 1 0
law 27600
subst 27591 27592 1 27599 27601
gen 27602
mp 54 27590 27603
intro 27604
* 0 198
= 27606 0
imp 49 27607
all 27608
* 0 0
= 27610 0
ind 49
mul0 0
law 27613
mp 27611 27612 27614
* 0 6
= 27616 1
+ 48 0
+ 1263 0
= 27619 1
add0 48
law 27621
subst 27620 48 0 2683 27622
mulS 0 1
law 27624
subst 27617 27618 0 27623 27625
intro 27626
gen 27627
mp 27609 27615 27628
mp 50 27605 27629
intro 27630
= 118 25
imp 27632 14626
= 133 8
imp 27634 6548
all 27635
spec 40 17 2683
spec 27636 5 27637
spec 27633 1 27638
= 1211 1
spec 14 5 13831
subst 27640 13 8 27641 2683
subst 16164 42 8 27642 15510
mp 36 27639 27643
intro 27644
gen 27645
gen 27646
gen 27647
mp 47 27631 27648
intro 27649
+ 17 198
= 27651 26473
imp 27652 37
imp 38 27653
all 27654
= 13838 13836
imp 27656 109
ind 38
subst 27193 13836 1 13842 2683
subst 944 13838 1 27659 16279
intro 27660
mp 27657 27658 27661
= 26519 9
inj 25 8
law 27664
+ 117 6
= 27666 1
subst 27667 26473 9 27428 2683
= 1 27666
addS 17 1
law 27670
refl 27651
law 27672
subst 27669 27651 26519 27671 27673
subst 26521 27651 9 27668 27674
mp 27663 27665 27675
mp 36 2683 27676
intro 27677
intro 27678
gen 27679
mp 27655 27662 27680
gen 27681
gen 27682
mp 41 27650 27683
intro 27684
+ 117 18
= 27686 1
+ 1184 5
= 27688 1
+ 15923 1
= 1201 22245
spec 21493 17 21494
spec 27691 1 27692
= 27688 13
refl 19
law 27695
subst 27694 18 15923 15929 27696
subst 27689 27690 31 27693 27697
= 1 27688
+ 1184 1
= 27700 22244
spec 16468 5 16469
spec 27701 1 27702
subst 27699 19 20 27703 27696
subst 27687 19 31 27698 27704
gen 27705
gen 27706
gen 27707
mp 35 27685 27708
intro 27709
+ 17 13
+ 140 17
= 1 27712
spec 16468 1 16469
spec 21492 5 27714
refl 26
law 27716
subst 27713 26 27711 27715 27717
= 27686 118
refl 20
law 27720
subst 27719 8 13 17396 27721
subst 27687 27711 26 27718 27722
subst 27689 20 26 27723 27703
gen 27724
gen 27725
gen 27726
mp 30 27710 27727
intro 27728
+ 18 198
+ 17 26473
= 27730 27731
imp 21 27732
all 27733
+ 8 0
+ 5 13836
= 27735 27736
ind 21
+ 18 0
= 27739 1
= 18 25
= 1 13838
refl 13836
law 27743
subst 27742 13836 1 13842 27744
subst 27741 1 13836 27745 16281
add0 8
law 27747
subst 27740 8 27736 27746 27748
mp 27737 27738 27749
+ 1184 6
= 27751 1
s 19
s 27688
= 27754 1
s 20
s 27686
= 27757 1
+ 17 9
+ 117 27381
= 27760 118
= 1 26485
subst 27762 26473 9 27428 26497
refl 27759
law 27764
subst 27761 9 26473 27763 27765
= 1 27760
addS 17 8
law 27768
subst 27767 27759 27756 27769 27765
subst 27758 27759 27731 27766 27770
= 27754 198
refl 27753
law 27773
subst 27772 19 20 2683 27774
subst 27755 27756 27731 27771 27775
addS 18 1
law 27777
subst 27752 27753 27731 27776 27778
intro 27779
gen 27780
mp 27734 27750 27781
gen 27782
gen 27783
mp 24 27729 27784
intro 27785
= 26473 24013
imp 14 27787
all 27788
= 13836 2
ind 14
= 1 17431
refl 2
law 27793
subst 27792 2 1 16931 27794
subst 27191 1 2 27795 13842
mp 27790 27791 27796
= 27381 1
s 13
= 1 24016
spec 11 1 2683
spec 10 5 27801
subst 27800 24013 27799 27802 24061
= 27381 198
refl 9
law 27805
subst 27804 8 13 2683 27806
subst 27798 27799 24013 27803 27807
subst 26486 9 24013 27808 27428
intro 27809
gen 27810
mp 27789 27797 27811
gen 27812
mp 16 27786 27813
intro 27814
+ 6 198
s 26473
= 27816 27817
imp 10 27818
all 27819
+ 198 0
= 27821 13837
ind 10
+ 6 0
= 27824 1
subst 26431 1 13836 27745 13877
add0 198
law 27827
subst 27825 198 13837 27826 27828
mp 27822 27823 27829
+ 173 6
= 27831 1
s 7
s 24019
= 27834 1
s 9
s 27381
= 27837 198
refl 27836
law 27839
subst 27838 9 26473 27763 27840
= 27834 198
refl 27833
law 27843
subst 27842 7 9 2683 27844
subst 27835 27836 27817 27841 27845
addS 6 1
law 27847
subst 27832 27833 27817 27846 27848
intro 27849
gen 27850
mp 27820 27830 27851
gen 27852
mp 12 27815 27853
intro 27854
+ 0 198
= 27856 198
imp 3 27857
all 27858
= 14594 0
ind 3
mp 27860 27861 14596
+ 0 6
= 27863 1
s 2
s 17431
= 27866 198
refl 27865
law 27868
subst 27867 2 1 2683 27869
addS 0 1
law 27871
subst 27864 27865 198 27870 27872
intro 27873
gen 27874
mp 27859 27862 27875
mp 4 27855 27876"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n1) * n3))) + n4)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n14) * n3))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n3))) + n16)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((((((∀ n18 : Nat, (((n0 + n18) = n17) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((n17 * n18) = (Nat.succ n14)) → False)) → False) → False)) → False) → False)) → False) → (n16 = (Nat.succ n15))) → (((((∀ n17 : Nat, (((((((∀ n18 : Nat, (((n0 + n18) = n17) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((n17 * n18) = (Nat.succ n14)) → False)) → False) → False)) → False) → False)) → False) → False) → (n16 = n15)) → False)) → False))))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n1) * n6))) + n7)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n14 + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n6))) → False)) → False) → (((∀ n16 : Nat, ((n5 = ((n16 * (Nat.succ ((Nat.succ n14) * n6))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ n1)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, (((n0 + n21) = n18) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((n21 * n22) = n18) → False)) → False) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((((((n18 = 0) → (n21 = 0)) → ((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = n18) → False)) → False) → ((((n18 * n21) + n22) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n19 + n21)) → False)) → False) → False)) → False)) → (((((((∀ n21 : Nat, (((n0 + n21) = n18) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((n21 * n22) = n18) → False)) → False) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))) → False)) → False) → False)) → False) → False) → (n20 = n19)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n14) * n9))) → False)) → False) → (((∀ n19 : Nat, ((n8 = ((n19 * (Nat.succ ((Nat.succ n14) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ n14) * n11))) + n16)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n9))) → False)) → False) → (((∀ n19 : Nat, ((n8 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n9))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, (((n0 + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = n14) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))) → False)) → False) → False)) → False) → (((n17 = (n14 * n15)) → ((n18 = (n15 + (n14 * n16))) → False)) → False)) → (((((((∀ n19 : Nat, (((n0 + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = n14) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))) → False)) → False) → False)) → False) → False) → (((n17 = n15) → ((n18 = n16) → False)) → False)) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n14 : Nat, ((((n4 * n12) + n14) = (n1 * n13)) → False)) → False)))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n1) * n3))) + n4)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n14) * n3))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n3))) + n16)))) → (((∃ n17 : Nat, (((∃ n18 : Nat, ((n0 + n18) = n17)) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))))) ∧ (∃ n18 : Nat, ((n17 * n18) = (Nat.succ n14))))) → (n16 = (Nat.succ n15))) ∧ (((∃ n17 : Nat, (((∃ n18 : Nat, ((n0 + n18) = n17)) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))))) ∧ (∃ n18 : Nat, ((n17 * n18) = (Nat.succ n14))))) → False) → (n16 = n15))))))))))) → ((((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n1) * n6))) + n7)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n14 + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n6)))) ∧ (∃ n16 : Nat, (n5 = ((n16 * (Nat.succ ((Nat.succ n14) * n6))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n17))) + n15)))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ n1))) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → ((((∃ n21 : Nat, ((n0 + n21) = n18)) ∧ ((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = n18)) ∧ (∀ n21 : Nat, ((∃ n22 : Nat, ((n21 * n22) = n18)) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))))) → (∃ n21 : Nat, ((((n18 = 0) → (n21 = 0)) ∧ ((∃ n22 : Nat, (((Nat.succ 0) + n22) = n18)) → (∃ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n22) + n23) = n18)) ∧ (((n18 * n21) + n22) = n14))))) ∧ (n20 = (n19 + n21))))) ∧ ((((∃ n21 : Nat, ((n0 + n21) = n18)) ∧ ((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = n18)) ∧ (∀ n21 : Nat, ((∃ n22 : Nat, ((n21 * n22) = n18)) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))))) → False) → (n20 = n19)))))))))))))))))) → ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n13)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n14) * n9)))) ∧ (∃ n19 : Nat, (n8 = ((n19 * (Nat.succ ((Nat.succ n14) * n9))) + n15)))) → (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ n14) * n11))) + n16)))) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n9)))) ∧ (∃ n19 : Nat, (n8 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n9))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n18)))) → ((((∃ n19 : Nat, ((n0 + n19) = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n14)) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = n14)) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))))) → ((n17 = (n14 * n15)) ∧ (n18 = (n15 + (n14 * n16))))) ∧ ((((∃ n19 : Nat, ((n0 + n19) = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n14)) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = n14)) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))))) → False) → ((n17 = n15) ∧ (n18 = n16)))))))))))))))))) → (∃ n14 : Nat, (((n4 * n12) + n14) = (n1 * n13))))))))))))))))))))) :=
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
