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
v n5
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n6
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n11
s 22
+ 23 2
v n14
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
v n4
s 42
+ 43 2
v n18
= 44 45
imp 46 8
all 47
imp 48 8
v n3
s 50
+ 51 2
* 43 22
s 53
= 52 54
imp 55 8
all 56
imp 57 8
v n12
* 2 54
+ 60 50
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
v n2
s 69
+ 70 2
v n9
* 43 72
s 73
= 71 74
imp 75 8
all 76
imp 77 8
v n10
* 2 74
+ 80 69
= 79 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 78 86
imp 87 8
v n1
s 89
+ 90 2
s 43
* 92 72
s 93
= 91 94
imp 95 8
all 96
imp 97 8
* 2 94
+ 99 89
= 79 100
imp 101 8
all 102
imp 103 8
imp 104 8
imp 98 105
imp 106 8
v n16
s 108
= 52 109
imp 110 8
all 111
imp 112 8
v n15
s 114
* 115 89
+ 116 69
= 2 117
imp 118 8
imp 113 119
imp 120 8
imp 107 121
imp 88 122
imp 68 123
imp 49 124
all 125
all 126
all 127
all 128
imp 129 8
imp 41 130
imp 131 8
imp 132 8
imp 21 133
imp 134 8
v n17
= 71 136
imp 137 8
all 138
imp 139 8
* 70 4
s 141
= 91 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 89
= 12 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
* 1 89
s 156
= 3 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 0
= 69 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
s 45
* 171 89
s 172
= 52 173
imp 174 8
all 175
imp 176 8
* 2 173
+ 178 50
= 69 179
imp 180 8
all 181
imp 182 8
imp 183 8
imp 177 184
imp 185 8
v n19
= 91 187
imp 188 8
all 189
imp 190 8
* 51 42
s 192
= 71 193
imp 194 8
all 195
imp 196 8
* 2 193
+ 198 69
= 4 199
imp 200 8
all 201
imp 202 8
imp 203 8
imp 197 204
imp 205 8
v n25
* 22 207
v n7
+ 208 209
s 210
v n29
* 211 212
s 213
= 44 214
imp 215 8
all 216
imp 217 8
v n30
* 2 214
+ 220 42
= 219 221
imp 222 8
all 223
imp 224 8
imp 225 8
imp 218 226
imp 227 8
v n27
* 211 229
s 230
= 52 231
imp 232 8
all 233
imp 234 8
v n28
* 2 231
+ 237 50
= 236 238
imp 239 8
all 240
imp 241 8
imp 242 8
imp 235 243
imp 244 8
s 209
* 246 45
s 247
= 71 248
imp 249 8
all 250
imp 251 8
* 2 248
+ 253 69
= 187 254
imp 255 8
all 256
imp 257 8
imp 258 8
imp 252 259
imp 260 8
+ 69 2
v n23
= 262 263
imp 264 8
all 265
imp 266 8
+ 89 2
v n22
= 268 269
imp 267 270
+ 263 2
= 272 69
imp 273 8
all 274
imp 275 8
= 2 0
imp 276 277
imp 278 8
imp 271 279
imp 280 8
* 50 89
* 69 2
+ 282 283
= 42 284
imp 285 8
imp 281 286
imp 287 8
imp 288 8
imp 261 289
imp 290 8
imp 291 8
imp 245 292
imp 293 8
imp 294 8
imp 228 295
imp 296 8
imp 297 8
all 298
imp 299 8
imp 300 8
all 301
imp 302 8
imp 303 8
all 304
imp 305 8
imp 306 8
all 307
imp 308 8
+ 69 89
s 310
+ 311 2
s 51
* 313 42
s 314
= 312 315
imp 316 8
all 317
imp 318 8
* 2 315
+ 320 310
= 4 321
imp 322 8
all 323
imp 324 8
imp 325 8
imp 319 326
imp 327 8
imp 328 8
imp 309 329
imp 330 8
imp 331 8
imp 206 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 191 340
all 341
imp 342 8
imp 186 343
imp 344 8
imp 345 8
imp 170 346
imp 347 8
imp 348 8
all 349
imp 350 8
imp 351 8
all 352
imp 353 8
imp 155 354
imp 140 355
all 356
all 357
s 72
+ 359 2
s 116
= 360 361
imp 362 8
all 363
imp 364 8
* 2 361
+ 366 72
= 69 367
imp 368 8
all 369
imp 370 8
imp 371 8
imp 365 372
imp 373 8
= 44 187
imp 375 8
all 376
imp 377 8
* 43 209
s 379
= 52 380
imp 381 8
all 382
imp 383 8
v n8
* 2 380
+ 386 50
= 385 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 384 392
imp 393 8
* 43 4
s 395
= 71 396
imp 397 8
all 398
imp 399 8
* 2 396
+ 401 69
= 12 402
imp 403 8
all 404
imp 405 8
imp 406 8
imp 400 407
imp 408 8
* 92 4
s 410
= 91 411
imp 412 8
all 413
imp 414 8
* 2 411
+ 416 89
= 12 417
imp 418 8
all 419
imp 420 8
imp 421 8
imp 415 422
imp 423 8
* 45 136
* 425 108
s 426
= 52 427
imp 428 8
all 429
imp 430 8
* 136 108
* 432 114
s 433
* 434 89
+ 435 69
= 2 436
imp 437 8
imp 431 438
imp 439 8
imp 424 440
imp 409 441
imp 394 442
imp 378 443
all 444
all 445
all 446
all 447
imp 448 8
imp 374 449
imp 450 8
imp 451 8
imp 170 452
imp 453 8
imp 454 8
imp 358 455
imp 456 8
imp 457 8
imp 135 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
s 79
+ 485 2
= 486 28
imp 487 8
all 488
imp 489 8
+ 33 79
= 12 491
imp 492 8
all 493
imp 494 8
imp 495 8
imp 490 496
imp 497 8
imp 498 130
imp 499 8
imp 500 8
imp 21 501
imp 502 8
imp 503 458
imp 504 8
imp 505 8
all 506
imp 507 8
imp 508 8
all 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 8
all 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
= 69 89
imp 530 8
= 71 59
imp 532 8
all 533
imp 534 8
= 91 485
imp 536 8
all 537
imp 538 8
imp 155 539
imp 535 540
all 541
all 542
* 70 50
s 544
= 91 545
imp 546 8
all 547
imp 548 8
* 2 545
+ 550 89
= 42 551
imp 552 8
all 553
imp 554 8
imp 555 8
imp 549 556
imp 557 8
imp 558 539
imp 535 559
all 560
all 561
v n13
= 52 563
imp 564 8
all 565
imp 566 8
* 51 12
s 568
= 71 569
imp 570 8
all 571
imp 572 8
* 2 569
+ 574 69
= 209 575
imp 576 8
all 577
imp 578 8
imp 579 8
imp 573 580
imp 581 8
= 91 193
imp 583 8
all 584
imp 585 8
+ 198 89
= 4 587
imp 588 8
all 589
imp 590 8
imp 591 8
imp 586 592
imp 593 8
= 89 2
imp 595 8
imp 596 8
imp 594 597
imp 598 8
imp 599 8
imp 582 600
imp 601 8
imp 602 8
imp 567 603
imp 604 8
imp 605 8
all 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
= 91 59
imp 615 8
all 616
imp 617 8
* 26 89
s 619
= 52 620
imp 621 8
all 622
imp 623 8
* 2 620
+ 625 50
= 69 626
imp 627 8
all 628
imp 629 8
imp 630 8
imp 624 631
imp 632 8
= 91 114
imp 634 8
all 635
imp 636 8
v n21
* 22 638
+ 639 209
s 640
* 641 207
s 642
= 44 643
imp 644 8
all 645
imp 646 8
v n26
* 2 643
+ 649 42
= 648 650
imp 651 8
all 652
imp 653 8
imp 654 8
imp 647 655
imp 656 8
* 641 263
s 658
= 52 659
imp 660 8
all 661
imp 662 8
v n24
* 2 659
+ 665 50
= 664 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 663 671
imp 672 8
* 246 25
s 674
= 71 675
imp 676 8
all 677
imp 678 8
* 2 675
+ 680 69
= 114 681
imp 682 8
all 683
imp 684 8
imp 685 8
imp 679 686
imp 687 8
= 262 187
imp 689 8
all 690
imp 691 8
= 268 45
imp 692 693
+ 187 2
= 695 69
imp 696 8
all 697
imp 698 8
imp 699 277
imp 700 8
imp 694 701
imp 702 8
imp 703 286
imp 704 8
imp 705 8
imp 688 706
imp 707 8
imp 708 8
imp 673 709
imp 710 8
imp 711 8
imp 657 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 329
imp 727 8
imp 728 8
imp 206 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 8
all 735
imp 736 8
imp 637 737
all 738
imp 739 8
imp 633 740
imp 741 8
imp 742 8
imp 170 743
imp 744 8
imp 745 8
all 746
imp 747 8
imp 748 8
all 749
imp 750 8
* 246 59
s 752
= 71 753
imp 754 8
all 755
imp 756 8
* 2 753
+ 758 69
= 563 759
imp 760 8
all 761
imp 762 8
imp 763 8
imp 757 764
imp 765 8
imp 766 706
imp 767 8
imp 768 8
imp 673 769
imp 770 8
imp 771 8
imp 657 772
imp 773 8
imp 774 8
all 775
imp 776 8
imp 777 8
all 778
imp 779 8
imp 780 8
all 781
imp 782 8
imp 783 8
all 784
imp 785 8
imp 786 329
imp 787 8
imp 788 8
imp 206 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 794 8
all 795
imp 796 8
imp 637 797
all 798
imp 799 8
imp 633 800
imp 801 8
imp 802 8
imp 170 803
imp 804 8
imp 805 8
all 806
imp 807 8
imp 808 8
all 809
imp 810 8
imp 811 8
imp 751 812
imp 813 8
imp 814 8
all 815
imp 816 8
imp 618 817
all 818
imp 819 8
imp 614 820
imp 821 8
imp 822 8
imp 562 823
imp 824 8
imp 825 8
imp 543 826
imp 827 8
imp 828 8
all 829
imp 830 8
imp 831 8
all 832
imp 833 8
imp 834 8
all 835
imp 836 8
imp 837 8
all 838
imp 839 8
imp 531 840
imp 529 841
imp 484 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
= 71 72
imp 855 8
all 856
imp 857 8
* 70 12
s 859
= 91 860
imp 861 8
all 862
imp 863 8
* 2 860
+ 865 89
= 209 866
imp 867 8
all 868
imp 869 8
imp 870 8
imp 864 871
imp 872 8
= 91 385
imp 874 8
all 875
imp 876 8
v n20
s 878
* 879 4
s 880
= 486 881
imp 882 8
all 883
imp 884 8
* 2 881
+ 886 79
= 12 887
imp 888 8
all 889
imp 890 8
imp 891 8
imp 885 892
imp 893 8
= 44 664
imp 895 8
all 896
imp 897 8
s 269
= 52 899
imp 900 8
all 901
imp 902 8
s 638
* 904 89
+ 905 69
= 2 906
imp 907 8
imp 903 908
imp 909 8
imp 107 910
imp 88 911
imp 68 912
imp 898 913
all 914
all 915
all 916
all 917
imp 918 8
imp 894 919
imp 920 8
imp 921 8
imp 21 922
imp 923 8
= 71 263
imp 925 8
all 926
imp 927 8
s 664
* 929 89
s 930
= 52 931
imp 932 8
all 933
imp 934 8
* 2 931
+ 936 50
= 69 937
imp 938 8
all 939
imp 940 8
imp 941 8
imp 935 942
imp 943 8
= 91 207
imp 945 8
all 946
imp 947 8
v n31
* 22 949
+ 950 209
s 951
v n35
* 952 953
s 954
= 44 955
imp 956 8
all 957
imp 958 8
v n36
* 2 955
+ 961 42
= 960 962
imp 963 8
all 964
imp 965 8
imp 966 8
imp 959 967
imp 968 8
v n33
* 952 970
s 971
= 52 972
imp 973 8
all 974
imp 975 8
v n34
* 2 972
+ 978 50
= 977 979
imp 980 8
all 981
imp 982 8
imp 983 8
imp 976 984
imp 985 8
= 262 212
imp 987 8
all 988
imp 989 8
= 268 236
imp 990 991
+ 212 2
= 993 69
imp 994 8
all 995
imp 996 8
imp 997 277
imp 998 8
imp 992 999
imp 1000 8
imp 1001 286
imp 1002 8
imp 1003 8
imp 261 1004
imp 1005 8
imp 1006 8
imp 986 1007
imp 1008 8
imp 1009 8
imp 969 1010
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 1018 8
all 1019
imp 1020 8
imp 1021 8
all 1022
imp 1023 8
imp 1024 329
imp 1025 8
imp 1026 8
imp 206 1027
imp 1028 8
imp 1029 8
all 1030
imp 1031 8
imp 1032 8
all 1033
imp 1034 8
imp 948 1035
all 1036
imp 1037 8
imp 944 1038
imp 1039 8
imp 1040 8
imp 170 1041
imp 1042 8
imp 1043 8
all 1044
imp 1045 8
imp 1046 8
all 1047
imp 1048 8
imp 155 1049
imp 928 1050
all 1051
all 1052
s 905
= 360 1054
imp 1055 8
all 1056
imp 1057 8
* 2 1054
+ 1059 72
= 69 1060
imp 1061 8
all 1062
imp 1063 8
imp 1064 8
imp 1058 1065
imp 1066 8
= 44 207
imp 1068 8
all 1069
imp 1070 8
* 664 263
* 1072 269
s 1073
= 52 1074
imp 1075 8
all 1076
imp 1077 8
* 263 269
* 1079 638
s 1080
* 1081 89
+ 1082 69
= 2 1083
imp 1084 8
imp 1078 1085
imp 1086 8
imp 424 1087
imp 409 1088
imp 394 1089
imp 1071 1090
all 1091
all 1092
all 1093
all 1094
imp 1095 8
imp 1067 1096
imp 1097 8
imp 1098 8
imp 170 1099
imp 1100 8
imp 1101 8
imp 1053 1102
imp 1103 8
imp 1104 8
imp 924 1105
imp 1106 8
imp 1107 8
all 1108
imp 1109 8
imp 1110 8
all 1111
imp 1112 8
imp 1113 8
all 1114
imp 1115 8
imp 1116 8
all 1117
imp 1118 8
imp 1119 8
all 1120
imp 1121 8
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
imp 1128 8
all 1129
imp 1130 8
imp 1131 8
imp 877 1132
imp 1133 8
imp 873 1134
imp 858 1135
all 1136
all 1137
= 52 209
imp 1139 8
all 1140
imp 1141 8
= 71 209
imp 1143 8
all 1144
imp 1145 8
* 70 42
s 1147
= 91 1148
imp 1149 8
all 1150
imp 1151 8
* 2 1148
+ 1153 89
= 4 1154
imp 1155 8
all 1156
imp 1157 8
imp 1158 8
imp 1152 1159
imp 1160 8
= 71 108
imp 1162 8
all 1163
imp 1164 8
= 91 26
imp 1166 8
all 1167
imp 1168 8
imp 155 1169
imp 1165 1170
all 1171
all 1172
imp 558 1169
imp 1165 1174
all 1175
all 1176
= 52 136
imp 1178 8
all 1179
imp 1180 8
imp 1181 603
imp 1182 8
imp 1183 8
all 1184
imp 1185 8
imp 1186 8
all 1187
imp 1188 8
imp 1189 8
all 1190
imp 1191 8
= 91 108
imp 1193 8
all 1194
imp 1195 8
imp 688 289
imp 1197 8
imp 1198 8
imp 245 1199
imp 1200 8
imp 1201 8
imp 228 1202
imp 1203 8
imp 1204 8
all 1205
imp 1206 8
imp 1207 8
all 1208
imp 1209 8
imp 1210 8
all 1211
imp 1212 8
imp 1213 8
all 1214
imp 1215 8
imp 1216 329
imp 1217 8
imp 1218 8
imp 206 1219
imp 1220 8
imp 1221 8
all 1222
imp 1223 8
imp 1224 8
all 1225
imp 1226 8
imp 191 1227
all 1228
imp 1229 8
imp 186 1230
imp 1231 8
imp 1232 8
imp 170 1233
imp 1234 8
imp 1235 8
all 1236
imp 1237 8
imp 1238 8
all 1239
imp 1240 8
imp 766 289
imp 1242 8
imp 1243 8
imp 245 1244
imp 1245 8
imp 1246 8
imp 228 1247
imp 1248 8
imp 1249 8
all 1250
imp 1251 8
imp 1252 8
all 1253
imp 1254 8
imp 1255 8
all 1256
imp 1257 8
imp 1258 8
all 1259
imp 1260 8
imp 1261 329
imp 1262 8
imp 1263 8
imp 206 1264
imp 1265 8
imp 1266 8
all 1267
imp 1268 8
imp 1269 8
all 1270
imp 1271 8
imp 191 1272
all 1273
imp 1274 8
imp 186 1275
imp 1276 8
imp 1277 8
imp 170 1278
imp 1279 8
imp 1280 8
all 1281
imp 1282 8
imp 1283 8
all 1284
imp 1285 8
imp 1286 8
imp 1241 1287
imp 1288 8
imp 1289 8
all 1290
imp 1291 8
imp 1196 1292
all 1293
imp 1294 8
imp 1192 1295
imp 1296 8
imp 1297 8
imp 1177 1298
imp 1299 8
imp 1300 8
imp 1173 1301
imp 1302 8
imp 1303 8
all 1304
imp 1305 8
imp 1306 8
all 1307
imp 1308 8
imp 1309 8
all 1310
imp 1311 8
imp 1312 8
all 1313
imp 1314 8
imp 1161 1315
imp 594 1316
imp 531 1317
imp 1146 1318
imp 1142 1319
imp 1138 1320
all 1321
all 1322
all 1323
all 1324
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
imp 854 1336"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n5
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n6
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n11
s 22
+ 23 2
v n14
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
v n4
s 42
+ 43 2
v n18
= 44 45
imp 46 8
all 47
imp 48 8
v n3
s 50
+ 51 2
* 43 22
s 53
= 52 54
imp 55 8
all 56
imp 57 8
v n12
* 2 54
+ 60 50
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
v n2
s 69
+ 70 2
v n9
* 43 72
s 73
= 71 74
imp 75 8
all 76
imp 77 8
v n10
* 2 74
+ 80 69
= 79 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 78 86
imp 87 8
v n1
s 89
+ 90 2
s 43
* 92 72
s 93
= 91 94
imp 95 8
all 96
imp 97 8
* 2 94
+ 99 89
= 79 100
imp 101 8
all 102
imp 103 8
imp 104 8
imp 98 105
imp 106 8
v n16
s 108
= 52 109
imp 110 8
all 111
imp 112 8
v n15
s 114
* 115 89
+ 116 69
= 2 117
imp 118 8
imp 113 119
imp 120 8
imp 107 121
imp 88 122
imp 68 123
imp 49 124
all 125
all 126
all 127
all 128
imp 129 8
imp 41 130
imp 131 8
imp 132 8
imp 21 133
imp 134 8
v n17
= 71 136
imp 137 8
all 138
imp 139 8
* 70 4
s 141
= 91 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 89
= 12 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
* 1 89
s 156
= 3 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 0
= 69 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
s 45
* 171 89
s 172
= 52 173
imp 174 8
all 175
imp 176 8
* 2 173
+ 178 50
= 69 179
imp 180 8
all 181
imp 182 8
imp 183 8
imp 177 184
imp 185 8
v n19
= 91 187
imp 188 8
all 189
imp 190 8
* 51 42
s 192
= 71 193
imp 194 8
all 195
imp 196 8
* 2 193
+ 198 69
= 4 199
imp 200 8
all 201
imp 202 8
imp 203 8
imp 197 204
imp 205 8
v n25
* 22 207
v n7
+ 208 209
s 210
v n29
* 211 212
s 213
= 44 214
imp 215 8
all 216
imp 217 8
v n30
* 2 214
+ 220 42
= 219 221
imp 222 8
all 223
imp 224 8
imp 225 8
imp 218 226
imp 227 8
v n27
* 211 229
s 230
= 52 231
imp 232 8
all 233
imp 234 8
v n28
* 2 231
+ 237 50
= 236 238
imp 239 8
all 240
imp 241 8
imp 242 8
imp 235 243
imp 244 8
s 209
* 246 45
s 247
= 71 248
imp 249 8
all 250
imp 251 8
* 2 248
+ 253 69
= 187 254
imp 255 8
all 256
imp 257 8
imp 258 8
imp 252 259
imp 260 8
+ 69 2
v n23
= 262 263
imp 264 8
all 265
imp 266 8
+ 89 2
v n22
= 268 269
imp 267 270
+ 263 2
= 272 69
imp 273 8
all 274
imp 275 8
= 2 0
imp 276 277
imp 278 8
imp 271 279
imp 280 8
* 50 89
* 69 2
+ 282 283
= 42 284
imp 285 8
imp 281 286
imp 287 8
imp 288 8
imp 261 289
imp 290 8
imp 291 8
imp 245 292
imp 293 8
imp 294 8
imp 228 295
imp 296 8
imp 297 8
all 298
imp 299 8
imp 300 8
all 301
imp 302 8
imp 303 8
all 304
imp 305 8
imp 306 8
all 307
imp 308 8
+ 69 89
s 310
+ 311 2
s 51
* 313 42
s 314
= 312 315
imp 316 8
all 317
imp 318 8
* 2 315
+ 320 310
= 4 321
imp 322 8
all 323
imp 324 8
imp 325 8
imp 319 326
imp 327 8
imp 328 8
imp 309 329
imp 330 8
imp 331 8
imp 206 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 191 340
all 341
imp 342 8
imp 186 343
imp 344 8
imp 345 8
imp 170 346
imp 347 8
imp 348 8
all 349
imp 350 8
imp 351 8
all 352
imp 353 8
imp 155 354
imp 140 355
all 356
all 357
s 72
+ 359 2
s 116
= 360 361
imp 362 8
all 363
imp 364 8
* 2 361
+ 366 72
= 69 367
imp 368 8
all 369
imp 370 8
imp 371 8
imp 365 372
imp 373 8
= 44 187
imp 375 8
all 376
imp 377 8
* 43 209
s 379
= 52 380
imp 381 8
all 382
imp 383 8
v n8
* 2 380
+ 386 50
= 385 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 384 392
imp 393 8
* 43 4
s 395
= 71 396
imp 397 8
all 398
imp 399 8
* 2 396
+ 401 69
= 12 402
imp 403 8
all 404
imp 405 8
imp 406 8
imp 400 407
imp 408 8
* 92 4
s 410
= 91 411
imp 412 8
all 413
imp 414 8
* 2 411
+ 416 89
= 12 417
imp 418 8
all 419
imp 420 8
imp 421 8
imp 415 422
imp 423 8
* 45 136
* 425 108
s 426
= 52 427
imp 428 8
all 429
imp 430 8
* 136 108
* 432 114
s 433
* 434 89
+ 435 69
= 2 436
imp 437 8
imp 431 438
imp 439 8
imp 424 440
imp 409 441
imp 394 442
imp 378 443
all 444
all 445
all 446
all 447
imp 448 8
imp 374 449
imp 450 8
imp 451 8
imp 170 452
imp 453 8
imp 454 8
imp 358 455
imp 456 8
imp 457 8
imp 135 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
s 79
+ 485 2
= 486 28
imp 487 8
all 488
imp 489 8
+ 33 79
= 12 491
imp 492 8
all 493
imp 494 8
imp 495 8
imp 490 496
imp 497 8
imp 498 130
imp 499 8
imp 500 8
imp 21 501
imp 502 8
imp 503 458
imp 504 8
imp 505 8
all 506
imp 507 8
imp 508 8
all 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 8
all 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
= 69 89
imp 530 8
= 71 59
imp 532 8
all 533
imp 534 8
= 91 485
imp 536 8
all 537
imp 538 8
imp 155 539
imp 535 540
all 541
all 542
* 70 50
s 544
= 91 545
imp 546 8
all 547
imp 548 8
* 2 545
+ 550 89
= 42 551
imp 552 8
all 553
imp 554 8
imp 555 8
imp 549 556
imp 557 8
imp 558 539
imp 535 559
all 560
all 561
v n13
= 52 563
imp 564 8
all 565
imp 566 8
* 51 12
s 568
= 71 569
imp 570 8
all 571
imp 572 8
* 2 569
+ 574 69
= 209 575
imp 576 8
all 577
imp 578 8
imp 579 8
imp 573 580
imp 581 8
= 91 193
imp 583 8
all 584
imp 585 8
+ 198 89
= 4 587
imp 588 8
all 589
imp 590 8
imp 591 8
imp 586 592
imp 593 8
= 89 2
imp 595 8
imp 596 8
imp 594 597
imp 598 8
imp 599 8
imp 582 600
imp 601 8
imp 602 8
imp 567 603
imp 604 8
imp 605 8
all 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
= 91 59
imp 615 8
all 616
imp 617 8
* 26 89
s 619
= 52 620
imp 621 8
all 622
imp 623 8
* 2 620
+ 625 50
= 69 626
imp 627 8
all 628
imp 629 8
imp 630 8
imp 624 631
imp 632 8
= 91 114
imp 634 8
all 635
imp 636 8
v n21
* 22 638
+ 639 209
s 640
* 641 207
s 642
= 44 643
imp 644 8
all 645
imp 646 8
v n26
* 2 643
+ 649 42
= 648 650
imp 651 8
all 652
imp 653 8
imp 654 8
imp 647 655
imp 656 8
* 641 263
s 658
= 52 659
imp 660 8
all 661
imp 662 8
v n24
* 2 659
+ 665 50
= 664 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 663 671
imp 672 8
* 246 25
s 674
= 71 675
imp 676 8
all 677
imp 678 8
* 2 675
+ 680 69
= 114 681
imp 682 8
all 683
imp 684 8
imp 685 8
imp 679 686
imp 687 8
= 262 187
imp 689 8
all 690
imp 691 8
= 268 45
imp 692 693
+ 187 2
= 695 69
imp 696 8
all 697
imp 698 8
imp 699 277
imp 700 8
imp 694 701
imp 702 8
imp 703 286
imp 704 8
imp 705 8
imp 688 706
imp 707 8
imp 708 8
imp 673 709
imp 710 8
imp 711 8
imp 657 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 329
imp 727 8
imp 728 8
imp 206 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 8
all 735
imp 736 8
imp 637 737
all 738
imp 739 8
imp 633 740
imp 741 8
imp 742 8
imp 170 743
imp 744 8
imp 745 8
all 746
imp 747 8
imp 748 8
all 749
imp 750 8
* 246 59
s 752
= 71 753
imp 754 8
all 755
imp 756 8
* 2 753
+ 758 69
= 563 759
imp 760 8
all 761
imp 762 8
imp 763 8
imp 757 764
imp 765 8
imp 766 706
imp 767 8
imp 768 8
imp 673 769
imp 770 8
imp 771 8
imp 657 772
imp 773 8
imp 774 8
all 775
imp 776 8
imp 777 8
all 778
imp 779 8
imp 780 8
all 781
imp 782 8
imp 783 8
all 784
imp 785 8
imp 786 329
imp 787 8
imp 788 8
imp 206 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 794 8
all 795
imp 796 8
imp 637 797
all 798
imp 799 8
imp 633 800
imp 801 8
imp 802 8
imp 170 803
imp 804 8
imp 805 8
all 806
imp 807 8
imp 808 8
all 809
imp 810 8
imp 811 8
imp 751 812
imp 813 8
imp 814 8
all 815
imp 816 8
imp 618 817
all 818
imp 819 8
imp 614 820
imp 821 8
imp 822 8
imp 562 823
imp 824 8
imp 825 8
imp 543 826
imp 827 8
imp 828 8
all 829
imp 830 8
imp 831 8
all 832
imp 833 8
imp 834 8
all 835
imp 836 8
imp 837 8
all 838
imp 839 8
imp 531 840
imp 529 841
imp 484 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
imp 854 843
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
= 71 72
imp 867 8
all 868
imp 869 8
* 70 12
s 871
= 91 872
imp 873 8
all 874
imp 875 8
* 2 872
+ 877 89
= 209 878
imp 879 8
all 880
imp 881 8
imp 882 8
imp 876 883
imp 884 8
= 91 385
imp 886 8
all 887
imp 888 8
v n20
s 890
* 891 4
s 892
= 486 893
imp 894 8
all 895
imp 896 8
* 2 893
+ 898 79
= 12 899
imp 900 8
all 901
imp 902 8
imp 903 8
imp 897 904
imp 905 8
= 44 664
imp 907 8
all 908
imp 909 8
s 269
= 52 911
imp 912 8
all 913
imp 914 8
s 638
* 916 89
+ 917 69
= 2 918
imp 919 8
imp 915 920
imp 921 8
imp 107 922
imp 88 923
imp 68 924
imp 910 925
all 926
all 927
all 928
all 929
imp 930 8
imp 906 931
imp 932 8
imp 933 8
imp 21 934
imp 935 8
= 71 263
imp 937 8
all 938
imp 939 8
s 664
* 941 89
s 942
= 52 943
imp 944 8
all 945
imp 946 8
* 2 943
+ 948 50
= 69 949
imp 950 8
all 951
imp 952 8
imp 953 8
imp 947 954
imp 955 8
= 91 207
imp 957 8
all 958
imp 959 8
v n31
* 22 961
+ 962 209
s 963
v n35
* 964 965
s 966
= 44 967
imp 968 8
all 969
imp 970 8
v n36
* 2 967
+ 973 42
= 972 974
imp 975 8
all 976
imp 977 8
imp 978 8
imp 971 979
imp 980 8
v n33
* 964 982
s 983
= 52 984
imp 985 8
all 986
imp 987 8
v n34
* 2 984
+ 990 50
= 989 991
imp 992 8
all 993
imp 994 8
imp 995 8
imp 988 996
imp 997 8
= 262 212
imp 999 8
all 1000
imp 1001 8
= 268 236
imp 1002 1003
+ 212 2
= 1005 69
imp 1006 8
all 1007
imp 1008 8
imp 1009 277
imp 1010 8
imp 1004 1011
imp 1012 8
imp 1013 286
imp 1014 8
imp 1015 8
imp 261 1016
imp 1017 8
imp 1018 8
imp 998 1019
imp 1020 8
imp 1021 8
imp 981 1022
imp 1023 8
imp 1024 8
all 1025
imp 1026 8
imp 1027 8
all 1028
imp 1029 8
imp 1030 8
all 1031
imp 1032 8
imp 1033 8
all 1034
imp 1035 8
imp 1036 329
imp 1037 8
imp 1038 8
imp 206 1039
imp 1040 8
imp 1041 8
all 1042
imp 1043 8
imp 1044 8
all 1045
imp 1046 8
imp 960 1047
all 1048
imp 1049 8
imp 956 1050
imp 1051 8
imp 1052 8
imp 170 1053
imp 1054 8
imp 1055 8
all 1056
imp 1057 8
imp 1058 8
all 1059
imp 1060 8
imp 155 1061
imp 940 1062
all 1063
all 1064
s 917
= 360 1066
imp 1067 8
all 1068
imp 1069 8
* 2 1066
+ 1071 72
= 69 1072
imp 1073 8
all 1074
imp 1075 8
imp 1076 8
imp 1070 1077
imp 1078 8
= 44 207
imp 1080 8
all 1081
imp 1082 8
* 664 263
* 1084 269
s 1085
= 52 1086
imp 1087 8
all 1088
imp 1089 8
* 263 269
* 1091 638
s 1092
* 1093 89
+ 1094 69
= 2 1095
imp 1096 8
imp 1090 1097
imp 1098 8
imp 424 1099
imp 409 1100
imp 394 1101
imp 1083 1102
all 1103
all 1104
all 1105
all 1106
imp 1107 8
imp 1079 1108
imp 1109 8
imp 1110 8
imp 170 1111
imp 1112 8
imp 1113 8
imp 1065 1114
imp 1115 8
imp 1116 8
imp 936 1117
imp 1118 8
imp 1119 8
all 1120
imp 1121 8
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
imp 1128 8
all 1129
imp 1130 8
imp 1131 8
all 1132
imp 1133 8
imp 1134 8
all 1135
imp 1136 8
imp 1137 8
all 1138
imp 1139 8
imp 1140 8
all 1141
imp 1142 8
imp 1143 8
imp 889 1144
imp 1145 8
imp 885 1146
imp 870 1147
all 1148
all 1149
= 52 209
imp 1151 8
all 1152
imp 1153 8
= 71 209
imp 1155 8
all 1156
imp 1157 8
* 70 42
s 1159
= 91 1160
imp 1161 8
all 1162
imp 1163 8
* 2 1160
+ 1165 89
= 4 1166
imp 1167 8
all 1168
imp 1169 8
imp 1170 8
imp 1164 1171
imp 1172 8
= 71 108
imp 1174 8
all 1175
imp 1176 8
= 91 26
imp 1178 8
all 1179
imp 1180 8
imp 155 1181
imp 1177 1182
all 1183
all 1184
imp 558 1181
imp 1177 1186
all 1187
all 1188
= 52 136
imp 1190 8
all 1191
imp 1192 8
imp 1193 603
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
imp 1198 8
all 1199
imp 1200 8
imp 1201 8
all 1202
imp 1203 8
= 91 108
imp 1205 8
all 1206
imp 1207 8
imp 688 289
imp 1209 8
imp 1210 8
imp 245 1211
imp 1212 8
imp 1213 8
imp 228 1214
imp 1215 8
imp 1216 8
all 1217
imp 1218 8
imp 1219 8
all 1220
imp 1221 8
imp 1222 8
all 1223
imp 1224 8
imp 1225 8
all 1226
imp 1227 8
imp 1228 329
imp 1229 8
imp 1230 8
imp 206 1231
imp 1232 8
imp 1233 8
all 1234
imp 1235 8
imp 1236 8
all 1237
imp 1238 8
imp 191 1239
all 1240
imp 1241 8
imp 186 1242
imp 1243 8
imp 1244 8
imp 170 1245
imp 1246 8
imp 1247 8
all 1248
imp 1249 8
imp 1250 8
all 1251
imp 1252 8
imp 766 289
imp 1254 8
imp 1255 8
imp 245 1256
imp 1257 8
imp 1258 8
imp 228 1259
imp 1260 8
imp 1261 8
all 1262
imp 1263 8
imp 1264 8
all 1265
imp 1266 8
imp 1267 8
all 1268
imp 1269 8
imp 1270 8
all 1271
imp 1272 8
imp 1273 329
imp 1274 8
imp 1275 8
imp 206 1276
imp 1277 8
imp 1278 8
all 1279
imp 1280 8
imp 1281 8
all 1282
imp 1283 8
imp 191 1284
all 1285
imp 1286 8
imp 186 1287
imp 1288 8
imp 1289 8
imp 170 1290
imp 1291 8
imp 1292 8
all 1293
imp 1294 8
imp 1295 8
all 1296
imp 1297 8
imp 1298 8
imp 1253 1299
imp 1300 8
imp 1301 8
all 1302
imp 1303 8
imp 1208 1304
all 1305
imp 1306 8
imp 1204 1307
imp 1308 8
imp 1309 8
imp 1189 1310
imp 1311 8
imp 1312 8
imp 1185 1313
imp 1314 8
imp 1315 8
all 1316
imp 1317 8
imp 1318 8
all 1319
imp 1320 8
imp 1321 8
all 1322
imp 1323 8
imp 1324 8
all 1325
imp 1326 8
imp 1173 1327
imp 594 1328
imp 531 1329
imp 1158 1330
imp 1154 1331
imp 1150 1332
imp 854 1333
all 1334
all 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
= 71 79
imp 1350 8
all 1351
imp 1352 8
* 70 209
s 1354
= 91 1355
imp 1356 8
all 1357
imp 1358 8
* 2 1355
+ 1360 89
= 385 1361
imp 1362 8
all 1363
imp 1364 8
imp 1365 8
imp 1359 1366
imp 1367 8
= 91 72
imp 1369 8
all 1370
imp 1371 8
* 916 4
s 1373
= 486 1374
imp 1375 8
all 1376
imp 1377 8
* 2 1374
+ 1379 79
= 12 1380
imp 1381 8
all 1382
imp 1383 8
imp 1384 8
imp 1378 1385
imp 1386 8
s 263
= 52 1388
imp 1389 8
all 1390
imp 1391 8
* 911 89
+ 1393 69
= 2 1394
imp 1395 8
imp 1392 1396
imp 1397 8
imp 107 1398
imp 88 1399
imp 68 1400
imp 1083 1401
all 1402
all 1403
all 1404
all 1405
imp 1406 8
imp 1387 1407
imp 1408 8
imp 1409 8
imp 21 1410
imp 1411 8
= 71 664
imp 1413 8
all 1414
imp 1415 8
s 207
* 1417 89
s 1418
= 52 1419
imp 1420 8
all 1421
imp 1422 8
* 2 1419
+ 1424 50
= 69 1425
imp 1426 8
all 1427
imp 1428 8
imp 1429 8
imp 1423 1430
imp 1431 8
= 91 648
imp 1433 8
all 1434
imp 1435 8
v n32
* 22 1437
+ 1438 209
s 1439
* 1440 972
s 1441
= 44 1442
imp 1443 8
all 1444
imp 1445 8
v n37
* 2 1442
+ 1448 42
= 1447 1449
imp 1450 8
all 1451
imp 1452 8
imp 1453 8
imp 1446 1454
imp 1455 8
* 1440 989
s 1457
= 52 1458
imp 1459 8
all 1460
imp 1461 8
* 2 1458
+ 1463 50
= 965 1464
imp 1465 8
all 1466
imp 1467 8
imp 1468 8
imp 1462 1469
imp 1470 8
= 262 219
imp 1472 8
all 1473
imp 1474 8
= 268 212
imp 1475 1476
+ 219 2
= 1478 69
imp 1479 8
all 1480
imp 1481 8
imp 1482 277
imp 1483 8
imp 1477 1484
imp 1485 8
imp 1486 286
imp 1487 8
imp 1488 8
imp 261 1489
imp 1490 8
imp 1491 8
imp 1471 1492
imp 1493 8
imp 1494 8
imp 1456 1495
imp 1496 8
imp 1497 8
all 1498
imp 1499 8
imp 1500 8
all 1501
imp 1502 8
imp 1503 8
all 1504
imp 1505 8
imp 1506 8
all 1507
imp 1508 8
imp 1509 329
imp 1510 8
imp 1511 8
imp 206 1512
imp 1513 8
imp 1514 8
all 1515
imp 1516 8
imp 1517 8
all 1518
imp 1519 8
imp 1436 1520
all 1521
imp 1522 8
imp 1432 1523
imp 1524 8
imp 1525 8
imp 170 1526
imp 1527 8
imp 1528 8
all 1529
imp 1530 8
imp 1531 8
all 1532
imp 1533 8
imp 155 1534
imp 1416 1535
all 1536
all 1537
s 1393
= 360 1539
imp 1540 8
all 1541
imp 1542 8
* 2 1539
+ 1544 72
= 69 1545
imp 1546 8
all 1547
imp 1548 8
imp 1549 8
imp 1543 1550
imp 1551 8
= 44 648
imp 1553 8
all 1554
imp 1555 8
* 207 664
* 1557 263
s 1558
= 52 1559
imp 1560 8
all 1561
imp 1562 8
* 1086 89
+ 1564 69
= 2 1565
imp 1566 8
imp 1563 1567
imp 1568 8
imp 424 1569
imp 409 1570
imp 394 1571
imp 1556 1572
all 1573
all 1574
all 1575
all 1576
imp 1577 8
imp 1552 1578
imp 1579 8
imp 1580 8
imp 170 1581
imp 1582 8
imp 1583 8
imp 1538 1584
imp 1585 8
imp 1586 8
imp 1412 1587
imp 1588 8
imp 1589 8
all 1590
imp 1591 8
imp 1592 8
all 1593
imp 1594 8
imp 1595 8
all 1596
imp 1597 8
imp 1598 8
all 1599
imp 1600 8
imp 1601 8
all 1602
imp 1603 8
imp 1604 8
all 1605
imp 1606 8
imp 1607 8
all 1608
imp 1609 8
imp 1610 8
all 1611
imp 1612 8
imp 1613 8
imp 1372 1614
imp 1615 8
imp 1368 1616
imp 1353 1617
all 1618
all 1619
= 44 385
imp 1621 8
all 1622
imp 1623 8
= 52 385
imp 1625 8
all 1626
imp 1627 8
= 50 69
imp 1629 8
= 91 396
imp 1631 8
all 1632
imp 1633 8
+ 401 89
= 12 1635
imp 1636 8
all 1637
imp 1638 8
imp 1639 8
imp 1634 1640
imp 1641 8
* 51 4
s 1643
= 91 1644
imp 1645 8
all 1646
imp 1647 8
* 2 1644
+ 1649 89
= 12 1650
imp 1651 8
all 1652
imp 1653 8
imp 1654 8
imp 1648 1655
imp 1656 8
= 91 115
imp 1658 8
all 1659
imp 1660 8
imp 155 1661
imp 140 1662
all 1663
all 1664
imp 558 1661
imp 140 1666
all 1667
all 1668
= 52 45
imp 1670 8
all 1671
imp 1672 8
imp 1673 603
imp 1674 8
imp 1675 8
all 1676
imp 1677 8
imp 1678 8
all 1679
imp 1680 8
imp 1681 8
all 1682
imp 1683 8
= 91 136
imp 1685 8
all 1686
imp 1687 8
s 187
* 1689 89
s 1690
= 52 1691
imp 1692 8
all 1693
imp 1694 8
* 2 1691
+ 1696 50
= 69 1697
imp 1698 8
all 1699
imp 1700 8
imp 1701 8
imp 1695 1702
imp 1703 8
= 91 890
imp 1705 8
all 1706
imp 1707 8
* 22 648
+ 1709 209
s 1710
* 1711 219
s 1712
= 44 1713
imp 1714 8
all 1715
imp 1716 8
* 2 1713
+ 1718 42
= 961 1719
imp 1720 8
all 1721
imp 1722 8
imp 1723 8
imp 1717 1724
imp 1725 8
* 1711 236
s 1727
= 52 1728
imp 1729 8
all 1730
imp 1731 8
* 2 1728
+ 1733 50
= 212 1734
imp 1735 8
all 1736
imp 1737 8
imp 1738 8
imp 1732 1739
imp 1740 8
= 262 664
imp 1742 8
all 1743
imp 1744 8
= 268 263
imp 1745 1746
+ 664 2
= 1748 69
imp 1749 8
all 1750
imp 1751 8
imp 1752 277
imp 1753 8
imp 1747 1754
imp 1755 8
imp 1756 286
imp 1757 8
imp 1758 8
imp 688 1759
imp 1760 8
imp 1761 8
imp 1741 1762
imp 1763 8
imp 1764 8
imp 1726 1765
imp 1766 8
imp 1767 8
all 1768
imp 1769 8
imp 1770 8
all 1771
imp 1772 8
imp 1773 8
all 1774
imp 1775 8
imp 1776 8
all 1777
imp 1778 8
imp 1779 329
imp 1780 8
imp 1781 8
imp 206 1782
imp 1783 8
imp 1784 8
all 1785
imp 1786 8
imp 1787 8
all 1788
imp 1789 8
imp 1708 1790
all 1791
imp 1792 8
imp 1704 1793
imp 1794 8
imp 1795 8
imp 170 1796
imp 1797 8
imp 1798 8
all 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
imp 766 1759
imp 1805 8
imp 1806 8
imp 1741 1807
imp 1808 8
imp 1809 8
imp 1726 1810
imp 1811 8
imp 1812 8
all 1813
imp 1814 8
imp 1815 8
all 1816
imp 1817 8
imp 1818 8
all 1819
imp 1820 8
imp 1821 8
all 1822
imp 1823 8
imp 1824 329
imp 1825 8
imp 1826 8
imp 206 1827
imp 1828 8
imp 1829 8
all 1830
imp 1831 8
imp 1832 8
all 1833
imp 1834 8
imp 1708 1835
all 1836
imp 1837 8
imp 1704 1838
imp 1839 8
imp 1840 8
imp 170 1841
imp 1842 8
imp 1843 8
all 1844
imp 1845 8
imp 1846 8
all 1847
imp 1848 8
imp 1849 8
imp 1804 1850
imp 1851 8
imp 1852 8
all 1853
imp 1854 8
imp 1688 1855
all 1856
imp 1857 8
imp 1684 1858
imp 1859 8
imp 1860 8
imp 1669 1861
imp 1862 8
imp 1863 8
imp 1665 1864
imp 1865 8
imp 1866 8
all 1867
imp 1868 8
imp 1869 8
all 1870
imp 1871 8
imp 1872 8
all 1873
imp 1874 8
imp 1875 8
all 1876
imp 1877 8
imp 1657 1878
imp 1642 1879
imp 1630 1880
imp 1628 1881
imp 1624 1882
imp 1620 1883
imp 854 1884
= 71 22
imp 1886 8
all 1887
imp 1888 8
* 70 385
s 1890
= 91 1891
imp 1892 8
all 1893
imp 1894 8
* 2 1891
+ 1896 89
= 72 1897
imp 1898 8
all 1899
imp 1900 8
imp 1901 8
imp 1895 1902
imp 1903 8
= 91 79
imp 1905 8
all 1906
imp 1907 8
* 911 4
s 1909
= 486 1910
imp 1911 8
all 1912
imp 1913 8
* 2 1910
+ 1915 79
= 12 1916
imp 1917 8
all 1918
imp 1919 8
imp 1920 8
imp 1914 1921
imp 1922 8
= 52 941
imp 1924 8
all 1925
imp 1926 8
* 1388 89
+ 1928 69
= 2 1929
imp 1930 8
imp 1927 1931
imp 1932 8
imp 107 1933
imp 88 1934
imp 68 1935
imp 1556 1936
all 1937
all 1938
all 1939
all 1940
imp 1941 8
imp 1923 1942
imp 1943 8
imp 1944 8
imp 21 1945
imp 1946 8
= 71 207
imp 1948 8
all 1949
imp 1950 8
s 648
* 1952 89
s 1953
= 52 1954
imp 1955 8
all 1956
imp 1957 8
* 2 1954
+ 1959 50
= 69 1960
imp 1961 8
all 1962
imp 1963 8
imp 1964 8
imp 1958 1965
imp 1966 8
= 91 229
imp 1968 8
all 1969
imp 1970 8
* 22 982
+ 1972 209
s 1973
* 1974 1447
s 1975
= 44 1976
imp 1977 8
all 1978
imp 1979 8
v n38
* 2 1976
+ 1982 42
= 1981 1983
imp 1984 8
all 1985
imp 1986 8
imp 1987 8
imp 1980 1988
imp 1989 8
* 1974 965
s 1991
= 52 1992
imp 1993 8
all 1994
imp 1995 8
* 2 1992
+ 1997 50
= 972 1998
imp 1999 8
all 2000
imp 2001 8
imp 2002 8
imp 1996 2003
imp 2004 8
= 262 961
imp 2006 8
all 2007
imp 2008 8
= 268 219
imp 2009 2010
+ 961 2
= 2012 69
imp 2013 8
all 2014
imp 2015 8
imp 2016 277
imp 2017 8
imp 2011 2018
imp 2019 8
imp 2020 286
imp 2021 8
imp 2022 8
imp 261 2023
imp 2024 8
imp 2025 8
imp 2005 2026
imp 2027 8
imp 2028 8
imp 1990 2029
imp 2030 8
imp 2031 8
all 2032
imp 2033 8
imp 2034 8
all 2035
imp 2036 8
imp 2037 8
all 2038
imp 2039 8
imp 2040 8
all 2041
imp 2042 8
imp 2043 329
imp 2044 8
imp 2045 8
imp 206 2046
imp 2047 8
imp 2048 8
all 2049
imp 2050 8
imp 2051 8
all 2052
imp 2053 8
imp 1971 2054
all 2055
imp 2056 8
imp 1967 2057
imp 2058 8
imp 2059 8
imp 170 2060
imp 2061 8
imp 2062 8
all 2063
imp 2064 8
imp 2065 8
all 2066
imp 2067 8
imp 155 2068
imp 1951 2069
all 2070
all 2071
s 1928
= 360 2073
imp 2074 8
all 2075
imp 2076 8
* 2 2073
+ 2078 72
= 69 2079
imp 2080 8
all 2081
imp 2082 8
imp 2083 8
imp 2077 2084
imp 2085 8
= 44 229
imp 2087 8
all 2088
imp 2089 8
* 648 207
* 2091 664
s 2092
= 52 2093
imp 2094 8
all 2095
imp 2096 8
* 1559 89
+ 2098 69
= 2 2099
imp 2100 8
imp 2097 2101
imp 2102 8
imp 424 2103
imp 409 2104
imp 394 2105
imp 2090 2106
all 2107
all 2108
all 2109
all 2110
imp 2111 8
imp 2086 2112
imp 2113 8
imp 2114 8
imp 170 2115
imp 2116 8
imp 2117 8
imp 2072 2118
imp 2119 8
imp 2120 8
imp 1947 2121
imp 2122 8
imp 2123 8
all 2124
imp 2125 8
imp 2126 8
all 2127
imp 2128 8
imp 2129 8
all 2130
imp 2131 8
imp 2132 8
all 2133
imp 2134 8
imp 2135 8
all 2136
imp 2137 8
imp 2138 8
all 2139
imp 2140 8
imp 2141 8
all 2142
imp 2143 8
imp 2144 8
all 2145
imp 2146 8
imp 2147 8
imp 1908 2148
imp 2149 8
imp 1904 2150
imp 1889 2151
all 2152
all 2153
s 4
+ 2155 2
= 2156 72
imp 2157 8
all 2158
imp 2159 8
= 42 89
imp 2161 8
* 2155 12
s 2163
= 91 2164
imp 2165 8
all 2166
imp 2167 8
* 2 2164
+ 2169 89
= 209 2170
imp 2171 8
all 2172
imp 2173 8
imp 2174 8
imp 2168 2175
imp 2176 8
= 71 45
imp 2178 8
all 2179
imp 2180 8
= 91 109
imp 2182 8
all 2183
imp 2184 8
imp 155 2185
imp 2181 2186
all 2187
all 2188
imp 558 2185
imp 2181 2190
all 2191
all 2192
= 52 187
imp 2194 8
all 2195
imp 2196 8
imp 2197 603
imp 2198 8
imp 2199 8
all 2200
imp 2201 8
imp 2202 8
all 2203
imp 2204 8
imp 2205 8
all 2206
imp 2207 8
= 91 45
imp 2209 8
all 2210
imp 2211 8
* 891 89
s 2213
= 52 2214
imp 2215 8
all 2216
imp 2217 8
* 2 2214
+ 2219 50
= 69 2220
imp 2221 8
all 2222
imp 2223 8
imp 2224 8
imp 2218 2225
imp 2226 8
= 91 638
imp 2228 8
all 2229
imp 2230 8
* 22 229
+ 2232 209
s 2233
* 2234 961
s 2235
= 44 2236
imp 2237 8
all 2238
imp 2239 8
* 2 2236
+ 2241 42
= 1437 2242
imp 2243 8
all 2244
imp 2245 8
imp 2246 8
imp 2240 2247
imp 2248 8
* 2234 212
s 2250
= 52 2251
imp 2252 8
all 2253
imp 2254 8
* 2 2251
+ 2256 50
= 219 2257
imp 2258 8
all 2259
imp 2260 8
imp 2261 8
imp 2255 2262
imp 2263 8
= 262 207
imp 2265 8
all 2266
imp 2267 8
= 268 664
imp 2268 2269
+ 207 2
= 2271 69
imp 2272 8
all 2273
imp 2274 8
imp 2275 277
imp 2276 8
imp 2270 2277
imp 2278 8
imp 2279 286
imp 2280 8
imp 2281 8
imp 688 2282
imp 2283 8
imp 2284 8
imp 2264 2285
imp 2286 8
imp 2287 8
imp 2249 2288
imp 2289 8
imp 2290 8
all 2291
imp 2292 8
imp 2293 8
all 2294
imp 2295 8
imp 2296 8
all 2297
imp 2298 8
imp 2299 8
all 2300
imp 2301 8
imp 2302 329
imp 2303 8
imp 2304 8
imp 206 2305
imp 2306 8
imp 2307 8
all 2308
imp 2309 8
imp 2310 8
all 2311
imp 2312 8
imp 2231 2313
all 2314
imp 2315 8
imp 2227 2316
imp 2317 8
imp 2318 8
imp 170 2319
imp 2320 8
imp 2321 8
all 2322
imp 2323 8
imp 2324 8
all 2325
imp 2326 8
imp 766 2282
imp 2328 8
imp 2329 8
imp 2264 2330
imp 2331 8
imp 2332 8
imp 2249 2333
imp 2334 8
imp 2335 8
all 2336
imp 2337 8
imp 2338 8
all 2339
imp 2340 8
imp 2341 8
all 2342
imp 2343 8
imp 2344 8
all 2345
imp 2346 8
imp 2347 329
imp 2348 8
imp 2349 8
imp 206 2350
imp 2351 8
imp 2352 8
all 2353
imp 2354 8
imp 2355 8
all 2356
imp 2357 8
imp 2231 2358
all 2359
imp 2360 8
imp 2227 2361
imp 2362 8
imp 2363 8
imp 170 2364
imp 2365 8
imp 2366 8
all 2367
imp 2368 8
imp 2369 8
all 2370
imp 2371 8
imp 2372 8
imp 2327 2373
imp 2374 8
imp 2375 8
all 2376
imp 2377 8
imp 2212 2378
all 2379
imp 2380 8
imp 2208 2381
imp 2382 8
imp 2383 8
imp 2193 2384
imp 2385 8
imp 2386 8
imp 2189 2387
imp 2388 8
imp 2389 8
all 2390
imp 2391 8
imp 2392 8
all 2393
imp 2394 8
imp 2395 8
all 2396
imp 2397 8
imp 2398 8
all 2399
imp 2400 8
imp 885 2401
imp 2177 2402
imp 2162 2403
imp 870 2404
imp 2160 2405
imp 2154 2406
imp 854 2407
all 2408
* 70 72
s 2410
= 91 2411
imp 2412 8
all 2413
imp 2414 8
* 2 2411
+ 2416 89
= 79 2417
imp 2418 8
all 2419
imp 2420 8
imp 2421 8
imp 2415 2422
imp 2423 8
= 91 22
imp 2425 8
all 2426
imp 2427 8
* 1388 4
s 2429
= 486 2430
imp 2431 8
all 2432
imp 2433 8
* 2 2430
+ 2435 79
= 12 2436
imp 2437 8
all 2438
imp 2439 8
imp 2440 8
imp 2434 2441
imp 2442 8
= 52 1417
imp 2444 8
all 2445
imp 2446 8
+ 942 69
= 2 2448
imp 2449 8
imp 2447 2450
imp 2451 8
imp 107 2452
imp 88 2453
imp 68 2454
imp 2090 2455
all 2456
all 2457
all 2458
all 2459
imp 2460 8
imp 2443 2461
imp 2462 8
imp 2463 8
imp 21 2464
imp 2465 8
= 71 648
imp 2467 8
all 2468
imp 2469 8
s 229
* 2471 89
s 2472
= 52 2473
imp 2474 8
all 2475
imp 2476 8
* 2 2473
+ 2478 50
= 69 2479
imp 2480 8
all 2481
imp 2482 8
imp 2483 8
imp 2477 2484
imp 2485 8
= 91 236
imp 2487 8
all 2488
imp 2489 8
* 22 989
+ 2491 209
s 2492
* 2493 1981
s 2494
= 44 2495
imp 2496 8
all 2497
imp 2498 8
v n39
* 2 2495
+ 2501 42
= 2500 2502
imp 2503 8
all 2504
imp 2505 8
imp 2506 8
imp 2499 2507
imp 2508 8
* 2493 972
s 2510
= 52 2511
imp 2512 8
all 2513
imp 2514 8
* 2 2511
+ 2516 50
= 1447 2517
imp 2518 8
all 2519
imp 2520 8
imp 2521 8
imp 2515 2522
imp 2523 8
= 262 1437
imp 2525 8
all 2526
imp 2527 8
= 268 961
imp 2528 2529
+ 1437 2
= 2531 69
imp 2532 8
all 2533
imp 2534 8
imp 2535 277
imp 2536 8
imp 2530 2537
imp 2538 8
imp 2539 286
imp 2540 8
imp 2541 8
imp 261 2542
imp 2543 8
imp 2544 8
imp 2524 2545
imp 2546 8
imp 2547 8
imp 2509 2548
imp 2549 8
imp 2550 8
all 2551
imp 2552 8
imp 2553 8
all 2554
imp 2555 8
imp 2556 8
all 2557
imp 2558 8
imp 2559 8
all 2560
imp 2561 8
imp 2562 329
imp 2563 8
imp 2564 8
imp 206 2565
imp 2566 8
imp 2567 8
all 2568
imp 2569 8
imp 2570 8
all 2571
imp 2572 8
imp 2490 2573
all 2574
imp 2575 8
imp 2486 2576
imp 2577 8
imp 2578 8
imp 170 2579
imp 2580 8
imp 2581 8
all 2582
imp 2583 8
imp 2584 8
all 2585
imp 2586 8
imp 155 2587
imp 2470 2588
all 2589
all 2590
= 360 943
imp 2592 8
all 2593
imp 2594 8
+ 948 72
= 69 2596
imp 2597 8
all 2598
imp 2599 8
imp 2600 8
imp 2595 2601
imp 2602 8
= 44 236
imp 2604 8
all 2605
imp 2606 8
* 229 648
* 2608 207
s 2609
= 52 2610
imp 2611 8
all 2612
imp 2613 8
* 2093 89
+ 2615 69
= 2 2616
imp 2617 8
imp 2614 2618
imp 2619 8
imp 424 2620
imp 409 2621
imp 394 2622
imp 2607 2623
all 2624
all 2625
all 2626
all 2627
imp 2628 8
imp 2603 2629
imp 2630 8
imp 2631 8
imp 170 2632
imp 2633 8
imp 2634 8
imp 2591 2635
imp 2636 8
imp 2637 8
imp 2466 2638
imp 2639 8
imp 2640 8
all 2641
imp 2642 8
imp 2643 8
all 2644
imp 2645 8
imp 2646 8
all 2647
imp 2648 8
imp 2649 8
all 2650
imp 2651 8
imp 2652 8
all 2653
imp 2654 8
imp 2655 8
all 2656
imp 2657 8
imp 2658 8
all 2659
imp 2660 8
imp 2661 8
all 2662
imp 2663 8
imp 2664 8
imp 2428 2665
imp 2666 8
imp 2424 2667
imp 535 2668
all 2669
all 2670
= 52 79
imp 2672 8
all 2673
imp 2674 8
* 51 209
s 2676
= 91 2677
imp 2678 8
all 2679
imp 2680 8
* 2 2677
+ 2682 89
= 385 2683
imp 2684 8
all 2685
imp 2686 8
imp 2687 8
imp 2681 2688
imp 2689 8
= 71 187
imp 2691 8
all 2692
imp 2693 8
s 136
= 91 2695
imp 2696 8
all 2697
imp 2698 8
imp 155 2699
imp 2694 2700
all 2701
all 2702
imp 558 2699
imp 2694 2704
all 2705
all 2706
= 52 890
imp 2708 8
all 2709
imp 2710 8
imp 2711 603
imp 2712 8
imp 2713 8
all 2714
imp 2715 8
imp 2716 8
all 2717
imp 2718 8
imp 2719 8
all 2720
imp 2721 8
= 52 1066
imp 2723 8
all 2724
imp 2725 8
+ 1071 50
= 69 2727
imp 2728 8
all 2729
imp 2730 8
imp 2731 8
imp 2726 2732
imp 2733 8
= 91 269
imp 2735 8
all 2736
imp 2737 8
* 22 236
+ 2739 209
s 2740
* 2741 1437
s 2742
= 44 2743
imp 2744 8
all 2745
imp 2746 8
* 2 2743
+ 2748 42
= 982 2749
imp 2750 8
all 2751
imp 2752 8
imp 2753 8
imp 2747 2754
imp 2755 8
* 2741 219
s 2757
= 52 2758
imp 2759 8
all 2760
imp 2761 8
* 2 2758
+ 2763 50
= 961 2764
imp 2765 8
all 2766
imp 2767 8
imp 2768 8
imp 2762 2769
imp 2770 8
= 262 648
imp 2772 8
all 2773
imp 2774 8
= 268 207
imp 2775 2776
+ 648 2
= 2778 69
imp 2779 8
all 2780
imp 2781 8
imp 2782 277
imp 2783 8
imp 2777 2784
imp 2785 8
imp 2786 286
imp 2787 8
imp 2788 8
imp 688 2789
imp 2790 8
imp 2791 8
imp 2771 2792
imp 2793 8
imp 2794 8
imp 2756 2795
imp 2796 8
imp 2797 8
all 2798
imp 2799 8
imp 2800 8
all 2801
imp 2802 8
imp 2803 8
all 2804
imp 2805 8
imp 2806 8
all 2807
imp 2808 8
imp 2809 329
imp 2810 8
imp 2811 8
imp 206 2812
imp 2813 8
imp 2814 8
all 2815
imp 2816 8
imp 2817 8
all 2818
imp 2819 8
imp 2738 2820
all 2821
imp 2822 8
imp 2734 2823
imp 2824 8
imp 2825 8
imp 170 2826
imp 2827 8
imp 2828 8
all 2829
imp 2830 8
imp 2831 8
all 2832
imp 2833 8
imp 766 2789
imp 2835 8
imp 2836 8
imp 2771 2837
imp 2838 8
imp 2839 8
imp 2756 2840
imp 2841 8
imp 2842 8
all 2843
imp 2844 8
imp 2845 8
all 2846
imp 2847 8
imp 2848 8
all 2849
imp 2850 8
imp 2851 8
all 2852
imp 2853 8
imp 2854 329
imp 2855 8
imp 2856 8
imp 206 2857
imp 2858 8
imp 2859 8
all 2860
imp 2861 8
imp 2862 8
all 2863
imp 2864 8
imp 2738 2865
all 2866
imp 2867 8
imp 2734 2868
imp 2869 8
imp 2870 8
imp 170 2871
imp 2872 8
imp 2873 8
all 2874
imp 2875 8
imp 2876 8
all 2877
imp 2878 8
imp 2879 8
imp 2834 2880
imp 2881 8
imp 2882 8
all 2883
imp 2884 8
imp 191 2885
all 2886
imp 2887 8
imp 2722 2888
imp 2889 8
imp 2890 8
imp 2707 2891
imp 2892 8
imp 2893 8
imp 2703 2894
imp 2895 8
imp 2896 8
all 2897
imp 2898 8
imp 2899 8
all 2900
imp 2901 8
imp 2902 8
all 2903
imp 2904 8
imp 2905 8
all 2906
imp 2907 8
imp 1368 2908
imp 2690 2909
imp 531 2910
imp 1353 2911
imp 2675 2912
imp 2671 2913
imp 854 2914
all 2915
all 2916
= 71 563
imp 2918 8
all 2919
imp 2920 8
= 22 878
imp 2922 8
all 2923
imp 2924 8
imp 2925 8
imp 876 2926
imp 2927 8
* 941 4
s 2929
= 486 2930
imp 2931 8
all 2932
imp 2933 8
* 2 2930
+ 2935 79
= 12 2936
imp 2937 8
all 2938
imp 2939 8
imp 2940 8
imp 2934 2941
imp 2942 8
= 52 1952
imp 2944 8
all 2945
imp 2946 8
+ 1418 69
= 2 2948
imp 2949 8
imp 2947 2950
imp 2951 8
imp 107 2952
imp 88 2953
imp 68 2954
imp 2607 2955
all 2956
all 2957
all 2958
all 2959
imp 2960 8
imp 2943 2961
imp 2962 8
imp 2963 8
imp 21 2964
imp 2965 8
= 71 229
imp 2967 8
all 2968
imp 2969 8
s 236
* 2971 89
s 2972
= 52 2973
imp 2974 8
all 2975
imp 2976 8
* 2 2973
+ 2978 50
= 69 2979
imp 2980 8
all 2981
imp 2982 8
imp 2983 8
imp 2977 2984
imp 2985 8
= 91 212
imp 2987 8
all 2988
imp 2989 8
* 22 965
+ 2991 209
s 2992
* 2993 2500
s 2994
= 44 2995
imp 2996 8
all 2997
imp 2998 8
v n40
* 2 2995
+ 3001 42
= 3000 3002
imp 3003 8
all 3004
imp 3005 8
imp 3006 8
imp 2999 3007
imp 3008 8
* 2993 1447
s 3010
= 52 3011
imp 3012 8
all 3013
imp 3014 8
* 2 3011
+ 3016 50
= 1981 3017
imp 3018 8
all 3019
imp 3020 8
imp 3021 8
imp 3015 3022
imp 3023 8
= 262 982
imp 3025 8
all 3026
imp 3027 8
= 268 1437
imp 3028 3029
+ 982 2
= 3031 69
imp 3032 8
all 3033
imp 3034 8
imp 3035 277
imp 3036 8
imp 3030 3037
imp 3038 8
imp 3039 286
imp 3040 8
imp 3041 8
imp 261 3042
imp 3043 8
imp 3044 8
imp 3024 3045
imp 3046 8
imp 3047 8
imp 3009 3048
imp 3049 8
imp 3050 8
all 3051
imp 3052 8
imp 3053 8
all 3054
imp 3055 8
imp 3056 8
all 3057
imp 3058 8
imp 3059 8
all 3060
imp 3061 8
imp 3062 329
imp 3063 8
imp 3064 8
imp 206 3065
imp 3066 8
imp 3067 8
all 3068
imp 3069 8
imp 3070 8
all 3071
imp 3072 8
imp 2990 3073
all 3074
imp 3075 8
imp 2986 3076
imp 3077 8
imp 3078 8
imp 170 3079
imp 3080 8
imp 3081 8
all 3082
imp 3083 8
imp 3084 8
all 3085
imp 3086 8
imp 155 3087
imp 2970 3088
all 3089
all 3090
= 360 1419
imp 3092 8
all 3093
imp 3094 8
+ 1424 72
= 69 3096
imp 3097 8
all 3098
imp 3099 8
imp 3100 8
imp 3095 3101
imp 3102 8
= 44 212
imp 3104 8
all 3105
imp 3106 8
* 236 229
* 3108 648
s 3109
= 52 3110
imp 3111 8
all 3112
imp 3113 8
* 2610 89
+ 3115 69
= 2 3116
imp 3117 8
imp 3114 3118
imp 3119 8
imp 424 3120
imp 409 3121
imp 394 3122
imp 3107 3123
all 3124
all 3125
all 3126
all 3127
imp 3128 8
imp 3103 3129
imp 3130 8
imp 3131 8
imp 170 3132
imp 3133 8
imp 3134 8
imp 3091 3135
imp 3136 8
imp 3137 8
imp 2966 3138
imp 3139 8
imp 3140 8
all 3141
imp 3142 8
imp 3143 8
all 3144
imp 3145 8
imp 3146 8
all 3147
imp 3148 8
imp 3149 8
all 3150
imp 3151 8
imp 3152 8
all 3153
imp 3154 8
imp 3155 8
all 3156
imp 3157 8
imp 3158 8
all 3159
imp 3160 8
imp 3161 8
all 3162
imp 3163 8
imp 3164 8
imp 618 3165
imp 3166 8
imp 2928 3167
imp 2921 3168
all 3169
all 3170
= 52 22
imp 3172 8
all 3173
imp 3174 8
= 72 587
imp 3176 8
all 3177
imp 3178 8
imp 3179 8
imp 586 3180
imp 3181 8
= 72 1166
imp 3183 8
all 3184
imp 3185 8
imp 3186 8
imp 1164 3187
imp 3188 8
= 71 890
imp 3190 8
all 3191
imp 3192 8
= 91 171
imp 3194 8
all 3195
imp 3196 8
imp 155 3197
imp 3193 3198
all 3199
all 3200
imp 558 3197
imp 3193 3202
all 3203
all 3204
= 52 638
imp 3206 8
all 3207
imp 3208 8
imp 3209 603
imp 3210 8
imp 3211 8
all 3212
imp 3213 8
imp 3214 8
all 3215
imp 3216 8
imp 3217 8
all 3218
imp 3219 8
= 52 1539
imp 3221 8
all 3222
imp 3223 8
+ 1544 50
= 69 3225
imp 3226 8
all 3227
imp 3228 8
imp 3229 8
imp 3224 3230
imp 3231 8
= 91 263
imp 3233 8
all 3234
imp 3235 8
* 22 212
+ 3237 209
s 3238
* 3239 982
s 3240
= 44 3241
imp 3242 8
all 3243
imp 3244 8
* 2 3241
+ 3246 42
= 989 3247
imp 3248 8
all 3249
imp 3250 8
imp 3251 8
imp 3245 3252
imp 3253 8
* 3239 961
s 3255
= 52 3256
imp 3257 8
all 3258
imp 3259 8
* 2 3256
+ 3261 50
= 1437 3262
imp 3263 8
all 3264
imp 3265 8
imp 3266 8
imp 3260 3267
imp 3268 8
= 262 229
imp 3270 8
all 3271
imp 3272 8
= 268 648
imp 3273 3274
+ 229 2
= 3276 69
imp 3277 8
all 3278
imp 3279 8
imp 3280 277
imp 3281 8
imp 3275 3282
imp 3283 8
imp 3284 286
imp 3285 8
imp 3286 8
imp 688 3287
imp 3288 8
imp 3289 8
imp 3269 3290
imp 3291 8
imp 3292 8
imp 3254 3293
imp 3294 8
imp 3295 8
all 3296
imp 3297 8
imp 3298 8
all 3299
imp 3300 8
imp 3301 8
all 3302
imp 3303 8
imp 3304 8
all 3305
imp 3306 8
imp 3307 329
imp 3308 8
imp 3309 8
imp 206 3310
imp 3311 8
imp 3312 8
all 3313
imp 3314 8
imp 3315 8
all 3316
imp 3317 8
imp 3236 3318
all 3319
imp 3320 8
imp 3232 3321
imp 3322 8
imp 3323 8
imp 170 3324
imp 3325 8
imp 3326 8
all 3327
imp 3328 8
imp 3329 8
all 3330
imp 3331 8
imp 766 3287
imp 3333 8
imp 3334 8
imp 3269 3335
imp 3336 8
imp 3337 8
imp 3254 3338
imp 3339 8
imp 3340 8
all 3341
imp 3342 8
imp 3343 8
all 3344
imp 3345 8
imp 3346 8
all 3347
imp 3348 8
imp 3349 8
all 3350
imp 3351 8
imp 3352 329
imp 3353 8
imp 3354 8
imp 206 3355
imp 3356 8
imp 3357 8
all 3358
imp 3359 8
imp 3360 8
all 3361
imp 3362 8
imp 3236 3363
all 3364
imp 3365 8
imp 3232 3366
imp 3367 8
imp 3368 8
imp 170 3369
imp 3370 8
imp 3371 8
all 3372
imp 3373 8
imp 3374 8
all 3375
imp 3376 8
imp 3377 8
imp 3332 3378
imp 3379 8
imp 3380 8
all 3381
imp 3382 8
imp 1708 3383
all 3384
imp 3385 8
imp 3220 3386
imp 3387 8
imp 3388 8
imp 3205 3389
imp 3390 8
imp 3391 8
imp 3201 3392
imp 3393 8
imp 3394 8
all 3395
imp 3396 8
imp 3397 8
all 3398
imp 3399 8
imp 3400 8
all 3401
imp 3402 8
imp 3403 8
all 3404
imp 3405 8
imp 3189 3406
imp 3182 3407
imp 531 3408
imp 1889 3409
imp 3175 3410
imp 3171 3411
imp 854 3412
all 3413
all 3414
all 3415
= 71 25
imp 3417 8
all 3418
imp 3419 8
= 91 563
imp 3421 8
all 3422
imp 3423 8
* 1417 4
s 3425
= 486 3426
imp 3427 8
all 3428
imp 3429 8
* 2 3426
+ 3431 79
= 12 3432
imp 3433 8
all 3434
imp 3435 8
imp 3436 8
imp 3430 3437
imp 3438 8
= 52 2471
imp 3440 8
all 3441
imp 3442 8
+ 1953 69
= 2 3444
imp 3445 8
imp 3443 3446
imp 3447 8
imp 107 3448
imp 88 3449
imp 68 3450
imp 3107 3451
all 3452
all 3453
all 3454
all 3455
imp 3456 8
imp 3439 3457
imp 3458 8
imp 3459 8
imp 21 3460
imp 3461 8
= 71 236
imp 3463 8
all 3464
imp 3465 8
s 212
* 3467 89
s 3468
= 52 3469
imp 3470 8
all 3471
imp 3472 8
* 2 3469
+ 3474 50
= 69 3475
imp 3476 8
all 3477
imp 3478 8
imp 3479 8
imp 3473 3480
imp 3481 8
= 91 219
imp 3483 8
all 3484
imp 3485 8
* 22 972
+ 3487 209
s 3488
* 3489 3000
s 3490
= 44 3491
imp 3492 8
all 3493
imp 3494 8
v n41
* 2 3491
+ 3497 42
= 3496 3498
imp 3499 8
all 3500
imp 3501 8
imp 3502 8
imp 3495 3503
imp 3504 8
* 3489 1981
s 3506
= 52 3507
imp 3508 8
all 3509
imp 3510 8
* 2 3507
+ 3512 50
= 2500 3513
imp 3514 8
all 3515
imp 3516 8
imp 3517 8
imp 3511 3518
imp 3519 8
= 262 989
imp 3521 8
all 3522
imp 3523 8
= 268 982
imp 3524 3525
+ 989 2
= 3527 69
imp 3528 8
all 3529
imp 3530 8
imp 3531 277
imp 3532 8
imp 3526 3533
imp 3534 8
imp 3535 286
imp 3536 8
imp 3537 8
imp 261 3538
imp 3539 8
imp 3540 8
imp 3520 3541
imp 3542 8
imp 3543 8
imp 3505 3544
imp 3545 8
imp 3546 8
all 3547
imp 3548 8
imp 3549 8
all 3550
imp 3551 8
imp 3552 8
all 3553
imp 3554 8
imp 3555 8
all 3556
imp 3557 8
imp 3558 329
imp 3559 8
imp 3560 8
imp 206 3561
imp 3562 8
imp 3563 8
all 3564
imp 3565 8
imp 3566 8
all 3567
imp 3568 8
imp 3486 3569
all 3570
imp 3571 8
imp 3482 3572
imp 3573 8
imp 3574 8
imp 170 3575
imp 3576 8
imp 3577 8
all 3578
imp 3579 8
imp 3580 8
all 3581
imp 3582 8
imp 155 3583
imp 3466 3584
all 3585
all 3586
= 360 1954
imp 3588 8
all 3589
imp 3590 8
+ 1959 72
= 69 3592
imp 3593 8
all 3594
imp 3595 8
imp 3596 8
imp 3591 3597
imp 3598 8
= 44 219
imp 3600 8
all 3601
imp 3602 8
* 212 236
* 3604 229
s 3605
= 52 3606
imp 3607 8
all 3608
imp 3609 8
* 3110 89
+ 3611 69
= 2 3612
imp 3613 8
imp 3610 3614
imp 3615 8
imp 424 3616
imp 409 3617
imp 394 3618
imp 3603 3619
all 3620
all 3621
all 3622
all 3623
imp 3624 8
imp 3599 3625
imp 3626 8
imp 3627 8
imp 170 3628
imp 3629 8
imp 3630 8
imp 3587 3631
imp 3632 8
imp 3633 8
imp 3462 3634
imp 3635 8
imp 3636 8
all 3637
imp 3638 8
imp 3639 8
all 3640
imp 3641 8
imp 3642 8
all 3643
imp 3644 8
imp 3645 8
all 3646
imp 3647 8
imp 3648 8
all 3649
imp 3650 8
imp 3651 8
all 3652
imp 3653 8
imp 3654 8
all 3655
imp 3656 8
imp 3657 8
all 3658
imp 3659 8
imp 3660 8
imp 3424 3661
imp 3662 8
imp 885 3663
imp 3420 3664
all 3665
all 3666
= 52 59
imp 3668 8
all 3669
imp 3670 8
= 71 638
imp 3672 8
all 3673
imp 3674 8
= 91 1689
imp 3676 8
all 3677
imp 3678 8
imp 155 3679
imp 3675 3680
all 3681
all 3682
imp 558 3679
imp 3675 3684
all 3685
all 3686
= 52 269
imp 3688 8
all 3689
imp 3690 8
imp 3691 603
imp 3692 8
imp 3693 8
all 3694
imp 3695 8
imp 3696 8
all 3697
imp 3698 8
imp 3699 8
all 3700
imp 3701 8
= 52 2073
imp 3703 8
all 3704
imp 3705 8
+ 2078 50
= 69 3707
imp 3708 8
all 3709
imp 3710 8
imp 3711 8
imp 3706 3712
imp 3713 8
= 91 664
imp 3715 8
all 3716
imp 3717 8
* 22 219
+ 3719 209
s 3720
* 3721 989
s 3722
= 44 3723
imp 3724 8
all 3725
imp 3726 8
* 2 3723
+ 3728 42
= 965 3729
imp 3730 8
all 3731
imp 3732 8
imp 3733 8
imp 3727 3734
imp 3735 8
* 3721 1437
s 3737
= 52 3738
imp 3739 8
all 3740
imp 3741 8
* 2 3738
+ 3743 50
= 982 3744
imp 3745 8
all 3746
imp 3747 8
imp 3748 8
imp 3742 3749
imp 3750 8
= 262 236
imp 3752 8
all 3753
imp 3754 8
= 268 229
imp 3755 3756
+ 236 2
= 3758 69
imp 3759 8
all 3760
imp 3761 8
imp 3762 277
imp 3763 8
imp 3757 3764
imp 3765 8
imp 3766 286
imp 3767 8
imp 3768 8
imp 688 3769
imp 3770 8
imp 3771 8
imp 3751 3772
imp 3773 8
imp 3774 8
imp 3736 3775
imp 3776 8
imp 3777 8
all 3778
imp 3779 8
imp 3780 8
all 3781
imp 3782 8
imp 3783 8
all 3784
imp 3785 8
imp 3786 8
all 3787
imp 3788 8
imp 3789 329
imp 3790 8
imp 3791 8
imp 206 3792
imp 3793 8
imp 3794 8
all 3795
imp 3796 8
imp 3797 8
all 3798
imp 3799 8
imp 3718 3800
all 3801
imp 3802 8
imp 3714 3803
imp 3804 8
imp 3805 8
imp 170 3806
imp 3807 8
imp 3808 8
all 3809
imp 3810 8
imp 3811 8
all 3812
imp 3813 8
imp 766 3769
imp 3815 8
imp 3816 8
imp 3751 3817
imp 3818 8
imp 3819 8
imp 3736 3820
imp 3821 8
imp 3822 8
all 3823
imp 3824 8
imp 3825 8
all 3826
imp 3827 8
imp 3828 8
all 3829
imp 3830 8
imp 3831 8
all 3832
imp 3833 8
imp 3834 329
imp 3835 8
imp 3836 8
imp 206 3837
imp 3838 8
imp 3839 8
all 3840
imp 3841 8
imp 3842 8
all 3843
imp 3844 8
imp 3718 3845
all 3846
imp 3847 8
imp 3714 3848
imp 3849 8
imp 3850 8
imp 170 3851
imp 3852 8
imp 3853 8
all 3854
imp 3855 8
imp 3856 8
all 3857
imp 3858 8
imp 3859 8
imp 3814 3860
imp 3861 8
imp 3862 8
all 3863
imp 3864 8
imp 2231 3865
all 3866
imp 3867 8
imp 3702 3868
imp 3869 8
imp 3870 8
imp 3687 3871
imp 3872 8
imp 3873 8
imp 3683 3874
imp 3875 8
imp 3876 8
all 3877
imp 3878 8
imp 3879 8
all 3880
imp 3881 8
imp 3882 8
all 3883
imp 3884 8
imp 3885 8
all 3886
imp 3887 8
imp 1173 3888
imp 594 3889
imp 531 3890
imp 535 3891
imp 3671 3892
imp 3667 3893
imp 854 3894
all 3895
all 3896
all 3897
all 3898
= 71 114
imp 3900 8
all 3901
imp 3902 8
* 1952 4
s 3904
= 486 3905
imp 3906 8
all 3907
imp 3908 8
* 2 3905
+ 3910 79
= 12 3911
imp 3912 8
all 3913
imp 3914 8
imp 3915 8
imp 3909 3916
imp 3917 8
= 52 2971
imp 3919 8
all 3920
imp 3921 8
+ 2472 69
= 2 3923
imp 3924 8
imp 3922 3925
imp 3926 8
imp 107 3927
imp 88 3928
imp 68 3929
imp 3603 3930
all 3931
all 3932
all 3933
all 3934
imp 3935 8
imp 3918 3936
imp 3937 8
imp 3938 8
imp 21 3939
imp 3940 8
= 71 212
imp 3942 8
all 3943
imp 3944 8
s 219
* 3946 89
s 3947
= 52 3948
imp 3949 8
all 3950
imp 3951 8
* 2 3948
+ 3953 50
= 69 3954
imp 3955 8
all 3956
imp 3957 8
imp 3958 8
imp 3952 3959
imp 3960 8
= 91 961
imp 3962 8
all 3963
imp 3964 8
* 22 1447
+ 3966 209
s 3967
* 3968 3496
s 3969
= 44 3970
imp 3971 8
all 3972
imp 3973 8
v n42
* 2 3970
+ 3976 42
= 3975 3977
imp 3978 8
all 3979
imp 3980 8
imp 3981 8
imp 3974 3982
imp 3983 8
* 3968 2500
s 3985
= 52 3986
imp 3987 8
all 3988
imp 3989 8
* 2 3986
+ 3991 50
= 3000 3992
imp 3993 8
all 3994
imp 3995 8
imp 3996 8
imp 3990 3997
imp 3998 8
= 262 965
imp 4000 8
all 4001
imp 4002 8
= 268 989
imp 4003 4004
+ 965 2
= 4006 69
imp 4007 8
all 4008
imp 4009 8
imp 4010 277
imp 4011 8
imp 4005 4012
imp 4013 8
imp 4014 286
imp 4015 8
imp 4016 8
imp 261 4017
imp 4018 8
imp 4019 8
imp 3999 4020
imp 4021 8
imp 4022 8
imp 3984 4023
imp 4024 8
imp 4025 8
all 4026
imp 4027 8
imp 4028 8
all 4029
imp 4030 8
imp 4031 8
all 4032
imp 4033 8
imp 4034 8
all 4035
imp 4036 8
imp 4037 329
imp 4038 8
imp 4039 8
imp 206 4040
imp 4041 8
imp 4042 8
all 4043
imp 4044 8
imp 4045 8
all 4046
imp 4047 8
imp 3965 4048
all 4049
imp 4050 8
imp 3961 4051
imp 4052 8
imp 4053 8
imp 170 4054
imp 4055 8
imp 4056 8
all 4057
imp 4058 8
imp 4059 8
all 4060
imp 4061 8
imp 155 4062
imp 3945 4063
all 4064
all 4065
= 360 2473
imp 4067 8
all 4068
imp 4069 8
+ 2478 72
= 69 4071
imp 4072 8
all 4073
imp 4074 8
imp 4075 8
imp 4070 4076
imp 4077 8
= 44 961
imp 4079 8
all 4080
imp 4081 8
* 219 212
* 4083 236
s 4084
= 52 4085
imp 4086 8
all 4087
imp 4088 8
* 3606 89
+ 4090 69
= 2 4091
imp 4092 8
imp 4089 4093
imp 4094 8
imp 424 4095
imp 409 4096
imp 394 4097
imp 4082 4098
all 4099
all 4100
all 4101
all 4102
imp 4103 8
imp 4078 4104
imp 4105 8
imp 4106 8
imp 170 4107
imp 4108 8
imp 4109 8
imp 4066 4110
imp 4111 8
imp 4112 8
imp 3941 4113
imp 4114 8
imp 4115 8
all 4116
imp 4117 8
imp 4118 8
all 4119
imp 4120 8
imp 4121 8
all 4122
imp 4123 8
imp 4124 8
all 4125
imp 4126 8
imp 4127 8
all 4128
imp 4129 8
imp 4130 8
all 4131
imp 4132 8
imp 4133 8
all 4134
imp 4135 8
imp 4136 8
all 4137
imp 4138 8
imp 4139 8
imp 889 4140
imp 4141 8
imp 885 4142
imp 3903 4143
all 4144
all 4145
= 71 269
imp 4147 8
all 4148
imp 4149 8
= 91 891
imp 4151 8
all 4152
imp 4153 8
imp 155 4154
imp 4150 4155
all 4156
all 4157
imp 558 4154
imp 4150 4159
all 4160
all 4161
= 52 263
imp 4163 8
all 4164
imp 4165 8
imp 4166 603
imp 4167 8
imp 4168 8
all 4169
imp 4170 8
imp 4171 8
all 4172
imp 4173 8
imp 4174 8
all 4175
imp 4176 8
imp 688 1016
imp 4178 8
imp 4179 8
imp 998 4180
imp 4181 8
imp 4182 8
imp 981 4183
imp 4184 8
imp 4185 8
all 4186
imp 4187 8
imp 4188 8
all 4189
imp 4190 8
imp 4191 8
all 4192
imp 4193 8
imp 4194 8
all 4195
imp 4196 8
imp 4197 329
imp 4198 8
imp 4199 8
imp 206 4200
imp 4201 8
imp 4202 8
all 4203
imp 4204 8
imp 4205 8
all 4206
imp 4207 8
imp 960 4208
all 4209
imp 4210 8
imp 956 4211
imp 4212 8
imp 4213 8
imp 170 4214
imp 4215 8
imp 4216 8
all 4217
imp 4218 8
imp 4219 8
all 4220
imp 4221 8
imp 766 1016
imp 4223 8
imp 4224 8
imp 998 4225
imp 4226 8
imp 4227 8
imp 981 4228
imp 4229 8
imp 4230 8
all 4231
imp 4232 8
imp 4233 8
all 4234
imp 4235 8
imp 4236 8
all 4237
imp 4238 8
imp 4239 8
all 4240
imp 4241 8
imp 4242 329
imp 4243 8
imp 4244 8
imp 206 4245
imp 4246 8
imp 4247 8
all 4248
imp 4249 8
imp 4250 8
all 4251
imp 4252 8
imp 960 4253
all 4254
imp 4255 8
imp 956 4256
imp 4257 8
imp 4258 8
imp 170 4259
imp 4260 8
imp 4261 8
all 4262
imp 4263 8
imp 4264 8
all 4265
imp 4266 8
imp 4267 8
imp 4222 4268
imp 4269 8
imp 4270 8
all 4271
imp 4272 8
imp 2738 4273
all 4274
imp 4275 8
imp 4177 4276
imp 4277 8
imp 4278 8
imp 4162 4279
imp 4280 8
imp 4281 8
imp 4158 4282
imp 4283 8
imp 4284 8
all 4285
imp 4286 8
imp 4287 8
all 4288
imp 4289 8
imp 4290 8
all 4291
imp 4292 8
imp 4293 8
all 4294
imp 4295 8
imp 1173 4296
imp 594 4297
imp 531 4298
imp 2921 4299
imp 567 4300
imp 4146 4301
imp 854 4302
all 4303
all 4304
all 4305
all 4306
all 4307
* 2471 4
s 4309
= 486 4310
imp 4311 8
all 4312
imp 4313 8
* 2 4310
+ 4315 79
= 12 4316
imp 4317 8
all 4318
imp 4319 8
imp 4320 8
imp 4314 4321
imp 4322 8
= 52 3467
imp 4324 8
all 4325
imp 4326 8
+ 2972 69
= 2 4328
imp 4329 8
imp 4327 4330
imp 4331 8
imp 107 4332
imp 88 4333
imp 68 4334
imp 4082 4335
all 4336
all 4337
all 4338
all 4339
imp 4340 8
imp 4323 4341
imp 4342 8
imp 4343 8
imp 21 4344
imp 4345 8
= 71 219
imp 4347 8
all 4348
imp 4349 8
s 961
* 4351 89
s 4352
= 52 4353
imp 4354 8
all 4355
imp 4356 8
* 2 4353
+ 4358 50
= 69 4359
imp 4360 8
all 4361
imp 4362 8
imp 4363 8
imp 4357 4364
imp 4365 8
= 91 1437
imp 4367 8
all 4368
imp 4369 8
* 22 1981
+ 4371 209
s 4372
* 4373 3975
s 4374
= 44 4375
imp 4376 8
all 4377
imp 4378 8
v n43
* 2 4375
+ 4381 42
= 4380 4382
imp 4383 8
all 4384
imp 4385 8
imp 4386 8
imp 4379 4387
imp 4388 8
* 4373 3000
s 4390
= 52 4391
imp 4392 8
all 4393
imp 4394 8
* 2 4391
+ 4396 50
= 3496 4397
imp 4398 8
all 4399
imp 4400 8
imp 4401 8
imp 4395 4402
imp 4403 8
= 262 972
imp 4405 8
all 4406
imp 4407 8
= 268 965
imp 4408 4409
+ 972 2
= 4411 69
imp 4412 8
all 4413
imp 4414 8
imp 4415 277
imp 4416 8
imp 4410 4417
imp 4418 8
imp 4419 286
imp 4420 8
imp 4421 8
imp 261 4422
imp 4423 8
imp 4424 8
imp 4404 4425
imp 4426 8
imp 4427 8
imp 4389 4428
imp 4429 8
imp 4430 8
all 4431
imp 4432 8
imp 4433 8
all 4434
imp 4435 8
imp 4436 8
all 4437
imp 4438 8
imp 4439 8
all 4440
imp 4441 8
imp 4442 329
imp 4443 8
imp 4444 8
imp 206 4445
imp 4446 8
imp 4447 8
all 4448
imp 4449 8
imp 4450 8
all 4451
imp 4452 8
imp 4370 4453
all 4454
imp 4455 8
imp 4366 4456
imp 4457 8
imp 4458 8
imp 170 4459
imp 4460 8
imp 4461 8
all 4462
imp 4463 8
imp 4464 8
all 4465
imp 4466 8
imp 155 4467
imp 4350 4468
all 4469
all 4470
= 360 2973
imp 4472 8
all 4473
imp 4474 8
+ 2978 72
= 69 4476
imp 4477 8
all 4478
imp 4479 8
imp 4480 8
imp 4475 4481
imp 4482 8
= 44 1437
imp 4484 8
all 4485
imp 4486 8
* 961 219
* 4488 212
s 4489
= 52 4490
imp 4491 8
all 4492
imp 4493 8
* 4085 89
+ 4495 69
= 2 4496
imp 4497 8
imp 4494 4498
imp 4499 8
imp 424 4500
imp 409 4501
imp 394 4502
imp 4487 4503
all 4504
all 4505
all 4506
all 4507
imp 4508 8
imp 4483 4509
imp 4510 8
imp 4511 8
imp 170 4512
imp 4513 8
imp 4514 8
imp 4471 4515
imp 4516 8
imp 4517 8
imp 4346 4518
imp 4519 8
imp 4520 8
all 4521
imp 4522 8
imp 4523 8
all 4524
imp 4525 8
imp 4526 8
all 4527
imp 4528 8
imp 4529 8
all 4530
imp 4531 8
imp 4532 8
all 4533
imp 4534 8
imp 4535 8
all 4536
imp 4537 8
imp 4538 8
all 4539
imp 4540 8
imp 4541 8
all 4542
imp 4543 8
imp 4544 8
imp 889 4545
imp 4546 8
imp 885 4547
imp 870 4548
all 4549
all 4550
= 91 916
imp 4552 8
all 4553
imp 4554 8
imp 155 4555
imp 940 4556
all 4557
all 4558
imp 558 4555
imp 940 4560
all 4561
all 4562
= 52 664
imp 4564 8
all 4565
imp 4566 8
imp 4567 603
imp 4568 8
imp 4569 8
all 4570
imp 4571 8
imp 4572 8
all 4573
imp 4574 8
imp 4575 8
all 4576
imp 4577 8
imp 688 1489
imp 4579 8
imp 4580 8
imp 1471 4581
imp 4582 8
imp 4583 8
imp 1456 4584
imp 4585 8
imp 4586 8
all 4587
imp 4588 8
imp 4589 8
all 4590
imp 4591 8
imp 4592 8
all 4593
imp 4594 8
imp 4595 8
all 4596
imp 4597 8
imp 4598 329
imp 4599 8
imp 4600 8
imp 206 4601
imp 4602 8
imp 4603 8
all 4604
imp 4605 8
imp 4606 8
all 4607
imp 4608 8
imp 1436 4609
all 4610
imp 4611 8
imp 1432 4612
imp 4613 8
imp 4614 8
imp 170 4615
imp 4616 8
imp 4617 8
all 4618
imp 4619 8
imp 4620 8
all 4621
imp 4622 8
imp 766 1489
imp 4624 8
imp 4625 8
imp 1471 4626
imp 4627 8
imp 4628 8
imp 1456 4629
imp 4630 8
imp 4631 8
all 4632
imp 4633 8
imp 4634 8
all 4635
imp 4636 8
imp 4637 8
all 4638
imp 4639 8
imp 4640 8
all 4641
imp 4642 8
imp 4643 329
imp 4644 8
imp 4645 8
imp 206 4646
imp 4647 8
imp 4648 8
all 4649
imp 4650 8
imp 4651 8
all 4652
imp 4653 8
imp 1436 4654
all 4655
imp 4656 8
imp 1432 4657
imp 4658 8
imp 4659 8
imp 170 4660
imp 4661 8
imp 4662 8
all 4663
imp 4664 8
imp 4665 8
all 4666
imp 4667 8
imp 4668 8
imp 4623 4669
imp 4670 8
imp 4671 8
all 4672
imp 4673 8
imp 3236 4674
all 4675
imp 4676 8
imp 4578 4677
imp 4678 8
imp 4679 8
imp 4563 4680
imp 4681 8
imp 4682 8
imp 4559 4683
imp 4684 8
imp 4685 8
all 4686
imp 4687 8
imp 4688 8
all 4689
imp 4690 8
imp 4691 8
all 4692
imp 4693 8
imp 4694 8
all 4695
imp 4696 8
imp 1173 4697
imp 594 4698
imp 531 4699
imp 1158 4700
imp 1154 4701
imp 4551 4702
imp 854 4703
all 4704
all 4705
all 4706
all 4707
all 4708
all 4709
* 2971 4
s 4711
= 486 4712
imp 4713 8
all 4714
imp 4715 8
* 2 4712
+ 4717 79
= 12 4718
imp 4719 8
all 4720
imp 4721 8
imp 4722 8
imp 4716 4723
imp 4724 8
imp 4487 925
all 4726
all 4727
all 4728
all 4729
imp 4730 8
imp 4725 4731
imp 4732 8
imp 4733 8
imp 21 4734
imp 4735 8
= 71 961
imp 4737 8
all 4738
imp 4739 8
s 1437
* 4741 89
s 4742
= 52 4743
imp 4744 8
all 4745
imp 4746 8
* 2 4743
+ 4748 50
= 69 4749
imp 4750 8
all 4751
imp 4752 8
imp 4753 8
imp 4747 4754
imp 4755 8
= 91 982
imp 4757 8
all 4758
imp 4759 8
* 22 2500
+ 4761 209
s 4762
* 4763 4380
s 4764
= 44 4765
imp 4766 8
all 4767
imp 4768 8
v n44
* 2 4765
+ 4771 42
= 4770 4772
imp 4773 8
all 4774
imp 4775 8
imp 4776 8
imp 4769 4777
imp 4778 8
* 4763 3496
s 4780
= 52 4781
imp 4782 8
all 4783
imp 4784 8
* 2 4781
+ 4786 50
= 3975 4787
imp 4788 8
all 4789
imp 4790 8
imp 4791 8
imp 4785 4792
imp 4793 8
imp 4794 1019
imp 4795 8
imp 4796 8
imp 4779 4797
imp 4798 8
imp 4799 8
all 4800
imp 4801 8
imp 4802 8
all 4803
imp 4804 8
imp 4805 8
all 4806
imp 4807 8
imp 4808 8
all 4809
imp 4810 8
imp 4811 329
imp 4812 8
imp 4813 8
imp 206 4814
imp 4815 8
imp 4816 8
all 4817
imp 4818 8
imp 4819 8
all 4820
imp 4821 8
imp 4760 4822
all 4823
imp 4824 8
imp 4756 4825
imp 4826 8
imp 4827 8
imp 170 4828
imp 4829 8
imp 4830 8
all 4831
imp 4832 8
imp 4833 8
all 4834
imp 4835 8
imp 155 4836
imp 4740 4837
all 4838
all 4839
= 360 3469
imp 4841 8
all 4842
imp 4843 8
+ 3474 72
= 69 4845
imp 4846 8
all 4847
imp 4848 8
imp 4849 8
imp 4844 4850
imp 4851 8
= 44 982
imp 4853 8
all 4854
imp 4855 8
* 1437 961
* 4857 269
s 4858
= 52 4859
imp 4860 8
all 4861
imp 4862 8
* 4488 638
s 4864
* 4865 89
+ 4866 69
= 2 4867
imp 4868 8
imp 4863 4869
imp 4870 8
imp 424 4871
imp 409 4872
imp 394 4873
imp 4856 4874
all 4875
all 4876
all 4877
all 4878
imp 4879 8
imp 4852 4880
imp 4881 8
imp 4882 8
imp 170 4883
imp 4884 8
imp 4885 8
imp 4840 4886
imp 4887 8
imp 4888 8
imp 4736 4889
imp 4890 8
imp 4891 8
all 4892
imp 4893 8
imp 4894 8
all 4895
imp 4896 8
imp 4897 8
all 4898
imp 4899 8
imp 4900 8
all 4901
imp 4902 8
imp 4903 8
all 4904
imp 4905 8
imp 4906 8
all 4907
imp 4908 8
imp 4909 8
all 4910
imp 4911 8
imp 4912 8
all 4913
imp 4914 8
imp 4915 8
imp 889 4916
imp 4917 8
imp 885 4918
imp 870 4919
all 4920
all 4921
imp 1416 1182
all 4923
all 4924
imp 1416 1186
all 4926
all 4927
= 52 207
imp 4929 8
all 4930
imp 4931 8
imp 4932 603
imp 4933 8
imp 4934 8
all 4935
imp 4936 8
imp 4937 8
all 4938
imp 4939 8
imp 4940 8
all 4941
imp 4942 8
imp 2005 1211
imp 4944 8
imp 4945 8
imp 1990 4946
imp 4947 8
imp 4948 8
all 4949
imp 4950 8
imp 4951 8
all 4952
imp 4953 8
imp 4954 8
all 4955
imp 4956 8
imp 4957 8
all 4958
imp 4959 8
imp 4960 329
imp 4961 8
imp 4962 8
imp 206 4963
imp 4964 8
imp 4965 8
all 4966
imp 4967 8
imp 4968 8
all 4969
imp 4970 8
imp 1971 4971
all 4972
imp 4973 8
imp 1967 4974
imp 4975 8
imp 4976 8
imp 170 4977
imp 4978 8
imp 4979 8
all 4980
imp 4981 8
imp 4982 8
all 4983
imp 4984 8
imp 2005 1256
imp 4986 8
imp 4987 8
imp 1990 4988
imp 4989 8
imp 4990 8
all 4991
imp 4992 8
imp 4993 8
all 4994
imp 4995 8
imp 4996 8
all 4997
imp 4998 8
imp 4999 8
all 5000
imp 5001 8
imp 5002 329
imp 5003 8
imp 5004 8
imp 206 5005
imp 5006 8
imp 5007 8
all 5008
imp 5009 8
imp 5010 8
all 5011
imp 5012 8
imp 1971 5013
all 5014
imp 5015 8
imp 1967 5016
imp 5017 8
imp 5018 8
imp 170 5019
imp 5020 8
imp 5021 8
all 5022
imp 5023 8
imp 5024 8
all 5025
imp 5026 8
imp 5027 8
imp 4985 5028
imp 5029 8
imp 5030 8
all 5031
imp 5032 8
imp 3718 5033
all 5034
imp 5035 8
imp 4943 5036
imp 5037 8
imp 5038 8
imp 4928 5039
imp 5040 8
imp 5041 8
imp 4925 5042
imp 5043 8
imp 5044 8
all 5045
imp 5046 8
imp 5047 8
all 5048
imp 5049 8
imp 5050 8
all 5051
imp 5052 8
imp 5053 8
all 5054
imp 5055 8
imp 1173 5056
imp 594 5057
imp 531 5058
imp 1158 5059
imp 1154 5060
imp 4922 5061
imp 854 5062
all 5063
all 5064
all 5065
all 5066
all 5067
all 5068
all 5069
* 3467 4
s 5071
= 486 5072
imp 5073 8
all 5074
imp 5075 8
* 2 5072
+ 5077 79
= 12 5078
imp 5079 8
all 5080
imp 5081 8
imp 5082 8
imp 5076 5083
imp 5084 8
imp 4856 925
all 5086
all 5087
all 5088
all 5089
imp 5090 8
imp 5085 5091
imp 5092 8
imp 5093 8
imp 21 5094
imp 5095 8
= 71 1437
imp 5097 8
all 5098
imp 5099 8
s 982
* 5101 89
s 5102
= 52 5103
imp 5104 8
all 5105
imp 5106 8
* 2 5103
+ 5108 50
= 69 5109
imp 5110 8
all 5111
imp 5112 8
imp 5113 8
imp 5107 5114
imp 5115 8
= 91 989
imp 5117 8
all 5118
imp 5119 8
* 22 3000
+ 5121 209
s 5122
* 5123 4770
s 5124
= 44 5125
imp 5126 8
all 5127
imp 5128 8
v n45
* 2 5125
+ 5131 42
= 5130 5132
imp 5133 8
all 5134
imp 5135 8
imp 5136 8
imp 5129 5137
imp 5138 8
* 5123 3975
s 5140
= 52 5141
imp 5142 8
all 5143
imp 5144 8
* 2 5141
+ 5146 50
= 4380 5147
imp 5148 8
all 5149
imp 5150 8
imp 5151 8
imp 5145 5152
imp 5153 8
imp 5154 1019
imp 5155 8
imp 5156 8
imp 5139 5157
imp 5158 8
imp 5159 8
all 5160
imp 5161 8
imp 5162 8
all 5163
imp 5164 8
imp 5165 8
all 5166
imp 5167 8
imp 5168 8
all 5169
imp 5170 8
imp 5171 329
imp 5172 8
imp 5173 8
imp 206 5174
imp 5175 8
imp 5176 8
all 5177
imp 5178 8
imp 5179 8
all 5180
imp 5181 8
imp 5120 5182
all 5183
imp 5184 8
imp 5116 5185
imp 5186 8
imp 5187 8
imp 170 5188
imp 5189 8
imp 5190 8
all 5191
imp 5192 8
imp 5193 8
all 5194
imp 5195 8
imp 155 5196
imp 5100 5197
all 5198
all 5199
= 360 3948
imp 5201 8
all 5202
imp 5203 8
+ 3953 72
= 69 5205
imp 5206 8
all 5207
imp 5208 8
imp 5209 8
imp 5204 5210
imp 5211 8
= 44 989
imp 5213 8
all 5214
imp 5215 8
* 982 263
* 5217 269
s 5218
= 52 5219
imp 5220 8
all 5221
imp 5222 8
* 1437 269
* 5224 638
s 5225
* 5226 89
+ 5227 69
= 2 5228
imp 5229 8
imp 5223 5230
imp 5231 8
imp 424 5232
imp 409 5233
imp 394 5234
imp 5216 5235
all 5236
all 5237
all 5238
all 5239
imp 5240 8
imp 5212 5241
imp 5242 8
imp 5243 8
imp 170 5244
imp 5245 8
imp 5246 8
imp 5200 5247
imp 5248 8
imp 5249 8
imp 5096 5250
imp 5251 8
imp 5252 8
all 5253
imp 5254 8
imp 5255 8
all 5256
imp 5257 8
imp 5258 8
all 5259
imp 5260 8
imp 5261 8
all 5262
imp 5263 8
imp 5264 8
all 5265
imp 5266 8
imp 5267 8
all 5268
imp 5269 8
imp 5270 8
all 5271
imp 5272 8
imp 5273 8
all 5274
imp 5275 8
imp 5276 8
imp 889 5277
imp 5278 8
imp 885 5279
imp 870 5280
all 5281
all 5282
imp 1951 1182
all 5284
all 5285
imp 1951 1186
all 5287
all 5288
= 52 648
imp 5290 8
all 5291
imp 5292 8
imp 5293 603
imp 5294 8
imp 5295 8
all 5296
imp 5297 8
imp 5298 8
all 5299
imp 5300 8
imp 5301 8
all 5302
imp 5303 8
imp 2524 1211
imp 5305 8
imp 5306 8
imp 2509 5307
imp 5308 8
imp 5309 8
all 5310
imp 5311 8
imp 5312 8
all 5313
imp 5314 8
imp 5315 8
all 5316
imp 5317 8
imp 5318 8
all 5319
imp 5320 8
imp 5321 329
imp 5322 8
imp 5323 8
imp 206 5324
imp 5325 8
imp 5326 8
all 5327
imp 5328 8
imp 5329 8
all 5330
imp 5331 8
imp 2490 5332
all 5333
imp 5334 8
imp 2486 5335
imp 5336 8
imp 5337 8
imp 170 5338
imp 5339 8
imp 5340 8
all 5341
imp 5342 8
imp 5343 8
all 5344
imp 5345 8
imp 2524 1256
imp 5347 8
imp 5348 8
imp 2509 5349
imp 5350 8
imp 5351 8
all 5352
imp 5353 8
imp 5354 8
all 5355
imp 5356 8
imp 5357 8
all 5358
imp 5359 8
imp 5360 8
all 5361
imp 5362 8
imp 5363 329
imp 5364 8
imp 5365 8
imp 206 5366
imp 5367 8
imp 5368 8
all 5369
imp 5370 8
imp 5371 8
all 5372
imp 5373 8
imp 2490 5374
all 5375
imp 5376 8
imp 2486 5377
imp 5378 8
imp 5379 8
imp 170 5380
imp 5381 8
imp 5382 8
all 5383
imp 5384 8
imp 5385 8
all 5386
imp 5387 8
imp 5388 8
imp 5346 5389
imp 5390 8
imp 5391 8
all 5392
imp 5393 8
imp 960 5394
all 5395
imp 5396 8
imp 5304 5397
imp 5398 8
imp 5399 8
imp 5289 5400
imp 5401 8
imp 5402 8
imp 5286 5403
imp 5404 8
imp 5405 8
all 5406
imp 5407 8
imp 5408 8
all 5409
imp 5410 8
imp 5411 8
all 5412
imp 5413 8
imp 5414 8
all 5415
imp 5416 8
imp 1173 5417
imp 594 5418
imp 531 5419
imp 1158 5420
imp 1154 5421
imp 5283 5422
imp 854 5423
all 5424
all 5425
all 5426
all 5427
all 5428
all 5429
all 5430
all 5431
= 71 982
imp 5433 8
all 5434
imp 5435 8
* 964 5130
s 5437
= 44 5438
imp 5439 8
all 5440
imp 5441 8
v n46
* 2 5438
+ 5444 42
= 5443 5445
imp 5446 8
all 5447
imp 5448 8
imp 5449 8
imp 5442 5450
imp 5451 8
* 964 4380
s 5453
= 52 5454
imp 5455 8
all 5456
imp 5457 8
* 2 5454
+ 5459 50
= 4770 5460
imp 5461 8
all 5462
imp 5463 8
imp 5464 8
imp 5458 5465
imp 5466 8
imp 5467 1019
imp 5468 8
imp 5469 8
imp 5452 5470
imp 5471 8
imp 5472 8
all 5473
imp 5474 8
imp 5475 8
all 5476
imp 5477 8
imp 5478 8
all 5479
imp 5480 8
imp 5481 8
all 5482
imp 5483 8
imp 5484 329
imp 5485 8
imp 5486 8
imp 206 5487
imp 5488 8
imp 5489 8
all 5490
imp 5491 8
imp 5492 8
all 5493
imp 5494 8
imp 960 5495
all 5496
imp 5497 8
imp 956 5498
imp 5499 8
imp 5500 8
imp 170 5501
imp 5502 8
imp 5503 8
all 5504
imp 5505 8
imp 5506 8
all 5507
imp 5508 8
imp 155 5509
imp 5436 5510
all 5511
all 5512
= 360 4353
imp 5514 8
all 5515
imp 5516 8
+ 4358 72
= 69 5518
imp 5519 8
all 5520
imp 5521 8
imp 5522 8
imp 5517 5523
imp 5524 8
= 44 965
imp 5526 8
all 5527
imp 5528 8
imp 5529 1102
all 5530
all 5531
all 5532
all 5533
imp 5534 8
imp 5525 5535
imp 5536 8
imp 5537 8
imp 170 5538
imp 5539 8
imp 5540 8
imp 5513 5541
imp 5542 8
imp 5543 8
imp 936 5544
imp 5545 8
imp 5546 8
all 5547
imp 5548 8
imp 5549 8
all 5550
imp 5551 8
imp 5552 8
all 5553
imp 5554 8
imp 5555 8
all 5556
imp 5557 8
imp 5558 8
all 5559
imp 5560 8
imp 5561 8
all 5562
imp 5563 8
imp 5564 8
all 5565
imp 5566 8
imp 5567 8
all 5568
imp 5569 8
imp 5570 8
imp 889 5571
imp 5572 8
imp 885 5573
imp 870 5574
all 5575
all 5576
* 211 2500
s 5578
= 44 5579
imp 5580 8
all 5581
imp 5582 8
* 2 5579
+ 5584 42
= 3000 5585
imp 5586 8
all 5587
imp 5588 8
imp 5589 8
imp 5583 5590
imp 5591 8
* 211 1447
s 5593
= 52 5594
imp 5595 8
all 5596
imp 5597 8
* 2 5594
+ 5599 50
= 1981 5600
imp 5601 8
all 5602
imp 5603 8
imp 5604 8
imp 5598 5605
imp 5606 8
imp 5607 1211
imp 5608 8
imp 5609 8
imp 5592 5610
imp 5611 8
imp 5612 8
all 5613
imp 5614 8
imp 5615 8
all 5616
imp 5617 8
imp 5618 8
all 5619
imp 5620 8
imp 5621 8
all 5622
imp 5623 8
imp 5624 329
imp 5625 8
imp 5626 8
imp 206 5627
imp 5628 8
imp 5629 8
all 5630
imp 5631 8
imp 5632 8
all 5633
imp 5634 8
imp 191 5635
all 5636
imp 5637 8
imp 186 5638
imp 5639 8
imp 5640 8
imp 170 5641
imp 5642 8
imp 5643 8
all 5644
imp 5645 8
imp 5646 8
all 5647
imp 5648 8
imp 5607 1256
imp 5650 8
imp 5651 8
imp 5592 5652
imp 5653 8
imp 5654 8
all 5655
imp 5656 8
imp 5657 8
all 5658
imp 5659 8
imp 5660 8
all 5661
imp 5662 8
imp 5663 8
all 5664
imp 5665 8
imp 5666 329
imp 5667 8
imp 5668 8
imp 206 5669
imp 5670 8
imp 5671 8
all 5672
imp 5673 8
imp 5674 8
all 5675
imp 5676 8
imp 191 5677
all 5678
imp 5679 8
imp 186 5680
imp 5681 8
imp 5682 8
imp 170 5683
imp 5684 8
imp 5685 8
all 5686
imp 5687 8
imp 5688 8
all 5689
imp 5690 8
imp 5691 8
imp 5649 5692
imp 5693 8
imp 5694 8
all 5695
imp 5696 8
imp 1436 5697
all 5698
imp 5699 8
imp 1204 5700
imp 5701 8
imp 5702 8
imp 1189 5703
imp 5704 8
imp 5705 8
imp 1185 5706
imp 5707 8
imp 5708 8
all 5709
imp 5710 8
imp 5711 8
all 5712
imp 5713 8
imp 5714 8
all 5715
imp 5716 8
imp 5717 8
all 5718
imp 5719 8
imp 1173 5720
imp 594 5721
imp 531 5722
imp 1158 5723
imp 1154 5724
imp 5577 5725
imp 854 5726
all 5727
all 5728
all 5729
all 5730
all 5731
all 5732
all 5733
all 5734
all 5735
* 964 5443
s 5737
= 44 5738
imp 5739 8
all 5740
imp 5741 8
v n47
* 2 5738
+ 5744 42
= 5743 5745
imp 5746 8
all 5747
imp 5748 8
imp 5749 8
imp 5742 5750
imp 5751 8
* 964 4770
s 5753
= 52 5754
imp 5755 8
all 5756
imp 5757 8
* 2 5754
+ 5759 50
= 5130 5760
imp 5761 8
all 5762
imp 5763 8
imp 5764 8
imp 5758 5765
imp 5766 8
imp 5767 1019
imp 5768 8
imp 5769 8
imp 5752 5770
imp 5771 8
imp 5772 8
all 5773
imp 5774 8
imp 5775 8
all 5776
imp 5777 8
imp 5778 8
all 5779
imp 5780 8
imp 5781 8
all 5782
imp 5783 8
imp 5784 329
imp 5785 8
imp 5786 8
imp 206 5787
imp 5788 8
imp 5789 8
all 5790
imp 5791 8
imp 5792 8
all 5793
imp 5794 8
imp 960 5795
all 5796
imp 5797 8
imp 956 5798
imp 5799 8
imp 5800 8
imp 170 5801
imp 5802 8
imp 5803 8
all 5804
imp 5805 8
imp 5806 8
all 5807
imp 5808 8
imp 155 5809
imp 940 5810
all 5811
all 5812
imp 5813 1114
imp 5814 8
imp 5815 8
imp 936 5816
imp 5817 8
imp 5818 8
all 5819
imp 5820 8
imp 5821 8
all 5822
imp 5823 8
imp 5824 8
all 5825
imp 5826 8
imp 5827 8
all 5828
imp 5829 8
imp 5830 8
all 5831
imp 5832 8
imp 5833 8
all 5834
imp 5835 8
imp 5836 8
all 5837
imp 5838 8
imp 5839 8
all 5840
imp 5841 8
imp 5842 8
imp 889 5843
imp 5844 8
imp 885 5845
imp 870 5846
all 5847
all 5848
* 211 3000
s 5850
= 44 5851
imp 5852 8
all 5853
imp 5854 8
* 2 5851
+ 5856 42
= 3496 5857
imp 5858 8
all 5859
imp 5860 8
imp 5861 8
imp 5855 5862
imp 5863 8
* 211 1981
s 5865
= 52 5866
imp 5867 8
all 5868
imp 5869 8
* 2 5866
+ 5871 50
= 2500 5872
imp 5873 8
all 5874
imp 5875 8
imp 5876 8
imp 5870 5877
imp 5878 8
imp 5879 1211
imp 5880 8
imp 5881 8
imp 5864 5882
imp 5883 8
imp 5884 8
all 5885
imp 5886 8
imp 5887 8
all 5888
imp 5889 8
imp 5890 8
all 5891
imp 5892 8
imp 5893 8
all 5894
imp 5895 8
imp 5896 329
imp 5897 8
imp 5898 8
imp 206 5899
imp 5900 8
imp 5901 8
all 5902
imp 5903 8
imp 5904 8
all 5905
imp 5906 8
imp 191 5907
all 5908
imp 5909 8
imp 186 5910
imp 5911 8
imp 5912 8
imp 170 5913
imp 5914 8
imp 5915 8
all 5916
imp 5917 8
imp 5918 8
all 5919
imp 5920 8
imp 5879 1256
imp 5922 8
imp 5923 8
imp 5864 5924
imp 5925 8
imp 5926 8
all 5927
imp 5928 8
imp 5929 8
all 5930
imp 5931 8
imp 5932 8
all 5933
imp 5934 8
imp 5935 8
all 5936
imp 5937 8
imp 5938 329
imp 5939 8
imp 5940 8
imp 206 5941
imp 5942 8
imp 5943 8
all 5944
imp 5945 8
imp 5946 8
all 5947
imp 5948 8
imp 191 5949
all 5950
imp 5951 8
imp 186 5952
imp 5953 8
imp 5954 8
imp 170 5955
imp 5956 8
imp 5957 8
all 5958
imp 5959 8
imp 5960 8
all 5961
imp 5962 8
imp 5963 8
imp 5921 5964
imp 5965 8
imp 5966 8
all 5967
imp 5968 8
imp 1208 5969
all 5970
imp 5971 8
imp 1204 5972
imp 5973 8
imp 5974 8
imp 1189 5975
imp 5976 8
imp 5977 8
imp 1185 5978
imp 5979 8
imp 5980 8
all 5981
imp 5982 8
imp 5983 8
all 5984
imp 5985 8
imp 5986 8
all 5987
imp 5988 8
imp 5989 8
all 5990
imp 5991 8
imp 1173 5992
imp 594 5993
imp 531 5994
imp 1158 5995
imp 1154 5996
imp 5849 5997
imp 854 5998
all 5999
all 6000
all 6001
all 6002
all 6003
all 6004
all 6005
all 6006
all 6007
all 6008
* 964 5743
s 6010
= 44 6011
imp 6012 8
all 6013
imp 6014 8
v n48
* 2 6011
+ 6017 42
= 6016 6018
imp 6019 8
all 6020
imp 6021 8
imp 6022 8
imp 6015 6023
imp 6024 8
= 5443 991
imp 6026 8
all 6027
imp 6028 8
imp 6029 8
imp 988 6030
imp 6031 8
imp 6032 1019
imp 6033 8
imp 6034 8
imp 6025 6035
imp 6036 8
imp 6037 8
all 6038
imp 6039 8
imp 6040 8
all 6041
imp 6042 8
imp 6043 8
all 6044
imp 6045 8
imp 6046 8
all 6047
imp 6048 8
imp 6049 329
imp 6050 8
imp 6051 8
imp 206 6052
imp 6053 8
imp 6054 8
all 6055
imp 6056 8
imp 6057 8
all 6058
imp 6059 8
imp 960 6060
all 6061
imp 6062 8
imp 956 6063
imp 6064 8
imp 6065 8
imp 170 6066
imp 6067 8
imp 6068 8
all 6069
imp 6070 8
imp 6071 8
all 6072
imp 6073 8
imp 155 6074
imp 940 6075
all 6076
all 6077
imp 6078 1114
imp 6079 8
imp 6080 8
imp 936 6081
imp 6082 8
imp 6083 8
all 6084
imp 6085 8
imp 6086 8
all 6087
imp 6088 8
imp 6089 8
all 6090
imp 6091 8
imp 6092 8
all 6093
imp 6094 8
imp 6095 8
all 6096
imp 6097 8
imp 6098 8
all 6099
imp 6100 8
imp 6101 8
all 6102
imp 6103 8
imp 6104 8
all 6105
imp 6106 8
imp 6107 8
imp 889 6108
imp 6109 8
imp 885 6110
imp 870 6111
all 6112
all 6113
* 211 3496
s 6115
= 44 6116
imp 6117 8
all 6118
imp 6119 8
* 2 6116
+ 6121 42
= 3975 6122
imp 6123 8
all 6124
imp 6125 8
imp 6126 8
imp 6120 6127
imp 6128 8
= 3000 238
imp 6130 8
all 6131
imp 6132 8
imp 6133 8
imp 235 6134
imp 6135 8
imp 6136 1211
imp 6137 8
imp 6138 8
imp 6129 6139
imp 6140 8
imp 6141 8
all 6142
imp 6143 8
imp 6144 8
all 6145
imp 6146 8
imp 6147 8
all 6148
imp 6149 8
imp 6150 8
all 6151
imp 6152 8
imp 6153 329
imp 6154 8
imp 6155 8
imp 206 6156
imp 6157 8
imp 6158 8
all 6159
imp 6160 8
imp 6161 8
all 6162
imp 6163 8
imp 191 6164
all 6165
imp 6166 8
imp 186 6167
imp 6168 8
imp 6169 8
imp 170 6170
imp 6171 8
imp 6172 8
all 6173
imp 6174 8
imp 6175 8
all 6176
imp 6177 8
imp 6136 1256
imp 6179 8
imp 6180 8
imp 6129 6181
imp 6182 8
imp 6183 8
all 6184
imp 6185 8
imp 6186 8
all 6187
imp 6188 8
imp 6189 8
all 6190
imp 6191 8
imp 6192 8
all 6193
imp 6194 8
imp 6195 329
imp 6196 8
imp 6197 8
imp 206 6198
imp 6199 8
imp 6200 8
all 6201
imp 6202 8
imp 6203 8
all 6204
imp 6205 8
imp 191 6206
all 6207
imp 6208 8
imp 186 6209
imp 6210 8
imp 6211 8
imp 170 6212
imp 6213 8
imp 6214 8
all 6215
imp 6216 8
imp 6217 8
all 6218
imp 6219 8
imp 6220 8
imp 6178 6221
imp 6222 8
imp 6223 8
all 6224
imp 6225 8
imp 1208 6226
all 6227
imp 6228 8
imp 1204 6229
imp 6230 8
imp 6231 8
imp 1189 6232
imp 6233 8
imp 6234 8
imp 1185 6235
imp 6236 8
imp 6237 8
all 6238
imp 6239 8
imp 6240 8
all 6241
imp 6242 8
imp 6243 8
all 6244
imp 6245 8
imp 6246 8
all 6247
imp 6248 8
imp 1173 6249
imp 594 6250
imp 531 6251
imp 1158 6252
imp 1154 6253
imp 6114 6254
imp 854 6255
all 6256
all 6257
all 6258
all 6259
all 6260
all 6261
all 6262
all 6263
all 6264
all 6265
all 6266
* 964 6016
s 6268
= 44 6269
imp 6270 8
all 6271
imp 6272 8
v n49
* 2 6269
+ 6275 42
= 6274 6276
imp 6277 8
all 6278
imp 6279 8
imp 6280 8
imp 6273 6281
imp 6282 8
imp 6283 1022
imp 6284 8
imp 6285 8
all 6286
imp 6287 8
imp 6288 8
all 6289
imp 6290 8
imp 6291 8
all 6292
imp 6293 8
imp 6294 8
all 6295
imp 6296 8
imp 6297 329
imp 6298 8
imp 6299 8
imp 206 6300
imp 6301 8
imp 6302 8
all 6303
imp 6304 8
imp 6305 8
all 6306
imp 6307 8
imp 960 6308
all 6309
imp 6310 8
imp 956 6311
imp 6312 8
imp 6313 8
imp 170 6314
imp 6315 8
imp 6316 8
all 6317
imp 6318 8
imp 6319 8
all 6320
imp 6321 8
imp 155 6322
imp 940 6323
all 6324
all 6325
imp 6326 1114
imp 6327 8
imp 6328 8
imp 936 6329
imp 6330 8
imp 6331 8
all 6332
imp 6333 8
imp 6334 8
all 6335
imp 6336 8
imp 6337 8
all 6338
imp 6339 8
imp 6340 8
all 6341
imp 6342 8
imp 6343 8
all 6344
imp 6345 8
imp 6346 8
all 6347
imp 6348 8
imp 6349 8
all 6350
imp 6351 8
imp 6352 8
all 6353
imp 6354 8
imp 6355 8
imp 889 6356
imp 6357 8
imp 885 6358
imp 870 6359
all 6360
all 6361
* 211 3975
s 6363
= 44 6364
imp 6365 8
all 6366
imp 6367 8
* 2 6364
+ 6369 42
= 4380 6370
imp 6371 8
all 6372
imp 6373 8
imp 6374 8
imp 6368 6375
imp 6376 8
imp 6377 1214
imp 6378 8
imp 6379 8
all 6380
imp 6381 8
imp 6382 8
all 6383
imp 6384 8
imp 6385 8
all 6386
imp 6387 8
imp 6388 8
all 6389
imp 6390 8
imp 6391 329
imp 6392 8
imp 6393 8
imp 206 6394
imp 6395 8
imp 6396 8
all 6397
imp 6398 8
imp 6399 8
all 6400
imp 6401 8
imp 191 6402
all 6403
imp 6404 8
imp 186 6405
imp 6406 8
imp 6407 8
imp 170 6408
imp 6409 8
imp 6410 8
all 6411
imp 6412 8
imp 6413 8
all 6414
imp 6415 8
imp 6377 1259
imp 6417 8
imp 6418 8
all 6419
imp 6420 8
imp 6421 8
all 6422
imp 6423 8
imp 6424 8
all 6425
imp 6426 8
imp 6427 8
all 6428
imp 6429 8
imp 6430 329
imp 6431 8
imp 6432 8
imp 206 6433
imp 6434 8
imp 6435 8
all 6436
imp 6437 8
imp 6438 8
all 6439
imp 6440 8
imp 191 6441
all 6442
imp 6443 8
imp 186 6444
imp 6445 8
imp 6446 8
imp 170 6447
imp 6448 8
imp 6449 8
all 6450
imp 6451 8
imp 6452 8
all 6453
imp 6454 8
imp 6455 8
imp 6416 6456
imp 6457 8
imp 6458 8
all 6459
imp 6460 8
imp 1208 6461
all 6462
imp 6463 8
imp 1204 6464
imp 6465 8
imp 6466 8
imp 1189 6467
imp 6468 8
imp 6469 8
imp 1185 6470
imp 6471 8
imp 6472 8
all 6473
imp 6474 8
imp 6475 8
all 6476
imp 6477 8
imp 6478 8
all 6479
imp 6480 8
imp 6481 8
all 6482
imp 6483 8
imp 1173 6484
imp 594 6485
imp 531 6486
imp 1158 6487
imp 1154 6488
imp 6362 6489
imp 854 6490
all 6491
all 6492
all 6493
all 6494
all 6495
all 6496
all 6497
all 6498
all 6499
all 6500
all 6501
all 6502
v n50
= 6504 974
imp 6505 8
all 6506
imp 6507 8
imp 6508 8
imp 971 6509
imp 6510 8
imp 6511 1022
imp 6512 8
imp 6513 8
all 6514
imp 6515 8
imp 6516 8
all 6517
imp 6518 8
imp 6519 8
all 6520
imp 6521 8
imp 6522 8
all 6523
imp 6524 8
imp 6525 329
imp 6526 8
imp 6527 8
imp 206 6528
imp 6529 8
imp 6530 8
all 6531
imp 6532 8
imp 6533 8
all 6534
imp 6535 8
imp 960 6536
all 6537
imp 6538 8
imp 956 6539
imp 6540 8
imp 6541 8
imp 170 6542
imp 6543 8
imp 6544 8
all 6545
imp 6546 8
imp 6547 8
all 6548
imp 6549 8
imp 155 6550
imp 940 6551
all 6552
all 6553
imp 6554 1114
imp 6555 8
imp 6556 8
imp 936 6557
imp 6558 8
imp 6559 8
all 6560
imp 6561 8
imp 6562 8
all 6563
imp 6564 8
imp 6565 8
all 6566
imp 6567 8
imp 6568 8
all 6569
imp 6570 8
imp 6571 8
all 6572
imp 6573 8
imp 6574 8
all 6575
imp 6576 8
imp 6577 8
all 6578
imp 6579 8
imp 6580 8
all 6581
imp 6582 8
imp 6583 8
imp 889 6584
imp 6585 8
imp 885 6586
imp 870 6587
all 6588
all 6589
= 4770 221
imp 6591 8
all 6592
imp 6593 8
imp 6594 8
imp 218 6595
imp 6596 8
imp 6597 1214
imp 6598 8
imp 6599 8
all 6600
imp 6601 8
imp 6602 8
all 6603
imp 6604 8
imp 6605 8
all 6606
imp 6607 8
imp 6608 8
all 6609
imp 6610 8
imp 6611 329
imp 6612 8
imp 6613 8
imp 206 6614
imp 6615 8
imp 6616 8
all 6617
imp 6618 8
imp 6619 8
all 6620
imp 6621 8
imp 191 6622
all 6623
imp 6624 8
imp 186 6625
imp 6626 8
imp 6627 8
imp 170 6628
imp 6629 8
imp 6630 8
all 6631
imp 6632 8
imp 6633 8
all 6634
imp 6635 8
imp 6597 1259
imp 6637 8
imp 6638 8
all 6639
imp 6640 8
imp 6641 8
all 6642
imp 6643 8
imp 6644 8
all 6645
imp 6646 8
imp 6647 8
all 6648
imp 6649 8
imp 6650 329
imp 6651 8
imp 6652 8
imp 206 6653
imp 6654 8
imp 6655 8
all 6656
imp 6657 8
imp 6658 8
all 6659
imp 6660 8
imp 191 6661
all 6662
imp 6663 8
imp 186 6664
imp 6665 8
imp 6666 8
imp 170 6667
imp 6668 8
imp 6669 8
all 6670
imp 6671 8
imp 6672 8
all 6673
imp 6674 8
imp 6675 8
imp 6636 6676
imp 6677 8
imp 6678 8
all 6679
imp 6680 8
imp 1208 6681
all 6682
imp 6683 8
imp 1204 6684
imp 6685 8
imp 6686 8
imp 1189 6687
imp 6688 8
imp 6689 8
imp 1185 6690
imp 6691 8
imp 6692 8
all 6693
imp 6694 8
imp 6695 8
all 6696
imp 6697 8
imp 6698 8
all 6699
imp 6700 8
imp 6701 8
all 6702
imp 6703 8
imp 1173 6704
imp 594 6705
imp 531 6706
imp 1158 6707
imp 1154 6708
imp 6590 6709
imp 854 6710
all 6711
all 6712
all 6713
all 6714
all 6715
all 6716
all 6717
all 6718
all 6719
all 6720
all 6721
all 6722
all 6723
hyp
spec 1348 25 6725
spec 6724 563 6726
spec 6503 59 6727
spec 6267 22 6728
spec 6009 79 6729
spec 5736 72 6730
spec 5432 385 6731
spec 5070 209 6732
spec 4710 12 6733
spec 4308 4 6734
spec 3899 42 6735
spec 3416 50 6736
spec 2917 69 6737
spec 2409 89 6738
spec 1885 2 6739
mp 854 6740 6725
gen 6741
gen 6742
gen 6743
gen 6744
gen 6745
gen 6746
gen 6747
gen 6748
gen 6749
gen 6750
gen 6751
gen 6752
gen 6753
gen 6754
gen 6755
intro 6756
intro 6757
* 171 4
s 6759
= 486 6760
imp 6761 8
all 6762
imp 6763 8
* 2 6760
+ 6765 79
= 12 6766
imp 6767 8
all 6768
imp 6769 8
imp 6770 8
imp 6764 6771
imp 6772 8
= 44 269
imp 6774 8
all 6775
imp 6776 8
= 52 891
imp 6778 8
all 6779
imp 6780 8
+ 1690 69
= 2 6782
imp 6783 8
imp 6781 6784
imp 6785 8
imp 107 6786
imp 88 6787
imp 68 6788
imp 6777 6789
all 6790
all 6791
all 6792
all 6793
imp 6794 8
imp 6773 6795
imp 6796 8
imp 6797 8
imp 21 6798
imp 6799 8
imp 261 3287
imp 6801 8
imp 6802 8
imp 3269 6803
imp 6804 8
imp 6805 8
imp 3254 6806
imp 6807 8
imp 6808 8
all 6809
imp 6810 8
imp 6811 8
all 6812
imp 6813 8
imp 6814 8
all 6815
imp 6816 8
imp 6817 8
all 6818
imp 6819 8
imp 6820 329
imp 6821 8
imp 6822 8
imp 206 6823
imp 6824 8
imp 6825 8
all 6826
imp 6827 8
imp 6828 8
all 6829
imp 6830 8
imp 3236 6831
all 6832
imp 6833 8
imp 3232 6834
imp 6835 8
imp 6836 8
imp 170 6837
imp 6838 8
imp 6839 8
all 6840
imp 6841 8
imp 6842 8
all 6843
imp 6844 8
imp 155 6845
imp 3675 6846
all 6847
all 6848
= 360 1691
imp 6850 8
all 6851
imp 6852 8
+ 1696 72
= 69 6854
imp 6855 8
all 6856
imp 6857 8
imp 6858 8
imp 6853 6859
imp 6860 8
= 44 263
imp 6862 8
all 6863
imp 6864 8
* 269 638
* 6866 890
s 6867
= 52 6868
imp 6869 8
all 6870
imp 6871 8
* 638 890
* 6873 187
s 6874
* 6875 89
+ 6876 69
= 2 6877
imp 6878 8
imp 6872 6879
imp 6880 8
imp 424 6881
imp 409 6882
imp 394 6883
imp 6865 6884
all 6885
all 6886
all 6887
all 6888
imp 6889 8
imp 6861 6890
imp 6891 8
imp 6892 8
imp 170 6893
imp 6894 8
imp 6895 8
imp 6849 6896
imp 6897 8
imp 6898 8
imp 6800 6899
imp 6900 8
imp 6901 8
all 6902
imp 6903 8
imp 6904 8
all 6905
imp 6906 8
imp 6907 8
all 6908
imp 6909 8
imp 6910 8
all 6911
imp 6912 8
imp 6913 8
all 6914
imp 6915 8
imp 6916 8
all 6917
imp 6918 8
imp 6919 8
all 6920
imp 6921 8
imp 6922 8
all 6923
imp 6924 8
= 24 6760
imp 6926 8
all 6927
imp 6928 8
+ 6765 22
= 12 6930
imp 6931 8
all 6932
imp 6933 8
imp 6934 8
imp 6929 6935
imp 6936 8
imp 6937 6795
imp 6938 8
imp 6939 8
imp 21 6940
imp 6941 8
imp 6942 6899
imp 6943 8
imp 6944 8
all 6945
imp 6946 8
imp 6947 8
all 6948
imp 6949 8
imp 6950 8
all 6951
imp 6952 8
imp 6953 8
all 6954
imp 6955 8
imp 6956 8
all 6957
imp 6958 8
imp 6959 8
all 6960
imp 6961 8
imp 6962 8
all 6963
imp 6964 8
imp 6965 8
all 6966
imp 6967 8
s 59
+ 6969 2
* 1689 4
s 6971
= 6970 6972
imp 6973 8
all 6974
imp 6975 8
* 2 6972
+ 6977 59
= 12 6978
imp 6979 8
all 6980
imp 6981 8
imp 6982 8
imp 6976 6983
imp 6984 8
= 52 916
imp 6986 8
all 6987
imp 6988 8
+ 2213 69
= 2 6990
imp 6991 8
imp 6989 6992
imp 6993 8
imp 107 6994
imp 88 6995
imp 68 6996
imp 6865 6997
all 6998
all 6999
all 7000
all 7001
imp 7002 8
imp 6985 7003
imp 7004 8
imp 7005 8
imp 21 7006
imp 7007 8
imp 261 3769
imp 7009 8
imp 7010 8
imp 3751 7011
imp 7012 8
imp 7013 8
imp 3736 7014
imp 7015 8
imp 7016 8
all 7017
imp 7018 8
imp 7019 8
all 7020
imp 7021 8
imp 7022 8
all 7023
imp 7024 8
imp 7025 8
all 7026
imp 7027 8
imp 7028 329
imp 7029 8
imp 7030 8
imp 206 7031
imp 7032 8
imp 7033 8
all 7034
imp 7035 8
imp 7036 8
all 7037
imp 7038 8
imp 3718 7039
all 7040
imp 7041 8
imp 3714 7042
imp 7043 8
imp 7044 8
imp 170 7045
imp 7046 8
imp 7047 8
all 7048
imp 7049 8
imp 7050 8
all 7051
imp 7052 8
imp 155 7053
imp 4150 7054
all 7055
all 7056
= 360 2214
imp 7058 8
all 7059
imp 7060 8
+ 2219 72
= 69 7062
imp 7063 8
all 7064
imp 7065 8
imp 7066 8
imp 7061 7067
imp 7068 8
= 52 1093
imp 7070 8
all 7071
imp 7072 8
* 6868 89
+ 7074 69
= 2 7075
imp 7076 8
imp 7073 7077
imp 7078 8
imp 424 7079
imp 409 7080
imp 394 7081
imp 910 7082
all 7083
all 7084
all 7085
all 7086
imp 7087 8
imp 7069 7088
imp 7089 8
imp 7090 8
imp 170 7091
imp 7092 8
imp 7093 8
imp 7057 7094
imp 7095 8
imp 7096 8
imp 7008 7097
imp 7098 8
imp 7099 8
all 7100
imp 7101 8
imp 7102 8
all 7103
imp 7104 8
imp 7105 8
all 7106
imp 7107 8
imp 7108 8
all 7109
imp 7110 8
imp 7111 8
all 7112
imp 7113 8
imp 7114 8
all 7115
imp 7116 8
imp 7117 8
all 7118
imp 7119 8
imp 7120 8
all 7121
imp 7122 8
= 24 6972
imp 7124 8
all 7125
imp 7126 8
+ 6977 22
= 12 7128
imp 7129 8
all 7130
imp 7131 8
imp 7132 8
imp 7127 7133
imp 7134 8
imp 7135 7003
imp 7136 8
imp 7137 8
imp 21 7138
imp 7139 8
imp 7140 7097
imp 7141 8
imp 7142 8
all 7143
imp 7144 8
imp 7145 8
all 7146
imp 7147 8
imp 7148 8
all 7149
imp 7150 8
imp 7151 8
all 7152
imp 7153 8
imp 7154 8
all 7155
imp 7156 8
imp 7157 8
all 7158
imp 7159 8
imp 7160 8
all 7161
imp 7162 8
imp 7163 8
all 7164
imp 7165 8
imp 1630 1878
imp 7166 7167
imp 7123 7168
imp 854 7169
s 563
+ 7171 2
= 7172 893
imp 7173 8
all 7174
imp 7175 8
+ 898 563
= 12 7177
imp 7178 8
all 7179
imp 7180 8
imp 7181 8
imp 7176 7182
imp 7183 8
imp 7184 931
imp 7185 8
imp 7186 8
imp 21 7187
imp 7188 8
imp 7189 1117
imp 7190 8
imp 7191 8
all 7192
imp 7193 8
imp 7194 8
all 7195
imp 7196 8
imp 7197 8
all 7198
imp 7199 8
imp 7200 8
all 7201
imp 7202 8
imp 7203 8
all 7204
imp 7205 8
imp 7206 8
all 7207
imp 7208 8
imp 7209 8
all 7210
imp 7211 8
imp 7212 8
all 7213
imp 7214 8
imp 2162 2401
imp 1143 7216
imp 7215 7217
imp 854 7218
all 7219
= 24 1374
imp 7221 8
all 7222
imp 7223 8
+ 1379 22
= 12 7225
imp 7226 8
all 7227
imp 7228 8
imp 7229 8
imp 7224 7230
imp 7231 8
imp 7232 1407
imp 7233 8
imp 7234 8
imp 21 7235
imp 7236 8
imp 7237 1587
imp 7238 8
imp 7239 8
all 7240
imp 7241 8
imp 7242 8
all 7243
imp 7244 8
imp 7245 8
all 7246
imp 7247 8
imp 7248 8
all 7249
imp 7250 8
imp 7251 8
all 7252
imp 7253 8
imp 7254 8
all 7255
imp 7256 8
imp 7257 8
all 7258
imp 7259 8
imp 7260 8
all 7261
imp 7262 8
imp 531 2908
imp 1613 7264
imp 7263 7265
imp 854 7266
all 7267
all 7268
= 24 1910
imp 7270 8
all 7271
imp 7272 8
+ 1915 22
= 12 7274
imp 7275 8
all 7276
imp 7277 8
imp 7278 8
imp 7273 7279
imp 7280 8
imp 1556 124
all 7282
all 7283
all 7284
all 7285
imp 7286 8
imp 7281 7287
imp 7288 8
imp 7289 8
imp 21 7290
imp 7291 8
imp 2005 292
imp 7293 8
imp 7294 8
imp 1990 7295
imp 7296 8
imp 7297 8
all 7298
imp 7299 8
imp 7300 8
all 7301
imp 7302 8
imp 7303 8
all 7304
imp 7305 8
imp 7306 8
all 7307
imp 7308 8
imp 7309 329
imp 7310 8
imp 7311 8
imp 206 7312
imp 7313 8
imp 7314 8
all 7315
imp 7316 8
imp 7317 8
all 7318
imp 7319 8
imp 1971 7320
all 7321
imp 7322 8
imp 1967 7323
imp 7324 8
imp 7325 8
imp 170 7326
imp 7327 8
imp 7328 8
all 7329
imp 7330 8
imp 7331 8
all 7332
imp 7333 8
imp 155 7334
imp 1951 7335
all 7336
all 7337
* 2091 108
s 7339
= 52 7340
imp 7341 8
all 7342
imp 7343 8
* 1557 114
s 7345
* 7346 89
+ 7347 69
= 2 7348
imp 7349 8
imp 7344 7350
imp 7351 8
imp 424 7352
imp 409 7353
imp 394 7354
imp 2090 7355
all 7356
all 7357
all 7358
all 7359
imp 7360 8
imp 2086 7361
imp 7362 8
imp 7363 8
imp 170 7364
imp 7365 8
imp 7366 8
imp 7338 7367
imp 7368 8
imp 7369 8
imp 7292 7370
imp 7371 8
imp 7372 8
all 7373
imp 7374 8
imp 7375 8
all 7376
imp 7377 8
imp 7378 8
all 7379
imp 7380 8
imp 7381 8
all 7382
imp 7383 8
imp 7384 8
all 7385
imp 7386 8
imp 7387 8
all 7388
imp 7389 8
imp 7390 8
all 7391
imp 7392 8
imp 7393 8
all 7394
imp 7395 8
imp 1923 7287
imp 7397 8
imp 7398 8
imp 21 7399
imp 7400 8
imp 7401 7370
imp 7402 8
imp 7403 8
all 7404
imp 7405 8
imp 7406 8
all 7407
imp 7408 8
imp 7409 8
all 7410
imp 7411 8
imp 7412 8
all 7413
imp 7414 8
imp 7415 8
all 7416
imp 7417 8
imp 7418 8
all 7419
imp 7420 8
imp 7421 8
all 7422
imp 7423 8
imp 7424 8
all 7425
imp 7426 8
imp 3193 540
all 7428
all 7429
imp 3193 559
all 7431
all 7432
imp 3269 709
imp 7434 8
imp 7435 8
imp 3254 7436
imp 7437 8
imp 7438 8
all 7439
imp 7440 8
imp 7441 8
all 7442
imp 7443 8
imp 7444 8
all 7445
imp 7446 8
imp 7447 8
all 7448
imp 7449 8
imp 7450 329
imp 7451 8
imp 7452 8
imp 206 7453
imp 7454 8
imp 7455 8
all 7456
imp 7457 8
imp 7458 8
all 7459
imp 7460 8
imp 3236 7461
all 7462
imp 7463 8
imp 3232 7464
imp 7465 8
imp 7466 8
imp 170 7467
imp 7468 8
imp 7469 8
all 7470
imp 7471 8
imp 7472 8
all 7473
imp 7474 8
imp 3269 769
imp 7476 8
imp 7477 8
imp 3254 7478
imp 7479 8
imp 7480 8
all 7481
imp 7482 8
imp 7483 8
all 7484
imp 7485 8
imp 7486 8
all 7487
imp 7488 8
imp 7489 8
all 7490
imp 7491 8
imp 7492 329
imp 7493 8
imp 7494 8
imp 206 7495
imp 7496 8
imp 7497 8
all 7498
imp 7499 8
imp 7500 8
all 7501
imp 7502 8
imp 3236 7503
all 7504
imp 7505 8
imp 3232 7506
imp 7507 8
imp 7508 8
imp 170 7509
imp 7510 8
imp 7511 8
all 7512
imp 7513 8
imp 7514 8
all 7515
imp 7516 8
imp 7517 8
imp 7475 7518
imp 7519 8
imp 7520 8
all 7521
imp 7522 8
imp 1708 7523
all 7524
imp 7525 8
imp 3220 7526
imp 7527 8
imp 7528 8
imp 7433 7529
imp 7530 8
imp 7531 8
imp 7430 7532
imp 7533 8
imp 7534 8
all 7535
imp 7536 8
imp 7537 8
all 7538
imp 7539 8
imp 7540 8
all 7541
imp 7542 8
imp 7543 8
all 7544
imp 7545 8
imp 531 7546
imp 7427 7547
imp 7396 7548
imp 854 7549
all 7550
all 7551
all 7552
= 24 2430
imp 7554 8
all 7555
imp 7556 8
+ 2435 22
= 12 7558
imp 7559 8
all 7560
imp 7561 8
imp 7562 8
imp 7557 7563
imp 7564 8
imp 2090 124
all 7566
all 7567
all 7568
all 7569
imp 7570 8
imp 7565 7571
imp 7572 8
imp 7573 8
imp 21 7574
imp 7575 8
imp 2524 292
imp 7577 8
imp 7578 8
imp 2509 7579
imp 7580 8
imp 7581 8
all 7582
imp 7583 8
imp 7584 8
all 7585
imp 7586 8
imp 7587 8
all 7588
imp 7589 8
imp 7590 8
all 7591
imp 7592 8
imp 7593 329
imp 7594 8
imp 7595 8
imp 206 7596
imp 7597 8
imp 7598 8
all 7599
imp 7600 8
imp 7601 8
all 7602
imp 7603 8
imp 2490 7604
all 7605
imp 7606 8
imp 2486 7607
imp 7608 8
imp 7609 8
imp 170 7610
imp 7611 8
imp 7612 8
all 7613
imp 7614 8
imp 7615 8
all 7616
imp 7617 8
imp 155 7618
imp 2470 7619
all 7620
all 7621
* 229 136
* 7623 108
s 7624
= 52 7625
imp 7626 8
all 7627
imp 7628 8
* 648 108
* 7630 114
s 7631
* 7632 89
+ 7633 69
= 2 7634
imp 7635 8
imp 7629 7636
imp 7637 8
imp 424 7638
imp 409 7639
imp 394 7640
imp 2607 7641
all 7642
all 7643
all 7644
all 7645
imp 7646 8
imp 2603 7647
imp 7648 8
imp 7649 8
imp 170 7650
imp 7651 8
imp 7652 8
imp 7622 7653
imp 7654 8
imp 7655 8
imp 7576 7656
imp 7657 8
imp 7658 8
all 7659
imp 7660 8
imp 7661 8
all 7662
imp 7663 8
imp 7664 8
all 7665
imp 7666 8
imp 7667 8
all 7668
imp 7669 8
imp 7670 8
all 7671
imp 7672 8
imp 7673 8
all 7674
imp 7675 8
imp 7676 8
all 7677
imp 7678 8
imp 7679 8
all 7680
imp 7681 8
imp 2443 7571
imp 7683 8
imp 7684 8
imp 21 7685
imp 7686 8
imp 7687 7656
imp 7688 8
imp 7689 8
all 7690
imp 7691 8
imp 7692 8
all 7693
imp 7694 8
imp 7695 8
all 7696
imp 7697 8
imp 7698 8
all 7699
imp 7700 8
imp 7701 8
all 7702
imp 7703 8
imp 7704 8
all 7705
imp 7706 8
imp 7707 8
all 7708
imp 7709 8
imp 7710 8
all 7711
imp 7712 8
imp 3675 540
all 7714
all 7715
imp 3675 559
all 7717
all 7718
imp 3751 709
imp 7720 8
imp 7721 8
imp 3736 7722
imp 7723 8
imp 7724 8
all 7725
imp 7726 8
imp 7727 8
all 7728
imp 7729 8
imp 7730 8
all 7731
imp 7732 8
imp 7733 8
all 7734
imp 7735 8
imp 7736 329
imp 7737 8
imp 7738 8
imp 206 7739
imp 7740 8
imp 7741 8
all 7742
imp 7743 8
imp 7744 8
all 7745
imp 7746 8
imp 3718 7747
all 7748
imp 7749 8
imp 3714 7750
imp 7751 8
imp 7752 8
imp 170 7753
imp 7754 8
imp 7755 8
all 7756
imp 7757 8
imp 7758 8
all 7759
imp 7760 8
imp 3751 769
imp 7762 8
imp 7763 8
imp 3736 7764
imp 7765 8
imp 7766 8
all 7767
imp 7768 8
imp 7769 8
all 7770
imp 7771 8
imp 7772 8
all 7773
imp 7774 8
imp 7775 8
all 7776
imp 7777 8
imp 7778 329
imp 7779 8
imp 7780 8
imp 206 7781
imp 7782 8
imp 7783 8
all 7784
imp 7785 8
imp 7786 8
all 7787
imp 7788 8
imp 3718 7789
all 7790
imp 7791 8
imp 3714 7792
imp 7793 8
imp 7794 8
imp 170 7795
imp 7796 8
imp 7797 8
all 7798
imp 7799 8
imp 7800 8
all 7801
imp 7802 8
imp 7803 8
imp 7761 7804
imp 7805 8
imp 7806 8
all 7807
imp 7808 8
imp 2231 7809
all 7810
imp 7811 8
imp 3702 7812
imp 7813 8
imp 7814 8
imp 7719 7815
imp 7816 8
imp 7817 8
imp 7716 7818
imp 7819 8
imp 7820 8
all 7821
imp 7822 8
imp 7823 8
all 7824
imp 7825 8
imp 7826 8
all 7827
imp 7828 8
imp 7829 8
all 7830
imp 7831 8
imp 531 7832
imp 7713 7833
imp 7682 7834
imp 854 7835
all 7836
all 7837
all 7838
all 7839
imp 5607 292
imp 7841 8
imp 7842 8
imp 5592 7843
imp 7844 8
imp 7845 8
all 7846
imp 7847 8
imp 7848 8
all 7849
imp 7850 8
imp 7851 8
all 7852
imp 7853 8
imp 7854 8
all 7855
imp 7856 8
imp 7857 329
imp 7858 8
imp 7859 8
imp 206 7860
imp 7861 8
imp 7862 8
all 7863
imp 7864 8
imp 7865 8
all 7866
imp 7867 8
imp 191 7868
all 7869
imp 7870 8
imp 186 7871
imp 7872 8
imp 7873 8
imp 170 7874
imp 7875 8
imp 7876 8
all 7877
imp 7878 8
imp 7879 8
all 7880
imp 7881 8
imp 155 7882
imp 2970 7883
all 7884
all 7885
imp 3107 443
all 7887
all 7888
all 7889
all 7890
imp 7891 8
imp 3103 7892
imp 7893 8
imp 7894 8
imp 170 7895
imp 7896 8
imp 7897 8
imp 7886 7898
imp 7899 8
imp 7900 8
imp 135 7901
imp 7902 8
imp 7903 8
all 7904
imp 7905 8
imp 7906 8
all 7907
imp 7908 8
imp 7909 8
all 7910
imp 7911 8
imp 7912 8
all 7913
imp 7914 8
imp 7915 8
all 7916
imp 7917 8
imp 7918 8
all 7919
imp 7920 8
imp 7921 8
all 7922
imp 7923 8
imp 7924 8
all 7925
imp 7926 8
imp 503 7901
imp 7928 8
imp 7929 8
all 7930
imp 7931 8
imp 7932 8
all 7933
imp 7934 8
imp 7935 8
all 7936
imp 7937 8
imp 7938 8
all 7939
imp 7940 8
imp 7941 8
all 7942
imp 7943 8
imp 7944 8
all 7945
imp 7946 8
imp 7947 8
all 7948
imp 7949 8
imp 7950 8
all 7951
imp 7952 8
* 641 965
s 7954
= 44 7955
imp 7956 8
all 7957
imp 7958 8
* 2 7955
+ 7960 42
= 972 7961
imp 7962 8
all 7963
imp 7964 8
imp 7965 8
imp 7959 7966
imp 7967 8
* 641 982
s 7969
= 52 7970
imp 7971 8
all 7972
imp 7973 8
* 2 7970
+ 7975 50
= 989 7976
imp 7977 8
all 7978
imp 7979 8
imp 7980 8
imp 7974 7981
imp 7982 8
imp 7983 709
imp 7984 8
imp 7985 8
imp 7968 7986
imp 7987 8
imp 7988 8
all 7989
imp 7990 8
imp 7991 8
all 7992
imp 7993 8
imp 7994 8
all 7995
imp 7996 8
imp 7997 8
all 7998
imp 7999 8
imp 8000 329
imp 8001 8
imp 8002 8
imp 206 8003
imp 8004 8
imp 8005 8
all 8006
imp 8007 8
imp 8008 8
all 8009
imp 8010 8
imp 637 8011
all 8012
imp 8013 8
imp 633 8014
imp 8015 8
imp 8016 8
imp 170 8017
imp 8018 8
imp 8019 8
all 8020
imp 8021 8
imp 8022 8
all 8023
imp 8024 8
imp 7983 769
imp 8026 8
imp 8027 8
imp 7968 8028
imp 8029 8
imp 8030 8
all 8031
imp 8032 8
imp 8033 8
all 8034
imp 8035 8
imp 8036 8
all 8037
imp 8038 8
imp 8039 8
all 8040
imp 8041 8
imp 8042 329
imp 8043 8
imp 8044 8
imp 206 8045
imp 8046 8
imp 8047 8
all 8048
imp 8049 8
imp 8050 8
all 8051
imp 8052 8
imp 637 8053
all 8054
imp 8055 8
imp 633 8056
imp 8057 8
imp 8058 8
imp 170 8059
imp 8060 8
imp 8061 8
all 8062
imp 8063 8
imp 8064 8
all 8065
imp 8066 8
imp 8067 8
imp 8025 8068
imp 8069 8
imp 8070 8
all 8071
imp 8072 8
imp 2738 8073
all 8074
imp 8075 8
imp 614 8076
imp 8077 8
imp 8078 8
imp 562 8079
imp 8080 8
imp 8081 8
imp 543 8082
imp 8083 8
imp 8084 8
all 8085
imp 8086 8
imp 8087 8
all 8088
imp 8089 8
imp 8090 8
all 8091
imp 8092 8
imp 8093 8
all 8094
imp 8095 8
imp 531 8096
imp 7953 8097
imp 7927 8098
imp 854 8099
all 8100
all 8101
all 8102
all 8103
all 8104
imp 5879 292
imp 8106 8
imp 8107 8
imp 5864 8108
imp 8109 8
imp 8110 8
all 8111
imp 8112 8
imp 8113 8
all 8114
imp 8115 8
imp 8116 8
all 8117
imp 8118 8
imp 8119 8
all 8120
imp 8121 8
imp 8122 329
imp 8123 8
imp 8124 8
imp 206 8125
imp 8126 8
imp 8127 8
all 8128
imp 8129 8
imp 8130 8
all 8131
imp 8132 8
imp 191 8133
all 8134
imp 8135 8
imp 186 8136
imp 8137 8
imp 8138 8
imp 170 8139
imp 8140 8
imp 8141 8
all 8142
imp 8143 8
imp 8144 8
all 8145
imp 8146 8
imp 155 8147
imp 140 8148
all 8149
all 8150
imp 8151 455
imp 8152 8
imp 8153 8
imp 135 8154
imp 8155 8
imp 8156 8
all 8157
imp 8158 8
imp 8159 8
all 8160
imp 8161 8
imp 8162 8
all 8163
imp 8164 8
imp 8165 8
all 8166
imp 8167 8
imp 8168 8
all 8169
imp 8170 8
imp 8171 8
all 8172
imp 8173 8
imp 8174 8
all 8175
imp 8176 8
imp 8177 8
all 8178
imp 8179 8
imp 503 8154
imp 8181 8
imp 8182 8
all 8183
imp 8184 8
imp 8185 8
all 8186
imp 8187 8
imp 8188 8
all 8189
imp 8190 8
imp 8191 8
all 8192
imp 8193 8
imp 8194 8
all 8195
imp 8196 8
imp 8197 8
all 8198
imp 8199 8
imp 8200 8
all 8201
imp 8202 8
imp 8203 8
all 8204
imp 8205 8
* 641 972
s 8207
= 44 8208
imp 8209 8
all 8210
imp 8211 8
* 2 8208
+ 8213 42
= 1447 8214
imp 8215 8
all 8216
imp 8217 8
imp 8218 8
imp 8212 8219
imp 8220 8
* 641 989
s 8222
= 52 8223
imp 8224 8
all 8225
imp 8226 8
* 2 8223
+ 8228 50
= 965 8229
imp 8230 8
all 8231
imp 8232 8
imp 8233 8
imp 8227 8234
imp 8235 8
imp 8236 709
imp 8237 8
imp 8238 8
imp 8221 8239
imp 8240 8
imp 8241 8
all 8242
imp 8243 8
imp 8244 8
all 8245
imp 8246 8
imp 8247 8
all 8248
imp 8249 8
imp 8250 8
all 8251
imp 8252 8
imp 8253 329
imp 8254 8
imp 8255 8
imp 206 8256
imp 8257 8
imp 8258 8
all 8259
imp 8260 8
imp 8261 8
all 8262
imp 8263 8
imp 637 8264
all 8265
imp 8266 8
imp 633 8267
imp 8268 8
imp 8269 8
imp 170 8270
imp 8271 8
imp 8272 8
all 8273
imp 8274 8
imp 8275 8
all 8276
imp 8277 8
imp 8236 769
imp 8279 8
imp 8280 8
imp 8221 8281
imp 8282 8
imp 8283 8
all 8284
imp 8285 8
imp 8286 8
all 8287
imp 8288 8
imp 8289 8
all 8290
imp 8291 8
imp 8292 8
all 8293
imp 8294 8
imp 8295 329
imp 8296 8
imp 8297 8
imp 206 8298
imp 8299 8
imp 8300 8
all 8301
imp 8302 8
imp 8303 8
all 8304
imp 8305 8
imp 637 8306
all 8307
imp 8308 8
imp 633 8309
imp 8310 8
imp 8311 8
imp 170 8312
imp 8313 8
imp 8314 8
all 8315
imp 8316 8
imp 8317 8
all 8318
imp 8319 8
imp 8320 8
imp 8278 8321
imp 8322 8
imp 8323 8
all 8324
imp 8325 8
imp 618 8326
all 8327
imp 8328 8
imp 614 8329
imp 8330 8
imp 8331 8
imp 562 8332
imp 8333 8
imp 8334 8
imp 543 8335
imp 8336 8
imp 8337 8
all 8338
imp 8339 8
imp 8340 8
all 8341
imp 8342 8
imp 8343 8
all 8344
imp 8345 8
imp 8346 8
all 8347
imp 8348 8
imp 531 8349
imp 8206 8350
imp 8180 8351
imp 854 8352
all 8353
all 8354
all 8355
all 8356
all 8357
all 8358
imp 6136 292
imp 8360 8
imp 8361 8
imp 6129 8362
imp 8363 8
imp 8364 8
all 8365
imp 8366 8
imp 8367 8
all 8368
imp 8369 8
imp 8370 8
all 8371
imp 8372 8
imp 8373 8
all 8374
imp 8375 8
imp 8376 329
imp 8377 8
imp 8378 8
imp 206 8379
imp 8380 8
imp 8381 8
all 8382
imp 8383 8
imp 8384 8
all 8385
imp 8386 8
imp 191 8387
all 8388
imp 8389 8
imp 186 8390
imp 8391 8
imp 8392 8
imp 170 8393
imp 8394 8
imp 8395 8
all 8396
imp 8397 8
imp 8398 8
all 8399
imp 8400 8
imp 155 8401
imp 140 8402
all 8403
all 8404
imp 8405 455
imp 8406 8
imp 8407 8
imp 135 8408
imp 8409 8
imp 8410 8
all 8411
imp 8412 8
imp 8413 8
all 8414
imp 8415 8
imp 8416 8
all 8417
imp 8418 8
imp 8419 8
all 8420
imp 8421 8
imp 8422 8
all 8423
imp 8424 8
imp 8425 8
all 8426
imp 8427 8
imp 8428 8
all 8429
imp 8430 8
imp 8431 8
all 8432
imp 8433 8
imp 503 8408
imp 8435 8
imp 8436 8
all 8437
imp 8438 8
imp 8439 8
all 8440
imp 8441 8
imp 8442 8
all 8443
imp 8444 8
imp 8445 8
all 8446
imp 8447 8
imp 8448 8
all 8449
imp 8450 8
imp 8451 8
all 8452
imp 8453 8
imp 8454 8
all 8455
imp 8456 8
imp 8457 8
all 8458
imp 8459 8
* 641 1447
s 8461
= 44 8462
imp 8463 8
all 8464
imp 8465 8
* 2 8462
+ 8467 42
= 1981 8468
imp 8469 8
all 8470
imp 8471 8
imp 8472 8
imp 8466 8473
imp 8474 8
= 972 666
imp 8476 8
all 8477
imp 8478 8
imp 8479 8
imp 663 8480
imp 8481 8
imp 8482 709
imp 8483 8
imp 8484 8
imp 8475 8485
imp 8486 8
imp 8487 8
all 8488
imp 8489 8
imp 8490 8
all 8491
imp 8492 8
imp 8493 8
all 8494
imp 8495 8
imp 8496 8
all 8497
imp 8498 8
imp 8499 329
imp 8500 8
imp 8501 8
imp 206 8502
imp 8503 8
imp 8504 8
all 8505
imp 8506 8
imp 8507 8
all 8508
imp 8509 8
imp 637 8510
all 8511
imp 8512 8
imp 633 8513
imp 8514 8
imp 8515 8
imp 170 8516
imp 8517 8
imp 8518 8
all 8519
imp 8520 8
imp 8521 8
all 8522
imp 8523 8
imp 8482 769
imp 8525 8
imp 8526 8
imp 8475 8527
imp 8528 8
imp 8529 8
all 8530
imp 8531 8
imp 8532 8
all 8533
imp 8534 8
imp 8535 8
all 8536
imp 8537 8
imp 8538 8
all 8539
imp 8540 8
imp 8541 329
imp 8542 8
imp 8543 8
imp 206 8544
imp 8545 8
imp 8546 8
all 8547
imp 8548 8
imp 8549 8
all 8550
imp 8551 8
imp 637 8552
all 8553
imp 8554 8
imp 633 8555
imp 8556 8
imp 8557 8
imp 170 8558
imp 8559 8
imp 8560 8
all 8561
imp 8562 8
imp 8563 8
all 8564
imp 8565 8
imp 8566 8
imp 8524 8567
imp 8568 8
imp 8569 8
all 8570
imp 8571 8
imp 618 8572
all 8573
imp 8574 8
imp 614 8575
imp 8576 8
imp 8577 8
imp 562 8578
imp 8579 8
imp 8580 8
imp 543 8581
imp 8582 8
imp 8583 8
all 8584
imp 8585 8
imp 8586 8
all 8587
imp 8588 8
imp 8589 8
all 8590
imp 8591 8
imp 8592 8
all 8593
imp 8594 8
imp 531 8595
imp 8460 8596
imp 8434 8597
imp 854 8598
all 8599
all 8600
all 8601
all 8602
all 8603
all 8604
all 8605
imp 6377 295
imp 8607 8
imp 8608 8
all 8609
imp 8610 8
imp 8611 8
all 8612
imp 8613 8
imp 8614 8
all 8615
imp 8616 8
imp 8617 8
all 8618
imp 8619 8
imp 8620 329
imp 8621 8
imp 8622 8
imp 206 8623
imp 8624 8
imp 8625 8
all 8626
imp 8627 8
imp 8628 8
all 8629
imp 8630 8
imp 191 8631
all 8632
imp 8633 8
imp 186 8634
imp 8635 8
imp 8636 8
imp 170 8637
imp 8638 8
imp 8639 8
all 8640
imp 8641 8
imp 8642 8
all 8643
imp 8644 8
imp 155 8645
imp 140 8646
all 8647
all 8648
imp 8649 455
imp 8650 8
imp 8651 8
imp 135 8652
imp 8653 8
imp 8654 8
all 8655
imp 8656 8
imp 8657 8
all 8658
imp 8659 8
imp 8660 8
all 8661
imp 8662 8
imp 8663 8
all 8664
imp 8665 8
imp 8666 8
all 8667
imp 8668 8
imp 8669 8
all 8670
imp 8671 8
imp 8672 8
all 8673
imp 8674 8
imp 8675 8
all 8676
imp 8677 8
imp 503 8652
imp 8679 8
imp 8680 8
all 8681
imp 8682 8
imp 8683 8
all 8684
imp 8685 8
imp 8686 8
all 8687
imp 8688 8
imp 8689 8
all 8690
imp 8691 8
imp 8692 8
all 8693
imp 8694 8
imp 8695 8
all 8696
imp 8697 8
imp 8698 8
all 8699
imp 8700 8
imp 8701 8
all 8702
imp 8703 8
* 641 1981
s 8705
= 44 8706
imp 8707 8
all 8708
imp 8709 8
* 2 8706
+ 8711 42
= 2500 8712
imp 8713 8
all 8714
imp 8715 8
imp 8716 8
imp 8710 8717
imp 8718 8
imp 8719 712
imp 8720 8
imp 8721 8
all 8722
imp 8723 8
imp 8724 8
all 8725
imp 8726 8
imp 8727 8
all 8728
imp 8729 8
imp 8730 8
all 8731
imp 8732 8
imp 8733 329
imp 8734 8
imp 8735 8
imp 206 8736
imp 8737 8
imp 8738 8
all 8739
imp 8740 8
imp 8741 8
all 8742
imp 8743 8
imp 637 8744
all 8745
imp 8746 8
imp 633 8747
imp 8748 8
imp 8749 8
imp 170 8750
imp 8751 8
imp 8752 8
all 8753
imp 8754 8
imp 8755 8
all 8756
imp 8757 8
imp 8719 772
imp 8759 8
imp 8760 8
all 8761
imp 8762 8
imp 8763 8
all 8764
imp 8765 8
imp 8766 8
all 8767
imp 8768 8
imp 8769 8
all 8770
imp 8771 8
imp 8772 329
imp 8773 8
imp 8774 8
imp 206 8775
imp 8776 8
imp 8777 8
all 8778
imp 8779 8
imp 8780 8
all 8781
imp 8782 8
imp 637 8783
all 8784
imp 8785 8
imp 633 8786
imp 8787 8
imp 8788 8
imp 170 8789
imp 8790 8
imp 8791 8
all 8792
imp 8793 8
imp 8794 8
all 8795
imp 8796 8
imp 8797 8
imp 8758 8798
imp 8799 8
imp 8800 8
all 8801
imp 8802 8
imp 618 8803
all 8804
imp 8805 8
imp 614 8806
imp 8807 8
imp 8808 8
imp 562 8809
imp 8810 8
imp 8811 8
imp 543 8812
imp 8813 8
imp 8814 8
all 8815
imp 8816 8
imp 8817 8
all 8818
imp 8819 8
imp 8820 8
all 8821
imp 8822 8
imp 8823 8
all 8824
imp 8825 8
imp 531 8826
imp 8704 8827
imp 8678 8828
imp 854 8829
all 8830
all 8831
all 8832
all 8833
all 8834
all 8835
all 8836
all 8837
imp 6597 295
imp 8839 8
imp 8840 8
all 8841
imp 8842 8
imp 8843 8
all 8844
imp 8845 8
imp 8846 8
all 8847
imp 8848 8
imp 8849 8
all 8850
imp 8851 8
imp 8852 329
imp 8853 8
imp 8854 8
imp 206 8855
imp 8856 8
imp 8857 8
all 8858
imp 8859 8
imp 8860 8
all 8861
imp 8862 8
imp 191 8863
all 8864
imp 8865 8
imp 186 8866
imp 8867 8
imp 8868 8
imp 170 8869
imp 8870 8
imp 8871 8
all 8872
imp 8873 8
imp 8874 8
all 8875
imp 8876 8
imp 155 8877
imp 140 8878
all 8879
all 8880
imp 8881 455
imp 8882 8
imp 8883 8
imp 135 8884
imp 8885 8
imp 8886 8
all 8887
imp 8888 8
imp 8889 8
all 8890
imp 8891 8
imp 8892 8
all 8893
imp 8894 8
imp 8895 8
all 8896
imp 8897 8
imp 8898 8
all 8899
imp 8900 8
imp 8901 8
all 8902
imp 8903 8
imp 8904 8
all 8905
imp 8906 8
imp 8907 8
all 8908
imp 8909 8
imp 503 8884
imp 8911 8
imp 8912 8
all 8913
imp 8914 8
imp 8915 8
all 8916
imp 8917 8
imp 8918 8
all 8919
imp 8920 8
imp 8921 8
all 8922
imp 8923 8
imp 8924 8
all 8925
imp 8926 8
imp 8927 8
all 8928
imp 8929 8
imp 8930 8
all 8931
imp 8932 8
imp 8933 8
all 8934
imp 8935 8
= 3000 650
imp 8937 8
all 8938
imp 8939 8
imp 8940 8
imp 647 8941
imp 8942 8
imp 8943 712
imp 8944 8
imp 8945 8
all 8946
imp 8947 8
imp 8948 8
all 8949
imp 8950 8
imp 8951 8
all 8952
imp 8953 8
imp 8954 8
all 8955
imp 8956 8
imp 8957 329
imp 8958 8
imp 8959 8
imp 206 8960
imp 8961 8
imp 8962 8
all 8963
imp 8964 8
imp 8965 8
all 8966
imp 8967 8
imp 637 8968
all 8969
imp 8970 8
imp 633 8971
imp 8972 8
imp 8973 8
imp 170 8974
imp 8975 8
imp 8976 8
all 8977
imp 8978 8
imp 8979 8
all 8980
imp 8981 8
imp 8943 772
imp 8983 8
imp 8984 8
all 8985
imp 8986 8
imp 8987 8
all 8988
imp 8989 8
imp 8990 8
all 8991
imp 8992 8
imp 8993 8
all 8994
imp 8995 8
imp 8996 329
imp 8997 8
imp 8998 8
imp 206 8999
imp 9000 8
imp 9001 8
all 9002
imp 9003 8
imp 9004 8
all 9005
imp 9006 8
imp 637 9007
all 9008
imp 9009 8
imp 633 9010
imp 9011 8
imp 9012 8
imp 170 9013
imp 9014 8
imp 9015 8
all 9016
imp 9017 8
imp 9018 8
all 9019
imp 9020 8
imp 9021 8
imp 8982 9022
imp 9023 8
imp 9024 8
all 9025
imp 9026 8
imp 618 9027
all 9028
imp 9029 8
imp 614 9030
imp 9031 8
imp 9032 8
imp 562 9033
imp 9034 8
imp 9035 8
imp 543 9036
imp 9037 8
imp 9038 8
all 9039
imp 9040 8
imp 9041 8
all 9042
imp 9043 8
imp 9044 8
all 9045
imp 9046 8
imp 9047 8
all 9048
imp 9049 8
imp 531 9050
imp 8936 9051
imp 8910 9052
imp 854 9053
all 9054
all 9055
all 9056
all 9057
all 9058
all 9059
all 9060
all 9061
all 9062
spec 865 25 6725
spec 9063 563 9064
spec 8838 59 9065
spec 8606 22 9066
spec 8359 79 9067
spec 8105 72 9068
spec 7840 385 9069
spec 7553 209 9070
spec 7269 69 9071
spec 7220 89 9072
spec 7170 2 9073
mp 854 9074 6725
= 91 12
imp 9076 8
all 9077
imp 9078 8
imp 6968 8
imp 9079 9080
= 91 209
imp 9082 8
all 9083
imp 9084 8
imp 7123 8
imp 9085 9086
imp 9087 8
imp 1642 9088
imp 1624 9089
spec 1149 69 6725
spec 9090 2 9091
mp 1154 9092 6725
mp 594 9093 6725
mp 6968 6725 6725
intro 9095
intro 9096
mp 9081 9094 9097
intro 9098
dne 9099
mp 6968 9075 9100
imp 6925 8
imp 9079 9102
imp 7166 8
imp 9085 9104
imp 9105 8
imp 1657 9106
imp 1628 9107
spec 1149 89 6725
spec 9108 2 9109
mp 1158 9110 6725
mp 1173 9111 6725
mp 6925 6725 6725
intro 9113
intro 9114
mp 9103 9112 9115
intro 9116
dne 9117
mp 6925 9101 9118
mp 531 9119 6725
intro 9120
intro 9121
intro 9122
intro 9123
intro 9124
intro 9125
intro 9126
gen 9127
gen 9128
gen 9129
gen 9130
gen 9131
gen 9132
gen 9133
gen 9134
gen 9135
gen 9136
gen 9137
gen 9138
gen 9139
gen 9140
gen 9141
mp 1349 6758 9142
intro 9143
* 115 4
s 9145
= 6970 9146
imp 9147 8
all 9148
imp 9149 8
* 2 9146
+ 9151 59
= 12 9152
imp 9153 8
all 9154
imp 9155 8
imp 9156 8
imp 9150 9157
imp 9158 8
= 52 2695
imp 9160 8
all 9161
imp 9162 8
* 109 89
+ 9164 69
= 2 9165
imp 9166 8
imp 9163 9167
imp 9168 8
imp 107 9169
imp 88 9170
imp 68 9171
imp 378 9172
all 9173
all 9174
all 9175
all 9176
imp 9177 8
imp 9159 9178
imp 9179 8
imp 9180 8
imp 21 9181
imp 9182 8
imp 261 1759
imp 9184 8
imp 9185 8
imp 1741 9186
imp 9187 8
imp 9188 8
imp 1726 9189
imp 9190 8
imp 9191 8
all 9192
imp 9193 8
imp 9194 8
all 9195
imp 9196 8
imp 9197 8
all 9198
imp 9199 8
imp 9200 8
all 9201
imp 9202 8
imp 9203 329
imp 9204 8
imp 9205 8
imp 206 9206
imp 9207 8
imp 9208 8
all 9209
imp 9210 8
imp 9211 8
all 9212
imp 9213 8
imp 1708 9214
all 9215
imp 9216 8
imp 1704 9217
imp 9218 8
imp 9219 8
imp 170 9220
imp 9221 8
imp 9222 8
all 9223
imp 9224 8
imp 9225 8
all 9226
imp 9227 8
imp 155 9228
imp 2181 9229
all 9230
all 9231
s 9164
= 360 9233
imp 9234 8
all 9235
imp 9236 8
* 2 9233
+ 9238 72
= 69 9239
imp 9240 8
all 9241
imp 9242 8
imp 9243 8
imp 9237 9244
imp 9245 8
= 44 890
imp 9247 8
all 9248
imp 9249 8
* 187 45
* 9251 136
s 9252
= 52 9253
imp 9254 8
all 9255
imp 9256 8
* 427 89
+ 9258 69
= 2 9259
imp 9260 8
imp 9257 9261
imp 9262 8
imp 424 9263
imp 409 9264
imp 394 9265
imp 9250 9266
all 9267
all 9268
all 9269
all 9270
imp 9271 8
imp 9246 9272
imp 9273 8
imp 9274 8
imp 170 9275
imp 9276 8
imp 9277 8
imp 9232 9278
imp 9279 8
imp 9280 8
imp 9183 9281
imp 9282 8
imp 9283 8
all 9284
imp 9285 8
imp 9286 8
all 9287
imp 9288 8
imp 9289 8
all 9290
imp 9291 8
imp 9292 8
all 9293
imp 9294 8
imp 9295 8
all 9296
imp 9297 8
imp 9298 8
all 9299
imp 9300 8
imp 9301 8
all 9302
imp 9303 8
imp 9304 8
all 9305
imp 9306 8
= 24 9146
imp 9308 8
all 9309
imp 9310 8
+ 9151 22
= 12 9312
imp 9313 8
all 9314
imp 9315 8
imp 9316 8
imp 9311 9317
imp 9318 8
imp 9319 9178
imp 9320 8
imp 9321 8
imp 21 9322
imp 9323 8
imp 9324 9281
imp 9325 8
imp 9326 8
all 9327
imp 9328 8
imp 9329 8
all 9330
imp 9331 8
imp 9332 8
all 9333
imp 9334 8
imp 9335 8
all 9336
imp 9337 8
imp 9338 8
all 9339
imp 9340 8
imp 9341 8
all 9342
imp 9343 8
imp 9344 8
all 9345
imp 9346 8
imp 9347 8
all 9348
imp 9349 8
= 91 23
imp 9351 8
all 9352
imp 9353 8
imp 155 9354
imp 2921 9355
all 9356
all 9357
imp 558 9354
imp 2921 9359
all 9360
all 9361
= 52 25
imp 9363 8
all 9364
imp 9365 8
imp 9366 603
imp 9367 8
imp 9368 8
all 9369
imp 9370 8
imp 9371 8
all 9372
imp 9373 8
imp 9374 8
all 9375
imp 9376 8
= 52 361
imp 9378 8
all 9379
imp 9380 8
+ 366 50
= 69 9382
imp 9383 8
all 9384
imp 9385 8
imp 9386 8
imp 9381 9387
imp 9388 8
* 22 269
+ 9390 209
s 9391
* 9392 648
s 9393
= 44 9394
imp 9395 8
all 9396
imp 9397 8
* 2 9394
+ 9399 42
= 229 9400
imp 9401 8
all 9402
imp 9403 8
imp 9404 8
imp 9398 9405
imp 9406 8
* 9392 664
s 9408
= 52 9409
imp 9410 8
all 9411
imp 9412 8
* 2 9409
+ 9414 50
= 207 9415
imp 9416 8
all 9417
imp 9418 8
imp 9419 8
imp 9413 9420
imp 9421 8
= 262 890
imp 9423 8
all 9424
imp 9425 8
= 268 187
imp 9426 9427
+ 890 2
= 9429 69
imp 9430 8
all 9431
imp 9432 8
imp 9433 277
imp 9434 8
imp 9428 9435
imp 9436 8
imp 9437 286
imp 9438 8
imp 9439 8
imp 688 9440
imp 9441 8
imp 9442 8
imp 9422 9443
imp 9444 8
imp 9445 8
imp 9407 9446
imp 9447 8
imp 9448 8
all 9449
imp 9450 8
imp 9451 8
all 9452
imp 9453 8
imp 9454 8
all 9455
imp 9456 8
imp 9457 8
all 9458
imp 9459 8
imp 9460 329
imp 9461 8
imp 9462 8
imp 206 9463
imp 9464 8
imp 9465 8
all 9466
imp 9467 8
imp 9468 8
all 9469
imp 9470 8
imp 1208 9471
all 9472
imp 9473 8
imp 9389 9474
imp 9475 8
imp 9476 8
imp 170 9477
imp 9478 8
imp 9479 8
all 9480
imp 9481 8
imp 9482 8
all 9483
imp 9484 8
imp 766 9440
imp 9486 8
imp 9487 8
imp 9422 9488
imp 9489 8
imp 9490 8
imp 9407 9491
imp 9492 8
imp 9493 8
all 9494
imp 9495 8
imp 9496 8
all 9497
imp 9498 8
imp 9499 8
all 9500
imp 9501 8
imp 9502 8
all 9503
imp 9504 8
imp 9505 329
imp 9506 8
imp 9507 8
imp 206 9508
imp 9509 8
imp 9510 8
all 9511
imp 9512 8
imp 9513 8
all 9514
imp 9515 8
imp 1208 9516
all 9517
imp 9518 8
imp 9389 9519
imp 9520 8
imp 9521 8
imp 170 9522
imp 9523 8
imp 9524 8
all 9525
imp 9526 8
imp 9527 8
all 9528
imp 9529 8
imp 9530 8
imp 9485 9531
imp 9532 8
imp 9533 8
all 9534
imp 9535 8
imp 3424 9536
all 9537
imp 9538 8
imp 9377 9539
imp 9540 8
imp 9541 8
imp 9362 9542
imp 9543 8
imp 9544 8
imp 9358 9545
imp 9546 8
imp 9547 8
all 9548
imp 9549 8
imp 9550 8
all 9551
imp 9552 8
imp 9553 8
all 9554
imp 9555 8
imp 9556 8
all 9557
imp 9558 8
imp 1630 9559
imp 9350 9560
imp 9307 9561
* 109 4
s 9563
= 7172 9564
imp 9565 8
all 9566
imp 9567 8
* 2 9564
+ 9569 563
= 12 9570
imp 9571 8
all 9572
imp 9573 8
imp 9574 8
imp 9568 9575
imp 9576 8
= 52 171
imp 9578 8
all 9579
imp 9580 8
* 2695 89
+ 9582 69
= 2 9583
imp 9584 8
imp 9581 9585
imp 9586 8
imp 107 9587
imp 88 9588
imp 68 9589
imp 9250 9590
all 9591
all 9592
all 9593
all 9594
imp 9595 8
imp 9577 9596
imp 9597 8
imp 9598 8
imp 21 9599
imp 9600 8
imp 261 2282
imp 9602 8
imp 9603 8
imp 2264 9604
imp 9605 8
imp 9606 8
imp 2249 9607
imp 9608 8
imp 9609 8
all 9610
imp 9611 8
imp 9612 8
all 9613
imp 9614 8
imp 9615 8
all 9616
imp 9617 8
imp 9618 8
all 9619
imp 9620 8
imp 9621 329
imp 9622 8
imp 9623 8
imp 206 9624
imp 9625 8
imp 9626 8
all 9627
imp 9628 8
imp 9629 8
all 9630
imp 9631 8
imp 2231 9632
all 9633
imp 9634 8
imp 2227 9635
imp 9636 8
imp 9637 8
imp 170 9638
imp 9639 8
imp 9640 8
all 9641
imp 9642 8
imp 9643 8
all 9644
imp 9645 8
imp 155 9646
imp 2694 9647
all 9648
all 9649
s 9582
= 360 9651
imp 9652 8
all 9653
imp 9654 8
* 2 9651
+ 9656 72
= 69 9657
imp 9658 8
all 9659
imp 9660 8
imp 9661 8
imp 9655 9662
imp 9663 8
= 44 638
imp 9665 8
all 9666
imp 9667 8
* 890 187
* 9669 45
s 9670
= 52 9671
imp 9672 8
all 9673
imp 9674 8
* 9253 89
+ 9676 69
= 2 9677
imp 9678 8
imp 9675 9679
imp 9680 8
imp 424 9681
imp 409 9682
imp 394 9683
imp 9668 9684
all 9685
all 9686
all 9687
all 9688
imp 9689 8
imp 9664 9690
imp 9691 8
imp 9692 8
imp 170 9693
imp 9694 8
imp 9695 8
imp 9650 9696
imp 9697 8
imp 9698 8
imp 9601 9699
imp 9700 8
imp 9701 8
all 9702
imp 9703 8
imp 9704 8
all 9705
imp 9706 8
imp 9707 8
all 9708
imp 9709 8
imp 9710 8
all 9711
imp 9712 8
imp 9713 8
all 9714
imp 9715 8
imp 9716 8
all 9717
imp 9718 8
imp 9719 8
all 9720
imp 9721 8
imp 9722 8
all 9723
imp 9724 8
= 486 9564
imp 9726 8
all 9727
imp 9728 8
+ 9569 79
= 12 9730
imp 9731 8
all 9732
imp 9733 8
imp 9734 8
imp 9729 9735
imp 9736 8
imp 9737 9596
imp 9738 8
imp 9739 8
imp 21 9740
imp 9741 8
imp 9742 9699
imp 9743 8
imp 9744 8
all 9745
imp 9746 8
imp 9747 8
all 9748
imp 9749 8
imp 9750 8
all 9751
imp 9752 8
imp 9753 8
all 9754
imp 9755 8
imp 9756 8
all 9757
imp 9758 8
imp 9759 8
all 9760
imp 9761 8
imp 9762 8
all 9763
imp 9764 8
imp 9765 8
all 9766
imp 9767 8
= 91 6969
imp 9769 8
all 9770
imp 9771 8
imp 155 9772
imp 3420 9773
all 9774
all 9775
imp 558 9772
imp 3420 9777
all 9778
all 9779
= 52 114
imp 9781 8
all 9782
imp 9783 8
imp 9784 603
imp 9785 8
imp 9786 8
all 9787
imp 9788 8
imp 9789 8
all 9790
imp 9791 8
imp 9792 8
all 9793
imp 9794 8
= 91 25
imp 9796 8
all 9797
imp 9798 8
= 52 9233
imp 9800 8
all 9801
imp 9802 8
+ 9238 50
= 69 9804
imp 9805 8
all 9806
imp 9807 8
imp 9808 8
imp 9803 9809
imp 9810 8
* 22 263
+ 9812 209
s 9813
* 9814 229
s 9815
= 44 9816
imp 9817 8
all 9818
imp 9819 8
* 2 9816
+ 9821 42
= 236 9822
imp 9823 8
all 9824
imp 9825 8
imp 9826 8
imp 9820 9827
imp 9828 8
* 9814 207
s 9830
= 52 9831
imp 9832 8
all 9833
imp 9834 8
* 2 9831
+ 9836 50
= 648 9837
imp 9838 8
all 9839
imp 9840 8
imp 9841 8
imp 9835 9842
imp 9843 8
= 262 638
imp 9845 8
all 9846
imp 9847 8
= 268 890
imp 9848 9849
+ 638 2
= 9851 69
imp 9852 8
all 9853
imp 9854 8
imp 9855 277
imp 9856 8
imp 9850 9857
imp 9858 8
imp 9859 286
imp 9860 8
imp 9861 8
imp 688 9862
imp 9863 8
imp 9864 8
imp 9844 9865
imp 9866 8
imp 9867 8
imp 9829 9868
imp 9869 8
imp 9870 8
all 9871
imp 9872 8
imp 9873 8
all 9874
imp 9875 8
imp 9876 8
all 9877
imp 9878 8
imp 9879 8
all 9880
imp 9881 8
imp 9882 329
imp 9883 8
imp 9884 8
imp 206 9885
imp 9886 8
imp 9887 8
all 9888
imp 9889 8
imp 9890 8
all 9891
imp 9892 8
imp 1688 9893
all 9894
imp 9895 8
imp 9811 9896
imp 9897 8
imp 9898 8
imp 170 9899
imp 9900 8
imp 9901 8
all 9902
imp 9903 8
imp 9904 8
all 9905
imp 9906 8
imp 766 9862
imp 9908 8
imp 9909 8
imp 9844 9910
imp 9911 8
imp 9912 8
imp 9829 9913
imp 9914 8
imp 9915 8
all 9916
imp 9917 8
imp 9918 8
all 9919
imp 9920 8
imp 9921 8
all 9922
imp 9923 8
imp 9924 8
all 9925
imp 9926 8
imp 9927 329
imp 9928 8
imp 9929 8
imp 206 9930
imp 9931 8
imp 9932 8
all 9933
imp 9934 8
imp 9935 8
all 9936
imp 9937 8
imp 1688 9938
all 9939
imp 9940 8
imp 9811 9941
imp 9942 8
imp 9943 8
imp 170 9944
imp 9945 8
imp 9946 8
all 9947
imp 9948 8
imp 9949 8
all 9950
imp 9951 8
imp 9952 8
imp 9907 9953
imp 9954 8
imp 9955 8
all 9956
imp 9957 8
imp 9799 9958
all 9959
imp 9960 8
imp 9795 9961
imp 9962 8
imp 9963 8
imp 9780 9964
imp 9965 8
imp 9966 8
imp 9776 9967
imp 9968 8
imp 9969 8
all 9970
imp 9971 8
imp 9972 8
all 9973
imp 9974 8
imp 9975 8
all 9976
imp 9977 8
imp 9978 8
all 9979
imp 9980 8
imp 2162 9981
imp 9768 9982
imp 9725 9983
all 9984
* 2695 4
s 9986
= 24 9987
imp 9988 8
all 9989
imp 9990 8
* 2 9987
+ 9992 22
= 12 9993
imp 9994 8
all 9995
imp 9996 8
imp 9997 8
imp 9991 9998
imp 9999 8
= 52 1689
imp 10001 8
all 10002
imp 10003 8
+ 172 69
= 2 10005
imp 10006 8
imp 10004 10007
imp 10008 8
imp 107 10009
imp 88 10010
imp 68 10011
imp 9668 10012
all 10013
all 10014
all 10015
all 10016
imp 10017 8
imp 10000 10018
imp 10019 8
imp 10020 8
imp 21 10021
imp 10022 8
imp 261 2789
imp 10024 8
imp 10025 8
imp 2771 10026
imp 10027 8
imp 10028 8
imp 2756 10029
imp 10030 8
imp 10031 8
all 10032
imp 10033 8
imp 10034 8
all 10035
imp 10036 8
imp 10037 8
all 10038
imp 10039 8
imp 10040 8
all 10041
imp 10042 8
imp 10043 329
imp 10044 8
imp 10045 8
imp 206 10046
imp 10047 8
imp 10048 8
all 10049
imp 10050 8
imp 10051 8
all 10052
imp 10053 8
imp 2738 10054
all 10055
imp 10056 8
imp 2734 10057
imp 10058 8
imp 10059 8
imp 170 10060
imp 10061 8
imp 10062 8
all 10063
imp 10064 8
imp 10065 8
all 10066
imp 10067 8
imp 155 10068
imp 3193 10069
all 10070
all 10071
= 360 173
imp 10073 8
all 10074
imp 10075 8
+ 178 72
= 69 10077
imp 10078 8
all 10079
imp 10080 8
imp 10081 8
imp 10076 10082
imp 10083 8
= 52 6875
imp 10085 8
all 10086
imp 10087 8
* 9671 89
+ 10089 69
= 2 10090
imp 10091 8
imp 10088 10092
imp 10093 8
imp 424 10094
imp 409 10095
imp 394 10096
imp 6777 10097
all 10098
all 10099
all 10100
all 10101
imp 10102 8
imp 10084 10103
imp 10104 8
imp 10105 8
imp 170 10106
imp 10107 8
imp 10108 8
imp 10072 10109
imp 10110 8
imp 10111 8
imp 10023 10112
imp 10113 8
imp 10114 8
all 10115
imp 10116 8
imp 10117 8
all 10118
imp 10119 8
imp 10120 8
all 10121
imp 10122 8
imp 10123 8
all 10124
imp 10125 8
imp 10126 8
all 10127
imp 10128 8
imp 10129 8
all 10130
imp 10131 8
imp 10132 8
all 10133
imp 10134 8
imp 10135 8
all 10136
imp 10137 8
= 486 9987
imp 10139 8
all 10140
imp 10141 8
+ 9992 79
= 12 10143
imp 10144 8
all 10145
imp 10146 8
imp 10147 8
imp 10142 10148
imp 10149 8
imp 10150 10018
imp 10151 8
imp 10152 8
imp 21 10153
imp 10154 8
imp 10155 10112
imp 10156 8
imp 10157 8
all 10158
imp 10159 8
imp 10160 8
all 10161
imp 10162 8
imp 10163 8
all 10164
imp 10165 8
imp 10166 8
all 10167
imp 10168 8
imp 10169 8
all 10170
imp 10171 8
imp 10172 8
all 10173
imp 10174 8
imp 10175 8
all 10176
imp 10177 8
imp 10178 8
all 10179
imp 10180 8
= 91 7171
imp 10182 8
all 10183
imp 10184 8
imp 155 10185
imp 3903 10186
all 10187
all 10188
imp 558 10185
imp 3903 10190
all 10191
all 10192
= 52 108
imp 10194 8
all 10195
imp 10196 8
imp 10197 603
imp 10198 8
imp 10199 8
all 10200
imp 10201 8
imp 10202 8
all 10203
imp 10204 8
imp 10205 8
all 10206
imp 10207 8
= 52 9651
imp 10209 8
all 10210
imp 10211 8
+ 9656 50
= 69 10213
imp 10214 8
all 10215
imp 10216 8
imp 10217 8
imp 10212 10218
imp 10219 8
* 22 664
+ 10221 209
s 10222
* 10223 236
s 10224
= 44 10225
imp 10226 8
all 10227
imp 10228 8
* 2 10225
+ 10230 42
= 212 10231
imp 10232 8
all 10233
imp 10234 8
imp 10235 8
imp 10229 10236
imp 10237 8
* 10223 648
s 10239
= 52 10240
imp 10241 8
all 10242
imp 10243 8
* 2 10240
+ 10245 50
= 229 10246
imp 10247 8
all 10248
imp 10249 8
imp 10250 8
imp 10244 10251
imp 10252 8
= 262 269
imp 10254 8
all 10255
imp 10256 8
= 268 638
imp 10257 10258
+ 269 2
= 10260 69
imp 10261 8
all 10262
imp 10263 8
imp 10264 277
imp 10265 8
imp 10259 10266
imp 10267 8
imp 10268 286
imp 10269 8
imp 10270 8
imp 688 10271
imp 10272 8
imp 10273 8
imp 10253 10274
imp 10275 8
imp 10276 8
imp 10238 10277
imp 10278 8
imp 10279 8
all 10280
imp 10281 8
imp 10282 8
all 10283
imp 10284 8
imp 10285 8
all 10286
imp 10287 8
imp 10288 8
all 10289
imp 10290 8
imp 10291 329
imp 10292 8
imp 10293 8
imp 206 10294
imp 10295 8
imp 10296 8
all 10297
imp 10298 8
imp 10299 8
all 10300
imp 10301 8
imp 2212 10302
all 10303
imp 10304 8
imp 10220 10305
imp 10306 8
imp 10307 8
imp 170 10308
imp 10309 8
imp 10310 8
all 10311
imp 10312 8
imp 10313 8
all 10314
imp 10315 8
imp 766 10271
imp 10317 8
imp 10318 8
imp 10253 10319
imp 10320 8
imp 10321 8
imp 10238 10322
imp 10323 8
imp 10324 8
all 10325
imp 10326 8
imp 10327 8
all 10328
imp 10329 8
imp 10330 8
all 10331
imp 10332 8
imp 10333 8
all 10334
imp 10335 8
imp 10336 329
imp 10337 8
imp 10338 8
imp 206 10339
imp 10340 8
imp 10341 8
all 10342
imp 10343 8
imp 10344 8
all 10345
imp 10346 8
imp 2212 10347
all 10348
imp 10349 8
imp 10220 10350
imp 10351 8
imp 10352 8
imp 170 10353
imp 10354 8
imp 10355 8
all 10356
imp 10357 8
imp 10358 8
all 10359
imp 10360 8
imp 10361 8
imp 10316 10362
imp 10363 8
imp 10364 8
all 10365
imp 10366 8
imp 637 10367
all 10368
imp 10369 8
imp 10208 10370
imp 10371 8
imp 10372 8
imp 10193 10373
imp 10374 8
imp 10375 8
imp 10189 10376
imp 10377 8
imp 10378 8
all 10379
imp 10380 8
imp 10381 8
all 10382
imp 10383 8
imp 10384 8
all 10385
imp 10386 8
imp 10387 8
all 10388
imp 10389 8
imp 531 10390
imp 10181 10391
imp 10138 10392
all 10393
all 10394
imp 6777 124
all 10396
all 10397
all 10398
all 10399
imp 10400 8
imp 6937 10401
imp 10402 8
imp 10403 8
imp 21 10404
imp 10405 8
imp 3269 292
imp 10407 8
imp 10408 8
imp 3254 10409
imp 10410 8
imp 10411 8
all 10412
imp 10413 8
imp 10414 8
all 10415
imp 10416 8
imp 10417 8
all 10418
imp 10419 8
imp 10420 8
all 10421
imp 10422 8
imp 10423 329
imp 10424 8
imp 10425 8
imp 206 10426
imp 10427 8
imp 10428 8
all 10429
imp 10430 8
imp 10431 8
all 10432
imp 10433 8
imp 3236 10434
all 10435
imp 10436 8
imp 3232 10437
imp 10438 8
imp 10439 8
imp 170 10440
imp 10441 8
imp 10442 8
all 10443
imp 10444 8
imp 10445 8
all 10446
imp 10447 8
imp 155 10448
imp 3675 10449
all 10450
all 10451
* 6866 108
s 10453
= 52 10454
imp 10455 8
all 10456
imp 10457 8
* 6873 114
s 10459
* 10460 89
+ 10461 69
= 2 10462
imp 10463 8
imp 10458 10464
imp 10465 8
imp 424 10466
imp 409 10467
imp 394 10468
imp 6865 10469
all 10470
all 10471
all 10472
all 10473
imp 10474 8
imp 6861 10475
imp 10476 8
imp 10477 8
imp 170 10478
imp 10479 8
imp 10480 8
imp 10452 10481
imp 10482 8
imp 10483 8
imp 10406 10484
imp 10485 8
imp 10486 8
all 10487
imp 10488 8
imp 10489 8
all 10490
imp 10491 8
imp 10492 8
all 10493
imp 10494 8
imp 10495 8
all 10496
imp 10497 8
imp 10498 8
all 10499
imp 10500 8
imp 10501 8
all 10502
imp 10503 8
imp 10504 8
all 10505
imp 10506 8
imp 10507 8
all 10508
imp 10509 8
imp 6773 10401
imp 10511 8
imp 10512 8
imp 21 10513
imp 10514 8
imp 10515 10484
imp 10516 8
imp 10517 8
all 10518
imp 10519 8
imp 10520 8
all 10521
imp 10522 8
imp 10523 8
all 10524
imp 10525 8
imp 10526 8
all 10527
imp 10528 8
imp 10529 8
all 10530
imp 10531 8
imp 10532 8
all 10533
imp 10534 8
imp 10535 8
all 10536
imp 10537 8
imp 10538 8
all 10539
imp 10540 8
imp 1177 540
all 10542
all 10543
imp 1177 559
all 10545
all 10546
imp 245 709
imp 10548 8
imp 10549 8
imp 228 10550
imp 10551 8
imp 10552 8
all 10553
imp 10554 8
imp 10555 8
all 10556
imp 10557 8
imp 10558 8
all 10559
imp 10560 8
imp 10561 8
all 10562
imp 10563 8
imp 10564 329
imp 10565 8
imp 10566 8
imp 206 10567
imp 10568 8
imp 10569 8
all 10570
imp 10571 8
imp 10572 8
all 10573
imp 10574 8
imp 191 10575
all 10576
imp 10577 8
imp 186 10578
imp 10579 8
imp 10580 8
imp 170 10581
imp 10582 8
imp 10583 8
all 10584
imp 10585 8
imp 10586 8
all 10587
imp 10588 8
imp 245 769
imp 10590 8
imp 10591 8
imp 228 10592
imp 10593 8
imp 10594 8
all 10595
imp 10596 8
imp 10597 8
all 10598
imp 10599 8
imp 10600 8
all 10601
imp 10602 8
imp 10603 8
all 10604
imp 10605 8
imp 10606 329
imp 10607 8
imp 10608 8
imp 206 10609
imp 10610 8
imp 10611 8
all 10612
imp 10613 8
imp 10614 8
all 10615
imp 10616 8
imp 191 10617
all 10618
imp 10619 8
imp 186 10620
imp 10621 8
imp 10622 8
imp 170 10623
imp 10624 8
imp 10625 8
all 10626
imp 10627 8
imp 10628 8
all 10629
imp 10630 8
imp 10631 8
imp 10589 10632
imp 10633 8
imp 10634 8
all 10635
imp 10636 8
imp 1208 10637
all 10638
imp 10639 8
imp 1204 10640
imp 10641 8
imp 10642 8
imp 10547 10643
imp 10644 8
imp 10645 8
imp 10544 10646
imp 10647 8
imp 10648 8
all 10649
imp 10650 8
imp 10651 8
all 10652
imp 10653 8
imp 10654 8
all 10655
imp 10656 8
imp 10657 8
all 10658
imp 10659 8
imp 531 10660
imp 10541 10661
imp 10510 10662
all 10663
all 10664
all 10665
imp 6865 124
all 10667
all 10668
all 10669
all 10670
imp 10671 8
imp 7135 10672
imp 10673 8
imp 10674 8
imp 21 10675
imp 10676 8
imp 3751 292
imp 10678 8
imp 10679 8
imp 3736 10680
imp 10681 8
imp 10682 8
all 10683
imp 10684 8
imp 10685 8
all 10686
imp 10687 8
imp 10688 8
all 10689
imp 10690 8
imp 10691 8
all 10692
imp 10693 8
imp 10694 329
imp 10695 8
imp 10696 8
imp 206 10697
imp 10698 8
imp 10699 8
all 10700
imp 10701 8
imp 10702 8
all 10703
imp 10704 8
imp 3718 10705
all 10706
imp 10707 8
imp 3714 10708
imp 10709 8
imp 10710 8
imp 170 10711
imp 10712 8
imp 10713 8
all 10714
imp 10715 8
imp 10716 8
all 10717
imp 10718 8
imp 155 10719
imp 4150 10720
all 10721
all 10722
* 263 136
* 10724 108
s 10725
= 52 10726
imp 10727 8
all 10728
imp 10729 8
* 269 108
* 10731 114
s 10732
* 10733 89
+ 10734 69
= 2 10735
imp 10736 8
imp 10730 10737
imp 10738 8
imp 424 10739
imp 409 10740
imp 394 10741
imp 910 10742
all 10743
all 10744
all 10745
all 10746
imp 10747 8
imp 7069 10748
imp 10749 8
imp 10750 8
imp 170 10751
imp 10752 8
imp 10753 8
imp 10723 10754
imp 10755 8
imp 10756 8
imp 10677 10757
imp 10758 8
imp 10759 8
all 10760
imp 10761 8
imp 10762 8
all 10763
imp 10764 8
imp 10765 8
all 10766
imp 10767 8
imp 10768 8
all 10769
imp 10770 8
imp 10771 8
all 10772
imp 10773 8
imp 10774 8
all 10775
imp 10776 8
imp 10777 8
all 10778
imp 10779 8
imp 10780 8
all 10781
imp 10782 8
= 486 6972
imp 10784 8
all 10785
imp 10786 8
+ 6977 79
= 12 10788
imp 10789 8
all 10790
imp 10791 8
imp 10792 8
imp 10787 10793
imp 10794 8
imp 10795 10672
imp 10796 8
imp 10797 8
imp 21 10798
imp 10799 8
imp 10800 10757
imp 10801 8
imp 10802 8
all 10803
imp 10804 8
imp 10805 8
all 10806
imp 10807 8
imp 10808 8
all 10809
imp 10810 8
imp 10811 8
all 10812
imp 10813 8
imp 10814 8
all 10815
imp 10816 8
imp 10817 8
all 10818
imp 10819 8
imp 10820 8
all 10821
imp 10822 8
imp 10823 8
all 10824
imp 10825 8
imp 140 540
all 10827
all 10828
imp 140 559
all 10830
all 10831
imp 1741 709
imp 10833 8
imp 10834 8
imp 1726 10835
imp 10836 8
imp 10837 8
all 10838
imp 10839 8
imp 10840 8
all 10841
imp 10842 8
imp 10843 8
all 10844
imp 10845 8
imp 10846 8
all 10847
imp 10848 8
imp 10849 329
imp 10850 8
imp 10851 8
imp 206 10852
imp 10853 8
imp 10854 8
all 10855
imp 10856 8
imp 10857 8
all 10858
imp 10859 8
imp 1708 10860
all 10861
imp 10862 8
imp 1704 10863
imp 10864 8
imp 10865 8
imp 170 10866
imp 10867 8
imp 10868 8
all 10869
imp 10870 8
imp 10871 8
all 10872
imp 10873 8
imp 1741 769
imp 10875 8
imp 10876 8
imp 1726 10877
imp 10878 8
imp 10879 8
all 10880
imp 10881 8
imp 10882 8
all 10883
imp 10884 8
imp 10885 8
all 10886
imp 10887 8
imp 10888 8
all 10889
imp 10890 8
imp 10891 329
imp 10892 8
imp 10893 8
imp 206 10894
imp 10895 8
imp 10896 8
all 10897
imp 10898 8
imp 10899 8
all 10900
imp 10901 8
imp 1708 10902
all 10903
imp 10904 8
imp 1704 10905
imp 10906 8
imp 10907 8
imp 170 10908
imp 10909 8
imp 10910 8
all 10911
imp 10912 8
imp 10913 8
all 10914
imp 10915 8
imp 10916 8
imp 10874 10917
imp 10918 8
imp 10919 8
all 10920
imp 10921 8
imp 1688 10922
all 10923
imp 10924 8
imp 1684 10925
imp 10926 8
imp 10927 8
imp 10832 10928
imp 10929 8
imp 10930 8
imp 10829 10931
imp 10932 8
imp 10933 8
all 10934
imp 10935 8
imp 10936 8
all 10937
imp 10938 8
imp 10939 8
all 10940
imp 10941 8
imp 10942 8
all 10943
imp 10944 8
imp 531 10945
imp 10826 10946
imp 10783 10947
all 10948
all 10949
all 10950
all 10951
* 211 965
s 10953
= 44 10954
imp 10955 8
all 10956
imp 10957 8
* 2 10954
+ 10959 42
= 972 10960
imp 10961 8
all 10962
imp 10963 8
imp 10964 8
imp 10958 10965
imp 10966 8
* 211 982
s 10968
= 52 10969
imp 10970 8
all 10971
imp 10972 8
* 2 10969
+ 10974 50
= 989 10975
imp 10976 8
all 10977
imp 10978 8
imp 10979 8
imp 10973 10980
imp 10981 8
imp 10982 292
imp 10983 8
imp 10984 8
imp 10967 10985
imp 10986 8
imp 10987 8
all 10988
imp 10989 8
imp 10990 8
all 10991
imp 10992 8
imp 10993 8
all 10994
imp 10995 8
imp 10996 8
all 10997
imp 10998 8
imp 10999 329
imp 11000 8
imp 11001 8
imp 206 11002
imp 11003 8
imp 11004 8
all 11005
imp 11006 8
imp 11007 8
all 11008
imp 11009 8
imp 191 11010
all 11011
imp 11012 8
imp 186 11013
imp 11014 8
imp 11015 8
imp 170 11016
imp 11017 8
imp 11018 8
all 11019
imp 11020 8
imp 11021 8
all 11022
imp 11023 8
imp 155 11024
imp 940 11025
all 11026
all 11027
imp 1083 443
all 11029
all 11030
all 11031
all 11032
imp 11033 8
imp 1079 11034
imp 11035 8
imp 11036 8
imp 170 11037
imp 11038 8
imp 11039 8
imp 11028 11040
imp 11041 8
imp 11042 8
imp 135 11043
imp 11044 8
imp 11045 8
all 11046
imp 11047 8
imp 11048 8
all 11049
imp 11050 8
imp 11051 8
all 11052
imp 11053 8
imp 11054 8
all 11055
imp 11056 8
imp 11057 8
all 11058
imp 11059 8
imp 11060 8
all 11061
imp 11062 8
imp 11063 8
all 11064
imp 11065 8
imp 11066 8
all 11067
imp 11068 8
imp 503 11043
imp 11070 8
imp 11071 8
all 11072
imp 11073 8
imp 11074 8
all 11075
imp 11076 8
imp 11077 8
all 11078
imp 11079 8
imp 11080 8
all 11081
imp 11082 8
imp 11083 8
all 11084
imp 11085 8
imp 11086 8
all 11087
imp 11088 8
imp 11089 8
all 11090
imp 11091 8
imp 11092 8
all 11093
imp 11094 8
* 641 961
s 11096
= 44 11097
imp 11098 8
all 11099
imp 11100 8
* 2 11097
+ 11102 42
= 1437 11103
imp 11104 8
all 11105
imp 11106 8
imp 11107 8
imp 11101 11108
imp 11109 8
* 641 212
s 11111
= 52 11112
imp 11113 8
all 11114
imp 11115 8
* 2 11112
+ 11117 50
= 219 11118
imp 11119 8
all 11120
imp 11121 8
imp 11122 8
imp 11116 11123
imp 11124 8
imp 11125 709
imp 11126 8
imp 11127 8
imp 11110 11128
imp 11129 8
imp 11130 8
all 11131
imp 11132 8
imp 11133 8
all 11134
imp 11135 8
imp 11136 8
all 11137
imp 11138 8
imp 11139 8
all 11140
imp 11141 8
imp 11142 329
imp 11143 8
imp 11144 8
imp 206 11145
imp 11146 8
imp 11147 8
all 11148
imp 11149 8
imp 11150 8
all 11151
imp 11152 8
imp 637 11153
all 11154
imp 11155 8
imp 633 11156
imp 11157 8
imp 11158 8
imp 170 11159
imp 11160 8
imp 11161 8
all 11162
imp 11163 8
imp 11164 8
all 11165
imp 11166 8
imp 11125 769
imp 11168 8
imp 11169 8
imp 11110 11170
imp 11171 8
imp 11172 8
all 11173
imp 11174 8
imp 11175 8
all 11176
imp 11177 8
imp 11178 8
all 11179
imp 11180 8
imp 11181 8
all 11182
imp 11183 8
imp 11184 329
imp 11185 8
imp 11186 8
imp 206 11187
imp 11188 8
imp 11189 8
all 11190
imp 11191 8
imp 11192 8
all 11193
imp 11194 8
imp 637 11195
all 11196
imp 11197 8
imp 633 11198
imp 11199 8
imp 11200 8
imp 170 11201
imp 11202 8
imp 11203 8
all 11204
imp 11205 8
imp 11206 8
all 11207
imp 11208 8
imp 11209 8
imp 11167 11210
imp 11211 8
imp 11212 8
all 11213
imp 11214 8
imp 2212 11215
all 11216
imp 11217 8
imp 614 11218
imp 11219 8
imp 11220 8
imp 562 11221
imp 11222 8
imp 11223 8
imp 543 11224
imp 11225 8
imp 11226 8
all 11227
imp 11228 8
imp 11229 8
all 11230
imp 11231 8
imp 11232 8
all 11233
imp 11234 8
imp 11235 8
all 11236
imp 11237 8
imp 531 11238
imp 11095 11239
imp 11069 11240
all 11241
all 11242
all 11243
all 11244
all 11245
* 211 972
s 11247
= 44 11248
imp 11249 8
all 11250
imp 11251 8
* 2 11248
+ 11253 42
= 1447 11254
imp 11255 8
all 11256
imp 11257 8
imp 11258 8
imp 11252 11259
imp 11260 8
* 211 989
s 11262
= 52 11263
imp 11264 8
all 11265
imp 11266 8
* 2 11263
+ 11268 50
= 965 11269
imp 11270 8
all 11271
imp 11272 8
imp 11273 8
imp 11267 11274
imp 11275 8
imp 11276 292
imp 11277 8
imp 11278 8
imp 11261 11279
imp 11280 8
imp 11281 8
all 11282
imp 11283 8
imp 11284 8
all 11285
imp 11286 8
imp 11287 8
all 11288
imp 11289 8
imp 11290 8
all 11291
imp 11292 8
imp 11293 329
imp 11294 8
imp 11295 8
imp 206 11296
imp 11297 8
imp 11298 8
all 11299
imp 11300 8
imp 11301 8
all 11302
imp 11303 8
imp 191 11304
all 11305
imp 11306 8
imp 186 11307
imp 11308 8
imp 11309 8
imp 170 11310
imp 11311 8
imp 11312 8
all 11313
imp 11314 8
imp 11315 8
all 11316
imp 11317 8
imp 155 11318
imp 140 11319
all 11320
all 11321
imp 11322 455
imp 11323 8
imp 11324 8
imp 135 11325
imp 11326 8
imp 11327 8
all 11328
imp 11329 8
imp 11330 8
all 11331
imp 11332 8
imp 11333 8
all 11334
imp 11335 8
imp 11336 8
all 11337
imp 11338 8
imp 11339 8
all 11340
imp 11341 8
imp 11342 8
all 11343
imp 11344 8
imp 11345 8
all 11346
imp 11347 8
imp 11348 8
all 11349
imp 11350 8
imp 503 11325
imp 11352 8
imp 11353 8
all 11354
imp 11355 8
imp 11356 8
all 11357
imp 11358 8
imp 11359 8
all 11360
imp 11361 8
imp 11362 8
all 11363
imp 11364 8
imp 11365 8
all 11366
imp 11367 8
imp 11368 8
all 11369
imp 11370 8
imp 11371 8
all 11372
imp 11373 8
imp 11374 8
all 11375
imp 11376 8
* 641 1437
s 11378
= 44 11379
imp 11380 8
all 11381
imp 11382 8
* 2 11379
+ 11384 42
= 982 11385
imp 11386 8
all 11387
imp 11388 8
imp 11389 8
imp 11383 11390
imp 11391 8
* 641 219
s 11393
= 52 11394
imp 11395 8
all 11396
imp 11397 8
* 2 11394
+ 11399 50
= 961 11400
imp 11401 8
all 11402
imp 11403 8
imp 11404 8
imp 11398 11405
imp 11406 8
imp 11407 709
imp 11408 8
imp 11409 8
imp 11392 11410
imp 11411 8
imp 11412 8
all 11413
imp 11414 8
imp 11415 8
all 11416
imp 11417 8
imp 11418 8
all 11419
imp 11420 8
imp 11421 8
all 11422
imp 11423 8
imp 11424 329
imp 11425 8
imp 11426 8
imp 206 11427
imp 11428 8
imp 11429 8
all 11430
imp 11431 8
imp 11432 8
all 11433
imp 11434 8
imp 637 11435
all 11436
imp 11437 8
imp 633 11438
imp 11439 8
imp 11440 8
imp 170 11441
imp 11442 8
imp 11443 8
all 11444
imp 11445 8
imp 11446 8
all 11447
imp 11448 8
imp 11407 769
imp 11450 8
imp 11451 8
imp 11392 11452
imp 11453 8
imp 11454 8
all 11455
imp 11456 8
imp 11457 8
all 11458
imp 11459 8
imp 11460 8
all 11461
imp 11462 8
imp 11463 8
all 11464
imp 11465 8
imp 11466 329
imp 11467 8
imp 11468 8
imp 206 11469
imp 11470 8
imp 11471 8
all 11472
imp 11473 8
imp 11474 8
all 11475
imp 11476 8
imp 637 11477
all 11478
imp 11479 8
imp 633 11480
imp 11481 8
imp 11482 8
imp 170 11483
imp 11484 8
imp 11485 8
all 11486
imp 11487 8
imp 11488 8
all 11489
imp 11490 8
imp 11491 8
imp 11449 11492
imp 11493 8
imp 11494 8
all 11495
imp 11496 8
imp 618 11497
all 11498
imp 11499 8
imp 614 11500
imp 11501 8
imp 11502 8
imp 562 11503
imp 11504 8
imp 11505 8
imp 543 11506
imp 11507 8
imp 11508 8
all 11509
imp 11510 8
imp 11511 8
all 11512
imp 11513 8
imp 11514 8
all 11515
imp 11516 8
imp 11517 8
all 11518
imp 11519 8
imp 531 11520
imp 11377 11521
imp 11351 11522
all 11523
all 11524
all 11525
all 11526
all 11527
all 11528
= 44 5594
imp 11530 8
all 11531
imp 11532 8
+ 5599 42
= 1981 11534
imp 11535 8
all 11536
imp 11537 8
imp 11538 8
imp 11533 11539
imp 11540 8
= 972 238
imp 11542 8
all 11543
imp 11544 8
imp 11545 8
imp 235 11546
imp 11547 8
imp 11548 292
imp 11549 8
imp 11550 8
imp 11541 11551
imp 11552 8
imp 11553 8
all 11554
imp 11555 8
imp 11556 8
all 11557
imp 11558 8
imp 11559 8
all 11560
imp 11561 8
imp 11562 8
all 11563
imp 11564 8
imp 11565 329
imp 11566 8
imp 11567 8
imp 206 11568
imp 11569 8
imp 11570 8
all 11571
imp 11572 8
imp 11573 8
all 11574
imp 11575 8
imp 191 11576
all 11577
imp 11578 8
imp 186 11579
imp 11580 8
imp 11581 8
imp 170 11582
imp 11583 8
imp 11584 8
all 11585
imp 11586 8
imp 11587 8
all 11588
imp 11589 8
imp 155 11590
imp 140 11591
all 11592
all 11593
imp 11594 455
imp 11595 8
imp 11596 8
imp 135 11597
imp 11598 8
imp 11599 8
all 11600
imp 11601 8
imp 11602 8
all 11603
imp 11604 8
imp 11605 8
all 11606
imp 11607 8
imp 11608 8
all 11609
imp 11610 8
imp 11611 8
all 11612
imp 11613 8
imp 11614 8
all 11615
imp 11616 8
imp 11617 8
all 11618
imp 11619 8
imp 11620 8
all 11621
imp 11622 8
imp 503 11597
imp 11624 8
imp 11625 8
all 11626
imp 11627 8
imp 11628 8
all 11629
imp 11630 8
imp 11631 8
all 11632
imp 11633 8
imp 11634 8
all 11635
imp 11636 8
imp 11637 8
all 11638
imp 11639 8
imp 11640 8
all 11641
imp 11642 8
imp 11643 8
all 11644
imp 11645 8
imp 11646 8
all 11647
imp 11648 8
= 44 7970
imp 11650 8
all 11651
imp 11652 8
+ 7975 42
= 989 11654
imp 11655 8
all 11656
imp 11657 8
imp 11658 8
imp 11653 11659
imp 11660 8
= 1437 666
imp 11662 8
all 11663
imp 11664 8
imp 11665 8
imp 663 11666
imp 11667 8
imp 11668 709
imp 11669 8
imp 11670 8
imp 11661 11671
imp 11672 8
imp 11673 8
all 11674
imp 11675 8
imp 11676 8
all 11677
imp 11678 8
imp 11679 8
all 11680
imp 11681 8
imp 11682 8
all 11683
imp 11684 8
imp 11685 329
imp 11686 8
imp 11687 8
imp 206 11688
imp 11689 8
imp 11690 8
all 11691
imp 11692 8
imp 11693 8
all 11694
imp 11695 8
imp 637 11696
all 11697
imp 11698 8
imp 633 11699
imp 11700 8
imp 11701 8
imp 170 11702
imp 11703 8
imp 11704 8
all 11705
imp 11706 8
imp 11707 8
all 11708
imp 11709 8
imp 11668 769
imp 11711 8
imp 11712 8
imp 11661 11713
imp 11714 8
imp 11715 8
all 11716
imp 11717 8
imp 11718 8
all 11719
imp 11720 8
imp 11721 8
all 11722
imp 11723 8
imp 11724 8
all 11725
imp 11726 8
imp 11727 329
imp 11728 8
imp 11729 8
imp 206 11730
imp 11731 8
imp 11732 8
all 11733
imp 11734 8
imp 11735 8
all 11736
imp 11737 8
imp 637 11738
all 11739
imp 11740 8
imp 633 11741
imp 11742 8
imp 11743 8
imp 170 11744
imp 11745 8
imp 11746 8
all 11747
imp 11748 8
imp 11749 8
all 11750
imp 11751 8
imp 11752 8
imp 11710 11753
imp 11754 8
imp 11755 8
all 11756
imp 11757 8
imp 618 11758
all 11759
imp 11760 8
imp 614 11761
imp 11762 8
imp 11763 8
imp 562 11764
imp 11765 8
imp 11766 8
imp 543 11767
imp 11768 8
imp 11769 8
all 11770
imp 11771 8
imp 11772 8
all 11773
imp 11774 8
imp 11775 8
all 11776
imp 11777 8
imp 11778 8
all 11779
imp 11780 8
imp 531 11781
imp 11649 11782
imp 11623 11783
all 11784
all 11785
all 11786
all 11787
all 11788
all 11789
all 11790
= 44 5866
imp 11792 8
all 11793
imp 11794 8
+ 5871 42
= 2500 11796
imp 11797 8
all 11798
imp 11799 8
imp 11800 8
imp 11795 11801
imp 11802 8
imp 11803 295
imp 11804 8
imp 11805 8
all 11806
imp 11807 8
imp 11808 8
all 11809
imp 11810 8
imp 11811 8
all 11812
imp 11813 8
imp 11814 8
all 11815
imp 11816 8
imp 11817 329
imp 11818 8
imp 11819 8
imp 206 11820
imp 11821 8
imp 11822 8
all 11823
imp 11824 8
imp 11825 8
all 11826
imp 11827 8
imp 191 11828
all 11829
imp 11830 8
imp 186 11831
imp 11832 8
imp 11833 8
imp 170 11834
imp 11835 8
imp 11836 8
all 11837
imp 11838 8
imp 11839 8
all 11840
imp 11841 8
imp 155 11842
imp 140 11843
all 11844
all 11845
imp 11846 455
imp 11847 8
imp 11848 8
imp 135 11849
imp 11850 8
imp 11851 8
all 11852
imp 11853 8
imp 11854 8
all 11855
imp 11856 8
imp 11857 8
all 11858
imp 11859 8
imp 11860 8
all 11861
imp 11862 8
imp 11863 8
all 11864
imp 11865 8
imp 11866 8
all 11867
imp 11868 8
imp 11869 8
all 11870
imp 11871 8
imp 11872 8
all 11873
imp 11874 8
imp 503 11849
imp 11876 8
imp 11877 8
all 11878
imp 11879 8
imp 11880 8
all 11881
imp 11882 8
imp 11883 8
all 11884
imp 11885 8
imp 11886 8
all 11887
imp 11888 8
imp 11889 8
all 11890
imp 11891 8
imp 11892 8
all 11893
imp 11894 8
imp 11895 8
all 11896
imp 11897 8
imp 11898 8
all 11899
imp 11900 8
= 44 8223
imp 11902 8
all 11903
imp 11904 8
+ 8228 42
= 965 11906
imp 11907 8
all 11908
imp 11909 8
imp 11910 8
imp 11905 11911
imp 11912 8
imp 11913 712
imp 11914 8
imp 11915 8
all 11916
imp 11917 8
imp 11918 8
all 11919
imp 11920 8
imp 11921 8
all 11922
imp 11923 8
imp 11924 8
all 11925
imp 11926 8
imp 11927 329
imp 11928 8
imp 11929 8
imp 206 11930
imp 11931 8
imp 11932 8
all 11933
imp 11934 8
imp 11935 8
all 11936
imp 11937 8
imp 637 11938
all 11939
imp 11940 8
imp 633 11941
imp 11942 8
imp 11943 8
imp 170 11944
imp 11945 8
imp 11946 8
all 11947
imp 11948 8
imp 11949 8
all 11950
imp 11951 8
imp 11913 772
imp 11953 8
imp 11954 8
all 11955
imp 11956 8
imp 11957 8
all 11958
imp 11959 8
imp 11960 8
all 11961
imp 11962 8
imp 11963 8
all 11964
imp 11965 8
imp 11966 329
imp 11967 8
imp 11968 8
imp 206 11969
imp 11970 8
imp 11971 8
all 11972
imp 11973 8
imp 11974 8
all 11975
imp 11976 8
imp 637 11977
all 11978
imp 11979 8
imp 633 11980
imp 11981 8
imp 11982 8
imp 170 11983
imp 11984 8
imp 11985 8
all 11986
imp 11987 8
imp 11988 8
all 11989
imp 11990 8
imp 11991 8
imp 11952 11992
imp 11993 8
imp 11994 8
all 11995
imp 11996 8
imp 618 11997
all 11998
imp 11999 8
imp 614 12000
imp 12001 8
imp 12002 8
imp 562 12003
imp 12004 8
imp 12005 8
imp 543 12006
imp 12007 8
imp 12008 8
all 12009
imp 12010 8
imp 12011 8
all 12012
imp 12013 8
imp 12014 8
all 12015
imp 12016 8
imp 12017 8
all 12018
imp 12019 8
imp 531 12020
imp 11901 12021
imp 11875 12022
all 12023
all 12024
all 12025
all 12026
all 12027
all 12028
all 12029
all 12030
= 3000 221
imp 12032 8
all 12033
imp 12034 8
imp 12035 8
imp 218 12036
imp 12037 8
imp 12038 295
imp 12039 8
imp 12040 8
all 12041
imp 12042 8
imp 12043 8
all 12044
imp 12045 8
imp 12046 8
all 12047
imp 12048 8
imp 12049 8
all 12050
imp 12051 8
imp 12052 329
imp 12053 8
imp 12054 8
imp 206 12055
imp 12056 8
imp 12057 8
all 12058
imp 12059 8
imp 12060 8
all 12061
imp 12062 8
imp 191 12063
all 12064
imp 12065 8
imp 186 12066
imp 12067 8
imp 12068 8
imp 170 12069
imp 12070 8
imp 12071 8
all 12072
imp 12073 8
imp 12074 8
all 12075
imp 12076 8
imp 155 12077
imp 140 12078
all 12079
all 12080
imp 12081 455
imp 12082 8
imp 12083 8
imp 135 12084
imp 12085 8
imp 12086 8
all 12087
imp 12088 8
imp 12089 8
all 12090
imp 12091 8
imp 12092 8
all 12093
imp 12094 8
imp 12095 8
all 12096
imp 12097 8
imp 12098 8
all 12099
imp 12100 8
imp 12101 8
all 12102
imp 12103 8
imp 12104 8
all 12105
imp 12106 8
imp 12107 8
all 12108
imp 12109 8
imp 503 12084
imp 12111 8
imp 12112 8
all 12113
imp 12114 8
imp 12115 8
all 12116
imp 12117 8
imp 12118 8
all 12119
imp 12120 8
imp 12121 8
all 12122
imp 12123 8
imp 12124 8
all 12125
imp 12126 8
imp 12127 8
all 12128
imp 12129 8
imp 12130 8
all 12131
imp 12132 8
imp 12133 8
all 12134
imp 12135 8
= 972 650
imp 12137 8
all 12138
imp 12139 8
imp 12140 8
imp 647 12141
imp 12142 8
imp 12143 712
imp 12144 8
imp 12145 8
all 12146
imp 12147 8
imp 12148 8
all 12149
imp 12150 8
imp 12151 8
all 12152
imp 12153 8
imp 12154 8
all 12155
imp 12156 8
imp 12157 329
imp 12158 8
imp 12159 8
imp 206 12160
imp 12161 8
imp 12162 8
all 12163
imp 12164 8
imp 12165 8
all 12166
imp 12167 8
imp 637 12168
all 12169
imp 12170 8
imp 633 12171
imp 12172 8
imp 12173 8
imp 170 12174
imp 12175 8
imp 12176 8
all 12177
imp 12178 8
imp 12179 8
all 12180
imp 12181 8
imp 12143 772
imp 12183 8
imp 12184 8
all 12185
imp 12186 8
imp 12187 8
all 12188
imp 12189 8
imp 12190 8
all 12191
imp 12192 8
imp 12193 8
all 12194
imp 12195 8
imp 12196 329
imp 12197 8
imp 12198 8
imp 206 12199
imp 12200 8
imp 12201 8
all 12202
imp 12203 8
imp 12204 8
all 12205
imp 12206 8
imp 637 12207
all 12208
imp 12209 8
imp 633 12210
imp 12211 8
imp 12212 8
imp 170 12213
imp 12214 8
imp 12215 8
all 12216
imp 12217 8
imp 12218 8
all 12219
imp 12220 8
imp 12221 8
imp 12182 12222
imp 12223 8
imp 12224 8
all 12225
imp 12226 8
imp 618 12227
all 12228
imp 12229 8
imp 614 12230
imp 12231 8
imp 12232 8
imp 562 12233
imp 12234 8
imp 12235 8
imp 543 12236
imp 12237 8
imp 12238 8
all 12239
imp 12240 8
imp 12241 8
all 12242
imp 12243 8
imp 12244 8
all 12245
imp 12246 8
imp 12247 8
all 12248
imp 12249 8
imp 531 12250
imp 12136 12251
imp 12110 12252
all 12253
all 12254
all 12255
all 12256
all 12257
all 12258
all 12259
all 12260
all 12261
spec 853 79 6725
spec 12262 72 12263
spec 12031 385 12264
spec 11791 209 12265
spec 11529 12 12266
spec 11246 4 12267
spec 10952 42 12268
spec 10666 50 12269
spec 10395 69 12270
spec 9985 89 12271
spec 9562 2 12272
intro 12273
gen 12274
gen 12275
gen 12276
gen 12277
gen 12278
gen 12279
gen 12280
gen 12281
gen 12282
gen 12283
gen 12284
mp 866 9144 12285"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n8) + n19) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n8)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12))) → False)) → False) → (((∀ n23 : Nat, ((n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ n7)) → False)) → False) → ((n22 = (((Nat.succ n7) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n21 : Nat, ((n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12))) → False)) → False) → (((∀ n30 : Nat, ((n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n23 : Nat, ((n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n9)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12))) → False)) → False) → (((∀ n23 : Nat, ((n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) → False)) → False) → (((∀ n23 : Nat, ((n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ n7)) → False)) → False) → ((n22 = (((Nat.succ n7) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n21 : Nat, ((n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12))) → False)) → False) → (((∀ n30 : Nat, ((n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n19) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n23 : Nat, ((n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n23 : Nat, ((n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n9) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n17 : Nat, ((n11 = ((n17 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ n7)) → False)) → False))))) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ n7)) → False)) → False))))) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n5) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → (((n16 = n17) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n4) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n5) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) → False)) → False) → (((∀ n26 : Nat, ((n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) → False)) → False) → (((∀ n26 : Nat, ((n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n12))) → False)) → False) → (((∀ n26 : Nat, ((n11 = ((n26 * (Nat.succ ((Nat.succ n19) * n12))) + n24)) → False)) → False) → False)) → False) → ((((((((∀ n26 : Nat, (((n24 + n26) = n7) → False)) → False) → ((n24 + n25) = n7)) → ((((∀ n26 : Nat, (((n7 + n26) = n24) → False)) → False) → (n25 = 0)) → False)) → False) → ((n21 = ((n22 * n24) + (n23 * n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n5) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) → False)) → False) → (((∀ n26 : Nat, ((n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) → False)) → False) → (((∀ n26 : Nat, ((n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n26 : Nat, ((n13 = ((n26 * (Nat.succ ((Nat.succ n19) * n14))) + n24)) → False)) → False) → False)) → False) → ((((((((∀ n26 : Nat, (((n24 + n26) = n7) → False)) → False) → ((n24 + n25) = n7)) → ((((∀ n26 : Nat, (((n7 + n26) = n24) → False)) → False) → (n25 = 0)) → False)) → False) → ((n21 = ((n22 * n24) + (n23 * n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n15) * n11))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((((((∀ n25 : Nat, ((((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n25 : Nat, ((n19 = ((n25 * (Nat.succ ((Nat.succ 0) * n20))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n15) + n25) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n25 : Nat, ((n19 = ((n25 * (Nat.succ ((Nat.succ n5) * n20))) + n15)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n25) + n29) = n5) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n18))) → False)) → False) → (((∀ n29 : Nat, ((n17 = ((n29 * (Nat.succ ((Nat.succ n25) * n18))) + n26)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n20))) → False)) → False) → (((∀ n29 : Nat, ((n19 = ((n29 * (Nat.succ ((Nat.succ n25) * n20))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n20))) → False)) → False) → (((∀ n29 : Nat, ((n19 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n20))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ n7)) → False)) → False) → ((n28 = (((Nat.succ n7) * n27) + n26)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n22))) → False)) → False) → (((∀ n27 : Nat, ((n21 = ((n27 * (Nat.succ ((Nat.succ n25) * n22))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ 0) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n5) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n5) * n28))) + n26)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n29) + n30) = n5) → False)) → False) → ((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ n30) + n32) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n32 : Nat, ((n27 = ((n32 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → (((((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((((((∀ n36 : Nat, ((((Nat.succ n32) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1))) → False)) → False) → (((∀ n36 : Nat, ((n0 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1))) + n32)) → False)) → False) → False)) → False) → (((((((∀ n36 : Nat, ((((Nat.succ n33) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3))) → False)) → False) → (((∀ n36 : Nat, ((n2 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3))) + n33)) → False)) → False) → False)) → False) → (((((((∀ n36 : Nat, ((((Nat.succ n34) + n36) = (Nat.succ ((Nat.succ n29) * n18))) → False)) → False) → (((∀ n36 : Nat, ((n17 = ((n36 * (Nat.succ ((Nat.succ n29) * n18))) + n34)) → False)) → False) → False)) → False) → ((((((((∀ n36 : Nat, (((n34 + n36) = n7) → False)) → False) → ((n34 + n35) = n7)) → ((((∀ n36 : Nat, (((n7 + n36) = n34) → False)) → False) → (n35 = 0)) → False)) → False) → ((n31 = ((n32 * n34) + (n33 * n35))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ (n30 + n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n32 : Nat, ((n27 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 + n31))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n25 : Nat, ((((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n25 : Nat, ((((Nat.succ n16) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n16)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n25) + n29) = n4) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n22))) → False)) → False) → (((∀ n29 : Nat, ((n21 = ((n29 * (Nat.succ ((Nat.succ n25) * n22))) + n26)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n29 : Nat, ((n23 = ((n29 * (Nat.succ ((Nat.succ n25) * n24))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n29 : Nat, ((n23 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n28 = (((Nat.succ ((n5 * n6) * n7)) * n27) + n26)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((n12 = n13) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n5) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n21 : Nat, ((n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ n7)) → False)) → False))))) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n5) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ n7)) → False)) → False))))) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = n5) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n16))) → False)) → False) → (((∀ n22 : Nat, ((n15 = ((n22 * (Nat.succ ((Nat.succ n19) * n16))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n21)) → False)) → False) → False)) → False) → (((n20 = n21) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n4) → False)) → False) → ((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n16))) → False)) → False) → (((∀ n30 : Nat, ((n15 = ((n30 * (Nat.succ ((Nat.succ n23) * n16))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n5) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) → False)) → False) → (((∀ n30 : Nat, ((n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) → False)) → False) → (((∀ n30 : Nat, ((n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n18))) → False)) → False) → (((∀ n30 : Nat, ((n17 = ((n30 * (Nat.succ ((Nat.succ n23) * n18))) + n28)) → False)) → False) → False)) → False) → ((((((((∀ n30 : Nat, (((n28 + n30) = n7) → False)) → False) → ((n28 + n29) = n7)) → ((((∀ n30 : Nat, (((n7 + n30) = n28) → False)) → False) → (n29 = 0)) → False)) → False) → ((n25 = ((n26 * n28) + (n27 * n29))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n26 : Nat, ((n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n8) + n19) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n8)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12)))) ∧ (∃ n23 : Nat, (n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ n7))) ∧ (n22 = (((Nat.succ n7) * n21) + n20))))))))))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n21 : Nat, (n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12)))) ∧ (∃ n30 : Nat, (n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n23 : Nat, (n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20))))))))))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n9) + n19) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n5) * n14))) + n9)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n12)))) ∧ (∃ n23 : Nat, (n11 = ((n23 * (Nat.succ ((Nat.succ n19) * n12))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ n19) * n14))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n14)))) ∧ (∃ n23 : Nat, (n13 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n14))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ n7))) ∧ (n22 = (((Nat.succ n7) * n21) + n20))))))))))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n21 : Nat, (n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n12)))) ∧ (∃ n30 : Nat, (n11 = ((n30 * (Nat.succ ((Nat.succ n23) * n12))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n10) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n10)))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n19) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n23 : Nat, (n15 = ((n23 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ n19) * n18))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n23 : Nat, (n17 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n22 = (((Nat.succ ((n5 * n6) * n7)) * n21) + n20))))))))))))))))))))))) → (((n8 = n9) → False) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n17 : Nat, (n11 = ((n17 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ n7))))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → (∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ n7))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n5)) ∧ (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) ∧ ((n16 = n17) → False))))))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n4)) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n5)) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1)))) ∧ (∃ n26 : Nat, (n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3)))) ∧ (∃ n26 : Nat, (n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)))) ∧ (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n12)))) ∧ (∃ n26 : Nat, (n11 = ((n26 * (Nat.succ ((Nat.succ n19) * n12))) + n24)))) ∧ ((((∃ n26 : Nat, ((n24 + n26) = n7)) → ((n24 + n25) = n7)) ∧ ((∃ n26 : Nat, ((n7 + n26) = n24)) → (n25 = 0))) ∧ (n21 = ((n22 * n24) + (n23 * n25))))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))))))))))))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n16)))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n5)) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1)))) ∧ (∃ n26 : Nat, (n0 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n1))) + n22)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3)))) ∧ (∃ n26 : Nat, (n2 = ((n26 * (Nat.succ ((Nat.succ ((n15 * n5) + n19)) * n3))) + n23)))) ∧ (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n26 : Nat, (n13 = ((n26 * (Nat.succ ((Nat.succ n19) * n14))) + n24)))) ∧ ((((∃ n26 : Nat, ((n24 + n26) = n7)) → ((n24 + n25) = n7)) ∧ ((∃ n26 : Nat, ((n7 + n26) = n24)) → (n25 = 0))) ∧ (n21 = ((n22 * n24) + (n23 * n25))))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21)))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n15) * n11))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((((∃ n25 : Nat, (((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n25 : Nat, (n19 = ((n25 * (Nat.succ ((Nat.succ 0) * n20))) + 0)))) ∧ (((∃ n25 : Nat, (((Nat.succ n15) + n25) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n25 : Nat, (n19 = ((n25 * (Nat.succ ((Nat.succ n5) * n20))) + n15)))) ∧ (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n25) + n29) = n5)) → (((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n18)))) ∧ (∃ n29 : Nat, (n17 = ((n29 * (Nat.succ ((Nat.succ n25) * n18))) + n26)))) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n20)))) ∧ (∃ n29 : Nat, (n19 = ((n29 * (Nat.succ ((Nat.succ n25) * n20))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n20)))) ∧ (∃ n29 : Nat, (n19 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n20))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ n7))) ∧ (n28 = (((Nat.succ n7) * n27) + n26))))))))))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n22)))) ∧ (∃ n27 : Nat, (n21 = ((n27 * (Nat.succ ((Nat.succ n25) * n22))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ 0) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + 0)))) ∧ (((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n5) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n5) * n28))) + n26)))) ∧ (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n29) + n30) = n5)) → (∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ n30) + n32) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n32 : Nat, (n27 = ((n32 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) ∧ ((∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, (((∃ n36 : Nat, (((Nat.succ n32) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1)))) ∧ (∃ n36 : Nat, (n0 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n1))) + n32)))) ∧ (((∃ n36 : Nat, (((Nat.succ n33) + n36) = (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3)))) ∧ (∃ n36 : Nat, (n2 = ((n36 * (Nat.succ ((Nat.succ ((n25 * n5) + n29)) * n3))) + n33)))) ∧ (((∃ n36 : Nat, (((Nat.succ n34) + n36) = (Nat.succ ((Nat.succ n29) * n18)))) ∧ (∃ n36 : Nat, (n17 = ((n36 * (Nat.succ ((Nat.succ n29) * n18))) + n34)))) ∧ ((((∃ n36 : Nat, ((n34 + n36) = n7)) → ((n34 + n35) = n7)) ∧ ((∃ n36 : Nat, ((n7 + n36) = n34)) → (n35 = 0))) ∧ (n31 = ((n32 * n34) + (n33 * n35))))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ (n30 + n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n32 : Nat, (n27 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 + n31))))))))))))))))))) ∧ (((∃ n25 : Nat, (((Nat.succ 0) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + 0)))) ∧ (((∃ n25 : Nat, (((Nat.succ n16) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n16)))) ∧ (∀ n25 : Nat, (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n25) + n29) = n4)) → (((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n25) * n22)))) ∧ (∃ n29 : Nat, (n21 = ((n29 * (Nat.succ ((Nat.succ n25) * n22))) + n26)))) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n29 : Nat, (n23 = ((n29 * (Nat.succ ((Nat.succ n25) * n24))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n29 : Nat, (n23 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n28 = (((Nat.succ ((n5 * n6) * n7)) * n27) + n26)))))))))))))))))))))))))))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((n12 = n13) → False) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n5)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n21 : Nat, (n15 = ((n21 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) → (∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ n7))))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n5)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → (∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ n7))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n19) + n22) = n5)) ∧ (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n16)))) ∧ (∃ n22 : Nat, (n15 = ((n22 * (Nat.succ ((Nat.succ n19) * n16))) + n20)))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n21)))) ∧ ((n20 = n21) → False))))))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n4)) → (∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n16)))) ∧ (∃ n30 : Nat, (n15 = ((n30 * (Nat.succ ((Nat.succ n23) * n16))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25))))))))))))))) ∧ (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ 0) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + 0)))) ∧ (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n20)))) ∧ (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n5)) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1)))) ∧ (∃ n30 : Nat, (n0 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n1))) + n26)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3)))) ∧ (∃ n30 : Nat, (n2 = ((n30 * (Nat.succ ((Nat.succ ((n19 * n5) + n23)) * n3))) + n27)))) ∧ (((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ ((Nat.succ n23) * n18)))) ∧ (∃ n30 : Nat, (n17 = ((n30 * (Nat.succ ((Nat.succ n23) * n18))) + n28)))) ∧ ((((∃ n30 : Nat, ((n28 + n30) = n7)) → ((n28 + n29) = n7)) ∧ ((∃ n30 : Nat, ((n7 + n30) = n28)) → (n29 = 0))) ∧ (n25 = ((n26 * n28) + (n27 * n29))))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ (n24 + n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n26 : Nat, (n21 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 + n25)))))))))))))))))))))))))))))))))))))))))))))))) :=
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
