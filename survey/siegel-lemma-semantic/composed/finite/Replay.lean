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
v n5
= 25 82
imp 83 10
all 84
imp 85 10
= 32 26
imp 87 10
all 88
imp 89 10
imp 64 90
imp 86 91
all 92
all 93
= 3 26
imp 95 10
all 96
imp 97 10
* 1 4
s 99
= 32 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 6
= 82 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
* 24 4
s 114
= 32 115
imp 116 10
all 117
imp 118 10
* 2 115
+ 120 6
= 82 121
imp 122 10
all 123
imp 124 10
imp 125 10
imp 119 126
imp 127 10
= 14 6
imp 128 129
imp 113 130
imp 30 131
imp 98 132
all 133
all 134
all 135
+ 0 2
= 137 4
imp 138 10
all 139
imp 140 10
imp 136 141
imp 94 142
all 143
all 144
all 145
all 146
imp 81 147"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
+ 122 1
= 146 18
imp 147 76
all 148
imp 149 76
imp 150 104
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 76
all 158
imp 159 76
imp 95 160
all 161
all 162
= 7 5
imp 164 76
all 165
imp 166 76
imp 167 76
all 168
= 156 5
imp 170 76
all 171
imp 172 76
imp 91 76
imp 173 174
all 175
all 176
= 1 0
imp 178 76
s 1
= 5 180
imp 181 76
all 182
imp 183 76
imp 179 184
all 185
imp 95 76
= 8 17
imp 188 76
all 189
imp 190 76
imp 187 191
all 192
all 193
imp 174 173
imp 95 195
all 196
all 197
imp 191 91
imp 95 199
all 200
all 201
s 0
+ 203 1
= 204 6
imp 205 76
all 206
imp 207 76
all 208
s 99
= 7 210
imp 211 76
all 212
imp 213 76
* 210 1
+ 215 5
= 216 17
imp 217 76
all 218
imp 219 76
imp 220 76
imp 214 221
imp 222 76
imp 223 76
all 224
imp 225 76
all 226
all 227
* 155 99
s 229
= 7 230
imp 231 76
all 232
imp 233 76
* 230 1
+ 235 5
= 236 114
imp 237 76
all 238
imp 239 76
imp 240 76
imp 234 241
imp 242 76
* 1 230
+ 244 5
= 114 245
imp 246 76
all 247
imp 248 76
imp 249 76
imp 234 250
imp 251 76
imp 243 252
all 253
all 254
all 255
all 256
imp 252 76
all 258
imp 259 76
all 260
all 261
all 262
+ 210 1
s 114
* 265 5
s 266
= 264 267
imp 268 76
all 269
imp 270 76
* 1 267
+ 272 99
= 17 273
imp 274 76
all 275
imp 276 76
imp 277 76
imp 271 278
imp 279 76
v n6
= 156 281
imp 282 76
all 283
imp 284 76
v n7
* 155 286
s 287
= 7 288
imp 289 76
all 290
imp 291 76
v n8
* 1 288
+ 294 5
= 293 295
imp 296 76
all 297
imp 298 76
imp 299 76
imp 292 300
imp 301 76
imp 302 252
imp 285 303
all 304
all 305
imp 306 76
imp 280 307
imp 308 76
imp 309 76
all 310
imp 311 76
imp 312 76
all 313
imp 314 76
all 315
all 316
all 317
all 318
imp 319 315
all 320
all 321
all 322
all 323
imp 160 95
all 325
all 326
= 7 17
imp 328 76
all 329
imp 330 76
imp 187 331
all 332
all 333
+ 265 1
v n5
s 336
= 335 337
imp 338 76
all 339
imp 340 76
+ 266 99
= 342 336
* 265 1
+ 344 17
= 345 336
imp 346 191
imp 343 347
imp 341 348
all 349
all 350
all 351
all 352
all 353
all 354
= 156 210
imp 356 76
all 357
imp 358 76
+ 215 17
= 360 114
imp 361 76
all 362
imp 363 76
imp 364 76
imp 359 365
imp 366 76
= 216 114
imp 368 76
all 369
imp 370 76
imp 371 76
imp 214 372
imp 373 76
imp 374 91
imp 367 375
all 376
all 377
all 378
all 379
imp 252 243
all 381
all 382
all 383
all 384
* 210 114
s 386
= 156 387
imp 388 76
all 389
imp 390 76
* 1 387
+ 392 17
= 336 393
imp 394 76
all 395
imp 396 76
imp 397 76
imp 391 398
imp 399 76
= 7 387
imp 401 76
all 402
imp 403 76
+ 392 5
= 336 405
imp 406 76
all 407
imp 408 76
imp 409 76
imp 404 410
imp 411 76
imp 412 91
imp 400 413
all 414
all 415
all 416
all 417
all 418
= 156 336
imp 420 76
all 421
imp 422 76
* 155 293
s 424
= 7 425
imp 426 76
all 427
imp 428 76
v n9
* 1 425
+ 431 5
= 430 432
imp 433 76
all 434
imp 435 76
imp 436 76
imp 429 437
imp 438 76
* 155 281
s 440
= 7 441
imp 442 76
all 443
imp 444 76
* 1 441
+ 446 5
= 286 447
imp 448 76
all 449
imp 450 76
imp 451 76
imp 445 452
imp 453 76
imp 439 454
imp 423 455
all 456
all 457
= 156 99
imp 459 76
all 460
imp 461 76
* 155 114
s 463
= 7 464
imp 465 76
all 466
imp 467 76
* 1 464
+ 469 5
= 336 470
imp 471 76
all 472
imp 473 76
imp 474 76
imp 468 475
imp 476 76
imp 477 454
imp 462 478
imp 458 479
all 480
all 481
all 482
all 483
all 484
all 485
all 486
* 210 286
s 488
= 7 489
imp 490 76
all 491
imp 492 76
* 1 489
+ 494 5
= 293 495
imp 496 76
all 497
imp 498 76
imp 499 76
imp 493 500
imp 501 76
= 1 336
= 5 114
imp 503 504
imp 503 76
imp 506 91
imp 507 76
imp 505 508
imp 509 76
imp 510 76
imp 502 511
imp 512 76
imp 513 76
all 514
imp 515 76
imp 516 76
all 517
imp 518 76
imp 331 519
all 520
* 210 430
s 522
= 7 523
imp 524 76
all 525
imp 526 76
v n10
* 1 523
+ 529 5
= 528 530
imp 531 76
all 532
imp 533 76
imp 534 76
imp 527 535
imp 536 76
= 1 286
= 5 281
imp 538 539
imp 538 76
imp 541 91
imp 542 76
imp 540 543
imp 544 76
imp 545 76
imp 537 546
imp 547 76
imp 548 76
all 549
imp 550 76
imp 252 551
imp 423 552
all 553
all 554
imp 555 76
all 556
imp 557 76
imp 558 76
all 559
imp 560 76
imp 521 561
all 562
imp 319 563
all 564
all 565
all 566
all 567
= 114 99
= 1 17
imp 569 570
imp 569 76
= 1 5
imp 572 573
imp 574 76
imp 571 575
imp 576 76
imp 577 76
all 578
imp 579 76
all 580
all 581
all 582
all 583
imp 319 561
all 585
all 586
all 587
all 588
all 589
= 100 114
imp 591 76
all 592
imp 593 76
= 25 114
imp 595 76
all 596
imp 597 76
= 5 17
imp 599 76
= 5 99
imp 601 570
imp 601 76
imp 603 573
imp 604 76
imp 602 605
imp 606 76
= 7 114
imp 608 76
all 609
imp 610 76
imp 607 611
imp 600 612
imp 598 613
imp 594 614
all 615
all 616
all 617
all 618
= 17 99
imp 620 76
= 17 114
= 1 99
imp 622 623
imp 622 76
imp 625 570
imp 626 76
imp 624 627
imp 628 76
imp 504 623
imp 504 76
imp 631 573
imp 632 76
imp 630 633
imp 634 76
imp 635 37
imp 629 636
imp 603 637
imp 621 638
all 639
all 640
all 641
all 642
all 643
= 156 337
imp 645 76
all 646
imp 647 76
= 7 265
imp 649 76
all 650
imp 651 76
imp 439 652
imp 648 653
all 654
all 655
s 281
= 264 657
imp 658 76
all 659
imp 660 76
= 156 657
imp 662 76
all 663
imp 664 76
* 155 430
s 666
= 7 667
imp 668 76
all 669
imp 670 76
* 1 667
+ 672 5
= 528 673
imp 674 76
all 675
imp 676 76
imp 677 76
imp 671 678
imp 679 76
imp 680 37
imp 537 681
imp 665 682
imp 661 683
all 684
all 685
all 686
* 210 281
s 688
= 7 689
imp 690 76
all 691
imp 692 76
* 1 689
+ 694 5
= 286 695
imp 696 76
all 697
imp 698 76
imp 699 76
imp 693 700
imp 701 76
= 1 114
imp 703 601
imp 703 76
imp 705 91
imp 706 76
imp 704 707
imp 708 76
imp 709 76
imp 537 710
imp 711 76
imp 712 76
all 713
imp 714 76
imp 454 715
imp 423 716
all 717
all 718
imp 454 611
imp 423 720
all 721
all 722
= 264 281
imp 724 76
all 725
imp 726 76
imp 302 37
imp 502 728
imp 285 729
imp 727 730
all 731
all 732
all 733
imp 734 76
imp 723 735
imp 736 76
imp 719 737
imp 702 738
imp 687 739
imp 656 740
all 741
all 742
all 743
all 744
all 745
all 746
all 747
= 7 430
imp 749 76
all 750
imp 751 76
imp 252 752
imp 423 753
all 754
all 755
imp 477 37
imp 412 757
imp 285 758
imp 727 759
all 760
all 761
all 762
= 100 286
imp 764 76
all 765
imp 766 76
imp 763 767
imp 756 768
all 769
all 770
all 771
= 7 657
imp 773 76
all 774
imp 775 76
imp 252 776
imp 648 777
all 778
all 779
imp 665 758
imp 661 781
all 782
all 783
all 784
= 264 265
imp 786 76
all 787
imp 788 76
imp 785 789
imp 780 790
imp 772 791
imp 319 792
all 793
all 794
all 795
all 796
= 7 281
imp 798 76
all 799
imp 800 76
imp 252 801
imp 423 802
all 803
all 804
imp 763 594
imp 805 806
all 807
all 808
all 809
all 810
imp 319 811
hyp
mp 319 813 813
intro 814
intro 815
imp 423 777
all 817
all 818
= 100 265
imp 820 76
all 821
imp 822 76
imp 763 823
imp 819 824
all 825
all 826
all 827
imp 810 828
all 829
= 7 0
imp 831 76
all 832
imp 833 76
imp 252 834
imp 423 835
all 836
all 837
= 100 0
imp 839 76
all 840
imp 841 76
imp 763 842
imp 838 843
all 844
all 845
all 846
ind 810
= 17 0
imp 849 76
* 203 17
s 851
= 7 852
imp 853 76
all 854
imp 855 76
* 1 852
+ 857 5
= 99 858
imp 859 76
all 860
imp 861 76
imp 862 76
imp 856 863
imp 864 76
imp 865 76
all 866
= 336 245
imp 868 76
all 869
imp 870 76
imp 871 76
imp 234 872
imp 873 76
imp 874 76
all 875
imp 876 76
all 877
spec 262 5 813
spec 878 1 879
spec 260 0 880
= 115 0
imp 882 76
all 883
imp 884 76
spec 168 1 813
= 156 0
imp 887 76
all 888
imp 889 76
imp 84 173
imp 890 891
= 264 17
imp 893 76
all 894
imp 895 76
= 264 5
imp 897 76
all 898
imp 899 76
imp 95 900
imp 896 901
all 902
spec 112 180 813
spec 903 0 904
spec 892 1 905
= 204 114
imp 907 76
all 908
imp 909 76
= 204 336
imp 911 76
all 912
imp 913 76
* 203 99
s 915
= 7 916
imp 917 76
all 918
imp 919 76
* 1 916
+ 921 5
= 114 922
imp 923 76
all 924
imp 925 76
imp 926 76
imp 920 927
imp 928 76
imp 929 834
imp 914 930
imp 477 834
imp 285 932
all 933
spec 934 0 813
spec 931 1 935
= 0 99
imp 937 76
= 2 114
imp 939 76
all 940
imp 941 76
= 0 1
imp 943 76
= 204 5
imp 945 76
all 946
imp 947 76
imp 944 948
imp 84 949
spec 197 0 813
spec 950 99 951
spec 84 99 813
mp 942 952 953
= 99 0
refl 0
law 956
subst 178 0 99 813 957
mp 955 813 958
intro 959
mp 938 954 960
mp 910 936 961
mp 865 962 813
mp 834 906 963
spec 84 1 813
mp 84 964 965
mp 167 886 966
intro 967
dne 968
mp 885 813 969
intro 970
gen 971
mp 867 881 972
intro 973
dne 974
mp 842 813 975
intro 976
= 8 0
imp 978 76
all 979
imp 980 76
refl 17
law 982
subst 623 17 0 813 983
spec 84 0 813
subst 981 0 17 984 985
mp 842 813 986
intro 987
mp 850 977 988
intro 989
dne 990
intro 991
intro 992
gen 993
gen 994
gen 995
mp 847 848 996
= 99 180
imp 998 76
all 999
spec 185 17 813
mp 850 1001 813
= 115 337
imp 1003 76
all 1004
imp 1005 76
= 8 657
imp 1007 76
all 1008
imp 1009 76
refl 99
law 1011
subst 703 99 180 813 1012
= 156 265
imp 1014 76
all 1015
imp 1016 76
* 210 336
s 1018
= 7 1019
imp 1020 76
all 1021
imp 1022 76
* 1 1019
+ 1024 5
= 281 1025
imp 1026 76
all 1027
imp 1028 76
imp 1029 76
imp 1023 1030
imp 1031 76
* 155 336
s 1033
= 7 1034
imp 1035 76
all 1036
imp 1037 76
* 1 1034
+ 1039 5
= 281 1040
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
imp 1038 1045
imp 1046 76
imp 1047 37
imp 1032 1048
imp 1017 1049
imp 789 1050
all 1051
all 1052
all 1053
s 286
= 7 1055
imp 1056 76
all 1057
imp 1058 76
imp 477 1059
imp 359 1060
all 1061
all 1062
= 7 528
imp 1064 76
all 1065
imp 1066 76
imp 252 1067
imp 423 1068
all 1069
all 1070
= 100 293
imp 1072 76
all 1073
imp 1074 76
imp 763 1075
imp 1071 1076
all 1077
all 1078
all 1079
v n11
= 7 1081
imp 1082 76
all 1083
imp 1084 76
imp 252 1085
imp 423 1086
all 1087
all 1088
= 100 430
imp 1090 76
all 1091
imp 1092 76
imp 763 1093
imp 1089 1094
all 1095
all 1096
all 1097
= 281 245
imp 1099 76
all 1100
imp 1101 76
imp 1102 76
imp 234 1103
imp 1104 76
s 293
= 7 1106
imp 1107 76
all 1108
imp 1109 76
imp 1105 1110
imp 1017 1111
all 1112
all 1113
= 264 337
imp 1115 76
all 1116
imp 1117 76
= 286 405
imp 1119 76
all 1120
imp 1121 76
imp 1122 76
imp 404 1123
imp 1124 76
= 286 470
imp 1126 76
all 1127
imp 1128 76
imp 1129 76
imp 468 1130
imp 1131 76
imp 1132 37
imp 1125 1133
imp 648 1134
imp 1118 1135
all 1136
all 1137
all 1138
imp 1139 665
imp 1114 1140
imp 1098 1141
imp 319 1142
v n12
= 7 1144
imp 1145 76
all 1146
imp 1147 76
imp 252 1148
imp 423 1149
all 1150
all 1151
= 100 528
imp 1153 76
all 1154
imp 1155 76
imp 763 1156
imp 1152 1157
all 1158
all 1159
all 1160
s 430
= 7 1162
imp 1163 76
all 1164
imp 1165 76
imp 252 1166
imp 648 1167
all 1168
all 1169
= 264 1055
imp 1171 76
all 1172
imp 1173 76
imp 785 1174
imp 1170 1175
imp 1161 1176
imp 319 1177
all 1178
v n13
= 7 1180
imp 1181 76
all 1182
imp 1183 76
imp 252 1184
imp 423 1185
all 1186
all 1187
= 100 1081
imp 1189 76
all 1190
imp 1191 76
imp 763 1192
imp 1188 1193
all 1194
all 1195
all 1196
s 528
= 7 1198
imp 1199 76
all 1200
imp 1201 76
imp 252 1202
imp 648 1203
all 1204
all 1205
= 264 1106
imp 1207 76
all 1208
imp 1209 76
imp 785 1210
imp 1206 1211
imp 1197 1212
imp 319 1213
all 1214
all 1215
spec 796 114 813
spec 1216 1 1217
spec 1179 17 1218
spec 1143 5 1219
mp 319 1220 813
mp 1080 1221 813
imp 1047 1110
imp 462 1223
all 1224
all 1225
subst 1226 99 180 813 813
mp 1063 1222 1227
= 264 114
imp 1229 76
all 1230
imp 1231 76
= 156 114
imp 1233 76
all 1234
imp 1235 76
imp 454 37
imp 702 1237
imp 1236 1238
imp 1232 1239
all 1240
all 1241
all 1242
subst 1243 99 180 813 813
mp 1054 1228 1244
subst 1010 180 99 1013 1245
mp 1006 813 1246
intro 1247
gen 1248
mp 1000 1002 1249
intro 1250
dne 1251
mp 823 813 1252
intro 1253
= 8 337
imp 1255 76
all 1256
imp 1257 76
spec 84 210 813
subst 1258 0 17 984 1259
mp 823 813 1260
intro 1261
mp 850 1254 1262
intro 1263
dne 1264
intro 1265
intro 1266
gen 1267
gen 1268
gen 1269
intro 1270
gen 1271
mp 830 997 1272
intro 1273
mp 812 816 1274
intro 1275
* 265 17
s 1277
= 7 1278
imp 1279 76
all 1280
imp 1281 76
* 1 1278
+ 1283 5
= 99 1284
imp 1285 76
all 1286
imp 1287 76
imp 1288 76
imp 1282 1289
imp 1290 76
imp 1291 76
all 1292
spec 260 17 880
= 156 293
imp 1295 76
all 1296
imp 1297 76
= 1 430
= 5 336
imp 1299 1300
imp 1299 76
imp 1302 91
imp 1303 76
imp 1301 1304
imp 1305 76
imp 1306 76
imp 502 1307
imp 1308 76
imp 1309 76
all 1310
imp 1311 76
imp 252 1312
imp 1298 1313
all 1314
all 1315
imp 1316 76
all 1317
imp 1318 76
imp 1319 76
all 1320
* 210 293
s 1322
= 7 1323
imp 1324 76
all 1325
imp 1326 76
* 1 1323
+ 1328 5
= 430 1329
imp 1330 76
all 1331
imp 1332 76
imp 1333 76
imp 1327 1334
imp 1335 76
= 1 528
imp 1337 539
imp 1337 76
imp 1339 91
imp 1340 76
imp 1338 1341
imp 1342 76
imp 1343 76
imp 1336 1344
imp 1345 76
imp 1346 76
all 1347
imp 1348 76
imp 252 1349
imp 423 1350
all 1351
all 1352
imp 1353 76
all 1354
imp 1355 76
imp 1356 76
all 1357
imp 1358 76
imp 319 1359
= 1 1081
imp 1361 539
imp 1361 76
imp 1363 91
imp 1364 76
imp 1362 1365
imp 1366 76
imp 1367 76
imp 537 1368
imp 1369 76
imp 1370 76
all 1371
imp 1372 76
imp 252 1373
imp 423 1374
all 1375
all 1376
imp 1377 76
all 1378
imp 1379 76
imp 1380 76
all 1381
imp 1382 76
imp 319 1383
all 1384
* 210 528
s 1386
= 7 1387
imp 1388 76
all 1389
imp 1390 76
* 1 1387
+ 1392 5
= 1081 1393
imp 1394 76
all 1395
imp 1396 76
imp 1397 76
imp 1391 1398
imp 1399 76
imp 1400 546
imp 1401 76
imp 1402 76
all 1403
imp 1404 76
imp 252 1405
imp 423 1406
all 1407
all 1408
imp 1409 76
all 1410
imp 1411 76
imp 1412 76
all 1413
imp 1414 76
imp 319 1415
all 1416
all 1417
= 1144 530
imp 1419 76
all 1420
imp 1421 76
imp 1422 76
imp 527 1423
imp 1424 76
imp 1425 546
imp 1426 76
imp 1427 76
all 1428
imp 1429 76
imp 252 1430
imp 423 1431
all 1432
all 1433
imp 1434 76
all 1435
imp 1436 76
imp 1437 76
all 1438
imp 1439 76
imp 319 1440
all 1441
all 1442
all 1443
spec 589 17 813
spec 1444 5 1445
spec 1418 114 1446
spec 1385 1 1447
spec 1360 99 1448
mp 319 1449 813
+ 337 1
= 1451 657
imp 1452 76
all 1453
imp 1454 76
+ 657 1
= 1456 1055
imp 1457 76
all 1458
imp 1459 76
imp 1298 753
all 1461
all 1462
= 264 430
imp 1464 76
all 1465
imp 1466 76
= 156 430
imp 1468 76
all 1469
imp 1470 76
imp 1471 758
imp 1467 1472
all 1473
all 1474
all 1475
imp 1476 76
imp 1463 1477
imp 1478 76
+ 281 1
= 1480 286
imp 1481 76
all 1482
imp 1483 76
+ 286 1
= 1485 5
imp 1486 76
all 1487
imp 1488 76
+ 1055 1
= 1490 6
imp 1491 76
all 1492
imp 1493 76
imp 1489 1494
spec 162 336 813
spec 1495 281 1496
imp 874 1067
imp 1471 1498
all 1499
all 1500
= 264 528
imp 1502 76
all 1503
imp 1504 76
= 156 528
imp 1506 76
all 1507
imp 1508 76
= 281 405
imp 1510 76
all 1511
imp 1512 76
imp 1513 76
imp 404 1514
imp 1515 76
= 281 470
imp 1517 76
all 1518
imp 1519 76
imp 1520 76
imp 468 1521
imp 1522 76
imp 1523 37
imp 1516 1524
imp 1509 1525
imp 1505 1526
all 1527
all 1528
all 1529
= 1485 293
imp 1531 76
all 1532
imp 1533 76
imp 1530 1534
imp 1501 1535
imp 1509 1086
all 1537
all 1538
= 264 1081
imp 1540 76
all 1541
imp 1542 76
= 156 1081
imp 1544 76
all 1545
imp 1546 76
imp 1547 758
imp 1543 1548
all 1549
all 1550
all 1551
+ 293 1
= 1553 430
imp 1554 76
all 1555
imp 1556 76
imp 1552 1557
imp 1539 1558
all 1559
spec 1160 336 813
spec 1560 5 1561
spec 1536 1 1562
mp 1463 1563 813
mp 1476 1564 813
mp 1484 1497 1565
intro 1566
mp 1476 813 813
intro 1568
intro 1569
mp 1478 813 1570
intro 1571
dne 1572
mp 1476 1567 1573
intro 1574
mp 1463 813 813
intro 1576
intro 1577
mp 1478 813 1578
intro 1579
dne 1580
mp 1463 1575 1581
intro 1582
* 657 114
s 1584
= 264 1585
imp 1586 76
all 1587
imp 1588 76
* 1 1585
+ 1590 99
= 336 1591
imp 1592 76
all 1593
imp 1594 76
imp 1595 76
imp 1589 1596
imp 1597 76
= 264 1162
imp 1599 76
all 1600
imp 1601 76
= 156 1162
imp 1603 76
all 1604
imp 1605 76
imp 1606 729
imp 1602 1607
all 1608
all 1609
all 1610
= 156 1106
imp 1612 76
all 1613
imp 1614 76
imp 454 1166
imp 1615 1616
all 1617
all 1618
imp 302 1202
imp 1606 1620
all 1621
all 1622
= 264 1198
imp 1624 76
all 1625
imp 1626 76
= 156 1198
imp 1628 76
all 1629
imp 1630 76
imp 439 37
imp 1336 1632
imp 1631 1633
imp 1627 1634
all 1635
all 1636
all 1637
* 1055 336
s 1639
= 7 1640
imp 1641 76
all 1642
imp 1643 76
* 1 1640
+ 1645 5
= 281 1646
imp 1647 76
all 1648
imp 1649 76
imp 1650 76
imp 1644 1651
imp 1652 76
imp 1337 601
imp 1654 1341
imp 1655 76
imp 1656 76
imp 1336 1657
imp 1658 76
imp 1659 76
all 1660
imp 1661 76
imp 477 1662
imp 1471 1663
all 1664
all 1665
imp 477 1067
imp 1471 1667
all 1668
all 1669
imp 1509 1049
imp 1505 1671
all 1672
all 1673
all 1674
imp 1675 76
imp 1670 1676
imp 1677 76
imp 1666 1678
imp 1653 1679
imp 1638 1680
imp 1623 1681
imp 1631 653
all 1683
all 1684
s 1081
= 264 1686
imp 1687 76
all 1688
imp 1689 76
= 156 1686
imp 1691 76
all 1692
imp 1693 76
imp 1694 682
imp 1690 1695
all 1696
all 1697
all 1698
* 1106 281
s 1700
= 7 1701
imp 1702 76
all 1703
imp 1704 76
* 1 1701
+ 1706 5
= 286 1707
imp 1708 76
all 1709
imp 1710 76
imp 1711 76
imp 1705 1712
imp 1713 76
imp 1047 715
imp 1509 1715
all 1716
all 1717
imp 1047 611
imp 1509 1719
all 1720
all 1721
imp 1547 1238
imp 1543 1723
all 1724
all 1725
all 1726
imp 1727 76
imp 1722 1728
imp 1729 76
imp 1718 1730
imp 1714 1731
imp 1699 1732
imp 1685 1733
all 1734
imp 680 652
imp 648 1736
all 1737
all 1738
* 155 528
s 1740
= 7 1741
imp 1742 76
all 1743
imp 1744 76
* 1 1741
+ 1746 5
= 1081 1747
imp 1748 76
all 1749
imp 1750 76
imp 1751 76
imp 1745 1752
imp 1753 76
imp 1754 37
imp 1400 1755
imp 665 1756
imp 661 1757
all 1758
all 1759
all 1760
imp 1400 710
imp 1762 76
imp 1763 76
all 1764
imp 1765 76
imp 454 1766
imp 423 1767
all 1768
all 1769
imp 1770 737
imp 502 1771
imp 1761 1772
imp 1739 1773
all 1774
all 1775
imp 1754 652
imp 648 1777
all 1778
all 1779
* 210 1081
s 1781
= 7 1782
imp 1783 76
all 1784
imp 1785 76
* 1 1782
+ 1787 5
= 1144 1788
imp 1789 76
all 1790
imp 1791 76
imp 1792 76
imp 1786 1793
imp 1794 76
* 155 1081
s 1796
= 7 1797
imp 1798 76
all 1799
imp 1800 76
* 1 1797
+ 1802 5
= 1144 1803
imp 1804 76
all 1805
imp 1806 76
imp 1807 76
imp 1801 1808
imp 1809 76
imp 1810 37
imp 1795 1811
imp 665 1812
imp 661 1813
all 1814
all 1815
all 1816
= 293 447
imp 1818 76
all 1819
imp 1820 76
imp 1821 76
imp 445 1822
imp 1823 76
imp 1795 710
imp 1825 76
imp 1826 76
all 1827
imp 1828 76
imp 1824 1829
imp 423 1830
all 1831
all 1832
imp 1824 611
imp 423 1834
all 1835
all 1836
= 430 495
imp 1838 76
all 1839
imp 1840 76
imp 1841 76
imp 493 1842
imp 1843 76
= 430 295
imp 1845 76
all 1846
imp 1847 76
imp 1848 76
imp 292 1849
imp 1850 76
imp 1851 37
imp 1844 1852
imp 285 1853
imp 727 1854
all 1855
all 1856
all 1857
imp 1858 76
imp 1837 1859
imp 1860 76
imp 1833 1861
imp 1336 1862
imp 1817 1863
imp 1780 1864
all 1865
all 1866
all 1867
imp 1810 652
imp 648 1869
all 1870
all 1871
* 210 1144
s 1873
= 7 1874
imp 1875 76
all 1876
imp 1877 76
* 1 1874
+ 1879 5
= 1180 1880
imp 1881 76
all 1882
imp 1883 76
imp 1884 76
imp 1878 1885
imp 1886 76
* 155 1144
s 1888
= 7 1889
imp 1890 76
all 1891
imp 1892 76
* 1 1889
+ 1894 5
= 1180 1895
imp 1896 76
all 1897
imp 1898 76
imp 1899 76
imp 1893 1900
imp 1901 76
imp 1902 37
imp 1887 1903
imp 665 1904
imp 661 1905
all 1906
all 1907
all 1908
imp 1887 710
imp 1910 76
imp 1911 76
all 1912
imp 1913 76
imp 454 1914
imp 423 1915
all 1916
all 1917
imp 1918 737
imp 537 1919
imp 1909 1920
imp 1872 1921
all 1922
all 1923
all 1924
all 1925
= 1180 432
imp 1927 76
all 1928
imp 1929 76
imp 1930 76
imp 429 1931
imp 1932 76
imp 1933 652
imp 648 1934
all 1935
all 1936
v n14
= 1938 530
imp 1939 76
all 1940
imp 1941 76
imp 1942 76
imp 527 1943
imp 1944 76
= 1938 673
imp 1946 76
all 1947
imp 1948 76
imp 1949 76
imp 671 1950
imp 1951 76
imp 1952 37
imp 1945 1953
imp 665 1954
imp 661 1955
all 1956
all 1957
all 1958
= 1081 695
imp 1960 76
all 1961
imp 1962 76
imp 1963 76
imp 693 1964
imp 1965 76
imp 1945 710
imp 1967 76
imp 1968 76
all 1969
imp 1970 76
imp 454 1971
imp 423 1972
all 1973
all 1974
imp 1975 737
imp 1966 1976
imp 1959 1977
imp 1937 1978
all 1979
all 1980
all 1981
all 1982
all 1983
spec 747 114 813
spec 1984 99 1985
spec 1926 5 1986
spec 1868 1 1987
spec 1776 336 1988
spec 1735 281 1989
spec 1682 17 1990
mp 1619 1991 813
mp 1611 1992 813
mp 1598 1993 813
mp 1316 1994 813
mp 1479 1583 1995
mp 1460 813 1996
intro 1997
gen 1998
mp 1318 813 1999
intro 2000
dne 2001
mp 1455 813 2002
intro 2003
gen 2004
mp 1321 1450 2005
intro 2006
dne 2007
mp 341 813 2008
intro 2009
gen 2010
mp 1293 1294 2011
intro 2012
dne 2013
intro 2014
intro 2015
intro 2016
intro 2017
gen 2018
gen 2019
gen 2020
gen 2021
mp 797 1276 2022
intro 2023
* 265 528
s 2025
= 7 2026
imp 2027 76
all 2028
imp 2029 76
* 1 2026
+ 2031 5
= 1081 2032
imp 2033 76
all 2034
imp 2035 76
imp 2036 76
imp 2030 2037
imp 2038 76
imp 2039 511
imp 2040 76
imp 2041 76
all 2042
imp 2043 76
imp 502 2044
imp 727 2045
= 156 286
imp 2047 76
all 2048
imp 2049 76
= 1 281
imp 2051 1300
imp 2051 76
imp 2053 91
imp 2054 76
imp 2052 2055
imp 2056 76
imp 2057 76
imp 1795 2058
imp 2059 76
imp 2060 76
all 2061
imp 2062 76
imp 439 2063
imp 2050 2064
all 2065
spec 2066 5 813
spec 2046 1 2067
mp 423 2068 813
mp 454 2069 813
imp 623 76
= 8 336
imp 2072 76
all 2073
imp 2074 76
= 115 336
imp 2076 76
all 2077
imp 2078 76
+ 336 1
= 2080 281
imp 2081 76
all 2082
imp 2083 76
= 25 281
imp 2085 76
all 2086
imp 2087 76
imp 1300 703
imp 1300 76
imp 2090 573
imp 2091 76
imp 2089 2092
imp 2093 76
imp 2094 801
imp 631 2095
imp 2088 2096
imp 2084 2097
= 25 286
imp 2099 76
all 2100
imp 2101 76
imp 539 503
imp 539 76
imp 2104 573
imp 2105 76
imp 2103 2106
imp 2107 76
= 7 286
imp 2109 76
all 2110
imp 2111 76
imp 2108 2112
imp 2090 2113
imp 2102 2114
imp 1484 2115
all 2116
= 25 293
imp 2118 76
all 2119
imp 2120 76
= 5 286
imp 2122 570
imp 2122 76
imp 2124 573
imp 2125 76
imp 2123 2126
imp 2127 76
= 7 293
imp 2129 76
all 2130
imp 2131 76
imp 2128 2132
imp 600 2133
imp 2121 2134
imp 1075 2135
all 2136
all 2137
spec 618 114 813
spec 2138 99 2139
spec 2117 1 2140
spec 2098 5 2141
= 1451 6
imp 2143 76
all 2144
imp 2145 76
= 2080 5
imp 2147 76
all 2148
imp 2149 76
imp 2146 2150
spec 326 99 813
spec 2151 114 2152
* 657 430
s 2154
= 335 2155
imp 2156 76
all 2157
imp 2158 76
* 1 2155
+ 2160 114
= 528 2161
imp 2162 76
all 2163
imp 2164 76
imp 2165 76
imp 2159 2166
imp 2167 76
= 1456 657
imp 2169 76
all 2170
imp 2171 76
= 1490 1055
imp 2173 76
all 2174
imp 2175 76
* 1055 528
s 2177
= 7 2178
imp 2179 76
all 2180
imp 2181 76
* 1 2178
+ 2183 5
= 1081 2184
imp 2185 76
all 2186
imp 2187 76
imp 2188 76
imp 2182 2189
imp 2190 76
imp 2191 776
imp 2176 2192
imp 1810 1059
imp 1615 2194
all 2195
spec 2196 336 813
spec 2193 99 2197
spec 79 337 813
mp 2172 2198 2199
mp 2168 2200 813
mp 341 2153 2201
mp 2079 2142 2202
= 7 337
imp 2204 76
all 2205
imp 2206 76
spec 326 1 813
spec 325 114 2208
= 335 1055
imp 2210 76
all 2211
imp 2212 76
imp 2039 776
imp 2213 2214
spec 2196 17 813
spec 2215 1 2216
= 1480 657
imp 2218 76
all 2219
imp 2220 76
= 335 286
imp 2222 76
all 2223
imp 2224 76
= 335 5
imp 2226 76
all 2227
imp 2228 76
imp 1489 2229
imp 2225 2230
= 1451 17
imp 2232 76
all 2233
imp 2234 76
= 1451 5
imp 2236 76
all 2237
imp 2238 76
imp 95 2239
imp 2235 2240
all 2241
spec 112 155 813
spec 2242 336 2243
spec 2231 337 2244
mp 727 2245 813
spec 89 336 813
mp 2221 2246 2247
mp 661 2217 2248
mp 537 2249 813
mp 2207 2209 2250
mp 2075 2203 2251
= 17 336
= 99 1
imp 2254 76
imp 2229 2255
spec 176 17 813
spec 2256 336 2257
mp 727 2258 813
= 335 523
imp 2260 76
all 2261
imp 2262 76
+ 529 114
= 528 2264
imp 2265 76
all 2266
imp 2267 76
imp 2268 76
imp 2263 2269
imp 2270 76
= 99 281
imp 2191 2272
imp 2039 2273
imp 2176 2274
imp 2213 2275
= 1451 1106
imp 2277 76
all 2278
imp 2279 76
* 337 1081
s 2281
= 7 2282
imp 2283 76
all 2284
imp 2285 76
* 1 2282
+ 2287 5
= 1144 2288
imp 2289 76
all 2290
imp 2291 76
imp 2292 76
imp 2286 2293
imp 2294 76
= 114 5
imp 1810 2296
imp 2295 2297
imp 1615 2298
imp 2280 2299
all 2300
imp 1606 1904
imp 1602 2302
all 2303
all 2304
spec 2305 17 813
spec 2301 336 2306
spec 2276 99 2307
mp 661 2308 2248
mp 2172 2309 2199
subst 2039 1 99 813 813
mp 2271 2310 2311
mp 2168 2312 813
mp 2253 2259 2313
intro 2314
mp 2071 2252 2315
mp 709 2316 813
intro 2317
mp 709 813 813
intro 2319
intro 2320
mp 711 813 2321
intro 2322
dne 2323
mp 709 2318 2324
intro 2325
mp 537 813 813
intro 2327
intro 2328
mp 711 813 2329
intro 2330
dne 2331
mp 537 2326 2332
intro 2333
mp 712 2334 813
mp 423 813 2335
intro 2336
gen 2337
mp 714 2070 2338
intro 2339
dne 2340
intro 2341
intro 2342
gen 2343
gen 2344
mp 723 813 2345
* 265 293
s 2347
= 7 2348
imp 2349 76
all 2350
imp 2351 76
* 1 2348
+ 2353 5
= 430 2354
imp 2355 76
all 2356
imp 2357 76
imp 2358 76
imp 2352 2359
imp 2360 76
imp 2295 2058
imp 2362 76
imp 2363 76
all 2364
imp 2365 76
imp 2361 2366
imp 2225 2367
imp 1887 546
imp 2369 76
imp 2370 76
all 2371
imp 2372 76
imp 680 2373
imp 1298 2374
all 2375
spec 2376 17 813
spec 2368 1 2377
mp 727 2378 813
mp 502 2379 813
= 99 17
* 265 1081
s 2382
= 7 2383
imp 2384 76
all 2385
imp 2386 76
* 1 2383
+ 2388 5
= 1144 2389
imp 2390 76
all 2391
imp 2392 76
imp 2393 76
imp 2387 2394
imp 2395 76
imp 2051 2253
= 17 1
imp 2053 2398
imp 2399 76
imp 2397 2400
imp 2401 76
imp 2402 76
imp 2396 2403
imp 2404 76
imp 2405 76
all 2406
= 156 1323
imp 2408 76
all 2409
imp 2410 76
+ 1328 17
= 430 2412
imp 2413 76
all 2414
imp 2415 76
imp 2416 76
imp 2411 2417
imp 2418 76
= 264 286
imp 2420 76
all 2421
imp 2422 76
= 335 293
imp 2424 76
all 2425
imp 2426 76
* 265 430
s 2428
= 7 2429
imp 2430 76
all 2431
imp 2432 76
* 1 2429
+ 2434 5
= 528 2435
imp 2436 76
all 2437
imp 2438 76
imp 2439 76
imp 2433 2440
imp 2441 76
* 337 1144
s 2443
= 7 2444
imp 2445 76
all 2446
imp 2447 76
* 1 2444
+ 2449 5
= 1180 2450
imp 2451 76
all 2452
imp 2453 76
imp 2454 76
imp 2448 2455
imp 2456 76
imp 2457 546
imp 2458 76
imp 2459 76
all 2460
imp 2461 76
imp 2442 2462
imp 2427 2463
* 210 1180
s 2465
= 7 2466
imp 2467 76
all 2468
imp 2469 76
* 1 2466
+ 2471 5
= 1938 2472
imp 2473 76
all 2474
imp 2475 76
imp 2476 76
imp 2470 2477
imp 2478 76
= 1 293
imp 2480 2122
imp 2480 76
imp 2482 91
imp 2483 76
imp 2481 2484
imp 2485 76
imp 2486 76
imp 2479 2487
imp 2488 76
imp 2489 76
all 2490
imp 2491 76
imp 1754 2492
imp 1471 2493
all 2494
spec 2495 17 813
spec 2464 5 2496
mp 2423 2497 813
mp 2419 2498 813
= 335 1106
imp 2500 76
all 2501
imp 2502 76
= 1456 1162
imp 2504 76
all 2505
imp 2506 76
= 1451 1162
imp 2508 76
all 2509
imp 2510 76
* 657 1144
s 2512
= 7 2513
imp 2514 76
all 2515
imp 2516 76
* 1 2513
+ 2518 5
= 1180 2519
imp 2520 76
all 2521
imp 2522 76
imp 2523 76
imp 2517 2524
imp 2525 76
= 336 114
imp 2457 2527
imp 2526 2528
imp 2511 2529
imp 2507 2530
= 1490 1198
imp 2532 76
all 2533
imp 2534 76
* 1055 1180
s 2536
= 7 2537
imp 2538 76
all 2539
imp 2540 76
* 1 2537
+ 2542 5
= 1938 2543
imp 2544 76
all 2545
imp 2546 76
imp 2547 76
imp 2541 2548
imp 2549 76
* 155 1180
s 2551
= 7 2552
imp 2553 76
all 2554
imp 2555 76
* 1 2552
+ 2557 5
= 1938 2558
imp 2559 76
all 2560
imp 2561 76
imp 2562 76
imp 2556 2563
imp 2564 76
= 281 5
imp 2565 2566
imp 2550 2567
imp 1631 2568
imp 2535 2569
all 2570
* 210 1938
s 2572
= 7 2573
imp 2574 76
all 2575
imp 2576 76
v n15
* 1 2573
+ 2579 5
= 2578 2580
imp 2581 76
all 2582
imp 2583 76
imp 2584 76
imp 2577 2585
imp 2586 76
* 155 1938
s 2588
= 7 2589
imp 2590 76
all 2591
imp 2592 76
* 1 2589
+ 2594 5
= 2578 2595
imp 2596 76
all 2597
imp 2598 76
imp 2599 76
imp 2593 2600
imp 2601 76
imp 2602 37
imp 2587 2603
imp 1694 2604
imp 1690 2605
all 2606
all 2607
spec 2608 114 813
spec 2571 99 2609
spec 2531 1 2610
= 1553 1106
imp 2612 76
all 2613
imp 2614 76
= 1451 293
imp 2616 76
all 2617
imp 2618 76
= 1456 430
imp 2620 76
all 2621
imp 2622 76
+ 430 1
= 2624 5
imp 2625 76
all 2626
imp 2627 76
= 1456 5
imp 2629 76
all 2630
imp 2631 76
imp 2628 2632
imp 2623 2633
= 1490 17
imp 2635 76
all 2636
imp 2637 76
= 1490 5
imp 2639 76
all 2640
imp 2641 76
imp 95 2642
imp 2638 2643
all 2644
spec 112 265 813
spec 2645 286 2646
spec 2634 1055 2647
mp 2619 2648 813
spec 89 286 813
mp 2615 2649 2650
mp 2280 2611 2651
= 1451 430
imp 2653 76
all 2654
imp 2655 76
imp 2628 2239
imp 2656 2657
= 1456 17
imp 2659 76
all 2660
imp 2661 76
imp 95 2632
imp 2662 2663
all 2664
spec 112 210 813
spec 2665 286 2666
spec 2658 1055 2667
mp 2427 2668 813
mp 2615 2669 2650
mp 2503 2652 2670
imp 539 2253
imp 2104 37
imp 2673 76
imp 2672 2674
imp 2675 76
= 17 281
imp 2677 76
= 17 286
imp 2679 2051
imp 2679 76
imp 2681 570
imp 2682 76
imp 2680 2683
imp 2684 76
imp 2122 2051
imp 2686 2126
imp 2687 76
imp 2688 37
imp 2685 2689
imp 2104 2690
imp 2678 2691
= 99 286
imp 2693 76
= 99 293
imp 2695 538
imp 2695 76
imp 2697 623
imp 2698 76
imp 2696 2699
imp 2700 76
= 5 293
imp 2702 538
imp 2702 76
imp 2704 573
imp 2705 76
imp 2703 2706
imp 2707 76
= 99 5
imp 2708 2709
imp 2701 2710
imp 2124 2711
imp 2694 2712
all 2713
= 17 293
imp 2715 76
= 17 430
imp 2717 2480
imp 2717 76
imp 2719 570
imp 2720 76
imp 2718 2721
imp 2722 76
= 5 430
imp 2724 2480
imp 2724 76
imp 2726 573
imp 2727 76
imp 2725 2728
imp 2729 76
imp 2730 37
imp 2723 2731
imp 2704 2732
imp 2716 2733
all 2734
all 2735
= 17 528
imp 2737 623
imp 2737 76
imp 2739 570
imp 2740 76
imp 2738 2741
imp 2742 76
= 5 528
imp 2744 623
imp 2744 76
imp 2746 573
imp 2747 76
imp 2745 2748
imp 2749 76
imp 2750 37
imp 2743 2751
imp 603 2752
imp 621 2753
all 2754
all 2755
all 2756
spec 643 281 813
spec 2757 336 2758
spec 2736 5 2759
spec 2714 1 2760
spec 2692 17 2761
= 114 286
= 336 1
imp 2764 76
imp 2632 2765
spec 176 114 813
spec 2766 286 2767
mp 2619 2768 813
* 1106 1081
s 2770
= 1456 2771
imp 2772 76
all 2773
imp 2774 76
* 1 2771
+ 2776 281
= 1144 2777
imp 2778 76
all 2779
imp 2780 76
imp 2781 76
imp 2775 2782
imp 2783 76
= 1456 2282
imp 2785 76
all 2786
imp 2787 76
+ 2287 281
= 1144 2789
imp 2790 76
all 2791
imp 2792 76
imp 2793 76
imp 2788 2794
imp 2795 76
+ 1106 1
= 2797 1106
imp 2798 76
all 2799
imp 2800 76
+ 1162 1
= 2802 1162
imp 2803 76
all 2804
imp 2805 76
* 1162 1144
s 2807
= 7 2808
imp 2809 76
all 2810
imp 2811 76
* 1 2808
+ 2813 5
= 1180 2814
imp 2815 76
all 2816
imp 2817 76
imp 2818 76
imp 2812 2819
imp 2820 76
= 336 293
imp 2821 2822
imp 2526 2823
imp 2806 2824
imp 2507 2825
spec 2571 286 2609
spec 2826 336 2827
mp 2280 2828 2651
spec 79 1055 813
mp 2801 2829 2830
subst 2526 5 336 813 813
mp 2796 2831 2832
mp 2784 2833 813
mp 2763 2769 2834
intro 2835
mp 2090 2762 2836
= 114 1
imp 2838 76
imp 2239 2839
spec 176 99 813
spec 2840 286 2841
mp 2427 2842 813
= 1456 2383
imp 2844 76
all 2845
imp 2846 76
+ 2388 281
= 1144 2848
imp 2849 76
all 2850
imp 2851 76
imp 2852 76
imp 2847 2853
imp 2854 76
= 114 293
imp 2821 2856
imp 2457 2857
imp 2806 2858
imp 2511 2859
= 1456 1198
imp 2861 76
all 2862
imp 2863 76
* 657 1180
s 2865
= 7 2866
imp 2867 76
all 2868
imp 2869 76
* 1 2866
+ 2871 5
= 1938 2872
imp 2873 76
all 2874
imp 2875 76
imp 2876 76
imp 2870 2877
imp 2878 76
= 336 5
imp 2565 2880
imp 2879 2881
imp 1631 2882
imp 2864 2883
all 2884
spec 2608 99 813
spec 2885 286 2886
spec 2860 336 2887
mp 2503 2888 2670
mp 2801 2889 2830
subst 2457 1 336 813 813
mp 2855 2890 2891
mp 2784 2892 813
mp 2693 2843 2893
intro 2894
mp 506 2837 2895
mp 2676 2896 813
mp 2402 2897 813
subst 2526 5 1 2898 813
mp 2295 2671 2899
mp 2396 2900 813
intro 2901
mp 2402 813 813
intro 2903
intro 2904
mp 2404 813 2905
intro 2906
dne 2907
mp 2402 2902 2908
intro 2909
mp 2396 813 813
intro 2911
intro 2912
mp 2404 813 2913
intro 2914
dne 2915
mp 2396 2910 2916
intro 2917
mp 2405 2918 813
mp 569 813 2919
intro 2920
gen 2921
mp 2407 2499 2922
intro 2923
dne 2924
intro 2925
mp 510 813 813
intro 2927
intro 2928
mp 2040 813 2929
intro 2930
dne 2931
mp 510 2926 2932
intro 2933
mp 2039 813 813
intro 2935
intro 2936
mp 2040 813 2937
intro 2938
dne 2939
mp 2039 2934 2940
intro 2941
mp 2041 2942 813
mp 2381 813 2943
intro 2944
gen 2945
mp 2043 2380 2946
intro 2947
dne 2948
intro 2949
intro 2950
intro 2951
intro 2952
gen 2953
gen 2954
gen 2955
mp 734 2346 2956
intro 2957
intro 2958
intro 2959
intro 2960
intro 2961
gen 2962
gen 2963
gen 2964
gen 2965
gen 2966
gen 2967
gen 2968
mp 748 2024 2969
intro 2970
mp 632 813 813
intro 2972
intro 2973
mp 634 813 2974
intro 2975
dne 2976
mp 631 2977 813
mp 626 813 813
intro 2979
intro 2980
mp 628 813 2981
intro 2982
dne 2983
mp 625 2984 813
refl 1
law 2986
subst 573 1 17 2985 2987
subst 2254 1 5 2978 2988
mp 37 813 2989
intro 2990
mp 630 813 813
intro 2992
intro 2993
mp 634 813 2994
intro 2995
dne 2996
mp 504 2997 813
subst 2254 1 99 2998 2988
mp 620 813 2999
intro 3000
dne 3001
mp 37 813 3002
intro 3003
mp 631 2991 3004
intro 3005
dne 3006
mp 37 813 3007
intro 3008
mp 624 813 813
intro 3010
intro 3011
mp 628 813 3012
intro 3013
dne 3014
mp 622 3015 813
subst 573 1 5 2978 2987
subst 2398 1 99 3016 3017
mp 601 813 3018
intro 3019
dne 3020
mp 37 813 3021
intro 3022
refl 5
law 3024
subst 570 5 114 813 3025
subst 2254 114 5 3026 813
mp 37 813 3027
intro 3028
mp 631 3023 3029
intro 3030
dne 3031
mp 37 813 3032
intro 3033
mp 625 3009 3034
intro 3035
dne 3036
intro 3037
intro 3038
intro 3039
intro 3040
gen 3041
gen 3042
gen 3043
gen 3044
gen 3045
mp 644 2971 3046
intro 3047
= 7 336
imp 3049 76
all 3050
imp 3051 76
mp 604 813 813
intro 3053
intro 3054
mp 606 813 3055
intro 3056
dne 3057
mp 603 3058 813
subst 573 1 5 3059 2987
imp 2398 76
imp 3061 900
imp 108 3062
spec 197 5 813
spec 3063 99 3064
mp 598 3065 813
mp 603 3066 813
subst 3052 5 1 3060 3067
mp 611 813 3068
intro 3069
mp 602 813 813
intro 3071
intro 3072
mp 606 813 3073
intro 3074
dne 3075
mp 601 3076 813
subst 573 1 17 3077 2987
= 115 5
imp 3079 76
all 3080
imp 3081 76
imp 2255 2229
imp 3082 3083
spec 197 17 813
spec 3084 99 3085
mp 594 3086 813
subst 623 17 99 813 983
subst 2398 99 17 3088 813
mp 599 813 3089
intro 3090
mp 621 3087 3091
subst 3052 17 1 3078 3092
mp 611 813 3093
intro 3094
mp 603 3070 3095
intro 3096
dne 3097
intro 3098
intro 3099
intro 3100
intro 3101
gen 3102
gen 3103
gen 3104
gen 3105
mp 619 3048 3106
intro 3107
imp 1336 2058
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
imp 3113 76
all 3114
imp 3115 76
imp 331 3116
all 3117
imp 1400 2487
imp 3119 76
imp 3120 76
all 3121
imp 3122 76
imp 252 3123
imp 423 3124
all 3125
all 3126
imp 3127 76
all 3128
imp 3129 76
imp 3130 76
all 3131
imp 3132 76
imp 3118 3133
imp 538 504
imp 3135 543
imp 3136 76
imp 3137 76
imp 537 3138
imp 3139 76
imp 3140 76
all 3141
imp 3142 76
imp 3143 76
all 3144
imp 3145 76
imp 331 3146
all 3147
imp 1299 539
imp 3149 1304
imp 3150 76
imp 3151 76
imp 1795 3152
imp 3153 76
imp 3154 76
all 3155
imp 3156 76
imp 252 3157
imp 423 3158
all 3159
all 3160
imp 3161 76
all 3162
imp 3163 76
imp 3164 76
all 3165
imp 3166 76
imp 3148 3167
all 3168
imp 319 3169
imp 1400 511
imp 3171 76
imp 3172 76
all 3173
imp 3174 76
imp 3175 76
all 3176
imp 3177 76
imp 331 3178
all 3179
imp 252 2373
imp 423 3181
all 3182
all 3183
imp 3184 76
all 3185
imp 3186 76
imp 3187 76
all 3188
imp 3189 76
imp 3180 3190
all 3191
imp 319 3192
all 3193
= 1144 495
imp 3195 76
all 3196
imp 3197 76
imp 3198 76
imp 493 3199
imp 3200 76
imp 3201 511
imp 3202 76
imp 3203 76
all 3204
imp 3205 76
imp 3206 76
all 3207
imp 3208 76
imp 331 3209
all 3210
imp 1945 546
imp 3212 76
imp 3213 76
all 3214
imp 3215 76
imp 252 3216
imp 423 3217
all 3218
all 3219
imp 3220 76
all 3221
imp 3222 76
imp 3223 76
all 3224
imp 3225 76
imp 3211 3226
all 3227
imp 319 3228
all 3229
all 3230
spec 567 114 813
spec 3231 99 3232
spec 3194 17 3233
spec 3170 5 3234
mp 319 3235 813
spec 3134 1 3236
imp 454 76
all 3238
imp 302 76
all 3240
imp 3241 76
= 430 245
imp 3243 76
all 3244
imp 3245 76
imp 3246 76
imp 234 3247
imp 3248 76
imp 3249 76
all 3250
imp 3251 76
all 3252
spec 262 336 813
spec 3253 114 3254
spec 3242 1 3255
imp 2361 2058
imp 3257 76
imp 3258 76
all 3259
imp 3260 76
imp 3261 76
all 3262
imp 3263 76
imp 2094 76
all 3265
imp 2677 503
imp 2678 573
imp 3268 76
imp 3267 3269
imp 3270 76
imp 3271 76
all 3272
imp 3273 76
imp 2693 570
imp 2694 573
imp 3276 76
imp 3275 3277
imp 3278 76
imp 3279 76
all 3280
imp 3281 76
all 3282
spec 583 1 813
spec 582 114 3284
spec 3283 99 3285
spec 3274 1 3286
* 337 430
s 3288
= 7 3289
imp 3290 76
all 3291
imp 3292 76
* 1 3289
+ 3294 5
= 528 3295
imp 3296 76
all 3297
imp 3298 76
imp 3299 76
imp 3293 3300
imp 3301 76
imp 3302 546
imp 3303 76
imp 3304 76
all 3305
imp 3306 76
imp 3307 76
all 3308
imp 3309 76
spec 3308 1 813
= 156 489
imp 3312 76
all 3313
imp 3314 76
+ 494 17
= 293 3316
imp 3317 76
all 3318
imp 3319 76
imp 3320 76
imp 3315 3321
imp 3322 76
imp 3323 3265
imp 3324 76
spec 3259 5 813
mp 3323 813 813
mp 2094 3327 813
intro 3328
mp 3325 3326 3329
intro 3330
mp 3261 3311 3331
intro 3332
mp 3310 813 3333
intro 3334
gen 3335
mp 3266 3287 3336
intro 3337
dne 3338
mp 3264 813 3339
intro 3340
gen 3341
mp 3239 3256 3342
intro 3343
dne 3344
intro 3345
gen 3346
mp 521 3237 3347
intro 3348
gen 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 590 3108 3354
intro 3355
imp 2381 76
imp 2381 573
= 1 1
imp 3357 3359
imp 3360 76
imp 3358 3361
imp 3362 76
spec 578 1 813
mp 2381 813 813
intro 3365
dne 3366
intro 3367
mp 3358 813 3368
intro 2987
mp 3360 3369 3370
intro 3371
mp 3363 3364 3372
intro 3373
mp 580 813 3374
intro 3375
= 5 5
imp 2381 3377
imp 3357 91
imp 3379 76
imp 3378 3380
imp 3381 76
spec 578 5 813
intro 3025
mp 3378 813 3384
mp 3379 3385 3368
intro 3386
mp 3382 3383 3387
intro 3388
mp 580 813 3389
intro 3390
mp 3357 3376 3391
intro 3392
dne 3393
gen 3394
gen 3395
gen 3396
gen 3397
mp 584 3356 3398
intro 3399
= 7 155
imp 3401 76
all 3402
imp 3403 76
imp 3404 519
all 3405
imp 648 552
all 3407
all 3408
imp 3409 76
all 3410
imp 3411 76
imp 3412 76
all 3413
imp 3414 76
imp 3406 3415
imp 562 3416
all 3417
imp 702 710
imp 3419 76
imp 3420 76
all 3421
imp 3422 76
imp 3423 76
all 3424
imp 3425 76
imp 834 3426
all 3427
imp 252 3113
imp 890 3429
all 3430
all 3431
imp 3432 76
all 3433
imp 3434 76
imp 3435 76
all 3436
imp 3437 76
imp 3428 3438
ind 562
= 0 245
imp 3441 76
all 3442
imp 3443 76
imp 3444 76
imp 234 3445
imp 3446 76
imp 3447 516
imp 890 3448
all 3449
all 3450
imp 3451 76
all 3452
imp 3453 76
spec 3436 0 813
* 155 0
s 3456
= 7 3457
imp 3458 76
all 3459
imp 3460 76
* 1 3457
+ 3462 5
= 0 3463
imp 3464 76
all 3465
imp 3466 76
imp 3467 76
imp 3461 3468
imp 3469 76
imp 3470 3423
imp 890 3471
all 3472
all 3473
spec 3452 0 813
= 156 17
imp 3476 76
all 3477
imp 3478 76
spec 168 5 813
= 2 17
imp 3481 76
all 3482
imp 3483 76
= 264 0
imp 3485 76
all 3486
imp 3487 76
imp 84 900
imp 3488 3489
= 335 17
imp 3491 76
all 3492
imp 3493 76
imp 95 2229
imp 3494 3495
all 3496
spec 112 6 813
spec 3497 0 3498
spec 3490 5 3499
mp 890 3500 813
spec 84 5 813
mp 3484 3501 3502
mp 3479 3480 3503
intro 3504
dne 3505
intro 3506
intro 3507
gen 3508
gen 3509
mp 3474 3475 3510
intro 3511
mp 3454 3455 3512
intro 3513
intro 3514
mp 3439 3440 3515
imp 214 3116
spec 3517 1 813
= 25 155
imp 3519 76
all 3520
imp 3521 76
imp 108 173
imp 462 3523
spec 903 5 904
spec 3524 6 3525
mp 331 3526 813
spec 89 5 813
mp 3522 3527 3528
mp 3404 3518 3529
intro 3530
gen 3531
mp 521 813 3532
imp 665 3124
all 3534
all 3535
imp 3536 76
all 3537
imp 3538 76
imp 3539 76
all 3540
imp 3541 76
= 156 1055
imp 3543 76
all 3544
imp 3545 76
imp 1299 2702
imp 3547 1304
imp 3548 76
imp 3549 76
imp 1795 3550
imp 3551 76
imp 3552 76
all 3553
imp 3554 76
imp 252 3555
imp 3546 3556
all 3557
all 3558
imp 3559 76
all 3560
imp 3561 76
imp 3562 76
all 3563
imp 3564 76
* 337 293
s 3566
= 7 3567
imp 3568 76
all 3569
imp 3570 76
* 1 3567
+ 3572 5
= 430 3573
imp 3574 76
all 3575
imp 3576 76
imp 3577 76
imp 3571 3578
imp 3579 76
imp 3580 2058
imp 3581 76
imp 3582 76
all 3583
imp 3584 76
imp 3585 76
all 3586
= 264 210
imp 3588 76
all 3589
imp 3590 76
imp 551 76
all 3592
imp 3593 76
imp 652 3594
spec 3595 17 813
spec 79 155 813
mp 3591 3596 3597
imp 1337 2724
imp 3599 1341
imp 3600 76
imp 3601 76
imp 1887 3602
imp 3603 76
imp 3604 76
all 3605
imp 3606 76
imp 252 3607
imp 1615 3608
all 3609
all 3610
imp 3611 76
all 3612
imp 3613 76
imp 3614 76
all 3615
imp 3616 76
* 657 5
s 3618
= 264 3619
imp 3620 76
all 3621
imp 3622 76
* 1 3619
+ 3624 99
= 17 3625
imp 3626 76
all 3627
imp 3628 76
imp 3629 76
imp 3623 3630
imp 3631 76
imp 454 252
imp 1298 3633
all 3634
all 3635
imp 3636 76
imp 3632 3637
imp 3638 76
imp 3639 76
all 3640
imp 3641 76
imp 3642 76
all 3643
* 1055 5
s 3645
= 264 3646
imp 3647 76
all 3648
imp 3649 76
* 1 3646
+ 3651 99
= 17 3652
imp 3653 76
all 3654
imp 3655 76
imp 3656 76
imp 3650 3657
imp 3658 76
imp 1471 303
all 3660
all 3661
imp 3662 76
imp 3659 3663
imp 3664 76
imp 3665 76
all 3666
imp 3667 76
imp 3668 76
all 3669
imp 3670 76
imp 319 3671
imp 439 252
imp 285 3673
all 3674
all 3675
imp 3676 76
imp 280 3677
imp 3678 76
imp 3679 76
all 3680
imp 3681 76
imp 3682 76
all 3683
imp 3684 76
imp 319 3685
all 3686
= 528 295
imp 3688 76
all 3689
imp 3690 76
imp 3691 76
imp 292 3692
imp 3693 76
imp 3694 252
imp 285 3695
all 3696
all 3697
imp 3698 76
imp 280 3699
imp 3700 76
imp 3701 76
all 3702
imp 3703 76
imp 3704 76
all 3705
imp 3706 76
imp 319 3707
all 3708
all 3709
spec 323 17 813
spec 3710 5 3711
spec 3687 99 3712
spec 3672 1 3713
mp 319 3714 813
imp 1361 2744
imp 3716 1365
imp 3717 76
imp 3718 76
imp 2479 3719
imp 3720 76
imp 3721 76
all 3722
imp 3723 76
imp 252 3724
imp 1606 3725
all 3726
all 3727
imp 3728 76
all 3729
imp 3730 76
imp 3731 76
all 3732
imp 3733 76
= 1 1144
= 5 1081
imp 3735 3736
imp 3735 76
imp 3738 91
imp 3739 76
imp 3737 3740
imp 3741 76
imp 3742 76
imp 2587 3743
imp 3744 76
imp 3745 76
all 3746
imp 3747 76
imp 252 3748
imp 1631 3749
all 3750
all 3751
imp 3752 76
all 3753
imp 3754 76
imp 3755 76
all 3756
imp 3757 76
imp 874 3724
imp 1606 3759
all 3760
all 3761
imp 3762 76
all 3763
imp 3764 76
spec 3756 5 813
spec 3763 1 813
* 265 1180
s 3768
= 7 3769
imp 3770 76
all 3771
imp 3772 76
* 1 3769
+ 3774 5
= 1938 3775
imp 3776 76
all 3777
imp 3778 76
imp 3779 76
imp 3773 3780
imp 3781 76
imp 3782 3719
imp 3783 76
imp 3784 76
all 3785
imp 3786 76
imp 502 3787
imp 1467 3788
imp 439 3748
imp 1509 3790
all 3791
spec 3792 5 813
spec 3789 1 3793
mp 1298 3794 813
imp 439 1047
imp 1509 3796
all 3797
all 3798
imp 680 454
imp 1547 3800
all 3801
all 3802
imp 412 502
imp 1467 3804
imp 3803 3805
= 156 1144
imp 3807 76
all 3808
imp 3809 76
imp 1754 302
imp 3810 3811
all 3812
all 3813
imp 1047 439
imp 1509 3815
imp 3814 3816
all 3817
imp 1810 439
imp 423 3819
all 3820
all 3821
imp 454 680
imp 462 3823
imp 3822 3824
all 3825
all 3826
= 528 447
imp 3828 76
all 3829
imp 3830 76
imp 3831 76
imp 445 3832
imp 3833 76
imp 1902 3834
imp 423 3835
all 3836
all 3837
= 293 470
imp 3839 76
all 3840
imp 3841 76
imp 3842 76
imp 468 3843
imp 3844 76
imp 3845 1754
imp 462 3846
imp 3838 3847
all 3848
all 3849
all 3850
imp 2565 454
imp 423 3852
all 3853
all 3854
imp 477 1810
imp 462 3856
imp 3855 3857
all 3858
all 3859
all 3860
all 3861
= 2578 432
imp 3863 76
all 3864
imp 3865 76
imp 3866 76
imp 429 3867
imp 3868 76
imp 3869 454
imp 423 3870
all 3871
all 3872
= 1180 447
imp 3874 76
all 3875
imp 3876 76
imp 3877 76
imp 445 3878
imp 3879 76
imp 477 3880
imp 462 3881
imp 3873 3882
all 3883
all 3884
all 3885
all 3886
all 3887
spec 486 281 813
spec 3888 336 3889
spec 3862 99 3890
spec 3851 17 3891
spec 3827 286 3892
spec 3818 5 3893
spec 3806 1 3894
mp 3799 3895 813
mp 1298 3896 813
mp 252 3897 813
mp 454 3795 3898
intro 3899
spec 3063 286 3064
= 264 6
imp 3902 76
all 3903
imp 3904 76
imp 3905 108
spec 326 5 813
spec 3906 286 3907
mp 1615 3908 813
mp 2121 3901 3909
mp 2124 3910 813
mp 1298 3900 3911
mp 3607 813 3912
intro 3913
imp 1361 2737
imp 1363 2398
imp 3916 76
imp 3915 3917
imp 3918 76
imp 3919 76
imp 2565 3920
imp 3921 76
imp 3922 76
all 3923
imp 3924 76
subst 570 5 286 813 3025
* 1198 1180
s 3927
= 7 3928
imp 3929 76
all 3930
imp 3931 76
* 1 3928
+ 3933 5
= 1938 3934
imp 3935 76
all 3936
imp 3937 76
imp 3938 76
imp 3932 3939
imp 3940 76
imp 3941 3719
imp 3942 76
imp 3943 76
all 3944
imp 3945 76
* 1106 99
s 3947
= 7 3948
imp 3949 76
all 3950
imp 3951 76
* 1 3948
+ 3953 5
= 114 3954
imp 3955 76
all 3956
imp 3957 76
imp 3958 76
imp 3952 3959
imp 3960 76
= 1451 3948
imp 3962 76
all 3963
imp 3964 76
+ 3953 336
= 114 3966
imp 3967 76
all 3968
imp 3969 76
imp 3970 76
imp 3965 3971
imp 3972 76
* 1162 114
s 3974
= 1456 3975
imp 3976 76
all 3977
imp 3978 76
* 1 3975
+ 3980 281
= 336 3981
imp 3982 76
all 3983
imp 3984 76
imp 3985 76
imp 3979 3986
imp 3987 76
= 7 3975
imp 3989 76
all 3990
imp 3991 76
+ 3980 5
= 336 3993
imp 3994 76
all 3995
imp 3996 76
imp 3997 76
imp 3992 3998
imp 3999 76
imp 4000 2764
imp 3988 4001
* 1198 336
s 4003
= 156 4004
imp 4005 76
all 4006
imp 4007 76
* 1 4004
+ 4009 17
= 281 4010
imp 4011 76
all 4012
imp 4013 76
imp 4014 76
imp 4008 4015
imp 4016 76
= 7 4004
imp 4018 76
all 4019
imp 4020 76
+ 4009 5
= 281 4022
imp 4023 76
all 4024
imp 4025 76
imp 4026 76
imp 4021 4027
imp 4028 76
imp 4029 91
imp 4017 4030
all 4031
= 156 689
imp 4033 76
all 4034
imp 4035 76
+ 694 17
= 286 4037
imp 4038 76
all 4039
imp 4040 76
imp 4041 76
imp 4036 4042
imp 4043 76
imp 702 91
imp 4044 4045
all 4046
all 4047
= 293 393
imp 4049 76
all 4050
imp 4051 76
imp 4052 76
imp 391 4053
imp 4054 76
= 293 405
imp 4056 76
all 4057
imp 4058 76
imp 4059 76
imp 404 4060
imp 4061 76
imp 4062 91
imp 4055 4063
all 4064
all 4065
all 4066
spec 418 99 813
spec 4067 17 4068
spec 4048 286 4069
spec 4032 114 4070
spec 4002 1 4071
mp 3973 4072 813
* 6 114
s 4074
= 156 4075
imp 4076 76
all 4077
imp 4078 76
* 1 4075
+ 4080 17
= 336 4081
imp 4082 76
all 4083
imp 4084 76
imp 4085 76
imp 4079 4086
imp 4087 76
subst 4088 5 286 813 813
mp 3961 4073 4089
subst 3946 114 1 4090 813
subst 3925 286 5 3926 4091
mp 3607 813 4092
intro 4093
mp 2124 3914 4094
intro 4095
dne 4096
intro 4097
intro 4098
gen 4099
gen 4100
mp 3611 3767 4101
intro 4102
mp 3765 3766 4103
intro 4104
intro 4105
mp 3636 813 813
intro 4107
intro 4108
mp 3638 813 4109
intro 4110
dne 4111
mp 3636 4106 4112
intro 4113
mp 3632 813 813
intro 4115
intro 4116
mp 3638 813 4117
intro 4118
dne 4119
mp 3632 4114 4120
intro 4121
mp 3639 4122 813
mp 3758 813 4123
intro 4124
gen 4125
mp 3641 813 4126
intro 4127
dne 4128
mp 3734 813 4129
intro 4130
gen 4131
mp 3644 3715 4132
intro 4133
dne 4134
mp 3617 813 4135
intro 4136
gen 4137
mp 3587 3598 4138
intro 4139
dne 4140
mp 3565 813 4141
intro 4142
gen 4143
mp 557 813 4144
intro 4145
dne 4146
mp 3542 813 4147
intro 4148
gen 4149
mp 560 3533 4150
intro 4151
dne 4152
intro 4153
intro 4154
gen 4155
mp 3418 3516 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
mp 568 3400 4162
intro 4163
imp 502 76
all 4165
imp 439 76
all 4167
imp 4168 76
= 528 245
imp 4170 76
all 4171
imp 4172 76
imp 4173 76
imp 234 4174
imp 4175 76
imp 4176 76
all 4177
imp 4178 76
all 4179
spec 262 281 813
spec 4180 336 4181
spec 4169 5 4182
= 156 1019
imp 4184 76
all 4185
imp 4186 76
+ 1024 17
= 281 4188
imp 4189 76
all 4190
imp 4191 76
imp 4192 76
imp 4187 4193
imp 4194 76
* 265 281
s 4196
= 156 4197
imp 4198 76
all 4199
imp 4200 76
* 1 4197
+ 4202 17
= 286 4203
imp 4204 76
all 4205
imp 4206 76
imp 4207 76
imp 4201 4208
imp 4209 76
= 7 4197
imp 4211 76
all 4212
imp 4213 76
+ 4202 5
= 286 4215
imp 4216 76
all 4217
imp 4218 76
imp 4219 76
imp 4214 4220
imp 4221 76
imp 4222 91
imp 4210 4223
* 337 286
s 4225
= 156 4226
imp 4227 76
all 4228
imp 4229 76
* 1 4226
+ 4231 17
= 293 4232
imp 4233 76
all 4234
imp 4235 76
imp 4236 76
imp 4230 4237
imp 4238 76
= 7 4226
imp 4240 76
all 4241
imp 4242 76
+ 4231 5
= 293 4244
imp 4245 76
all 4246
imp 4247 76
imp 4248 76
imp 4243 4249
imp 4250 76
imp 4251 91
imp 4239 4252
all 4253
imp 1336 91
imp 2419 4255
all 4256
all 4257
= 528 393
imp 4259 76
all 4260
imp 4261 76
imp 4262 76
imp 391 4263
imp 4264 76
= 528 405
imp 4266 76
all 4267
imp 4268 76
imp 4269 76
imp 404 4270
imp 4271 76
imp 4272 91
imp 4265 4273
all 4274
all 4275
all 4276
spec 418 336 813
spec 4277 114 4278
spec 4258 17 4279
spec 4254 1 4280
spec 4224 5 4281
= 335 336
imp 4283 76
all 4284
imp 4285 76
imp 2361 4222
imp 4286 4287
imp 680 302
imp 285 4289
all 4290
spec 4291 17 813
spec 4288 1 4292
mp 1232 4293 813
mp 502 4294 813
mp 1032 4282 4295
mp 4195 4296 813
subst 2361 1 5 4297 813
mp 3323 813 4298
intro 4299
gen 4300
mp 4166 4183 4301
intro 4302
dne 4303
intro 4304
intro 4305
intro 4306
gen 4307
gen 4308
gen 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 487 4164 4314
intro 4315
* 387 1
+ 4317 5
= 4318 336
imp 4319 76
all 4320
imp 4321 76
imp 4322 76
imp 404 4323
imp 4324 76
+ 4317 17
= 4326 336
imp 4327 76
all 4328
imp 4329 76
imp 4330 76
imp 391 4331
imp 4332 76
* 265 336
s 4334
= 264 4335
imp 4336 76
all 4337
imp 4338 76
* 4335 1
+ 4340 99
= 4341 281
imp 4342 76
all 4343
imp 4344 76
imp 4345 76
imp 4339 4346
imp 4347 76
= 7 4335
imp 4349 76
all 4350
imp 4351 76
+ 4340 5
= 4353 281
imp 4354 76
all 4355
imp 4356 76
imp 4357 76
imp 4352 4358
imp 4359 76
imp 4360 2398
imp 4348 4361
* 337 281
s 4363
= 156 4364
imp 4365 76
all 4366
imp 4367 76
* 4364 1
+ 4369 17
= 4370 286
imp 4371 76
all 4372
imp 4373 76
imp 4374 76
imp 4368 4375
imp 4376 76
= 7 4364
imp 4378 76
all 4379
imp 4380 76
+ 4369 5
= 4382 286
imp 4383 76
all 4384
imp 4385 76
imp 4386 76
imp 4381 4387
imp 4388 76
imp 4389 91
imp 4377 4390
all 4391
= 360 293
imp 4393 76
all 4394
imp 4395 76
imp 4396 76
imp 359 4397
imp 4398 76
= 216 293
imp 4400 76
all 4401
imp 4402 76
imp 4403 76
imp 214 4404
imp 4405 76
imp 4406 91
imp 4399 4407
all 4408
all 4409
spec 379 114 813
spec 4410 229 4411
spec 4392 5 4412
spec 4362 1 4413
* 1 4335
+ 4415 5
= 281 4416
imp 4417 76
all 4418
imp 4419 76
imp 4420 76
imp 4352 4421
imp 4422 76
imp 4423 4360
* 441 1
+ 4425 5
= 4426 286
imp 4427 76
all 4428
imp 4429 76
imp 4430 76
imp 445 4431
imp 4432 76
imp 454 4433
all 4434
= 293 245
imp 4436 76
all 4437
imp 4438 76
imp 4439 76
imp 234 4440
imp 4441 76
= 236 293
imp 4443 76
all 4444
imp 4445 76
imp 4446 76
imp 234 4447
imp 4448 76
imp 4442 4449
all 4450
all 4451
spec 384 114 813
spec 4452 99 4453
spec 4435 17 4454
spec 4424 5 4455
mp 400 4456 813
mp 4333 4414 4457
spec 4424 1 4455
mp 412 4459 813
mp 4325 4458 4460
intro 4461
intro 4462
gen 4463
gen 4464
gen 4465
gen 4466
gen 4467
mp 419 4316 4468
intro 4469
mp 234 813 813
intro 4471
intro 4472
mp 251 813 4473
intro 4474
dne 4475
mp 234 813 4476
mp 249 813 813
intro 4478
intro 4479
mp 251 813 4480
intro 4481
dne 4482
spec 4328 1 813
* 387 5
+ 4485 17
= 4486 1
refl 114
law 4488
subst 503 114 245 813 4489
= 4486 42
= 4317 392
spec 59 230 813
spec 4492 1 4493
refl 236
law 4495
subst 4491 235 244 4494 4496
subst 4487 245 114 4490 4497
mp 237 4484 4498
intro 4499
mp 4330 813 4500
intro 4501
gen 4502
mp 248 4483 4503
intro 4504
dne 4505
mp 240 4477 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
gen 4512
mp 385 4470 4513
intro 4514
imp 346 76
all 4516
+ 266 17
= 342 4518
+ 1 114
+ 1 99
= 4520 4521
imp 4522 569
+ 1 336
= 4524 13
imp 4525 2880
all 4526
spec 46 99 813
spec 4527 17 4528
spec 4523 266 4529
* 337 17
+ 4531 114
= 4532 1
= 281 1
* 337 1
+ 4535 99
+ 4531 99
= 4536 4537
= 8 99
imp 4539 76
all 4540
imp 4541 76
imp 4542 2398
imp 108 4543
spec 201 5 813
spec 4544 1 4545
= 335 657
imp 4547 76
all 4548
imp 4549 76
* 337 5
+ 4551 99
= 4552 281
+ 4535 114
= 4554 281
imp 4555 191
imp 4553 4556
imp 4550 4557
= 1451 1055
imp 4559 76
all 4560
imp 4561 76
+ 3618 114
= 4563 286
* 657 1
+ 4565 336
= 4566 286
imp 4567 191
imp 4564 4568
imp 4562 4569
all 4570
= 1456 1106
imp 4572 76
all 4573
imp 4574 76
+ 3645 336
= 4576 293
* 1055 1
+ 4578 17
= 4579 293
imp 4580 191
imp 4577 4581
imp 4575 4582
all 4583
all 4584
= 335 1162
imp 4586 76
all 4587
imp 4588 76
* 1106 5
+ 4590 99
= 4591 430
* 1106 1
+ 4593 17
= 4594 430
imp 4595 191
imp 4592 4596
imp 4589 4597
all 4598
all 4599
all 4600
= 342 528
= 345 528
imp 4603 191
imp 4602 4604
imp 341 4605
all 4606
all 4607
all 4608
all 4609
spec 354 336 813
spec 4610 114 4611
spec 4601 17 4612
spec 4585 99 4613
spec 4571 1 4614
spec 4558 5 4615
mp 1118 4616 813
mp 346 4617 813
mp 343 4618 813
mp 95 4546 4619
= 4532 281
= 4536 281
imp 4622 4542
imp 4621 4623
imp 1455 4624
+ 3618 336
= 4626 286
+ 4565 114
= 4628 286
imp 4629 191
imp 4627 4630
imp 1460 4631
all 4632
= 1490 1106
imp 4634 76
all 4635
imp 4636 76
+ 3645 281
= 4638 293
imp 4639 4581
imp 4637 4640
all 4641
all 4642
spec 4601 99 4612
spec 4643 17 4644
spec 4633 5 4645
spec 4625 1 4646
mp 341 4647 813
mp 343 4648 813
mp 346 4649 813
mp 191 4620 4650
subst 570 5 1 4651 3025
subst 573 1 5 4652 2987
refl 4518
law 4654
subst 4538 5 1 4653 4655
= 1 4552
refl 345
law 4658
subst 4657 345 336 813 4659
subst 4534 345 4518 4656 4660
subst 4533 336 4518 4661 813
mp 4519 4530 4662
mp 2381 813 4663
intro 4664
gen 4665
mp 4517 813 4666
intro 4667
dne 4668
mp 37 813 4669
intro 4670
gen 4671
mp 363 813 4672
intro 4673
dne 4674
intro 4675
mp 371 813 813
intro 4677
intro 4678
mp 373 813 4679
intro 4680
dne 4681
mp 371 4676 4682
intro 4683
mp 214 813 813
intro 4685
intro 4686
mp 373 813 4687
intro 4688
dne 4689
mp 214 4684 4690
intro 4691
mp 374 4692 813
intro 4693
mp 364 813 813
intro 4695
intro 4696
mp 366 813 4697
intro 4698
dne 4699
mp 364 4694 4700
intro 4701
mp 359 813 813
intro 4703
intro 4704
mp 366 813 4705
intro 4706
dne 4707
mp 359 4702 4708
intro 4709
mp 367 4710 813
intro 4711
intro 4712
gen 4713
gen 4714
gen 4715
gen 4716
mp 380 4515 4717
intro 4718
s 4532
+ 4720 1
= 4721 4532
imp 4722 76
all 4723
imp 4724 76
spec 168 342 813
+ 4552 1
= 4727 4532
imp 4728 76
all 4729
imp 4730 76
= 4721 4552
imp 4732 76
all 4733
imp 4734 76
* 657 99
+ 4736 336
s 4737
+ 4738 1
* 657 17
+ 4740 114
= 4739 4741
imp 4742 76
all 4743
imp 4744 76
+ 4741 1
= 4746 5
imp 4747 76
all 4748
imp 4749 76
= 4739 5
imp 4751 76
all 4752
imp 4753 76
imp 4750 4754
imp 4745 4755
* 1055 114
+ 4757 281
s 4758
+ 4759 1
= 4760 17
imp 4761 76
all 4762
imp 4763 76
= 4760 5
imp 4765 76
all 4766
imp 4767 76
imp 95 4768
imp 4764 4769
all 4770
s 342
spec 112 4772 813
spec 4771 345 4773
spec 4756 342 4774
+ 4531 337
+ 4776 1
= 4777 4552
imp 4778 76
all 4779
imp 4780 76
= 4721 4776
imp 4782 76
all 4783
imp 4784 76
+ 4736 657
= 4739 4786
imp 4787 76
all 4788
imp 4789 76
+ 4786 1
= 4791 5
imp 4792 76
all 4793
imp 4794 76
imp 4795 4754
imp 4790 4796
+ 266 265
spec 4771 4798 4773
spec 4797 345 4799
+ 4531 265
+ 4801 1
= 4802 4776
imp 4803 76
all 4804
imp 4805 76
= 4721 4801
imp 4807 76
all 4808
imp 4809 76
+ 4736 337
= 4739 4811
imp 4812 76
all 4813
imp 4814 76
+ 4811 1
= 4816 5
imp 4817 76
all 4818
imp 4819 76
imp 4820 4754
imp 4815 4821
+ 266 210
spec 4771 4823 4773
spec 4822 4798 4824
= 4772 4823
= 4720 1
imp 4827 4754
spec 97 4772 813
spec 4828 4823 4829
= 1 4801
addS 266 99
law 4832
refl 4823
law 4834
subst 4831 4823 4772 4833 4835
mp 4826 4830 4836
mp 4810 4825 4837
+ 4531 1
= 4839 4531
imp 4840 76
all 4841
imp 4842 76
+ 4736 1
= 4844 4736
imp 4845 76
all 4846
imp 4847 76
+ 4736 5
= 4816 4849
imp 4850 76
all 4851
imp 4852 76
imp 2239 4853
imp 4848 4854
+ 4757 1
= 4856 4757
imp 4857 76
all 4858
imp 4859 76
+ 4757 17
+ 4861 1
+ 4757 5
= 4862 4863
imp 4864 76
all 4865
imp 4866 76
imp 95 4867
imp 4860 4868
all 4869
* 1106 336
+ 4871 1
= 4872 99
imp 4873 76
all 4874
imp 4875 76
+ 4871 17
+ 4877 1
= 4878 122
imp 4879 76
all 4880
imp 4881 76
imp 95 4882
imp 4876 4883
all 4884
all 4885
spec 131 266 813
spec 4886 266 4887
spec 4870 210 4888
spec 4855 265 4889
spec 79 266 813
mp 4843 4890 4891
mp 341 4892 813
mp 4806 4838 4893
mp 4785 4800 4894
+ 4551 1
= 4896 4552
imp 4897 76
all 4898
imp 4899 76
= 4777 4551
imp 4901 76
all 4902
imp 4903 76
= 4791 4740
imp 4905 76
all 4906
imp 4907 76
+ 4740 1
= 4909 5
imp 4910 76
all 4911
imp 4912 76
imp 4913 4795
imp 4908 4914
+ 4757 1055
+ 4916 1
= 4917 17
imp 4918 76
all 4919
imp 4920 76
= 4917 5
imp 4922 76
all 4923
imp 4924 76
imp 95 4925
imp 4921 4926
all 4927
spec 112 4798 813
spec 4928 344 4929
spec 4915 345 4930
* 337 155
+ 4932 1
= 4933 4551
imp 4934 76
all 4935
imp 4936 76
= 4777 4932
imp 4938 76
all 4939
imp 4940 76
* 657 210
= 4791 4942
imp 4943 76
all 4944
imp 4945 76
+ 4942 1
= 4947 5
imp 4948 76
all 4949
imp 4950 76
imp 4951 4795
imp 4946 4952
* 265 6
spec 4928 4954 4929
spec 4953 344 4955
= 4798 4954
= 4776 1
imp 4958 4795
spec 97 4798 813
spec 4959 4954 4960
= 1 4932
mulS 265 5
law 4963
refl 4954
law 4965
subst 4962 4954 4798 4964 4966
mp 4957 4961 4967
mp 4941 4956 4968
= 1451 337
imp 4970 76
all 4971
imp 4972 76
= 4947 3618
imp 4974 76
all 4975
imp 4976 76
imp 900 4977
imp 2172 4978
* 1055 17
+ 4980 1
= 4981 3645
imp 4982 76
all 4983
imp 4984 76
imp 95 4985
imp 2176 4986
all 4987
= 2797 99
imp 4989 76
all 4990
imp 4991 76
* 1106 17
+ 4993 1
= 4994 135
imp 4995 76
all 4996
imp 4997 76
imp 95 4998
imp 4992 4999
all 5000
all 5001
spec 144 265 813
spec 5002 265 5003
spec 4988 6 5004
spec 4979 1 5005
spec 79 265 813
mp 4973 5006 5007
mp 173 5008 813
mp 4937 4969 5009
mp 4904 4931 5010
= 345 345
spec 4898 17 813
mp 5012 5013 4659
intro 5014
mp 4900 5011 5015
mp 4781 4895 5016
mp 4735 4775 5017
= 345 342
= 4552 1
imp 5020 4750
spec 97 345 813
spec 5021 342 5022
= 1 4532
refl 342
law 5025
subst 5024 342 336 813 5026
subst 5020 336 342 5027 813
mp 5019 5023 5028
mp 4731 5018 5029
mp 4725 4726 5030
intro 5031
imp 191 76
spec 333 1 813
spec 332 5 5034
mp 5033 5035 813
mp 173 5032 5036
intro 5037
dne 5038
intro 5039
intro 5040
intro 5041
gen 5042
gen 5043
gen 5044
gen 5045
gen 5046
gen 5047
mp 355 4719 5048
intro 5049
imp 573 76
spec 197 1 813
spec 196 5 5052
imp 108 76
imp 5054 4542
spec 193 5 813
spec 5055 1 5056
mp 187 5057 813
mp 191 5053 5058
imp 2398 108
spec 97 5 813
spec 5060 1 5061
subst 573 1 5 813 2987
mp 91 5062 5063
mp 95 813 5064
intro 5065
mp 5051 5059 5066
intro 5067
gen 5068
gen 5069
mp 334 5050 5070
intro 5071
+ 17 203
+ 5073 1
+ 5 203
= 5074 5075
imp 5076 76
all 5077
imp 5078 76
+ 114 5
+ 5080 1
= 5081 18
imp 5082 76
all 5083
imp 5084 76
= 115 17
imp 5086 76
all 5087
imp 5088 76
imp 5085 5089
all 5090
spec 153 5 813
spec 5091 1 5092
spec 151 203 5093
= 156 5075
imp 5095 76
all 5096
imp 5097 76
= 5074 155
imp 5099 76
all 5100
imp 5101 76
+ 99 203
+ 5103 1
= 5104 210
imp 5105 76
all 5106
imp 5107 76
= 5104 5
imp 5109 76
all 5110
imp 5111 76
imp 900 5112
imp 5108 5113
+ 1 203
+ 114 203
+ 5116 1
= 5117 17
imp 5118 76
all 5119
imp 5120 76
= 5117 5
imp 5122 76
all 5123
imp 5124 76
imp 95 5125
imp 5121 5126
all 5127
spec 112 5075 813
spec 5128 6 5129
spec 5114 5115 5130
= 5075 6
= 5073 1
imp 5133 5112
spec 97 5075 813
spec 5134 6 5135
+ 203 5
= 1 155
= 155 1
= 25 42
spec 15 5 813
spec 5140 203 5141
= 1 5073
+ 5 0
s 5144
+ 17 0
s 5146
= 5147 180
add0 5
law 5149
refl 5145
law 5151
subst 5148 5144 5 5150 5152
addS 5 0
law 5154
subst 5133 5145 6 5153 5155
refl 5075
law 5157
subst 5143 5075 6 5156 5158
subst 5139 5075 5137 5142 5159
refl 6
law 5161
subst 5138 6 5137 5160 5162
subst 5133 5137 6 5163 5142
mp 5132 5136 5164
mp 5102 5131 5165
= 7 5075
imp 5167 76
all 5168
imp 5169 76
= 264 155
imp 5171 76
all 5172
imp 5173 76
imp 173 900
imp 5174 5175
spec 3497 180 3498
spec 5176 5115 5177
mp 160 5178 813
= 180 5115
= 6 1
imp 5181 173
spec 97 180 813
spec 5182 5115 5183
= 1 5075
spec 15 1 813
spec 14 203 5186
refl 5115
law 5188
subst 5185 5115 204 5187 5189
= 5075 1
+ 1 0
s 5192
= 5145 180
add0 1
law 5195
refl 5193
law 5197
subst 5194 5192 1 5196 5198
addS 1 0
law 5200
subst 5191 5193 180 5199 5201
subst 5185 5115 180 5202 5189
subst 5181 5115 204 5187 5203
subst 5181 204 5115 5190 5204
mp 5180 5184 5205
mp 5170 5179 5206
mp 5098 5166 5207
mp 5079 5094 5208
intro 5209
gen 5210
gen 5211
mp 327 5072 5212
intro 5213
s 4551
= 264 5215
imp 5216 76
all 5217
imp 5218 76
* 1 5215
+ 5220 99
= 17 5221
imp 5222 76
all 5223
imp 5224 76
imp 5225 76
imp 5219 5226
imp 5227 76
imp 2050 3673
all 5229
all 5230
imp 5231 76
imp 5228 5232
imp 5233 76
imp 5234 76
all 5235
imp 5236 76
imp 5237 76
all 5238
imp 5239 76
imp 680 252
imp 285 5241
all 5242
all 5243
imp 5244 76
imp 280 5245
imp 5246 76
imp 5247 76
all 5248
imp 5249 76
imp 5250 76
all 5251
imp 5252 76
all 5253
= 1081 295
imp 5255 76
all 5256
imp 5257 76
imp 5258 76
imp 292 5259
imp 5260 76
imp 5261 252
imp 285 5262
all 5263
all 5264
imp 5265 76
imp 280 5266
imp 5267 76
imp 5268 76
all 5269
imp 5270 76
imp 5271 76
all 5272
imp 5273 76
all 5274
all 5275
spec 318 99 813
spec 5276 17 5277
spec 5254 5 5278
spec 5240 1 5279
intro 5280
gen 5281
gen 5282
gen 5283
gen 5284
mp 324 5214 5285
intro 5286
imp 243 76
all 5288
= 4318 17
imp 5290 76
all 5291
imp 5292 76
imp 5293 76
imp 404 5294
imp 5295 76
imp 5296 76
all 5297
imp 5298 76
* 180 5
spec 227 5300 813
spec 5299 17 5301
imp 412 76
all 5303
imp 5304 76
spec 5303 1 813
imp 4325 412
* 1034 1
+ 5308 5
= 5309 281
imp 5310 76
all 5311
imp 5312 76
imp 5313 76
imp 1038 5314
imp 5315 76
imp 5316 1047
all 5317
= 236 286
imp 5319 76
all 5320
imp 5321 76
imp 5322 76
imp 234 5323
imp 5324 76
= 286 245
imp 5326 76
all 5327
imp 5328 76
imp 5329 76
imp 234 5330
imp 5331 76
imp 5325 5332
all 5333
all 5334
spec 256 99 813
spec 5335 17 5336
spec 5318 5 5337
spec 5307 1 5338
mp 243 5339 813
mp 252 5306 5340
intro 5341
mp 5305 813 5342
intro 5343
gen 5344
mp 5289 5302 5345
intro 5346
dne 5347
gen 5348
gen 5349
gen 5350
mp 263 5287 5351
intro 5352
mp 242 813 4473
intro 5354
dne 5355
mp 234 813 5356
mp 240 813 813
intro 5358
intro 5359
mp 242 813 5360
intro 5361
dne 5362
spec 395 1 813
= 1 4486
subst 5365 236 114 813 4496
subst 2764 236 245 4497 5366
mp 246 5364 5367
intro 5368
mp 397 813 5369
intro 5370
gen 5371
mp 239 5363 5372
intro 5373
dne 5374
mp 249 5357 5375
intro 5376
intro 5377
gen 5378
gen 5379
gen 5380
gen 5381
mp 257 5353 5382
intro 5383
= 216 155
imp 5385 76
all 5386
imp 5387 76
imp 5388 76
imp 214 5389
imp 5390 76
imp 5391 76
all 5392
imp 5393 76
imp 226 5394
all 5395
* 155 1
+ 5397 5
= 5398 0
imp 5399 76
all 5400
imp 5401 76
imp 5402 76
imp 3404 5403
imp 5404 76
imp 5405 76
all 5406
imp 5407 76
ind 226
+ 51 0
= 5410 0
imp 5411 76
all 5412
imp 5413 76
imp 5414 76
imp 208 5415
imp 5416 76
spec 5406 0 813
spec 208 1 813
mp 208 813 5419
* 180 0
+ 5421 0
= 5422 0
spec 5412 0 813
* 6 0
+ 5425 0
= 5426 1
mul0 180
law 5428
add0 5421
law 5430
subst 5427 5421 0 5429 5431
mp 5423 5424 5432
intro 5433
mp 5414 5420 5434
intro 5435
mp 5417 5418 5436
intro 5437
mp 5408 5409 5438
+ 344 5
= 5440 210
imp 5441 76
all 5442
imp 5443 76
imp 5444 76
imp 652 5445
imp 5446 76
imp 5447 76
all 5448
imp 5449 76
mp 220 813 813
intro 5451
intro 5452
mp 222 813 5453
intro 5454
dne 5455
+ 4535 5
= 5457 265
imp 5458 76
all 5459
imp 5460 76
imp 5461 76
imp 2207 5462
imp 5463 76
imp 5464 76
all 5465
imp 5466 76
= 6 210
imp 5468 76
s 155
+ 5470 1
= 5471 265
imp 5472 76
all 5473
imp 5474 76
+ 344 155
= 5476 210
imp 5477 76
all 5478
imp 5479 76
imp 5480 76
imp 5475 5481
imp 5482 76
spec 5465 6 813
imp 5139 76
s 210
+ 5486 1
= 5487 5
imp 5488 76
all 5489
imp 5490 76
imp 5485 5491
imp 900 5492
spec 197 6 813
spec 5493 210 5494
mp 1017 5495 813
mp 5469 5496 813
mp 5475 813 5497
+ 215 6
= 5499 155
spec 5478 1 813
+ 266 155
= 5502 1
s 216
s 4518
= 5505 180
refl 5504
law 5507
subst 5506 216 17 813 5508
addS 215 5
law 5510
subst 5503 5504 155 5509 5511
mp 5500 5501 5512
intro 5513
mp 5480 5498 5514
intro 5515
mp 5483 5484 5516
intro 5517
mp 5467 813 5518
intro 5519
= 204 265
imp 5521 76
all 5522
imp 5523 76
+ 344 0
= 5525 210
imp 5526 76
all 5527
imp 5528 76
imp 5529 76
imp 5524 5530
imp 5531 76
spec 5465 0 813
spec 208 99 813
mp 5524 813 5534
* 210 180
+ 5536 0
= 5537 155
spec 5527 180 813
+ 4954 0
= 5540 1
+ 215 210
= 4798 1
+ 57 1
+ 57 155
= 5544 5545
= 1 265
subst 5138 6 210 813 5162
refl 210
law 5549
subst 5547 210 6 5548 5550
+ 51 6
refl 5552
law 5553
subst 5546 6 210 5551 5554
subst 5543 5499 155 5512 5555
mulS 210 1
law 5557
add0 5536
law 5559
subst 5541 5536 5542 5558 5560
subst 5541 5542 155 5556 5561
mp 5538 5539 5562
intro 5563
mp 5529 5535 5564
intro 5565
mp 5532 5533 5566
intro 5567
mp 5467 813 5568
intro 5569
mp 5469 5520 5570
intro 5571
dne 5572
mp 5467 813 5573
intro 5574
gen 5575
mp 219 5456 5576
intro 5577
dne 5578
intro 5579
mp 222 813 4687
intro 5581
dne 5582
mp 214 5580 5583
mp 5450 813 5584
intro 5585
gen 5586
mp 225 813 5587
intro 5588
dne 5589
intro 5590
gen 5591
mp 5396 5439 5592
gen 5593
mp 228 5384 5594
intro 5595
imp 84 208
spec 162 0 813
spec 5597 1 5598
mp 84 5599 965
gen 5600
mp 209 5596 5601
intro 5602
spec 3497 1 3498
spec 902 5 5604
spec 3063 1 3064
mp 95 5606 813
mp 174 5607 813
mp 173 5605 5608
mp 191 5609 813
mp 3479 3480 5610
intro 5611
dne 5612
intro 5613
intro 5614
gen 5615
gen 5616
mp 202 5603 5617
intro 5618
spec 185 1 813
mp 179 5620 813
= 335 99
imp 5622 76
all 5623
imp 5624 76
spec 5623 1 813
+ 265 5
= 5627 1
= 1 120
refl 122
law 5630
subst 5629 122 17 813 5631
subst 623 17 122 5632 983
= 5627 115
subst 570 5 180 813 3025
+ 203 4521
+ 99 180
+ 114 6
= 1 5638
= 5638 1
+ 99 204
+ 114 5137
= 5642 1
+ 203 100
+ 203 5080
= 5645 204
= 115 4520
spec 15 99 813
spec 5647 1 5648
refl 5644
law 5650
subst 5646 100 4521 5649 5651
+ 114 204
+ 203 115
= 5653 5654
+ 336 8
+ 5 2080
= 5656 5657
all 5658
spec 34 99 813
spec 5659 203 5660
spec 5655 1 5661
subst 5643 5644 5636 5652 5662
= 5638 115
refl 5637
law 5665
subst 5664 180 204 5204 5666
subst 5640 5641 5636 5663 5667
subst 5639 5637 5636 5668 5666
+ 203 99
+ 5670 1
+ 203 114
+ 5672 5
= 5673 1
+ 5672 1
= 5675 5654
+ 5137 1
+ 203 8
= 5677 5678
all 5679
spec 23 203 813
spec 5680 99 5681
spec 5676 1 5682
subst 5674 5644 5636 5652 5683
= 5627 13
= 265 1
spec 5647 203 5648
= 1 5116
= 5116 1
+ 99 0
s 5690
+ 114 0
s 5692
= 5693 180
add0 99
law 5695
refl 5691
law 5697
subst 5694 5690 99 5696 5698
addS 99 0
law 5700
subst 5689 5691 210 5699 5701
refl 5103
law 5703
subst 5688 5103 210 5702 5704
subst 5686 5103 5670 5687 5705
refl 264
law 5707
subst 5685 210 5670 5706 5708
subst 5628 5671 5636 5684 5709
subst 5628 5636 5637 5669 5710
subst 5634 180 5 5635 5711
subst 5628 122 17 5633 5712
mp 893 5626 5713
intro 5714
mp 5625 813 5715
intro 5716
gen 5717
mp 183 5621 5718
intro 5719
dne 5720
mp 896 813 5721
intro 5722
= 99 100
subst 573 1 0 813 2987
= 1 5690
add0 17
law 5727
refl 5146
law 5729
subst 5726 5146 17 5728 5730
subst 5724 0 1 5725 5731
subst 2254 25 5 813 5732
mp 37 813 5733
intro 5734
dne 5735
mp 896 813 5736
intro 5737
mp 179 5723 5738
intro 5739
dne 5740
mp 896 813 5741
intro 5742
gen 5743
mp 94 813 5744
intro 5745
dne 5746
intro 5747
intro 5748
gen 5749
gen 5750
mp 198 5619 5751
intro 5752
imp 173 76
= 8 155
imp 5755 76
all 5756
imp 5757 76
imp 5754 5758
all 5759
imp 193 5760
all 5761
imp 84 76
imp 5763 981
all 5764
ind 193
mp 84 813 965
intro 5767
dne 5768
intro 5769
gen 5770
mp 5765 5766 5771
= 25 210
imp 5773 76
all 5774
imp 5775 76
= 8 265
imp 5777 76
all 5778
imp 5779 76
spec 162 1 813
spec 161 17 5781
imp 3082 76
= 8 114
imp 5784 76
all 5785
imp 5786 76
imp 5783 5787
spec 5788 1 813
= 335 6
imp 5790 76
all 5791
imp 5792 76
imp 3082 5793
spec 162 17 813
spec 5794 1 5795
mp 108 5796 813
subst 2229 180 5 5635 5797
mp 896 813 5798
intro 5799
mp 5054 5789 5800
mp 4542 5782 5801
subst 5780 180 5 5635 5802
mp 5776 813 5803
intro 5804
gen 5805
mp 183 5621 5806
intro 5807
dne 5808
mp 5758 813 5809
intro 5810
= 8 210
imp 5812 76
all 5813
imp 5814 76
spec 84 6 813
subst 5815 0 1 5725 5816
mp 5758 813 5817
intro 5818
mp 179 5811 5819
intro 5820
dne 5821
intro 5822
gen 5823
intro 5824
gen 5825
mp 5762 5772 5826
mp 194 5753 5827
intro 5828
= 180 0
imp 5830 76
= 6 180
imp 5832 76
all 5833
imp 5834 76
imp 5831 5835
imp 185 5836
all 5837
= 0 0
imp 5839 76
= 0 180
imp 5841 76
all 5842
imp 5843 76
imp 5840 5844
ind 185
mp 5839 813 957
intro 5847
dne 5848
intro 5849
mp 5845 5846 5850
= 180 180
spec 5833 1 813
refl 180
law 5854
mp 5852 5853 5855
intro 5856
intro 5857
intro 5858
gen 5859
mp 5838 5851 5860
mp 186 5829 5861
intro 5862
mp 173 5605 813
spec 97 1 813
spec 96 5 5865
subst 570 5 1 813 3025
mp 573 5866 5867
mp 191 5864 5868
mp 3479 3480 5869
intro 5870
intro 5871
gen 5872
gen 5873
mp 177 5863 5874
intro 5875
nz 1
law 5877
+ 5 180
= 5879 5144
+ 1 6
= 5881 5192
= 6 0
imp 5882 5883
+ 1 155
= 5885 13
= 155 5
imp 5886 5887
all 5888
spec 46 180 813
spec 5889 0 5890
spec 5884 5 5891
+ 17 6
= 5893 1
+ 155 5
= 5895 1
= 1 5146
refl 5144
law 5898
subst 5897 5144 5 5150 5899
subst 5896 5 5144 5900 813
+ 203 13
= 1 5895
+ 203 17
+ 5904 5
= 5905 1
+ 203 18
= 5907 204
spec 5140 1 5141
refl 5678
law 5910
subst 5908 8 13 5909 5911
+ 5904 1
+ 203 25
= 5913 5914
spec 5680 5 5681
spec 5915 1 5916
subst 5906 5678 5902 5912 5917
= 5895 13
refl 7
law 5920
subst 5919 6 5137 5160 5921
subst 5896 5677 5902 5918 5922
subst 5903 7 5902 5923 5921
+ 5 204
+ 17 5137
= 5926 1
+ 17 204
= 5928 5914
+ 99 8
+ 5 100
= 5930 5931
all 5932
spec 34 5 813
spec 5933 203 5934
spec 5929 1 5935
subst 5927 5678 5902 5912 5936
= 5893 25
refl 5879
law 5939
subst 5938 180 204 5204 5940
subst 5894 5925 5902 5937 5941
subst 5894 5902 7 5924 5942
subst 5894 7 5144 5901 5943
mp 5880 5892 5944
mp 5830 5878 5945
mp 76 813 5946
intro 5947
gen 5948
mp 166 813 5949
intro 5950
dne 5951
intro 5952
gen 5953
mp 169 5876 5954
intro 5955
spec 5172 1 813
+ 210 5
= 5958 180
= 1 122
refl 25
law 5961
subst 5960 25 5 813 5962
subst 570 5 25 5963 3025
= 5958 1
+ 203 42
s 25
s 122
= 1 5968
= 5968 1
+ 42 203
+ 5 99
+ 5972 203
= 5973 1
+ 1 5904
= 5925 5678
spec 34 1 813
spec 33 203 5977
spec 5976 17 5978
+ 1 5073
+ 5 5103
= 5981 8
= 100 4521
spec 15 17 813
spec 5983 203 5984
refl 5980
law 5986
subst 5982 5073 5904 5985 5987
+ 5972 1
= 5989 5931
spec 23 1 813
spec 22 17 5991
spec 5990 203 5992
subst 5974 5980 5975 5988 5993
subst 5974 5975 5966 5979 5994
s 42
= 1 5973
+ 42 0
s 5998
+ 5972 0
s 6000
= 6001 180
add0 42
law 6003
refl 5999
law 6005
subst 6002 5998 42 6004 6006
addS 42 0
law 6008
subst 5974 5999 5996 6007 6009
refl 5971
law 6011
subst 5997 5971 5996 6010 6012
= 5968 180
spec 5983 1 5984
refl 5967
law 6016
subst 6014 25 42 6015 6017
subst 5970 5996 5971 6013 6018
subst 5970 5971 5966 5995 6019
subst 5969 5967 5966 6020 6017
+ 5670 5
= 6022 1
+ 203 122
= 6024 204
refl 5914
law 6026
subst 6025 25 42 6015 6027
= 5671 5644
spec 5680 17 5681
spec 6029 1 6030
subst 6023 5914 5966 6028 6031
= 5958 13
= 210 1
= 1 5103
= 5103 1
= 5691 180
refl 5147
law 6038
subst 6037 5146 17 5728 6039
addS 17 0
law 6041
subst 6036 5147 155 6040 6042
refl 5073
law 6044
subst 6035 5073 155 6043 6045
subst 6034 5073 5904 5985 6046
refl 156
law 6048
subst 6033 155 5904 6047 6049
subst 5965 5913 5966 6032 6050
subst 5965 5966 5967 6021 6051
subst 5959 25 5 5964 6052
mp 157 5957 6053
intro 6054
mp 5174 813 6055
intro 6056
gen 6057
mp 94 813 6058
intro 6059
dne 6060
intro 6061
gen 6062
gen 6063
mp 163 5956 6064
intro 6065
spec 117 1 813
+ 100 5
= 6068 18
= 5081 100
= 5080 99
imp 6070 6071
+ 336 17
+ 6073 1
= 6074 8
= 6073 5
imp 6075 6076
all 6077
spec 40 100 813
spec 6078 17 6079
spec 6072 5 6080
+ 5080 17
= 6082 1
+ 1 5972
+ 120 5
= 1 6085
= 6085 1
+ 17 114
+ 6088 5
= 6089 1
+ 5 4521
spec 5933 1 5934
spec 32 99 6092
+ 17 5080
= 6094 25
refl 5931
law 6096
subst 6095 100 4521 5649 6097
+ 6088 1
+ 17 115
= 6099 6100
= 146 5930
all 6102
spec 23 5 813
spec 6103 99 6104
spec 6101 1 6105
subst 6090 5931 6091 6098 6106
subst 6090 6091 6084 6093 6107
= 6085 13
spec 5647 5 5648
refl 146
law 6111
subst 6109 122 5972 6110 6112
subst 6087 5989 6084 6108 6113
subst 6086 146 6084 6114 6112
+ 4521 5
+ 5 114
+ 6117 17
= 6118 1
+ 1 122
+ 5 120
= 6121 8
refl 6120
law 6123
subst 6122 122 5972 6110 6124
+ 6117 1
+ 5 115
= 6126 6127
spec 22 99 5991
spec 6128 5 6129
subst 6119 6120 6084 6125 6130
= 6082 42
refl 6068
law 6133
subst 6132 100 4521 5649 6134
subst 6083 6116 6084 6131 6135
subst 6083 6084 146 6115 6136
subst 6083 146 18 813 6137
mp 6069 6081 6138
mp 101 6067 6139
intro 6140
mp 119 813 6141
intro 6142
gen 6143
mp 149 813 6144
intro 6145
dne 6146
intro 6147
gen 6148
gen 6149
gen 6150
mp 154 6066 6151
intro 6152
* 336 99
+ 6154 1
= 6155 133
imp 6156 76
all 6157
imp 6158 76
* 281 114
+ 6160 1
= 6161 6154
imp 6162 76
all 6163
imp 6164 76
* 5 99
* 114 1
+ 6166 6167
+ 6154 6168
= 6169 133
spec 6163 6168 813
* 17 114
+ 6172 57
+ 6160 6173
* 1 99
= 6174 6175
+ 336 5
+ 281 17
= 1 6178
refl 6177
law 6180
subst 6179 6177 114 813 6181
subst 503 114 6177 6182 4489
* 6178 5
+ 6172 6184
+ 6160 6185
* 6178 1
= 6186 6187
= 1 5080
refl 100
law 6190
subst 6189 100 17 813 6191
subst 623 17 100 6192 983
= 6186 1
* 1 336
* 99 336
+ 6166 6196
+ 6195 6197
+ 57 6198
* 6177 100
* 6178 5080
= 1 6201
= 6201 1
+ 5 336
* 6204 4521
+ 17 281
* 6206 6117
= 6207 1
+ 57 6166
+ 6195 6196
+ 6209 6210
* 5 17
+ 6212 6172
* 5 281
* 114 281
+ 6214 6215
+ 6213 6216
= 6217 1
+ 6166 6210
+ 57 6219
+ 6172 6216
+ 6212 6221
+ 6212 1
= 6222 6223
+ 6214 1
+ 6172 6225
+ 6172 1
+ 6214 6227
= 6226 6228
+ 6196 8
+ 6196 1
+ 5 6231
= 6230 6232
all 6233
spec 34 6166 813
spec 6234 6195 6235
spec 6229 6196 6236
refl 6220
law 6238
subst 6224 6219 6198 6237 6239
+ 6213 1
+ 6212 6227
= 6241 6242
* 17 99
+ 6244 5
+ 6245 1
+ 6244 8
= 6246 6247
all 6248
spec 23 57 813
spec 6249 6166 6250
spec 6243 6210 6251
subst 6218 6220 6199 6240 6252
* 5 4521
* 336 4521
+ 6254 6255
* 17 6117
* 281 6117
+ 6257 6258
= 6259 1
+ 6209 6255
+ 6213 6258
= 6262 6241
= 6258 1
* 336 1
+ 6265 6154
* 281 5
+ 6267 6160
= 6268 1
+ 6195 6154
+ 6214 6160
= 6271 6225
* 281 1
* 1 281
= 6273 6274
spec 59 336 813
spec 6275 99 6276
refl 6270
law 6278
subst 6272 6154 6196 6277 6279
+ 1 6160
= 6268 6281
spec 6275 1 6276
refl 6266
law 6284
subst 6282 6265 6195 6283 6285
subst 6269 6270 6210 6280 6286
* 281 8
+ 6267 6273
= 6288 6289
* 286 8
* 286 5
* 286 1
+ 6292 6293
= 6291 6294
all 6295
spec 67 336 813
spec 6296 1 6297
spec 6290 99 6298
subst 6264 6266 6210 6287 6299
refl 6261
law 6301
subst 6263 6255 6210 6300 6302
+ 1 6258
= 6259 6304
= 6257 1
+ 52 6166
+ 62 6172
+ 1 6172
= 6308 6309
* 1 17
= 63 6311
spec 59 5 813
spec 6312 1 6313
refl 6307
law 6315
subst 6310 52 57 6314 6316
* 99 8
* 99 1
+ 135 6319
= 6318 6320
all 6321
spec 67 5 813
spec 6322 1 6323
spec 65 99 6324
subst 6306 6307 6209 6317 6325
refl 6256
law 6327
subst 6305 6254 6209 6326 6328
subst 6260 6261 6211 6303 6329
* 6206 1
+ 63 6273
= 6331 6332
* 122 1
+ 6319 52
= 6334 6335
all 6336
spec 73 5 813
spec 6337 336 6338
spec 6333 4521 6339
subst 6208 6256 6211 6330 6340
subst 6208 6211 6199 6253 6341
* 6204 100
* 6206 5080
= 6344 6331
refl 6343
law 6346
subst 6345 100 4521 5649 6347
* 1 5080
= 6201 6349
+ 1 281
= 1480 6351
spec 15 336 813
spec 6352 5 6353
refl 6200
law 6355
subst 6350 6177 6204 6354 6356
subst 6203 6343 6205 6348 6357
subst 6203 6205 6199 6342 6358
subst 6202 6200 6199 6359 6356
+ 6195 6166
+ 57 6361
+ 6196 6362
+ 6214 6172
+ 6212 6364
+ 6215 6365
= 6366 1
+ 6196 6361
+ 57 6368
+ 6215 6364
+ 6212 6370
= 6371 6223
= 6370 1
+ 6196 6166
+ 6195 6374
+ 6215 6172
+ 6214 6376
= 6377 6225
+ 6215 1
+ 1 6215
= 6379 6380
spec 15 6196 813
spec 6381 6166 6382
refl 6375
law 6384
subst 6378 6374 6197 6383 6385
+ 6215 6225
+ 6214 6379
= 6387 6388
* 336 286
+ 6390 8
+ 6390 1
+ 5 6392
= 6391 6393
all 6394
spec 34 6196 813
spec 6395 6195 6396
spec 6389 6166 6397
subst 6373 6375 6198 6386 6398
refl 6369
law 6400
subst 6372 6368 6198 6399 6401
+ 6215 6223
+ 6212 6379
= 6403 6404
spec 6395 57 6396
spec 6405 6361 6406
subst 6367 6369 6199 6402 6407
* 6177 1
+ 6166 6409
+ 6196 6410
+ 6215 6185
= 6412 6379
= 6185 1
+ 57 6195
+ 6166 6415
+ 6212 6214
+ 6172 6417
= 6418 1
+ 6166 6195
+ 57 6420
+ 6172 6214
+ 6212 6422
= 6423 6223
= 6227 6309
spec 15 6166 813
spec 6425 6195 6426
refl 6421
law 6428
subst 6424 6420 6361 6427 6429
+ 6172 6223
= 6431 6242
spec 6234 57 6235
spec 6432 6195 6433
subst 6419 6421 6362 6430 6434
= 6185 6227
= 6184 1
* 6204 1
* 6206 5
= 6439 1
+ 52 6265
+ 62 6267
= 6442 1
+ 57 6265
+ 6212 6267
= 6445 6223
refl 6444
law 6447
subst 6446 6265 6195 6283 6448
+ 1 6267
= 6442 6450
refl 6441
law 6452
subst 6451 52 57 6314 6453
subst 6443 6444 6415 6449 6454
spec 6333 1 6339
subst 6440 6441 6415 6455 6456
= 6184 57
refl 6409
law 6459
subst 6458 6177 6204 6354 6460
subst 6437 6438 6415 6457 6461
refl 6410
law 6463
subst 6436 6409 6415 6462 6464
subst 6414 6416 6362 6435 6465
refl 6411
law 6467
subst 6413 6410 6362 6466 6468
+ 1 6185
= 6186 6470
+ 6154 6410
refl 6472
law 6473
subst 6471 6154 6196 6277 6474
subst 6194 6411 6363 6469 6475
subst 6194 6363 6199 6408 6476
subst 6194 6199 6200 6360 6477
subst 6188 100 17 6193 6478
subst 6176 6177 114 6183 6479
mp 6170 6171 6480
intro 6481
mp 6165 813 6482
intro 6483
gen 6484
mp 103 813 6485
intro 6486
dne 6487
mp 6159 813 6488
intro 6489
gen 6490
mp 118 813 6491
intro 6492
dne 6493
intro 6494
intro 6495
gen 6496
gen 6497
gen 6498
gen 6499
mp 145 6153 6500
intro 6501
+ 336 99
+ 6503 1
= 6504 120
imp 6505 76
all 6506
imp 6507 76
+ 281 114
+ 6509 1
= 6510 6503
imp 6511 76
all 6512
imp 6513 76
+ 6503 8
= 6515 120
spec 6512 8 813
+ 6509 18
= 6518 4521
+ 6178 1
= 6518 6520
= 6518 1
+ 99 336
+ 5 6523
+ 1 6524
+ 6177 100
+ 6178 5080
= 1 6527
= 6527 1
+ 6204 4521
+ 6206 6117
= 6531 1
+ 1 6523
+ 5 6533
spec 32 6523 6092
+ 336 4521
+ 5 6536
+ 281 6117
+ 17 6538
= 6539 25
= 6538 1
+ 1 6503
+ 5 6509
= 6543 8
spec 6352 99 6353
refl 6542
law 6546
subst 6544 6503 6523 6545 6547
+ 281 8
+ 5 1480
= 6549 6550
+ 286 8
+ 5 1485
= 6552 6553
all 6554
spec 34 336 813
spec 6555 1 6556
spec 6551 99 6557
subst 6541 6542 6533 6548 6558
refl 6537
law 6560
subst 6540 6536 6533 6559 6561
+ 6206 1
+ 17 1480
= 6563 6564
spec 6103 336 6104
spec 6565 4521 6566
subst 6532 6537 6534 6562 6567
subst 6532 6534 6525 6535 6568
+ 6204 100
+ 6206 5080
= 6571 6563
refl 6570
law 6573
subst 6572 100 4521 5649 6574
+ 1 5080
= 6527 6576
refl 6526
law 6578
subst 6577 6177 6204 6354 6579
subst 6529 6570 6530 6575 6580
subst 6529 6530 6525 6569 6581
subst 6528 6526 6525 6582 6579
+ 6523 13
+ 114 281
+ 5 17
+ 6585 6586
= 6587 1
+ 1 6204
+ 99 6589
+ 5 6206
+ 114 6591
= 6592 1
+ 99 6204
+ 1 6594
+ 114 6206
+ 5 6596
= 6597 8
+ 114 25
= 6599 6100
spec 5659 5 5660
spec 6600 336 6601
refl 6595
law 6603
subst 6598 6594 6524 6602 6604
+ 114 8
= 6606 6127
spec 5659 1 5660
spec 6607 6204 6608
subst 6593 6595 6525 6605 6609
+ 336 13
+ 99 6611
+ 281 6586
+ 114 6613
= 6614 115
= 6613 1
+ 1 6177
+ 5 6178
= 6618 8
refl 6617
law 6620
subst 6619 6177 6204 6354 6621
spec 6551 5 6557
subst 6616 6617 6589 6622 6623
refl 6612
law 6625
subst 6615 6611 6589 6624 6626
+ 6585 1
+ 114 1480
= 6628 6629
+ 6177 1
= 6631 5656
all 6632
spec 23 99 813
spec 6633 336 6634
spec 6630 13 6635
subst 6588 6612 6590 6627 6636
subst 6588 6590 6525 6610 6637
+ 6523 8
+ 6585 18
= 6640 6628
refl 6639
law 6642
subst 6641 8 13 5909 6643
+ 1 18
= 6518 6645
refl 6515
law 6647
subst 6646 6503 6523 6545 6648
subst 6522 6639 6584 6644 6649
subst 6522 6584 6525 6638 6650
subst 6522 6525 6526 6583 6651
subst 6521 100 17 6193 6652
subst 6519 6177 114 6183 6653
mp 6516 6517 6654
intro 6655
mp 6514 813 6656
intro 6657
gen 6658
mp 103 813 6659
intro 6660
dne 6661
mp 6508 813 6662
intro 6663
gen 6664
mp 118 813 6665
intro 6666
dne 6667
intro 6668
intro 6669
gen 6670
gen 6671
gen 6672
gen 6673
mp 132 6502 6674
intro 6675
= 2080 99
imp 6677 76
all 6678
imp 6679 76
= 6606 17
spec 6678 8 813
+ 336 18
= 6683 1
= 6683 13
= 1 6073
refl 5080
law 6687
subst 6686 5080 99 813 6688
subst 703 99 5080 6689 1012
+ 1 6117
+ 6073 5
= 1 6692
= 6692 1
+ 17 336
+ 6695 5
= 6696 1
+ 5 4520
spec 32 114 6092
+ 17 6177
= 6700 25
= 2080 4524
spec 15 114 813
spec 6702 1 6703
refl 6127
law 6705
subst 6701 115 4520 6704 6706
+ 6695 1
+ 17 2080
= 6708 6709
spec 6103 114 6104
spec 6710 1 6711
subst 6697 6127 6698 6707 6712
subst 6697 6698 6691 6699 6713
= 6692 13
spec 6702 5 6703
refl 5081
law 6717
subst 6715 5080 6117 6716 6718
subst 6694 6126 6691 6714 6719
subst 6693 5081 6691 6720 6718
+ 114 13
+ 336 6586
= 6723 1
+ 5 6073
= 6725 8
refl 6576
law 6727
subst 6726 5080 6117 6716 6728
all 6551
spec 34 114 813
spec 6730 1 6731
spec 5658 5 6732
subst 6724 6576 6691 6729 6733
= 6683 2080
refl 6606
law 6736
subst 6735 8 13 5909 6737
subst 6684 6722 6691 6734 6738
subst 6684 6691 5081 6721 6739
subst 6685 5080 99 6690 6740
subst 6684 100 17 6193 6741
mp 6681 6682 6742
intro 6743
mp 6680 813 6744
intro 6745
gen 6746
mp 103 813 6747
intro 6748
dne 6749
mp 5089 813 6750
intro 6751
gen 6752
mp 103 813 6753
intro 6754
dne 6755
intro 6756
intro 6757
gen 6758
gen 6759
gen 6760
mp 113 6676 6761
intro 6762
= 5144 1
spec 93 0 813
= 5146 1
subst 6766 5 1 813 5150
mp 6764 6765 6767
intro 6768
intro 6769
gen 6770
gen 6771
mp 98 6763 6772
intro 6773
= 5115 180
spec 87 203 813
= 1 6
subst 6777 180 204 5204 5855
subst 5191 204 180 6778 5187
mp 6775 6776 6779
intro 6780
gen 6781
mp 90 6774 6782
intro 6783
spec 82 1 813
spec 3 1 813
mp 3 6785 6786
intro 6787
gen 6788
mp 85 6784 6789
intro 6790
= 5192 1
spec 77 0 813
mp 6792 6793 5196
intro 6794
gen 6795
mp 80 6791 6796
intro 6797
+ 99 17
* 6799 5
= 6800 1
* 1 18
* 5 6799
= 6803 1
+ 6311 57
+ 6166 6212
= 6806 1
+ 63 57
+ 135 6212
+ 135 1
= 6809 6810
spec 59 1 813
spec 58 5 6812
refl 6808
law 6814
subst 6811 57 52 6813 6815
+ 1 6212
= 6806 6817
spec 58 17 6812
refl 6805
law 6820
subst 6818 6311 63 6819 6821
subst 6807 6808 70 6816 6822
* 5 100
+ 6166 52
= 6824 6825
spec 67 1 813
spec 66 17 6827
spec 6826 5 6828
subst 6804 6805 70 6823 6829
* 6799 1
* 1 6799
= 6831 6832
spec 59 18 813
spec 6833 1 6834
subst 6801 6802 70 6830 6835
gen 6836
gen 6837
gen 6838
mp 74 6798 6839
intro 6840
* 17 5879
* 17 180
+ 62 6843
= 6842 6844
imp 65 6845
all 6846
* 5 5192
* 5 0
+ 52 6849
= 6848 6850
ind 65
* 17 5144
= 6853 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 6857 6858
* 17 0
= 1 6860
mul0 5
law 6862
refl 6849
law 6864
subst 6861 6849 0 6863 6865
refl 6856
law 6867
subst 6859 0 6849 6866 6868
= 1 6857
add0 52
law 6871
subst 6870 6856 52 6872 6868
subst 6855 6856 6850 6869 6873
= 6853 63
refl 6848
law 6876
subst 6875 5192 1 5196 6877
subst 6854 52 6850 6874 6878
mp 6851 6852 6879
* 99 5893
= 6881 1
* 17 9
s 18
* 99 6884
= 6885 1
+ 61 17
* 99 18
+ 6888 99
= 6889 1
+ 64 17
* 99 17
+ 6892 135
+ 6893 99
= 6894 1
+ 63 17
+ 62 6896
+ 135 99
+ 6892 6898
+ 6892 1
= 6899 6900
* 99 6
= 1 6902
mulS 17 1
law 6904
refl 6843
law 6906
subst 6903 6843 6896 6905 6907
refl 6897
law 6909
subst 6901 6896 6843 6908 6910
+ 6893 1
+ 6892 6810
= 6912 6913
* 114 99
+ 6915 5
+ 6916 1
+ 6915 8
= 6917 6918
all 6919
spec 23 62 813
spec 6920 63 6921
spec 6914 17 6922
subst 6895 6897 6844 6911 6923
= 6889 4521
refl 6887
law 6926
subst 6925 61 64 813 6927
subst 6890 6891 6844 6924 6928
mulS 17 8
law 6930
subst 6886 6887 6844 6929 6931
= 6881 6319
addS 5 1
law 6934
refl 6842
law 6936
subst 6933 5879 9 6935 6937
subst 6882 6883 6844 6932 6938
intro 6939
gen 6940
mp 6847 6880 6941
gen 6942
gen 6943
mp 68 6841 6944
intro 6945
* 5 180
= 6947 5300
imp 58 6948
all 6949
* 1 0
= 6951 48
ind 58
= 6849 1
* 0 5
= 1 6955
spec 49 1 813
refl 48
law 6958
subst 6956 48 0 6957 6959
mul0 1
law 6961
subst 6954 0 48 6960 6962
mp 6952 6953 6963
* 17 6
= 6965 1
+ 52 5
+ 62 17
= 6968 1
+ 57 5
* 6 17
= 1 6971
spec 55 1 813
spec 54 5 6973
refl 5300
law 6975
subst 6972 5300 6970 6974 6976
= 6968 42
refl 6967
law 6979
subst 6978 52 57 813 6980
subst 6969 6970 5300 6977 6981
mulS 5 1
law 6983
subst 6966 6967 5300 6982 6984
intro 6985
gen 6986
mp 6950 6964 6987
gen 6988
mp 60 6946 6989
intro 6990
* 6 180
+ 6947 180
= 6992 6993
imp 54 6994
all 6995
+ 6951 0
= 5421 6997
ind 54
= 5425 1
+ 6849 0
= 1 7001
add0 6951
law 7003
refl 6997
law 7005
subst 7002 6997 6951 7004 7006
= 1 6849
refl 6951
law 7009
subst 7008 6951 0 6962 7010
subst 943 6951 6997 7007 7011
subst 7000 0 6997 7012 5429
mp 6998 6999 7013
* 155 6
= 7015 1
* 155 5
+ 7017 155
= 7018 1
+ 53 6
+ 62 5
+ 7021 155
= 7022 1
+ 53 5
s 7024
+ 7021 17
s 7026
= 7027 1
+ 6967 1
s 7029
+ 6968 5
s 7031
= 7032 1
+ 6967 180
+ 6968 6
= 7035 5881
= 1 6965
refl 6947
law 7038
subst 7037 6947 6967 6984 7039
refl 7034
law 7041
subst 7036 6967 6947 7040 7042
= 1 7035
addS 6967 1
law 7045
subst 7044 7034 7030 7046 7042
subst 7033 7034 6993 7043 7047
= 7027 180
+ 7021 1
+ 6858 5
= 7050 7051
+ 6892 5
+ 7053 1
+ 6900 5
= 7054 7055
all 7056
spec 29 52 813
spec 7057 1 7058
spec 7052 5 7059
refl 7025
law 7061
subst 7049 7024 7029 7060 7062
subst 7028 7030 6993 7048 7063
addS 53 5
law 7065
subst 7023 7025 6993 7064 7066
= 7018 5885
subst 7068 51 53 813 5554
subst 7019 7020 6993 7067 7069
mulS 6 1
law 7071
subst 7016 5552 6993 7070 7072
intro 7073
gen 7074
mp 6996 7014 7075
gen 7076
mp 56 6991 7077
intro 7078
* 0 180
= 7080 0
imp 49 7081
all 7082
* 0 0
= 7084 0
ind 49
mul0 0
law 7087
mp 7085 7086 7088
* 0 6
= 7090 1
+ 48 0
+ 6955 0
= 7093 1
add0 48
law 7095
subst 7094 48 0 813 7096
mulS 0 1
law 7098
subst 7091 7092 0 7097 7099
intro 7100
gen 7101
mp 7083 7089 7102
mp 50 7079 7103
intro 7104
= 100 25
imp 7106 2381
= 115 8
imp 7108 2296
all 7109
spec 40 17 813
spec 7110 5 7111
spec 7107 1 7112
= 122 1
= 5972 1
spec 14 5 5186
subst 7115 13 8 7116 813
subst 7114 42 8 7117 6015
mp 36 7113 7118
intro 7119
gen 7120
gen 7121
gen 7122
mp 47 7105 7123
intro 7124
+ 17 180
= 7126 5879
imp 7127 37
imp 38 7128
all 7129
= 5144 5192
imp 7131 91
ind 38
subst 6766 5192 1 5196 813
subst 2398 5144 1 7134 5900
intro 7135
mp 7132 7133 7136
= 5967 9
inj 25 8
law 7139
+ 99 6
= 7141 1
subst 7142 5879 9 6935 813
= 1 7141
addS 17 1
law 7145
refl 7126
law 7147
subst 7144 7126 5967 7146 7148
subst 5970 7126 9 7143 7149
mp 7138 7140 7150
mp 36 813 7151
intro 7152
intro 7153
gen 7154
mp 7130 7137 7155
gen 7156
gen 7157
mp 41 7125 7158
intro 7159
+ 99 18
= 7161 1
+ 6799 5
= 7163 1
+ 6586 1
+ 17 99
+ 7166 1
+ 17 100
= 7167 7168
spec 6103 17 6104
spec 7169 1 7170
= 7163 13
spec 5983 5 5984
refl 19
law 7174
subst 7172 18 6586 7173 7175
subst 7164 7165 31 7171 7176
= 1 7163
+ 6799 1
+ 99 25
= 7179 7180
= 5081 6606
all 7182
spec 23 17 813
spec 7183 5 7184
spec 7181 1 7185
subst 7178 19 20 7186 7175
subst 7162 19 31 7177 7187
gen 7188
gen 7189
gen 7190
mp 35 7160 7191
intro 7192
+ 17 13
+ 122 17
= 1 7195
spec 7183 1 7184
spec 6102 5 7197
refl 26
law 7199
subst 7196 26 7194 7198 7200
= 7161 100
refl 20
law 7203
subst 7202 8 13 5909 7204
subst 7162 7194 26 7201 7205
subst 7164 20 26 7206 7186
gen 7207
gen 7208
gen 7209
mp 30 7193 7210
intro 7211
+ 18 180
+ 17 5879
= 7213 7214
imp 21 7215
all 7216
+ 8 0
+ 5 5192
= 7218 7219
ind 21
+ 18 0
= 7222 1
= 18 25
= 1 5144
refl 5192
law 7226
subst 7225 5192 1 5196 7227
refl 8
law 7229
subst 7224 1 5192 7228 7230
add0 8
law 7232
subst 7223 8 7219 7231 7233
mp 7220 7221 7234
+ 6799 6
= 7236 1
s 19
s 7163
= 7239 1
s 20
s 7161
= 7242 1
+ 17 9
+ 99 6884
= 7245 100
= 1 5893
subst 7247 5879 9 6935 5940
refl 7244
law 7249
subst 7246 9 5879 7248 7250
= 1 7245
addS 17 8
law 7253
subst 7252 7244 7241 7254 7250
subst 7243 7244 7214 7251 7255
= 7239 180
refl 7238
law 7258
subst 7257 19 20 813 7259
subst 7240 7241 7214 7256 7260
addS 18 1
law 7262
subst 7237 7238 7214 7261 7263
intro 7264
gen 7265
mp 7217 7235 7266
gen 7267
gen 7268
mp 24 7212 7269
intro 7270
+ 180 5
= 5879 7272
imp 14 7273
all 7274
= 5192 2
ind 14
+ 0 5
= 1 7278
refl 2
law 7280
subst 7279 2 1 6786 7281
subst 6764 1 2 7282 5196
mp 7276 7277 7283
= 6884 1
s 13
+ 6 17
= 1 7287
spec 11 1 813
spec 10 5 7289
refl 7272
law 7291
subst 7288 7272 7286 7290 7292
= 6884 180
refl 9
law 7295
subst 7294 8 13 813 7296
subst 7285 7286 7272 7293 7297
subst 5894 9 7272 7298 6935
intro 7299
gen 7300
mp 7275 7284 7301
gen 7302
mp 16 7271 7303
intro 7304
+ 6 180
s 5879
= 7306 7307
imp 10 7308
all 7309
+ 180 0
= 7311 5193
ind 10
+ 6 0
= 7314 1
subst 5832 1 5192 7228 5855
add0 180
law 7317
subst 7315 180 5193 7316 7318
mp 7312 7313 7319
+ 155 6
= 7321 1
s 7
s 5895
= 7324 1
s 9
s 6884
= 7327 180
refl 7326
law 7329
subst 7328 9 5879 7248 7330
= 7324 180
refl 7323
law 7333
subst 7332 7 9 813 7334
subst 7325 7326 7307 7331 7335
addS 6 1
law 7337
subst 7322 7323 7307 7336 7338
intro 7339
gen 7340
mp 7310 7320 7341
gen 7342
mp 12 7305 7343
intro 7344
+ 0 180
= 7346 180
imp 3 7347
all 7348
+ 0 0
= 7350 0
ind 3
add0 0
law 7353
mp 7351 7352 7354
+ 0 6
= 7356 1
s 2
s 7278
= 7359 180
refl 7358
law 7361
subst 7360 2 1 813 7362
addS 0 1
law 7364
subst 7357 7358 180 7363 7365
intro 7366
gen 7367
mp 7349 7355 7368
mp 4 7345 7369"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0))))))))) :=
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
