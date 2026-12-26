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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n3
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n4
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n6
= 12 30
imp 31 6
all 32
imp 33 6
imp 29 34
imp 9 35
all 36
all 37
s 13
+ 39 2
= 40 30
imp 41 6
all 42
imp 43 6
= 3 30
imp 45 6
all 46
imp 47 6
* 39 20
s 49
= 12 50
imp 51 6
all 52
imp 53 6
* 2 50
+ 55 10
= 4 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 54 61
imp 62 6
* 1 20
s 64
= 12 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 10
= 4 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
= 0 10
imp 78 79
imp 63 80
imp 48 81
imp 44 82
all 83
all 84
all 85
+ 13 2
= 87 20
imp 88 6
all 89
imp 90 6
imp 86 91
imp 38 92
all 93
all 94
all 95
all 96
= 12 4
imp 98 6
all 99
imp 100 6
z
s 102
+ 103 2
* 103 4
s 105
= 104 106
imp 107 6
all 108
imp 109 6
* 2 106
+ 111 102
= 30 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 110 117
imp 118 6
v n10
s 120
+ 121 2
v n17
s 123
* 124 4
s 125
= 122 126
imp 127 6
all 128
imp 129 6
* 2 126
+ 131 120
= 30 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 130 137
imp 138 6
s 20
+ 140 2
v n21
= 141 142
imp 143 6
all 144
imp 145 6
v n11
* 140 147
s 148
= 40 149
imp 150 6
all 151
imp 152 6
v n12
* 2 149
+ 155 13
= 154 156
imp 157 6
all 158
imp 159 6
imp 160 6
imp 153 161
imp 162 6
v n9
* 140 164
s 165
= 3 166
imp 167 6
all 168
imp 169 6
* 2 166
+ 171 0
= 120 172
imp 173 6
all 174
imp 175 6
imp 176 6
imp 170 177
imp 178 6
s 140
* 180 164
s 181
= 12 182
imp 183 6
all 184
imp 185 6
* 2 182
+ 187 10
= 120 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 186 193
imp 194 6
v n19
s 196
= 40 197
imp 198 6
all 199
imp 200 6
v n18
s 202
* 203 10
+ 204 0
= 2 205
imp 206 6
imp 201 207
imp 208 6
imp 195 209
imp 179 210
imp 163 211
imp 146 212
all 213
all 214
all 215
all 216
imp 217 6
imp 139 218
imp 219 6
imp 220 6
imp 119 221
imp 222 6
v n20
= 3 224
imp 225 6
all 226
imp 227 6
* 1 4
s 229
= 12 230
imp 231 6
all 232
imp 233 6
* 2 230
+ 235 10
= 30 236
imp 237 6
all 238
imp 239 6
imp 240 6
imp 234 241
imp 242 6
* 103 10
s 244
= 104 245
imp 246 6
all 247
imp 248 6
* 2 245
+ 250 102
= 0 251
imp 252 6
all 253
imp 254 6
imp 255 6
imp 249 256
imp 257 6
s 142
* 259 10
s 260
= 40 261
imp 262 6
all 263
imp 264 6
* 2 261
+ 266 13
= 0 267
imp 268 6
all 269
imp 270 6
imp 271 6
imp 265 272
imp 273 6
v n22
= 12 275
imp 276 6
all 277
imp 278 6
= 3 50
imp 280 6
all 281
imp 282 6
+ 55 0
= 4 284
imp 285 6
all 286
imp 287 6
imp 288 6
imp 283 289
imp 290 6
v n28
* 147 292
v n7
+ 293 294
s 295
v n32
* 296 297
s 298
= 141 299
imp 300 6
all 301
imp 302 6
v n33
* 2 299
+ 305 20
= 304 306
imp 307 6
all 308
imp 309 6
imp 310 6
imp 303 311
imp 312 6
v n30
* 296 314
s 315
= 40 316
imp 317 6
all 318
imp 319 6
v n31
* 2 316
+ 322 13
= 321 323
imp 324 6
all 325
imp 326 6
imp 327 6
imp 320 328
imp 329 6
s 294
* 331 202
s 332
= 3 333
imp 334 6
all 335
imp 336 6
* 2 333
+ 338 0
= 196 339
imp 340 6
all 341
imp 342 6
imp 343 6
imp 337 344
imp 345 6
+ 0 2
v n26
= 347 348
imp 349 6
all 350
imp 351 6
+ 10 2
v n25
= 353 354
imp 352 355
+ 348 2
= 357 0
imp 358 6
all 359
imp 360 6
= 2 102
imp 361 362
imp 363 6
imp 356 364
imp 365 6
* 13 10
* 0 2
+ 367 368
= 20 369
imp 370 6
imp 366 371
imp 372 6
imp 373 6
imp 346 374
imp 375 6
imp 376 6
imp 330 377
imp 378 6
imp 379 6
imp 313 380
imp 381 6
imp 382 6
all 383
imp 384 6
imp 385 6
all 386
imp 387 6
imp 388 6
all 389
imp 390 6
imp 391 6
all 392
imp 393 6
+ 0 10
s 395
+ 396 2
s 39
* 398 20
s 399
= 397 400
imp 401 6
all 402
imp 403 6
* 2 400
+ 405 395
= 4 406
imp 407 6
all 408
imp 409 6
imp 410 6
imp 404 411
imp 412 6
imp 413 6
imp 394 414
imp 415 6
imp 416 6
imp 291 417
imp 418 6
imp 419 6
all 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 279 425
all 426
imp 427 6
imp 274 428
imp 429 6
imp 430 6
imp 258 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
imp 243 439
imp 228 440
all 441
all 442
s 164
+ 444 2
s 204
= 445 446
imp 447 6
all 448
imp 449 6
* 2 446
+ 451 164
= 0 452
imp 453 6
all 454
imp 455 6
imp 456 6
imp 450 457
imp 458 6
= 141 275
imp 460 6
all 461
imp 462 6
* 140 294
s 464
= 40 465
imp 466 6
all 467
imp 468 6
v n8
* 2 465
+ 471 13
= 470 472
imp 473 6
all 474
imp 475 6
imp 476 6
imp 469 477
imp 478 6
* 140 4
s 480
= 3 481
imp 482 6
all 483
imp 484 6
* 2 481
+ 486 0
= 30 487
imp 488 6
all 489
imp 490 6
imp 491 6
imp 485 492
imp 493 6
* 180 4
s 495
= 12 496
imp 497 6
all 498
imp 499 6
* 2 496
+ 501 10
= 30 502
imp 503 6
all 504
imp 505 6
imp 506 6
imp 500 507
imp 508 6
* 142 224
* 510 196
s 511
= 40 512
imp 513 6
all 514
imp 515 6
* 224 196
* 517 202
s 518
* 519 10
+ 520 0
= 2 521
imp 522 6
imp 516 523
imp 524 6
imp 509 525
imp 494 526
imp 479 527
imp 463 528
all 529
all 530
all 531
all 532
imp 533 6
imp 459 534
imp 535 6
imp 536 6
imp 258 537
imp 538 6
imp 539 6
imp 443 540
imp 541 6
imp 542 6
imp 223 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 557 6
all 558
imp 559 6
imp 560 6
all 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 569 6
imp 101 570
imp 571 6
imp 29 572
imp 48 573
all 574
all 575
= 40 20
imp 577 6
all 578
imp 579 6
= 40 294
imp 581 6
all 582
imp 583 6
= 3 294
imp 585 6
all 586
imp 587 6
imp 79 6
imp 78 6
imp 63 590
imp 591 6
imp 592 6
imp 589 593
imp 594 6
imp 595 6
imp 588 596
imp 597 6
imp 598 6
imp 584 599
imp 600 6
imp 601 6
all 602
imp 603 6
imp 604 6
all 605
imp 606 6
imp 607 6
all 608
imp 609 6
imp 580 610
imp 576 611
all 612
all 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
imp 97 624"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
s 17
+ 114 1
v n5
= 115 116
imp 117 91
all 118
imp 119 91
* 114 88
s 121
= 7 122
imp 123 91
all 124
imp 125 91
v n4
* 1 122
+ 128 5
= 127 129
imp 130 91
all 131
imp 132 91
imp 133 91
imp 126 134
imp 135 91
v n6
= 7 137
imp 138 91
all 139
imp 140 91
imp 136 141
imp 120 142
all 143
all 144
s 88
+ 146 1
= 147 137
imp 148 91
all 149
imp 150 91
= 115 137
imp 152 91
all 153
imp 154 91
* 146 127
s 156
= 7 157
imp 158 91
all 159
imp 160 91
* 1 157
+ 162 5
= 116 163
imp 164 91
all 165
imp 166 91
imp 167 91
imp 161 168
imp 169 91
* 114 127
s 171
= 7 172
imp 173 91
all 174
imp 175 91
* 1 172
+ 177 5
= 116 178
imp 179 91
all 180
imp 181 91
imp 182 91
imp 176 183
imp 184 91
imp 185 37
imp 170 186
imp 155 187
imp 151 188
all 189
all 190
all 191
= 89 127
imp 193 91
all 194
imp 195 91
imp 192 196
imp 145 197
all 198
all 199
all 200
all 201
imp 202 202
= 7 116
imp 204 91
all 205
imp 206 91
+ 51 1
* 51 116
s 209
= 208 210
imp 211 91
all 212
imp 213 91
* 1 210
+ 215 0
= 137 216
imp 217 91
all 218
imp 219 91
imp 220 91
imp 214 221
imp 222 91
v n10
s 224
+ 225 1
v n17
s 227
* 228 116
s 229
= 226 230
imp 231 91
all 232
imp 233 91
* 1 230
+ 235 224
= 137 236
imp 237 91
all 238
imp 239 91
imp 240 91
imp 234 241
imp 242 91
s 127
+ 244 1
v n21
= 245 246
imp 247 91
all 248
imp 249 91
v n11
* 244 251
s 252
= 147 253
imp 254 91
all 255
imp 256 91
v n12
* 1 253
+ 259 88
= 258 260
imp 261 91
all 262
imp 263 91
imp 264 91
imp 257 265
imp 266 91
v n9
* 244 268
s 269
= 115 270
imp 271 91
all 272
imp 273 91
* 1 270
+ 275 17
= 224 276
imp 277 91
all 278
imp 279 91
imp 280 91
imp 274 281
imp 282 91
s 244
* 284 268
s 285
= 7 286
imp 287 91
all 288
imp 289 91
* 1 286
+ 291 5
= 224 292
imp 293 91
all 294
imp 295 91
imp 296 91
imp 290 297
imp 298 91
v n19
s 300
= 147 301
imp 302 91
all 303
imp 304 91
v n18
s 306
* 307 5
+ 308 17
= 1 309
imp 310 91
imp 305 311
imp 312 91
imp 299 313
imp 283 314
imp 267 315
imp 250 316
all 317
all 318
all 319
all 320
imp 321 91
imp 243 322
imp 323 91
imp 324 91
imp 223 325
imp 326 91
v n20
= 115 328
imp 329 91
all 330
imp 331 91
* 114 116
s 333
= 7 334
imp 335 91
all 336
imp 337 91
* 1 334
+ 339 5
= 137 340
imp 341 91
all 342
imp 343 91
imp 344 91
imp 338 345
imp 346 91
* 51 5
s 348
= 208 349
imp 350 91
all 351
imp 352 91
* 1 349
+ 354 0
= 17 355
imp 356 91
all 357
imp 358 91
imp 359 91
imp 353 360
imp 361 91
s 246
* 363 5
s 364
= 147 365
imp 366 91
all 367
imp 368 91
* 1 365
+ 370 88
= 17 371
imp 372 91
all 373
imp 374 91
imp 375 91
imp 369 376
imp 377 91
v n22
= 7 379
imp 380 91
all 381
imp 382 91
= 115 157
imp 384 91
all 385
imp 386 91
+ 162 17
= 116 388
imp 389 91
all 390
imp 391 91
imp 392 91
imp 387 393
imp 394 91
v n28
* 251 396
v n7
+ 397 398
s 399
v n32
* 400 401
s 402
= 245 403
imp 404 91
all 405
imp 406 91
v n33
* 1 403
+ 409 127
= 408 410
imp 411 91
all 412
imp 413 91
imp 414 91
imp 407 415
imp 416 91
v n30
* 400 418
s 419
= 147 420
imp 421 91
all 422
imp 423 91
v n31
* 1 420
+ 426 88
= 425 427
imp 428 91
all 429
imp 430 91
imp 431 91
imp 424 432
imp 433 91
s 398
* 435 306
s 436
= 115 437
imp 438 91
all 439
imp 440 91
* 1 437
+ 442 17
= 300 443
imp 444 91
all 445
imp 446 91
imp 447 91
imp 441 448
imp 449 91
v n26
= 25 451
imp 452 91
all 453
imp 454 91
v n25
= 8 456
imp 455 457
+ 451 1
= 459 17
imp 460 91
all 461
imp 462 91
= 1 0
imp 463 464
imp 465 91
imp 458 466
imp 467 91
* 88 5
+ 469 70
= 127 470
imp 471 91
imp 468 472
imp 473 91
imp 474 91
imp 450 475
imp 476 91
imp 477 91
imp 434 478
imp 479 91
imp 480 91
imp 417 481
imp 482 91
imp 483 91
all 484
imp 485 91
imp 486 91
all 487
imp 488 91
imp 489 91
all 490
imp 491 91
imp 492 91
all 493
imp 494 91
s 18
+ 496 1
s 146
* 498 127
s 499
= 497 500
imp 501 91
all 502
imp 503 91
* 1 500
+ 505 18
= 116 506
imp 507 91
all 508
imp 509 91
imp 510 91
imp 504 511
imp 512 91
imp 513 91
imp 495 514
imp 515 91
imp 516 91
imp 395 517
imp 518 91
imp 519 91
all 520
imp 521 91
imp 522 91
all 523
imp 524 91
imp 383 525
all 526
imp 527 91
imp 378 528
imp 529 91
imp 530 91
imp 362 531
imp 532 91
imp 533 91
all 534
imp 535 91
imp 536 91
all 537
imp 538 91
imp 347 539
imp 332 540
all 541
all 542
s 268
+ 544 1
s 308
= 545 546
imp 547 91
all 548
imp 549 91
* 1 546
+ 551 268
= 17 552
imp 553 91
all 554
imp 555 91
imp 556 91
imp 550 557
imp 558 91
= 245 379
imp 560 91
all 561
imp 562 91
* 244 398
s 564
= 147 565
imp 566 91
all 567
imp 568 91
v n8
* 1 565
+ 571 88
= 570 572
imp 573 91
all 574
imp 575 91
imp 576 91
imp 569 577
imp 578 91
* 244 116
s 580
= 115 581
imp 582 91
all 583
imp 584 91
* 1 581
+ 586 17
= 137 587
imp 588 91
all 589
imp 590 91
imp 591 91
imp 585 592
imp 593 91
* 284 116
s 595
= 7 596
imp 597 91
all 598
imp 599 91
* 1 596
+ 601 5
= 137 602
imp 603 91
all 604
imp 605 91
imp 606 91
imp 600 607
imp 608 91
* 246 328
* 610 300
s 611
= 147 612
imp 613 91
all 614
imp 615 91
* 328 300
* 617 306
s 618
* 619 5
+ 620 17
= 1 621
imp 622 91
imp 616 623
imp 624 91
imp 609 625
imp 594 626
imp 579 627
imp 563 628
all 629
all 630
all 631
all 632
imp 633 91
imp 559 634
imp 635 91
imp 636 91
imp 362 637
imp 638 91
imp 639 91
imp 543 640
imp 641 91
imp 642 91
imp 327 643
imp 644 91
imp 645 91
all 646
imp 647 91
imp 648 91
all 649
imp 650 91
imp 651 91
all 652
imp 653 91
imp 654 91
all 655
imp 656 91
imp 657 91
all 658
imp 659 91
imp 660 91
all 661
imp 662 91
imp 663 91
all 664
imp 665 91
imp 666 91
all 667
imp 668 91
imp 669 91
imp 207 670
imp 671 91
imp 136 672
imp 155 673
all 674
all 675
= 147 127
imp 677 91
all 678
imp 679 91
= 147 398
imp 681 91
all 682
imp 683 91
= 115 398
imp 685 91
all 686
imp 687 91
imp 37 91
imp 185 91
imp 170 690
imp 691 91
imp 692 91
imp 689 693
imp 694 91
imp 695 91
imp 688 696
imp 697 91
imp 698 91
imp 684 699
imp 700 91
imp 701 91
all 702
imp 703 91
imp 704 91
all 705
imp 706 91
imp 707 91
all 708
imp 709 91
imp 680 710
imp 676 711
imp 202 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
all 724
= 116 129
imp 726 91
all 727
imp 728 91
imp 729 91
imp 126 730
imp 731 91
* 307 116
s 733
= 226 734
imp 735 91
all 736
imp 737 91
* 1 734
+ 739 224
= 137 740
imp 741 91
all 742
imp 743 91
imp 744 91
imp 738 745
imp 746 91
s 328
= 147 748
imp 749 91
all 750
imp 751 91
* 301 5
+ 753 17
= 1 754
imp 755 91
imp 752 756
imp 757 91
imp 299 758
imp 283 759
imp 267 760
imp 563 761
all 762
all 763
all 764
all 765
imp 766 91
imp 747 767
imp 768 91
imp 769 91
imp 223 770
imp 771 91
= 115 246
imp 773 91
all 774
imp 775 91
s 379
* 777 5
s 778
= 147 779
imp 780 91
all 781
imp 782 91
* 1 779
+ 784 88
= 17 785
imp 786 91
all 787
imp 788 91
imp 789 91
imp 783 790
imp 791 91
v n23
= 7 793
imp 794 91
all 795
imp 796 91
v n29
* 251 798
+ 799 398
s 800
* 801 408
s 802
= 245 803
imp 804 91
all 805
imp 806 91
v n34
* 1 803
+ 809 127
= 808 810
imp 811 91
all 812
imp 813 91
imp 814 91
imp 807 815
imp 816 91
* 801 425
s 818
= 147 819
imp 820 91
all 821
imp 822 91
* 1 819
+ 824 88
= 401 825
imp 826 91
all 827
imp 828 91
imp 829 91
imp 823 830
imp 831 91
v n27
= 25 833
imp 834 91
all 835
imp 836 91
= 8 451
imp 837 838
+ 833 1
= 840 17
imp 841 91
all 842
imp 843 91
imp 844 464
imp 845 91
imp 839 846
imp 847 91
imp 848 472
imp 849 91
imp 850 91
imp 450 851
imp 852 91
imp 853 91
imp 832 854
imp 855 91
imp 856 91
imp 817 857
imp 858 91
imp 859 91
all 860
imp 861 91
imp 862 91
all 863
imp 864 91
imp 865 91
all 866
imp 867 91
imp 868 91
all 869
imp 870 91
imp 871 514
imp 872 91
imp 873 91
imp 395 874
imp 875 91
imp 876 91
all 877
imp 878 91
imp 879 91
all 880
imp 881 91
imp 797 882
all 883
imp 884 91
imp 792 885
imp 886 91
imp 887 91
imp 362 888
imp 889 91
imp 890 91
all 891
imp 892 91
imp 893 91
all 894
imp 895 91
imp 347 896
imp 776 897
all 898
all 899
s 753
= 545 901
imp 902 91
all 903
imp 904 91
* 1 901
+ 906 268
= 17 907
imp 908 91
all 909
imp 910 91
imp 911 91
imp 905 912
imp 913 91
= 245 793
imp 915 91
all 916
imp 917 91
* 379 246
* 919 328
s 920
= 147 921
imp 922 91
all 923
imp 924 91
* 612 5
+ 926 17
= 1 927
imp 928 91
imp 925 929
imp 930 91
imp 609 931
imp 594 932
imp 579 933
imp 918 934
all 935
all 936
all 937
all 938
imp 939 91
imp 914 940
imp 941 91
imp 942 91
imp 362 943
imp 944 91
imp 945 91
imp 900 946
imp 947 91
imp 948 91
imp 772 949
imp 950 91
imp 951 91
all 952
imp 953 91
imp 954 91
all 955
imp 956 91
imp 957 91
all 958
imp 959 91
imp 960 91
all 961
imp 962 91
imp 963 91
all 964
imp 965 91
imp 966 91
all 967
imp 968 91
imp 969 91
all 970
imp 971 91
imp 972 91
all 973
imp 974 91
imp 975 91
imp 141 976
imp 977 91
imp 732 978
imp 688 979
all 980
all 981
= 245 116
imp 983 91
all 984
imp 985 91
= 147 570
imp 987 91
all 988
imp 989 91
= 115 570
imp 991 91
all 992
imp 993 91
= 137 163
imp 995 91
all 996
imp 997 91
imp 998 91
imp 161 999
imp 1000 91
= 137 178
imp 1002 91
all 1003
imp 1004 91
imp 1005 91
imp 176 1006
imp 1007 91
imp 1008 91
imp 1001 1009
imp 1010 91
imp 1011 91
imp 689 1012
imp 1013 91
imp 1014 91
imp 994 1015
imp 1016 91
imp 1017 91
imp 990 1018
imp 1019 91
imp 1020 91
all 1021
imp 1022 91
imp 1023 91
all 1024
imp 1025 91
imp 1026 91
all 1027
imp 1028 91
imp 986 1029
imp 982 1030
imp 202 1031
= 7 398
imp 1033 91
all 1034
imp 1035 91
* 301 116
s 1037
= 226 1038
imp 1039 91
all 1040
imp 1041 91
* 1 1038
+ 1043 224
= 137 1044
imp 1045 91
all 1046
imp 1047 91
imp 1048 91
imp 1042 1049
imp 1050 91
= 147 363
imp 1052 91
all 1053
imp 1054 91
* 748 5
+ 1056 17
= 1 1057
imp 1058 91
imp 1055 1059
imp 1060 91
imp 299 1061
imp 283 1062
imp 267 1063
imp 918 1064
all 1065
all 1066
all 1067
all 1068
imp 1069 91
imp 1051 1070
imp 1071 91
imp 1072 91
imp 223 1073
imp 1074 91
= 115 379
imp 1076 91
all 1077
imp 1078 91
s 793
* 1080 5
s 1081
= 147 1082
imp 1083 91
all 1084
imp 1085 91
* 1 1082
+ 1087 88
= 17 1088
imp 1089 91
all 1090
imp 1091 91
imp 1092 91
imp 1086 1093
imp 1094 91
v n24
= 7 1096
imp 1097 91
all 1098
imp 1099 91
* 251 418
+ 1101 398
s 1102
* 1103 808
s 1104
= 245 1105
imp 1106 91
all 1107
imp 1108 91
v n35
* 1 1105
+ 1111 127
= 1110 1112
imp 1113 91
all 1114
imp 1115 91
imp 1116 91
imp 1109 1117
imp 1118 91
* 1103 401
s 1120
= 147 1121
imp 1122 91
all 1123
imp 1124 91
* 1 1121
+ 1126 88
= 408 1127
imp 1128 91
all 1129
imp 1130 91
imp 1131 91
imp 1125 1132
imp 1133 91
= 25 396
imp 1135 91
all 1136
imp 1137 91
= 8 833
imp 1138 1139
+ 396 1
= 1141 17
imp 1142 91
all 1143
imp 1144 91
imp 1145 464
imp 1146 91
imp 1140 1147
imp 1148 91
imp 1149 472
imp 1150 91
imp 1151 91
imp 450 1152
imp 1153 91
imp 1154 91
imp 1134 1155
imp 1156 91
imp 1157 91
imp 1119 1158
imp 1159 91
imp 1160 91
all 1161
imp 1162 91
imp 1163 91
all 1164
imp 1165 91
imp 1166 91
all 1167
imp 1168 91
imp 1169 91
all 1170
imp 1171 91
imp 1172 514
imp 1173 91
imp 1174 91
imp 395 1175
imp 1176 91
imp 1177 91
all 1178
imp 1179 91
imp 1180 91
all 1181
imp 1182 91
imp 1100 1183
all 1184
imp 1185 91
imp 1095 1186
imp 1187 91
imp 1188 91
imp 362 1189
imp 1190 91
imp 1191 91
all 1192
imp 1193 91
imp 1194 91
all 1195
imp 1196 91
imp 347 1197
imp 1079 1198
all 1199
all 1200
s 1056
= 545 1202
imp 1203 91
all 1204
imp 1205 91
* 1 1202
+ 1207 268
= 17 1208
imp 1209 91
all 1210
imp 1211 91
imp 1212 91
imp 1206 1213
imp 1214 91
= 245 1096
imp 1216 91
all 1217
imp 1218 91
* 793 379
* 1220 246
s 1221
= 147 1222
imp 1223 91
all 1224
imp 1225 91
* 921 5
+ 1227 17
= 1 1228
imp 1229 91
imp 1226 1230
imp 1231 91
imp 609 1232
imp 594 1233
imp 579 1234
imp 1219 1235
all 1236
all 1237
all 1238
all 1239
imp 1240 91
imp 1215 1241
imp 1242 91
imp 1243 91
imp 362 1244
imp 1245 91
imp 1246 91
imp 1201 1247
imp 1248 91
imp 1249 91
imp 1075 1250
imp 1251 91
imp 1252 91
all 1253
imp 1254 91
imp 1255 91
all 1256
imp 1257 91
imp 1258 91
all 1259
imp 1260 91
imp 1261 91
all 1262
imp 1263 91
imp 1264 91
all 1265
imp 1266 91
imp 1267 91
all 1268
imp 1269 91
imp 1270 91
all 1271
imp 1272 91
imp 1273 91
all 1274
imp 1275 91
imp 1276 91
imp 1036 1277
imp 1278 91
imp 136 1279
imp 994 1280
all 1281
all 1282
s 116
+ 1284 1
= 1285 137
imp 1286 91
all 1287
imp 1288 91
= 147 268
imp 1290 91
all 1291
imp 1292 91
= 115 268
imp 1294 91
all 1295
imp 1296 91
imp 1297 696
imp 1298 91
imp 1299 91
imp 1293 1300
imp 1301 91
imp 1302 91
all 1303
imp 1304 91
imp 1305 91
all 1306
imp 1307 91
imp 1308 91
all 1309
imp 1310 91
imp 1289 1311
imp 1283 1312
imp 202 1313
all 1314
* 748 116
s 1316
= 226 1317
imp 1318 91
all 1319
imp 1320 91
* 1 1317
+ 1322 224
= 137 1323
imp 1324 91
all 1325
imp 1326 91
imp 1327 91
imp 1321 1328
imp 1329 91
= 147 777
imp 1331 91
all 1332
imp 1333 91
+ 364 17
= 1 1335
imp 1336 91
imp 1334 1337
imp 1338 91
imp 299 1339
imp 283 1340
imp 267 1341
imp 1219 1342
all 1343
all 1344
all 1345
all 1346
imp 1347 91
imp 1330 1348
imp 1349 91
imp 1350 91
imp 223 1351
imp 1352 91
= 115 793
imp 1354 91
all 1355
imp 1356 91
s 1096
* 1358 5
s 1359
= 147 1360
imp 1361 91
all 1362
imp 1363 91
* 1 1360
+ 1365 88
= 17 1366
imp 1367 91
all 1368
imp 1369 91
imp 1370 91
imp 1364 1371
imp 1372 91
= 7 456
imp 1374 91
all 1375
imp 1376 91
* 251 425
+ 1378 398
s 1379
* 1380 1110
s 1381
= 245 1382
imp 1383 91
all 1384
imp 1385 91
v n36
* 1 1382
+ 1388 127
= 1387 1389
imp 1390 91
all 1391
imp 1392 91
imp 1393 91
imp 1386 1394
imp 1395 91
* 1380 408
s 1397
= 147 1398
imp 1399 91
all 1400
imp 1401 91
* 1 1398
+ 1403 88
= 808 1404
imp 1405 91
all 1406
imp 1407 91
imp 1408 91
imp 1402 1409
imp 1410 91
= 25 798
imp 1412 91
all 1413
imp 1414 91
= 8 396
imp 1415 1416
+ 798 1
= 1418 17
imp 1419 91
all 1420
imp 1421 91
imp 1422 464
imp 1423 91
imp 1417 1424
imp 1425 91
imp 1426 472
imp 1427 91
imp 1428 91
imp 450 1429
imp 1430 91
imp 1431 91
imp 1411 1432
imp 1433 91
imp 1434 91
imp 1396 1435
imp 1436 91
imp 1437 91
all 1438
imp 1439 91
imp 1440 91
all 1441
imp 1442 91
imp 1443 91
all 1444
imp 1445 91
imp 1446 91
all 1447
imp 1448 91
imp 1449 514
imp 1450 91
imp 1451 91
imp 395 1452
imp 1453 91
imp 1454 91
all 1455
imp 1456 91
imp 1457 91
all 1458
imp 1459 91
imp 1377 1460
all 1461
imp 1462 91
imp 1373 1463
imp 1464 91
imp 1465 91
imp 362 1466
imp 1467 91
imp 1468 91
all 1469
imp 1470 91
imp 1471 91
all 1472
imp 1473 91
imp 347 1474
imp 1357 1475
all 1476
all 1477
= 545 365
imp 1479 91
all 1480
imp 1481 91
+ 370 268
= 17 1483
imp 1484 91
all 1485
imp 1486 91
imp 1487 91
imp 1482 1488
imp 1489 91
= 245 456
imp 1491 91
all 1492
imp 1493 91
* 1096 793
* 1495 379
s 1496
= 147 1497
imp 1498 91
all 1499
imp 1500 91
* 1222 5
+ 1502 17
= 1 1503
imp 1504 91
imp 1501 1505
imp 1506 91
imp 609 1507
imp 594 1508
imp 579 1509
imp 1494 1510
all 1511
all 1512
all 1513
all 1514
imp 1515 91
imp 1490 1516
imp 1517 91
imp 1518 91
imp 362 1519
imp 1520 91
imp 1521 91
imp 1478 1522
imp 1523 91
imp 1524 91
imp 1353 1525
imp 1526 91
imp 1527 91
all 1528
imp 1529 91
imp 1530 91
all 1531
imp 1532 91
imp 1533 91
all 1534
imp 1535 91
imp 1536 91
all 1537
imp 1538 91
imp 1539 91
all 1540
imp 1541 91
imp 1542 91
all 1543
imp 1544 91
imp 1545 91
all 1546
imp 1547 91
imp 1548 91
all 1549
imp 1550 91
imp 1551 91
imp 207 1552
imp 1553 91
imp 136 1554
imp 1297 1555
all 1556
all 1557
= 147 224
imp 1559 91
all 1560
imp 1561 91
= 115 224
imp 1563 91
all 1564
imp 1565 91
imp 1566 696
imp 1567 91
imp 1568 91
imp 1562 1569
imp 1570 91
imp 1571 91
all 1572
imp 1573 91
imp 1574 91
all 1575
imp 1576 91
imp 1577 91
all 1578
imp 1579 91
imp 684 1580
imp 1558 1581
imp 202 1582
all 1583
all 1584
* 363 116
s 1586
= 226 1587
imp 1588 91
all 1589
imp 1590 91
* 1 1587
+ 1592 224
= 137 1593
imp 1594 91
all 1595
imp 1596 91
imp 1597 91
imp 1591 1598
imp 1599 91
= 147 1080
imp 1601 91
all 1602
imp 1603 91
+ 778 17
= 1 1605
imp 1606 91
imp 1604 1607
imp 1608 91
imp 299 1609
imp 283 1610
imp 267 1611
imp 1494 1612
all 1613
all 1614
all 1615
all 1616
imp 1617 91
imp 1600 1618
imp 1619 91
imp 1620 91
imp 223 1621
imp 1622 91
= 115 1096
imp 1624 91
all 1625
imp 1626 91
s 456
* 1628 5
s 1629
= 147 1630
imp 1631 91
all 1632
imp 1633 91
* 1 1630
+ 1635 88
= 17 1636
imp 1637 91
all 1638
imp 1639 91
imp 1640 91
imp 1634 1641
imp 1642 91
= 7 451
imp 1644 91
all 1645
imp 1646 91
* 251 401
+ 1648 398
s 1649
* 1650 1387
s 1651
= 245 1652
imp 1653 91
all 1654
imp 1655 91
v n37
* 1 1652
+ 1658 127
= 1657 1659
imp 1660 91
all 1661
imp 1662 91
imp 1663 91
imp 1656 1664
imp 1665 91
* 1650 808
s 1667
= 147 1668
imp 1669 91
all 1670
imp 1671 91
* 1 1668
+ 1673 88
= 1110 1674
imp 1675 91
all 1676
imp 1677 91
imp 1678 91
imp 1672 1679
imp 1680 91
= 25 418
imp 1682 91
all 1683
imp 1684 91
= 8 798
imp 1685 1686
+ 418 1
= 1688 17
imp 1689 91
all 1690
imp 1691 91
imp 1692 464
imp 1693 91
imp 1687 1694
imp 1695 91
imp 1696 472
imp 1697 91
imp 1698 91
imp 450 1699
imp 1700 91
imp 1701 91
imp 1681 1702
imp 1703 91
imp 1704 91
imp 1666 1705
imp 1706 91
imp 1707 91
all 1708
imp 1709 91
imp 1710 91
all 1711
imp 1712 91
imp 1713 91
all 1714
imp 1715 91
imp 1716 91
all 1717
imp 1718 91
imp 1719 514
imp 1720 91
imp 1721 91
imp 395 1722
imp 1723 91
imp 1724 91
all 1725
imp 1726 91
imp 1727 91
all 1728
imp 1729 91
imp 1647 1730
all 1731
imp 1732 91
imp 1643 1733
imp 1734 91
imp 1735 91
imp 362 1736
imp 1737 91
imp 1738 91
all 1739
imp 1740 91
imp 1741 91
all 1742
imp 1743 91
imp 347 1744
imp 1627 1745
all 1746
all 1747
= 545 779
imp 1749 91
all 1750
imp 1751 91
+ 784 268
= 17 1753
imp 1754 91
all 1755
imp 1756 91
imp 1757 91
imp 1752 1758
imp 1759 91
= 245 451
imp 1761 91
all 1762
imp 1763 91
* 456 1096
* 1765 793
s 1766
= 147 1767
imp 1768 91
all 1769
imp 1770 91
* 1497 5
+ 1772 17
= 1 1773
imp 1774 91
imp 1771 1775
imp 1776 91
imp 609 1777
imp 594 1778
imp 579 1779
imp 1764 1780
all 1781
all 1782
all 1783
all 1784
imp 1785 91
imp 1760 1786
imp 1787 91
imp 1788 91
imp 362 1789
imp 1790 91
imp 1791 91
imp 1748 1792
imp 1793 91
imp 1794 91
imp 1623 1795
imp 1796 91
imp 1797 91
all 1798
imp 1799 91
imp 1800 91
all 1801
imp 1802 91
imp 1803 91
all 1804
imp 1805 91
imp 1806 91
all 1807
imp 1808 91
imp 1809 91
all 1810
imp 1811 91
imp 1812 91
all 1813
imp 1814 91
imp 1815 91
all 1816
imp 1817 91
imp 1818 91
all 1819
imp 1820 91
imp 1821 91
imp 207 1822
imp 1823 91
imp 136 1824
imp 155 1825
all 1826
all 1827
imp 1828 711
imp 202 1829
all 1830
all 1831
all 1832
* 777 116
s 1834
= 226 1835
imp 1836 91
all 1837
imp 1838 91
* 1 1835
+ 1840 224
= 137 1841
imp 1842 91
all 1843
imp 1844 91
imp 1845 91
imp 1839 1846
imp 1847 91
imp 1764 316
all 1849
all 1850
all 1851
all 1852
imp 1853 91
imp 1848 1854
imp 1855 91
imp 1856 91
imp 223 1857
imp 1858 91
= 115 456
imp 1860 91
all 1861
imp 1862 91
s 451
* 1864 5
s 1865
= 147 1866
imp 1867 91
all 1868
imp 1869 91
* 1 1866
+ 1871 88
= 17 1872
imp 1873 91
all 1874
imp 1875 91
imp 1876 91
imp 1870 1877
imp 1878 91
= 7 833
imp 1880 91
all 1881
imp 1882 91
* 251 408
+ 1884 398
s 1885
* 1886 1657
s 1887
= 245 1888
imp 1889 91
all 1890
imp 1891 91
v n38
* 1 1888
+ 1894 127
= 1893 1895
imp 1896 91
all 1897
imp 1898 91
imp 1899 91
imp 1892 1900
imp 1901 91
* 1886 1110
s 1903
= 147 1904
imp 1905 91
all 1906
imp 1907 91
* 1 1904
+ 1909 88
= 1387 1910
imp 1911 91
all 1912
imp 1913 91
imp 1914 91
imp 1908 1915
imp 1916 91
imp 1917 478
imp 1918 91
imp 1919 91
imp 1902 1920
imp 1921 91
imp 1922 91
all 1923
imp 1924 91
imp 1925 91
all 1926
imp 1927 91
imp 1928 91
all 1929
imp 1930 91
imp 1931 91
all 1932
imp 1933 91
imp 1934 514
imp 1935 91
imp 1936 91
imp 395 1937
imp 1938 91
imp 1939 91
all 1940
imp 1941 91
imp 1942 91
all 1943
imp 1944 91
imp 1883 1945
all 1946
imp 1947 91
imp 1879 1948
imp 1949 91
imp 1950 91
imp 362 1951
imp 1952 91
imp 1953 91
all 1954
imp 1955 91
imp 1956 91
all 1957
imp 1958 91
imp 347 1959
imp 1863 1960
all 1961
all 1962
= 545 1082
imp 1964 91
all 1965
imp 1966 91
+ 1087 268
= 17 1968
imp 1969 91
all 1970
imp 1971 91
imp 1972 91
imp 1967 1973
imp 1974 91
= 245 833
imp 1976 91
all 1977
imp 1978 91
* 451 456
* 1980 300
s 1981
= 147 1982
imp 1983 91
all 1984
imp 1985 91
* 1765 306
s 1987
* 1988 5
+ 1989 17
= 1 1990
imp 1991 91
imp 1986 1992
imp 1993 91
imp 609 1994
imp 594 1995
imp 579 1996
imp 1979 1997
all 1998
all 1999
all 2000
all 2001
imp 2002 91
imp 1975 2003
imp 2004 91
imp 2005 91
imp 362 2006
imp 2007 91
imp 2008 91
imp 1963 2009
imp 2010 91
imp 2011 91
imp 1859 2012
imp 2013 91
imp 2014 91
all 2015
imp 2016 91
imp 2017 91
all 2018
imp 2019 91
imp 2020 91
all 2021
imp 2022 91
imp 2023 91
all 2024
imp 2025 91
imp 2026 91
all 2027
imp 2028 91
imp 2029 91
all 2030
imp 2031 91
imp 2032 91
all 2033
imp 2034 91
imp 2035 91
all 2036
imp 2037 91
imp 2038 91
imp 207 2039
imp 2040 91
imp 136 2041
imp 155 2042
all 2043
all 2044
imp 2045 711
imp 202 2046
all 2047
all 2048
all 2049
all 2050
* 1080 116
s 2052
= 226 2053
imp 2054 91
all 2055
imp 2056 91
* 1 2053
+ 2058 224
= 137 2059
imp 2060 91
all 2061
imp 2062 91
imp 2063 91
imp 2057 2064
imp 2065 91
imp 1979 316
all 2067
all 2068
all 2069
all 2070
imp 2071 91
imp 2066 2072
imp 2073 91
imp 2074 91
imp 223 2075
imp 2076 91
= 115 451
imp 2078 91
all 2079
imp 2080 91
s 833
* 2082 5
s 2083
= 147 2084
imp 2085 91
all 2086
imp 2087 91
* 1 2084
+ 2089 88
= 17 2090
imp 2091 91
all 2092
imp 2093 91
imp 2094 91
imp 2088 2095
imp 2096 91
= 7 396
imp 2098 91
all 2099
imp 2100 91
* 251 808
+ 2102 398
s 2103
* 2104 1893
s 2105
= 245 2106
imp 2107 91
all 2108
imp 2109 91
v n39
* 1 2106
+ 2112 127
= 2111 2113
imp 2114 91
all 2115
imp 2116 91
imp 2117 91
imp 2110 2118
imp 2119 91
* 2104 1387
s 2121
= 147 2122
imp 2123 91
all 2124
imp 2125 91
* 1 2122
+ 2127 88
= 1657 2128
imp 2129 91
all 2130
imp 2131 91
imp 2132 91
imp 2126 2133
imp 2134 91
imp 2135 478
imp 2136 91
imp 2137 91
imp 2120 2138
imp 2139 91
imp 2140 91
all 2141
imp 2142 91
imp 2143 91
all 2144
imp 2145 91
imp 2146 91
all 2147
imp 2148 91
imp 2149 91
all 2150
imp 2151 91
imp 2152 514
imp 2153 91
imp 2154 91
imp 395 2155
imp 2156 91
imp 2157 91
all 2158
imp 2159 91
imp 2160 91
all 2161
imp 2162 91
imp 2101 2163
all 2164
imp 2165 91
imp 2097 2166
imp 2167 91
imp 2168 91
imp 362 2169
imp 2170 91
imp 2171 91
all 2172
imp 2173 91
imp 2174 91
all 2175
imp 2176 91
imp 347 2177
imp 2081 2178
all 2179
all 2180
= 545 1360
imp 2182 91
all 2183
imp 2184 91
+ 1365 268
= 17 2186
imp 2187 91
all 2188
imp 2189 91
imp 2190 91
imp 2185 2191
imp 2192 91
= 245 396
imp 2194 91
all 2195
imp 2196 91
* 833 328
* 2198 300
s 2199
= 147 2200
imp 2201 91
all 2202
imp 2203 91
* 451 300
* 2205 306
s 2206
* 2207 5
+ 2208 17
= 1 2209
imp 2210 91
imp 2204 2211
imp 2212 91
imp 609 2213
imp 594 2214
imp 579 2215
imp 2197 2216
all 2217
all 2218
all 2219
all 2220
imp 2221 91
imp 2193 2222
imp 2223 91
imp 2224 91
imp 362 2225
imp 2226 91
imp 2227 91
imp 2181 2228
imp 2229 91
imp 2230 91
imp 2077 2231
imp 2232 91
imp 2233 91
all 2234
imp 2235 91
imp 2236 91
all 2237
imp 2238 91
imp 2239 91
all 2240
imp 2241 91
imp 2242 91
all 2243
imp 2244 91
imp 2245 91
all 2246
imp 2247 91
imp 2248 91
all 2249
imp 2250 91
imp 2251 91
all 2252
imp 2253 91
imp 2254 91
all 2255
imp 2256 91
imp 2257 91
imp 207 2258
imp 2259 91
imp 136 2260
imp 155 2261
all 2262
all 2263
imp 2264 711
imp 202 2265
all 2266
all 2267
all 2268
all 2269
all 2270
= 115 833
imp 2272 91
all 2273
imp 2274 91
* 400 2111
s 2276
= 245 2277
imp 2278 91
all 2279
imp 2280 91
v n40
* 1 2277
+ 2283 127
= 2282 2284
imp 2285 91
all 2286
imp 2287 91
imp 2288 91
imp 2281 2289
imp 2290 91
* 400 1657
s 2292
= 147 2293
imp 2294 91
all 2295
imp 2296 91
* 1 2293
+ 2298 88
= 1893 2299
imp 2300 91
all 2301
imp 2302 91
imp 2303 91
imp 2297 2304
imp 2305 91
imp 2306 478
imp 2307 91
imp 2308 91
imp 2291 2309
imp 2310 91
imp 2311 91
all 2312
imp 2313 91
imp 2314 91
all 2315
imp 2316 91
imp 2317 91
all 2318
imp 2319 91
imp 2320 91
all 2321
imp 2322 91
imp 2323 514
imp 2324 91
imp 2325 91
imp 395 2326
imp 2327 91
imp 2328 91
all 2329
imp 2330 91
imp 2331 91
all 2332
imp 2333 91
imp 383 2334
all 2335
imp 2336 91
imp 378 2337
imp 2338 91
imp 2339 91
imp 362 2340
imp 2341 91
imp 2342 91
all 2343
imp 2344 91
imp 2345 91
all 2346
imp 2347 91
imp 347 2348
imp 2275 2349
all 2350
all 2351
= 545 1630
imp 2353 91
all 2354
imp 2355 91
+ 1635 268
= 17 2357
imp 2358 91
all 2359
imp 2360 91
imp 2361 91
imp 2356 2362
imp 2363 91
= 245 798
imp 2365 91
all 2366
imp 2367 91
imp 2368 628
all 2369
all 2370
all 2371
all 2372
imp 2373 91
imp 2364 2374
imp 2375 91
imp 2376 91
imp 362 2377
imp 2378 91
imp 2379 91
imp 2352 2380
imp 2381 91
imp 2382 91
imp 327 2383
imp 2384 91
imp 2385 91
all 2386
imp 2387 91
imp 2388 91
all 2389
imp 2390 91
imp 2391 91
all 2392
imp 2393 91
imp 2394 91
all 2395
imp 2396 91
imp 2397 91
all 2398
imp 2399 91
imp 2400 91
all 2401
imp 2402 91
imp 2403 91
all 2404
imp 2405 91
imp 2406 91
all 2407
imp 2408 91
imp 2409 91
imp 207 2410
imp 2411 91
imp 136 2412
imp 155 2413
all 2414
all 2415
imp 2416 711
imp 202 2417
all 2418
all 2419
all 2420
all 2421
all 2422
all 2423
* 400 2282
s 2425
= 245 2426
imp 2427 91
all 2428
imp 2429 91
v n41
* 1 2426
+ 2432 127
= 2431 2433
imp 2434 91
all 2435
imp 2436 91
imp 2437 91
imp 2430 2438
imp 2439 91
* 400 1893
s 2441
= 147 2442
imp 2443 91
all 2444
imp 2445 91
* 1 2442
+ 2447 88
= 2111 2448
imp 2449 91
all 2450
imp 2451 91
imp 2452 91
imp 2446 2453
imp 2454 91
imp 2455 478
imp 2456 91
imp 2457 91
imp 2440 2458
imp 2459 91
imp 2460 91
all 2461
imp 2462 91
imp 2463 91
all 2464
imp 2465 91
imp 2466 91
all 2467
imp 2468 91
imp 2469 91
all 2470
imp 2471 91
imp 2472 514
imp 2473 91
imp 2474 91
imp 395 2475
imp 2476 91
imp 2477 91
all 2478
imp 2479 91
imp 2480 91
all 2481
imp 2482 91
imp 383 2483
all 2484
imp 2485 91
imp 378 2486
imp 2487 91
imp 2488 91
imp 362 2489
imp 2490 91
imp 2491 91
all 2492
imp 2493 91
imp 2494 91
all 2495
imp 2496 91
imp 347 2497
imp 332 2498
all 2499
all 2500
imp 2501 640
imp 2502 91
imp 2503 91
imp 327 2504
imp 2505 91
imp 2506 91
all 2507
imp 2508 91
imp 2509 91
all 2510
imp 2511 91
imp 2512 91
all 2513
imp 2514 91
imp 2515 91
all 2516
imp 2517 91
imp 2518 91
all 2519
imp 2520 91
imp 2521 91
all 2522
imp 2523 91
imp 2524 91
all 2525
imp 2526 91
imp 2527 91
all 2528
imp 2529 91
imp 2530 91
imp 207 2531
imp 2532 91
imp 136 2533
imp 155 2534
all 2535
all 2536
imp 2537 711
imp 202 2538
all 2539
all 2540
all 2541
all 2542
all 2543
all 2544
all 2545
* 400 2431
s 2547
= 245 2548
imp 2549 91
all 2550
imp 2551 91
v n42
* 1 2548
+ 2554 127
= 2553 2555
imp 2556 91
all 2557
imp 2558 91
imp 2559 91
imp 2552 2560
imp 2561 91
= 2282 427
imp 2563 91
all 2564
imp 2565 91
imp 2566 91
imp 424 2567
imp 2568 91
imp 2569 478
imp 2570 91
imp 2571 91
imp 2562 2572
imp 2573 91
imp 2574 91
all 2575
imp 2576 91
imp 2577 91
all 2578
imp 2579 91
imp 2580 91
all 2581
imp 2582 91
imp 2583 91
all 2584
imp 2585 91
imp 2586 514
imp 2587 91
imp 2588 91
imp 395 2589
imp 2590 91
imp 2591 91
all 2592
imp 2593 91
imp 2594 91
all 2595
imp 2596 91
imp 383 2597
all 2598
imp 2599 91
imp 378 2600
imp 2601 91
imp 2602 91
imp 362 2603
imp 2604 91
imp 2605 91
all 2606
imp 2607 91
imp 2608 91
all 2609
imp 2610 91
imp 347 2611
imp 332 2612
all 2613
all 2614
imp 2615 640
imp 2616 91
imp 2617 91
imp 327 2618
imp 2619 91
imp 2620 91
all 2621
imp 2622 91
imp 2623 91
all 2624
imp 2625 91
imp 2626 91
all 2627
imp 2628 91
imp 2629 91
all 2630
imp 2631 91
imp 2632 91
all 2633
imp 2634 91
imp 2635 91
all 2636
imp 2637 91
imp 2638 91
all 2639
imp 2640 91
imp 2641 91
all 2642
imp 2643 91
imp 2644 91
imp 207 2645
imp 2646 91
imp 136 2647
imp 155 2648
all 2649
all 2650
imp 2651 711
imp 202 2652
all 2653
all 2654
all 2655
all 2656
all 2657
all 2658
all 2659
all 2660
* 400 2553
s 2662
= 245 2663
imp 2664 91
all 2665
imp 2666 91
v n43
* 1 2663
+ 2669 127
= 2668 2670
imp 2671 91
all 2672
imp 2673 91
imp 2674 91
imp 2667 2675
imp 2676 91
imp 2677 481
imp 2678 91
imp 2679 91
all 2680
imp 2681 91
imp 2682 91
all 2683
imp 2684 91
imp 2685 91
all 2686
imp 2687 91
imp 2688 91
all 2689
imp 2690 91
imp 2691 514
imp 2692 91
imp 2693 91
imp 395 2694
imp 2695 91
imp 2696 91
all 2697
imp 2698 91
imp 2699 91
all 2700
imp 2701 91
imp 383 2702
all 2703
imp 2704 91
imp 378 2705
imp 2706 91
imp 2707 91
imp 362 2708
imp 2709 91
imp 2710 91
all 2711
imp 2712 91
imp 2713 91
all 2714
imp 2715 91
imp 347 2716
imp 332 2717
all 2718
all 2719
imp 2720 640
imp 2721 91
imp 2722 91
imp 327 2723
imp 2724 91
imp 2725 91
all 2726
imp 2727 91
imp 2728 91
all 2729
imp 2730 91
imp 2731 91
all 2732
imp 2733 91
imp 2734 91
all 2735
imp 2736 91
imp 2737 91
all 2738
imp 2739 91
imp 2740 91
all 2741
imp 2742 91
imp 2743 91
all 2744
imp 2745 91
imp 2746 91
all 2747
imp 2748 91
imp 2749 91
imp 207 2750
imp 2751 91
imp 136 2752
imp 155 2753
all 2754
all 2755
imp 2756 711
imp 202 2757
all 2758
all 2759
all 2760
all 2761
all 2762
all 2763
all 2764
all 2765
all 2766
v n44
= 2768 410
imp 2769 91
all 2770
imp 2771 91
imp 2772 91
imp 407 2773
imp 2774 91
imp 2775 481
imp 2776 91
imp 2777 91
all 2778
imp 2779 91
imp 2780 91
all 2781
imp 2782 91
imp 2783 91
all 2784
imp 2785 91
imp 2786 91
all 2787
imp 2788 91
imp 2789 514
imp 2790 91
imp 2791 91
imp 395 2792
imp 2793 91
imp 2794 91
all 2795
imp 2796 91
imp 2797 91
all 2798
imp 2799 91
imp 383 2800
all 2801
imp 2802 91
imp 378 2803
imp 2804 91
imp 2805 91
imp 362 2806
imp 2807 91
imp 2808 91
all 2809
imp 2810 91
imp 2811 91
all 2812
imp 2813 91
imp 347 2814
imp 332 2815
all 2816
all 2817
imp 2818 640
imp 2819 91
imp 2820 91
imp 327 2821
imp 2822 91
imp 2823 91
all 2824
imp 2825 91
imp 2826 91
all 2827
imp 2828 91
imp 2829 91
all 2830
imp 2831 91
imp 2832 91
all 2833
imp 2834 91
imp 2835 91
all 2836
imp 2837 91
imp 2838 91
all 2839
imp 2840 91
imp 2841 91
all 2842
imp 2843 91
imp 2844 91
all 2845
imp 2846 91
imp 2847 91
imp 207 2848
imp 2849 91
imp 136 2850
imp 155 2851
all 2852
all 2853
imp 2854 711
imp 202 2855
all 2856
all 2857
all 2858
all 2859
all 2860
all 2861
all 2862
all 2863
all 2864
all 2865
hyp
spec 724 251 2867
spec 2866 224 2868
spec 2767 268 2869
spec 2661 570 2870
spec 2546 398 2871
spec 2424 137 2872
spec 2271 116 2873
spec 2051 127 2874
spec 1833 88 2875
spec 1585 17 2876
spec 1315 5 2877
spec 1032 1 2878
mp 202 2879 2867
gen 2880
gen 2881
gen 2882
gen 2883
gen 2884
gen 2885
gen 2886
gen 2887
gen 2888
gen 2889
gen 2890
gen 2891
intro 2892
intro 2893
imp 710 91
= 147 88
imp 2896 91
all 2897
imp 2898 91
spec 112 17 2867
+ 127 1
= 2901 88
imp 2902 91
all 2903
imp 2904 91
+ 116 1
= 2906 5
imp 2907 91
all 2908
imp 2909 91
= 245 5
imp 2911 91
all 2912
imp 2913 91
imp 2910 2914
imp 986 2915
= 1285 17
imp 2917 91
all 2918
imp 2919 91
= 1285 5
imp 2921 91
all 2922
imp 2923 91
imp 98 2924
imp 2920 2925
all 2926
spec 106 114 2867
spec 2927 88 2928
spec 2916 17 2929
mp 680 2930 2867
imp 688 187
imp 684 2932
all 2933
all 2934
all 2935
imp 136 207
imp 155 2937
all 2938
all 2939
imp 732 141
imp 688 2941
all 2942
all 2943
imp 1008 37
imp 1001 2945
imp 994 2946
imp 990 2947
all 2948
all 2949
all 2950
= 2906 127
imp 2952 91
all 2953
imp 2954 91
imp 2951 2955
imp 2944 2956
imp 136 1036
imp 994 2958
all 2959
all 2960
imp 1297 187
imp 1293 2962
all 2963
all 2964
all 2965
+ 137 1
= 2967 116
imp 2968 91
all 2969
imp 2970 91
imp 2966 2971
imp 2961 2972
all 2973
= 7 570
imp 2975 91
all 2976
imp 2977 91
imp 136 2978
imp 120 2979
all 2980
all 2981
= 89 137
imp 2983 91
all 2984
imp 2985 91
imp 192 2986
imp 2982 2987
all 2988
all 2989
mp 202 2867 2867
spec 201 17 2991
spec 2990 88 2992
spec 2974 5 2993
spec 2957 1 2994
s 251
+ 2996 1
= 2997 734
imp 2998 91
all 2999
imp 3000 91
+ 739 251
= 137 3002
imp 3003 91
all 3004
imp 3005 91
imp 3006 91
imp 3001 3007
imp 3008 91
imp 3009 767
imp 3010 91
imp 3011 91
imp 223 3012
imp 3013 91
imp 3014 949
imp 3015 91
imp 3016 91
all 3017
imp 3018 91
imp 3019 91
all 3020
imp 3021 91
imp 3022 91
all 3023
imp 3024 91
imp 3025 91
all 3026
imp 3027 91
imp 3028 91
all 3029
imp 3030 91
imp 3031 91
all 3032
imp 3033 91
imp 3034 91
all 3035
imp 3036 91
imp 3037 91
all 3038
imp 3039 91
imp 3040 91
imp 141 3041
imp 3042 91
imp 170 3043
imp 684 3044
imp 347 1279
imp 994 3046
all 3047
spec 3048 5 2867
spec 3045 1 3049
mp 155 3050 2867
mp 136 3051 2867
mp 207 2867 2867
intro 3053
intro 3054
mp 671 3052 3055
intro 3056
dne 3057
intro 3058
intro 3059
gen 3060
gen 3061
mp 2940 2995 3062
* 146 398
s 3064
= 7 3065
imp 3066 91
all 3067
imp 3068 91
* 1 3065
+ 3070 5
= 570 3071
imp 3072 91
all 3073
imp 3074 91
imp 3075 91
imp 3069 3076
imp 3077 91
* 114 398
s 3079
= 7 3080
imp 3081 91
all 3082
imp 3083 91
* 1 3080
+ 3085 5
= 570 3086
imp 3087 91
all 3088
imp 3089 91
imp 3090 91
imp 3084 3091
imp 3092 91
imp 3093 91
imp 3078 3094
imp 3095 91
imp 3096 91
imp 689 3097
imp 3098 91
imp 3099 91
imp 1566 3100
imp 3101 91
imp 3102 91
imp 1562 3103
imp 3104 91
imp 3105 91
all 3106
imp 3107 91
imp 3108 91
all 3109
imp 3110 91
imp 3111 91
all 3112
imp 3113 91
= 1285 268
imp 3115 91
all 3116
imp 3117 91
= 127 5
imp 3119 91
* 1284 137
s 3121
= 7 3122
imp 3123 91
all 3124
imp 3125 91
* 1 3122
+ 3127 5
= 398 3128
imp 3129 91
all 3130
imp 3131 91
imp 3132 91
imp 3126 3133
imp 3134 91
* 114 137
s 3136
= 7 3137
imp 3138 91
all 3139
imp 3140 91
* 1 3137
+ 3142 5
= 398 3143
imp 3144 91
all 3145
imp 3146 91
imp 3147 91
imp 3141 3148
imp 3149 91
imp 3150 91
imp 3135 3151
imp 3152 91
imp 3153 91
imp 3120 3154
imp 3155 91
imp 3156 91
imp 1297 3157
imp 3158 91
imp 3159 91
imp 3118 3160
imp 3161 91
imp 3162 91
all 3163
imp 3164 91
imp 3165 91
all 3166
imp 3167 91
spec 3112 17 2867
= 245 570
imp 3170 91
all 3171
imp 3172 91
= 88 17
imp 3174 91
= 7 581
imp 3176 91
all 3177
imp 3178 91
+ 586 5
= 137 3180
imp 3181 91
all 3182
imp 3183 91
imp 3184 91
imp 3179 3185
imp 3186 91
* 146 116
s 3188
= 7 3189
imp 3190 91
all 3191
imp 3192 91
* 1 3189
+ 3194 5
= 137 3195
imp 3196 91
all 3197
imp 3198 91
imp 3199 91
imp 3193 3200
imp 3201 91
imp 3202 91
imp 3187 3203
imp 3204 91
imp 3205 91
imp 3175 3206
imp 3207 91
imp 3208 91
imp 990 3209
imp 3210 91
imp 3211 91
imp 3173 3212
imp 3213 91
imp 3214 91
all 3215
imp 3216 91
spec 3166 5 2867
spec 3215 1 2867
mp 684 2867 2867
mp 688 2867 2867
mp 689 2867 2867
mp 170 2867 2867
mp 185 3223 2867
intro 3224
mp 692 3222 3225
intro 3226
mp 695 3221 3227
intro 3228
mp 698 3220 3229
intro 3230
mp 701 3219 3231
intro 3232
mp 3217 3218 3233
intro 3234
mp 3168 3169 3235
intro 3236
mp 3114 2867 3237
intro 3238
dne 3239
mp 37 2867 3240
intro 3241
mp 37 2867 2867
intro 3243
mp 689 3242 3244
intro 3245
dne 3246
intro 3247
intro 3248
intro 3249
intro 3250
gen 3251
gen 3252
gen 3253
mp 2936 3063 3254
mp 2905 2931 3255
mp 2899 2900 3256
intro 3257
dne 3258
mp 710 2867 3259
intro 3260
mp 710 2867 2867
intro 3262
mp 2895 3261 3263
intro 3264
dne 3265
intro 3266
intro 3267
intro 3268
gen 3269
gen 3270
gen 3271
gen 3272
gen 3273
gen 3274
gen 3275
gen 3276
gen 3277
gen 3278
gen 3279
gen 3280
mp 725 2894 3281
intro 3282
intro 2867
mp 203 3283 3284
intro 3285
s 1
= 3287 0
nz 1
law 3289
+ 5 3287
+ 5 0
= 3291 3292
+ 1 6
+ 1 0
= 3294 3295
= 6 0
imp 3296 3297
+ 1 114
= 3299 13
= 114 5
imp 3300 3301
all 3302
spec 46 3287 2867
spec 3303 0 3304
spec 3298 5 3305
+ 17 6
= 3307 1
+ 114 5
= 3309 1
+ 17 0
= 1 3311
add0 5
law 3313
refl 3292
law 3315
subst 3312 3292 5 3314 3316
subst 3310 5 3292 3317 2867
+ 51 13
= 1 3309
+ 51 5
+ 3321 1
+ 51 17
+ 3323 5
= 3324 1
+ 51 8
+ 51 18
= 3327 208
= 25 42
spec 15 5 2867
spec 3329 1 3330
refl 3326
law 3332
subst 3328 8 13 3331 3333
+ 3323 1
+ 51 25
= 3335 3336
= 3322 3326
all 3338
spec 23 51 2867
spec 3339 5 3340
spec 3337 1 3341
subst 3325 3326 3319 3334 3342
= 3309 13
= 114 1
+ 5 51
spec 3329 51 3330
+ 17 51
= 1 3348
= 3348 1
s 3292
s 3311
= 3352 3287
refl 3351
law 3354
subst 3353 3292 5 3314 3355
addS 5 0
law 3357
subst 3350 3351 6 3356 3358
refl 3346
law 3360
subst 3349 3346 6 3359 3361
subst 3345 3346 3321 3347 3362
refl 7
law 3364
subst 3344 6 3321 3363 3365
subst 3310 3322 3319 3343 3366
subst 3320 7 3319 3367 3365
+ 5 208
+ 17 3321
= 3370 1
+ 17 208
= 3372 3336
+ 88 8
+ 5 89
= 3374 3375
all 3376
spec 34 5 2867
spec 3377 51 3378
spec 3373 1 3379
subst 3371 3326 3319 3334 3380
= 3307 25
= 6 1
+ 1 51
spec 15 1 2867
spec 14 51 3385
= 1 3346
= 3346 1
s 3295
= 3351 3287
add0 1
law 3391
refl 3389
law 3393
subst 3390 3295 1 3392 3394
addS 1 0
law 3396
subst 3388 3389 3287 3395 3397
refl 3384
law 3399
subst 3387 3384 3287 3398 3400
subst 3383 3384 208 3386 3401
refl 3291
law 3403
subst 3382 3287 208 3402 3404
subst 3308 3369 3319 3381 3405
subst 3308 3319 7 3368 3406
subst 3308 7 3292 3318 3407
mp 3293 3306 3408
mp 3288 3290 3409
mp 91 2867 3410
intro 3411
gen 3412
mp 110 2867 3413
intro 3414
dne 3415
intro 3416
gen 3417
mp 113 3286 3418
intro 3419
= 2901 17
imp 3421 91
all 3422
imp 3423 91
= 2906 88
imp 3425 91
all 3426
imp 3427 91
+ 127 8
= 3429 17
spec 3426 8 2867
+ 116 18
= 3432 1
= 1 88
+ 127 5
= 1 3435
refl 89
law 3437
subst 3436 89 17 2867 3438
refl 17
law 3440
subst 3434 17 89 3439 3441
= 3432 13
= 1 127
+ 116 17
= 1 3445
refl 3435
law 3447
subst 3446 3435 88 2867 3448
refl 88
law 3450
subst 3444 88 3435 3449 3451
+ 5 127
+ 1 3453
+ 3435 1
+ 3445 5
= 1 3456
= 3456 1
+ 3453 1
+ 17 116
+ 3460 5
= 3461 1
+ 1 127
+ 5 3463
spec 3377 1 3378
spec 32 127 3465
+ 5 2901
+ 116 5
+ 17 3468
= 3469 25
+ 1 116
= 2906 3471
spec 15 127 2867
spec 3472 1 3473
refl 3467
law 3475
subst 3470 2901 3463 3474 3476
+ 3460 1
+ 17 2906
= 3478 3479
+ 88 5
+ 3481 1
= 3482 3374
all 3483
spec 23 5 2867
spec 3484 127 3485
spec 3480 1 3486
subst 3462 3467 3464 3477 3487
subst 3462 3464 3454 3466 3488
= 3456 13
spec 3472 5 3473
refl 3455
law 3492
subst 3490 3435 3453 3491 3493
subst 3458 3459 3454 3489 3494
subst 3457 3455 3454 3495 3493
+ 127 13
+ 5 17
+ 116 3498
= 3499 1
+ 1 3435
+ 5 3445
= 3502 8
refl 3501
law 3504
subst 3503 3435 3453 3491 3505
+ 116 8
+ 5 2906
= 3507 3508
+ 137 8
+ 5 2967
= 3510 3511
all 3512
spec 34 127 2867
spec 3513 1 3514
spec 3509 5 3515
subst 3500 3501 3454 3506 3516
= 3432 2906
refl 3429
law 3519
subst 3518 8 13 3331 3520
subst 3433 3497 3454 3517 3521
subst 3433 3454 3455 3496 3522
subst 3443 3435 88 3452 3523
subst 3433 89 17 3442 3524
mp 3430 3431 3525
intro 3526
mp 3428 2867 3527
intro 3528
gen 3529
mp 93 2867 3530
intro 3531
dne 3532
mp 3424 2867 3533
intro 3534
gen 3535
mp 93 2867 3536
intro 3537
dne 3538
intro 3539
intro 3540
gen 3541
gen 3542
gen 3543
mp 107 3420 3544
intro 3545
* 69 3287
* 5 3287
* 17 3548
= 3547 3549
imp 84 3550
all 3551
* 59 0
* 1 0
* 5 3554
= 3553 3555
ind 84
* 69 0
= 3558 1
= 0 1
* 5 0
* 17 0
= 3562 70
= 1 3561
mul0 1
law 3565
refl 3554
law 3567
subst 3564 3554 0 3566 3568
refl 3561
law 3570
subst 3563 0 3554 3569 3571
= 1 3562
mul0 5
law 3574
subst 3573 3561 0 3575 3571
subst 3560 3561 3555 3572 3576
mul0 59
law 3578
subst 3559 0 3555 3577 3579
mp 3556 3557 3580
* 88 17
* 3582 6
= 3583 1
+ 82 69
* 3582 5
+ 3586 3582
= 3587 1
+ 83 69
* 88 69
+ 3590 3582
= 3591 1
+ 59 5
* 17 3593
+ 69 17
* 88 3595
* 88 1
= 3596 3597
* 17 6
= 1 3599
mulS 5 1
law 3601
refl 3548
law 3603
subst 3600 3548 3593 3602 3604
refl 3594
law 3606
subst 3598 3593 3548 3605 3607
= 1 3596
+ 69 1
* 88 3610
+ 3590 3597
= 3611 3612
* 127 8
* 127 5
* 127 1
+ 3615 3616
= 3614 3617
all 3618
spec 74 17 2867
spec 3619 59 3620
spec 3613 5 3621
subst 3609 3594 3589 3622 3607
subst 3592 3594 3549 3608 3623
+ 1 3582
= 3587 3625
refl 3585
law 3627
subst 3626 82 83 2867 3628
subst 3588 3589 3549 3624 3629
mulS 69 1
law 3631
subst 3584 3585 3549 3630 3632
intro 3633
gen 3634
mp 3552 3581 3635
gen 3636
gen 3637
mp 87 3546 3638
intro 3639
+ 88 17
* 3641 5
= 3642 1
* 1 18
* 5 3641
= 3645 1
* 1 17
+ 3647 64
* 5 88
* 5 17
+ 3649 3650
= 3651 1
+ 70 64
+ 469 3650
+ 469 1
= 3654 3655
spec 66 1 2867
spec 65 5 3657
refl 3653
law 3659
subst 3656 64 59 3658 3660
+ 1 3650
= 3651 3662
spec 65 17 3657
refl 3648
law 3665
subst 3663 3647 70 3664 3666
subst 3652 3653 77 3661 3667
* 5 89
+ 3649 59
= 3669 3670
spec 74 1 2867
spec 73 17 3672
spec 3671 5 3673
subst 3646 3648 77 3668 3674
* 3641 1
* 1 3641
= 3676 3677
spec 66 18 2867
spec 3678 1 3679
subst 3643 3644 77 3675 3680
gen 3681
gen 3682
gen 3683
mp 81 3640 3684
intro 3685
* 17 3291
* 17 3287
+ 69 3688
= 3687 3689
imp 72 3690
all 3691
* 5 3295
+ 59 3561
= 3693 3694
ind 72
* 17 3292
= 3697 1
= 69 1
+ 59 0
+ 69 0
= 3701 3610
refl 3700
law 3703
subst 3702 0 3561 3576 3704
= 1 3701
add0 59
law 3707
subst 3706 3700 59 3708 3704
subst 3699 3700 3694 3705 3709
= 3697 70
refl 3693
law 3712
subst 3711 3295 1 3392 3713
subst 3698 59 3694 3710 3714
mp 3695 3696 3715
* 88 3307
= 3717 1
* 17 9
* 88 496
= 3720 1
+ 68 17
* 88 18
+ 3723 88
= 3724 1
+ 71 17
+ 3582 469
+ 3727 88
= 3728 1
+ 70 17
+ 69 3730
+ 469 88
+ 3582 3732
+ 3582 1
= 3733 3734
* 88 6
= 1 3736
mulS 17 1
law 3738
refl 3688
law 3740
subst 3737 3688 3730 3739 3741
refl 3731
law 3743
subst 3735 3730 3688 3742 3744
+ 3727 1
+ 3582 3655
= 3746 3747
* 127 88
+ 3749 5
+ 3750 1
+ 3749 8
= 3751 3752
all 3753
spec 23 69 2867
spec 3754 70 3755
spec 3748 17 3756
subst 3729 3731 3689 3745 3757
+ 1 88
= 3724 3759
refl 3722
law 3761
subst 3760 68 71 2867 3762
subst 3725 3726 3689 3758 3763
mulS 17 8
law 3765
subst 3721 3722 3689 3764 3766
= 3717 3597
addS 5 1
law 3769
refl 3687
law 3771
subst 3768 3291 9 3770 3772
subst 3718 3719 3689 3767 3773
intro 3774
gen 3775
mp 3692 3716 3776
gen 3777
gen 3778
mp 75 3686 3779
intro 3780
* 3287 5
= 3548 3782
imp 65 3783
all 3784
= 3554 48
ind 65
= 3561 1
* 0 5
= 1 3789
spec 49 1 2867
refl 48
law 3792
subst 3790 48 0 3791 3793
subst 3788 0 48 3794 3566
mp 3786 3787 3795
= 3599 1
= 3595 1
+ 64 5
* 6 17
= 1 3800
spec 62 1 2867
spec 61 5 3802
refl 3782
law 3804
subst 3801 3782 3799 3803 3805
= 3595 42
refl 3593
law 3808
subst 3807 59 64 2867 3809
subst 3798 3799 3782 3806 3810
subst 3797 3593 3782 3811 3602
intro 3812
gen 3813
mp 3785 3796 3814
gen 3815
mp 67 3781 3816
intro 3817
* 6 3287
+ 3548 3287
= 3819 3820
imp 61 3821
all 3822
* 3287 0
+ 3554 0
= 3824 3825
ind 61
* 6 0
= 3828 1
+ 3561 0
= 1 3830
add0 3554
law 3832
refl 3825
law 3834
subst 3831 3825 3554 3833 3835
subst 3560 3554 3825 3836 3569
mul0 3287
law 3838
subst 3829 0 3825 3837 3839
mp 3826 3827 3840
* 114 6
= 3842 1
+ 58 6
* 114 5
+ 3845 114
= 3846 1
+ 60 6
+ 69 5
+ 3849 114
= 3850 1
+ 60 5
s 3852
+ 3849 17
s 3854
= 3855 1
+ 3593 1
s 3857
+ 3595 5
s 3859
= 3860 1
+ 3593 3287
+ 3595 6
= 3863 3294
refl 3862
law 3865
subst 3864 3593 3548 3605 3866
= 1 3863
addS 3593 1
law 3869
subst 3868 3862 3858 3870 3866
subst 3861 3862 3820 3867 3871
= 3855 3287
+ 3849 1
+ 3610 5
= 3874 3875
+ 3582 5
+ 3877 1
+ 3734 5
= 3878 3879
all 3880
spec 29 59 2867
spec 3881 1 3882
spec 3876 5 3883
refl 3853
law 3885
subst 3873 3852 3857 3884 3886
subst 3856 3858 3820 3872 3887
addS 60 5
law 3889
subst 3851 3853 3820 3888 3890
= 3846 3299
refl 3844
law 3893
subst 3892 58 60 2867 3894
subst 3847 3848 3820 3891 3895
mulS 6 1
law 3897
subst 3843 3844 3820 3896 3898
intro 3899
gen 3900
mp 3823 3841 3901
gen 3902
mp 63 3818 3903
intro 3904
* 51 3287
= 3906 3287
imp 56 3907
all 3908
* 51 0
= 3910 0
ind 56
mul0 51
law 3913
mp 3911 3912 3914
* 51 6
= 3916 1
+ 55 51
+ 348 51
= 3919 1
+ 55 0
s 3921
+ 348 0
s 3923
= 3924 1
s 55
= 349 3287
refl 3926
law 3928
subst 3927 55 1 2867 3929
= 3924 3287
add0 55
law 3932
refl 3922
law 3934
subst 3931 3921 55 3933 3935
subst 3925 3926 3287 3930 3936
addS 55 0
law 3938
subst 3920 3922 3287 3937 3939
mulS 51 1
law 3941
subst 3917 3918 3287 3940 3942
intro 3943
gen 3944
mp 3909 3915 3945
mp 57 3905 3946
intro 3947
* 5 51
= 3949 1
+ 3554 1
+ 3561 5
= 3952 1
spec 3 1 2867
= 3952 13
refl 3951
law 3956
subst 3955 3554 0 3566 3957
subst 3953 2 1 3954 3958
mulS 1 0
law 3960
subst 3950 3951 1 3959 3961
gen 3962
mp 54 3948 3963
intro 3964
* 0 3287
= 3966 0
imp 49 3967
all 3968
* 0 0
= 3970 0
ind 49
mul0 0
law 3973
mp 3971 3972 3974
* 0 6
= 3976 1
+ 48 0
+ 3789 0
= 3979 1
add0 48
law 3981
subst 3980 48 0 2867 3982
mulS 0 1
law 3984
subst 3977 3978 0 3983 3985
intro 3986
gen 3987
mp 3969 3975 3988
mp 50 3965 3989
intro 3990
= 89 25
imp 3992 3174
= 2901 8
imp 3994 3119
all 3995
spec 40 17 2867
spec 3996 5 3997
spec 3993 1 3998
= 3481 1
+ 5 88
= 4001 1
spec 14 5 3385
subst 4002 13 8 4003 2867
= 89 3759
spec 15 17 2867
spec 4005 1 4006
subst 4000 42 8 4004 4007
mp 36 3999 4008
intro 4009
gen 4010
gen 4011
gen 4012
mp 47 3991 4013
intro 4014
+ 17 3287
= 4016 3291
imp 4017 37
imp 38 4018
all 4019
= 3292 3295
= 5 1
imp 4021 4022
ind 38
= 17 1
= 3311 1
subst 4026 3295 1 3392 2867
subst 4025 3292 1 4027 3317
intro 4028
mp 4023 4024 4029
s 25
= 4031 9
inj 25 8
law 4033
s 3481
= 4035 1
+ 88 6
= 4037 1
subst 4038 3291 9 3770 2867
= 1 4037
addS 17 1
law 4041
refl 4016
law 4043
subst 4040 4016 4031 4042 4044
subst 4036 4016 9 4039 4045
mp 4032 4034 4046
mp 36 2867 4047
intro 4048
intro 4049
gen 4050
mp 4020 4030 4051
gen 4052
gen 4053
mp 41 4015 4054
intro 4055
+ 88 18
= 4057 1
+ 3641 5
= 4059 1
+ 3498 1
+ 17 88
+ 4062 1
+ 17 89
= 4063 4064
spec 3484 17 3485
spec 4065 1 4066
= 4059 13
spec 4005 5 4006
refl 19
law 4070
subst 4068 18 3498 4069 4071
subst 4060 4061 31 4067 4072
= 1 4059
+ 3641 1
+ 88 25
= 4075 4076
= 3455 3429
all 4078
spec 23 17 2867
spec 4079 5 4080
spec 4077 1 4081
subst 4074 19 20 4082 4071
subst 4058 19 31 4073 4083
gen 4084
gen 4085
gen 4086
mp 35 4056 4087
intro 4088
+ 17 13
+ 3481 17
= 1 4091
spec 4079 1 4080
spec 3483 5 4093
refl 26
law 4095
subst 4092 26 4090 4094 4096
= 4057 89
refl 20
law 4099
subst 4098 8 13 3331 4100
subst 4058 4090 26 4097 4101
subst 4060 20 26 4102 4082
gen 4103
gen 4104
gen 4105
mp 30 4089 4106
intro 4107
+ 18 3287
+ 17 3291
= 4109 4110
imp 21 4111
all 4112
+ 8 0
+ 5 3295
= 4114 4115
ind 21
+ 18 0
= 4118 1
= 18 25
= 1 3292
refl 3295
law 4122
subst 4121 3295 1 3392 4123
refl 8
law 4125
subst 4120 1 3295 4124 4126
add0 8
law 4128
subst 4119 8 4115 4127 4129
mp 4116 4117 4130
+ 3641 6
= 4132 1
s 19
s 4059
= 4135 1
s 20
s 4057
= 4138 1
+ 17 9
+ 88 496
= 4141 89
= 1 3307
subst 4143 3291 9 3770 3404
refl 4140
law 4145
subst 4142 9 3291 4144 4146
= 1 4141
addS 17 8
law 4149
subst 4148 4140 4137 4150 4146
subst 4139 4140 4110 4147 4151
= 4135 3287
refl 4134
law 4154
subst 4153 19 20 2867 4155
subst 4136 4137 4110 4152 4156
addS 18 1
law 4158
subst 4133 4134 4110 4157 4159
intro 4160
gen 4161
mp 4113 4131 4162
gen 4163
gen 4164
mp 24 4108 4165
intro 4166
+ 3287 5
= 3291 4168
imp 14 4169
all 4170
= 3295 2
ind 14
= 3292 1
+ 0 5
= 1 4175
refl 2
law 4177
subst 4176 2 1 3954 4178
subst 4174 1 2 4179 3392
mp 4172 4173 4180
= 496 1
s 13
+ 6 17
= 1 4184
spec 11 1 2867
spec 10 5 4186
refl 4168
law 4188
subst 4185 4168 4183 4187 4189
= 496 3287
refl 9
law 4192
subst 4191 8 13 2867 4193
subst 4182 4183 4168 4190 4194
subst 3308 9 4168 4195 3770
intro 4196
gen 4197
mp 4171 4181 4198
gen 4199
mp 16 4167 4200
intro 4201
+ 6 3287
s 3291
= 4203 4204
imp 10 4205
all 4206
+ 3287 0
= 4208 3389
ind 10
+ 6 0
= 4211 1
= 6 3287
refl 3287
law 4214
subst 4213 1 3295 4124 4215
add0 3287
law 4217
subst 4212 3287 3389 4216 4218
mp 4209 4210 4219
+ 114 6
= 4221 1
s 7
s 3309
= 4224 1
s 9
s 496
= 4227 3287
refl 4226
law 4229
subst 4228 9 3291 4144 4230
= 4224 3287
refl 4223
law 4233
subst 4232 7 9 2867 4234
subst 4225 4226 4204 4231 4235
addS 6 1
law 4237
subst 4222 4223 4204 4236 4238
intro 4239
gen 4240
mp 4207 4220 4241
gen 4242
mp 12 4202 4243
intro 4244
+ 0 3287
= 4246 3287
imp 3 4247
all 4248
+ 0 0
= 4250 0
ind 3
add0 0
law 4253
mp 4251 4252 4254
+ 0 6
= 4256 1
s 2
s 4175
= 4259 3287
refl 4258
law 4261
subst 4260 2 1 2867 4262
addS 0 1
law 4264
subst 4257 4258 3287 4263 4265
intro 4266
gen 4267
mp 4249 4255 4268
mp 4 4245 4269"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n9) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n22 : Nat, ((n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) → False)) → False) → (((∀ n26 : Nat, ((n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ n7)) → False)) → False) → ((n25 = (((Nat.succ n7) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n24 : Nat, ((n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n5) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) → False)) → False) → (((∀ n33 : Nat, ((n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) → False)) → False) → (((∀ n33 : Nat, ((n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n33 : Nat, ((n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)) → False)) → False) → False)) → False) → ((((((((∀ n33 : Nat, (((n31 + n33) = n7) → False)) → False) → ((n31 + n32) = n7)) → ((((∀ n33 : Nat, (((n7 + n33) = n31) → False)) → False) → (n32 = 0)) → False)) → False) → ((n28 = ((n29 * n31) + (n30 * n32))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n29 : Nat, ((n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n22) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19))) → False)) → False) → (((∀ n26 : Nat, ((n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7))) → False)) → False) → ((n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((n12 = n13) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n9)) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n12) + n22) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n22 : Nat, (n16 = ((n22 * (Nat.succ ((Nat.succ n5) * n17))) + n12)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n22) * n15))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ n22) * n17))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n17)))) ∧ (∃ n26 : Nat, (n16 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n17))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ n7))) ∧ (n25 = (((Nat.succ n7) * n24) + n23))))))))))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n24 : Nat, (n18 = ((n24 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n5) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n5) * n25))) + n23)))) ∧ (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n5)) → (∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1)))) ∧ (∃ n33 : Nat, (n0 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n1))) + n29)))) ∧ (((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3)))) ∧ (∃ n33 : Nat, (n2 = ((n33 * (Nat.succ ((Nat.succ ((n22 * n5) + n26)) * n3))) + n30)))) ∧ (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n33 : Nat, (n14 = ((n33 * (Nat.succ ((Nat.succ n26) * n15))) + n31)))) ∧ ((((∃ n33 : Nat, ((n31 + n33) = n7)) → ((n31 + n32) = n7)) ∧ ((∃ n33 : Nat, ((n7 + n33) = n31)) → (n32 = 0))) ∧ (n28 = ((n29 * n31) + (n30 * n32))))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ (n27 + n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n29 : Nat, (n24 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 + n28))))))))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ 0) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + 0)))) ∧ (((∃ n22 : Nat, (((Nat.succ n13) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n13)))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n22) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n22) * n19)))) ∧ (∃ n26 : Nat, (n18 = ((n26 * (Nat.succ ((Nat.succ n22) * n19))) + n23)))) → (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ n22) * n21))) + n24)))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((n5 * n6) * n7)))) ∧ (n25 = (((Nat.succ ((n5 * n6) * n7)) * n24) + n23)))))))))))))))))))))))))))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n8)) ∧ ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) ∧ (((n12 = n13) → False) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) ∧ ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)))))))))))))))))))))))))) :=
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
