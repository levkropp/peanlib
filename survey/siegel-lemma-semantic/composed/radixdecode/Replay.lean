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
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
s 40
* 101 4
s 102
= 3 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 0
= 91 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
+ 5 2
v n12
= 117 118
imp 119 10
all 120
imp 121 10
v n10
* 5 123
s 124
= 3 125
imp 126 10
all 127
imp 128 10
v n11
* 2 125
+ 131 0
= 130 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 129 137
imp 138 10
* 5 40
s 140
= 25 141
imp 142 10
all 143
imp 144 10
v n9
* 2 141
+ 147 14
= 146 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 145 153
imp 154 10
s 5
* 156 40
s 157
= 32 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 6
= 146 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
v n13
= 3 172
imp 173 10
all 174
imp 175 10
* 118 6
+ 177 14
= 2 178
imp 179 10
imp 176 180
imp 181 10
imp 171 182
imp 155 183
imp 139 184
imp 122 185
all 186
all 187
all 188
all 189
imp 190 10
imp 116 191
imp 192 10
imp 193 10
imp 100 194
imp 195 10
* 101 26
s 197
= 25 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 14
= 33 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
= 25 146
imp 212 10
all 213
imp 214 10
* 40 14
+ 216 6
= 2 217
* 83 6
s 219
= 84 220
imp 221 10
all 222
imp 223 10
* 2 220
+ 225 82
= 14 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 224 231
imp 232 10
s 123
s 234
* 235 6
s 236
= 3 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 0
= 14 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
v n14
s 251
= 117 252
imp 253 10
all 254
imp 255 10
* 5 118
s 257
= 3 258
imp 259 10
all 260
imp 261 10
* 2 258
+ 263 0
= 172 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 262 269
imp 270 10
* 5 91
s 272
= 25 273
imp 274 10
all 275
imp 276 10
* 2 273
+ 278 14
= 26 279
imp 280 10
all 281
imp 282 10
imp 283 10
imp 277 284
imp 285 10
* 156 91
s 287
= 32 288
imp 289 10
all 290
imp 291 10
* 2 288
+ 293 6
= 26 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
v n15
= 3 302
imp 303 10
all 304
imp 305 10
* 251 6
+ 307 14
= 2 308
imp 309 10
imp 306 310
imp 311 10
imp 301 312
imp 286 313
imp 271 314
imp 256 315
all 316
all 317
all 318
all 319
imp 320 10
imp 250 321
imp 322 10
imp 323 10
imp 233 324
imp 325 10
imp 326 10
all 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 218 332
imp 215 333
imp 211 334
imp 196 335
all 336
all 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
* 83 14
s 346
= 84 347
imp 348 10
all 349
imp 350 10
* 2 347
+ 352 82
= 0 353
imp 354 10
all 355
imp 356 10
imp 357 10
imp 351 358
imp 359 10
* 101 14
s 361
= 32 362
imp 363 10
all 364
imp 365 10
* 2 362
+ 367 6
= 0 368
imp 369 10
all 370
imp 371 10
imp 372 10
imp 366 373
imp 374 10
* 5 26
s 376
= 25 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 14
= 33 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
* 156 26
s 391
= 32 392
imp 393 10
all 394
imp 395 10
* 2 392
+ 397 6
= 33 398
imp 399 10
all 400
imp 401 10
imp 402 10
imp 396 403
imp 404 10
imp 405 182
imp 390 406
imp 139 407
imp 122 408
all 409
all 410
all 411
all 412
imp 413 10
imp 375 414
imp 415 10
imp 416 10
imp 360 417
imp 418 10
= 25 123
imp 420 10
all 421
imp 422 10
* 24 40
s 424
= 32 425
imp 426 10
all 427
imp 428 10
* 2 425
+ 430 6
= 146 431
imp 432 10
all 433
imp 434 10
imp 435 10
imp 429 436
imp 437 10
* 24 26
s 439
= 32 440
imp 441 10
all 442
imp 443 10
* 2 440
+ 445 6
= 33 446
imp 447 10
all 448
imp 449 10
imp 450 10
imp 444 451
imp 452 10
imp 438 453
imp 423 454
all 455
all 456
= 3 141
imp 458 10
all 459
imp 460 10
+ 147 0
= 146 462
imp 463 10
all 464
imp 465 10
imp 466 10
imp 461 467
imp 468 10
imp 469 407
imp 122 470
all 471
all 472
all 473
all 474
imp 475 10
imp 375 476
imp 477 10
imp 478 10
imp 360 479
imp 480 10
imp 457 481
imp 419 482
all 483
all 484
all 485
all 486
all 487
all 488
all 489
all 490
all 491
= 84 6
imp 493 10
all 494
imp 495 10
s 83
+ 497 2
= 498 220
imp 499 10
all 500
imp 501 10
+ 225 83
= 14 503
imp 504 10
all 505
imp 506 10
imp 507 10
imp 502 508
imp 509 10
= 25 33
imp 511 10
all 512
imp 513 10
* 6 40
s 515
+ 516 2
s 24
* 518 0
s 519
= 517 520
imp 521 10
all 522
imp 523 10
* 2 520
+ 525 515
= 4 526
imp 527 10
all 528
imp 529 10
imp 530 10
imp 524 531
imp 532 10
imp 64 533
imp 514 534
all 535
all 536
s 91
* 538 6
s 539
= 117 540
imp 541 10
all 542
imp 543 10
* 2 540
+ 545 4
= 14 546
imp 547 10
all 548
imp 549 10
imp 550 10
imp 544 551
imp 552 10
imp 553 10
imp 537 554
imp 555 10
imp 556 10
imp 510 557
imp 558 10
imp 559 10
all 560
imp 561 10
imp 562 10
all 563
imp 564 10
= 32 14
imp 566 10
all 567
imp 568 10
+ 538 2
s 33
* 571 6
s 572
= 570 573
imp 574 10
all 575
imp 576 10
* 2 573
+ 578 91
= 14 579
imp 580 10
all 581
imp 582 10
imp 583 10
imp 577 584
imp 585 10
= 117 130
imp 587 10
all 588
imp 589 10
* 5 33
s 591
= 3 592
imp 593 10
all 594
imp 595 10
* 2 592
+ 597 0
= 40 598
imp 599 10
all 600
imp 601 10
imp 602 10
imp 596 603
imp 604 10
= 3 118
imp 606 10
all 607
imp 608 10
* 130 6
+ 610 14
= 2 611
imp 612 10
imp 609 613
imp 614 10
imp 301 615
imp 286 616
imp 605 617
imp 590 618
all 619
all 620
all 621
all 622
imp 623 10
imp 586 624
imp 625 10
imp 626 10
imp 233 627
imp 628 10
imp 629 10
all 630
imp 631 10
imp 632 10
all 633
imp 634 10
imp 635 10
all 636
imp 637 10
imp 638 10
all 639
imp 640 10
imp 569 641
imp 565 642
all 643
all 644
all 645
imp 496 646
all 647
imp 492 648
imp 345 649
imp 81 650"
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
imp 160 95
all 203
all 204
= 7 17
imp 206 76
all 207
imp 208 76
imp 187 209
all 210
all 211
s 114
+ 213 1
v n5
s 215
= 214 216
imp 217 76
all 218
imp 219 76
* 213 5
+ 221 99
= 222 215
* 213 1
+ 224 17
= 225 215
imp 226 191
imp 223 227
imp 220 228
all 229
all 230
all 231
all 232
all 233
all 234
s 99
= 156 236
imp 237 76
all 238
imp 239 76
* 236 1
+ 241 17
= 242 114
imp 243 76
all 244
imp 245 76
imp 246 76
imp 240 247
imp 248 76
= 7 236
imp 250 76
all 251
imp 252 76
+ 241 5
= 254 114
imp 255 76
all 256
imp 257 76
imp 258 76
imp 253 259
imp 260 76
imp 261 91
imp 249 262
all 263
all 264
all 265
all 266
* 155 99
s 268
= 7 269
imp 270 76
all 271
imp 272 76
* 1 269
+ 274 5
= 114 275
imp 276 76
all 277
imp 278 76
imp 279 76
imp 273 280
imp 281 76
* 269 1
+ 283 5
= 284 114
imp 285 76
all 286
imp 287 76
imp 288 76
imp 273 289
imp 290 76
imp 282 291
all 292
all 293
all 294
all 295
* 236 114
s 297
= 156 298
imp 299 76
all 300
imp 301 76
* 1 298
+ 303 17
= 215 304
imp 305 76
all 306
imp 307 76
imp 308 76
imp 302 309
imp 310 76
= 7 298
imp 312 76
all 313
imp 314 76
+ 303 5
= 215 316
imp 317 76
all 318
imp 319 76
imp 320 76
imp 315 321
imp 322 76
imp 323 91
imp 311 324
all 325
all 326
all 327
all 328
all 329
s 0
s 331
+ 332 1
* 331 5
s 334
= 333 335
imp 336 76
all 337
imp 338 76
* 1 335
+ 340 331
= 17 341
imp 342 76
all 343
imp 344 76
imp 345 76
imp 339 346
imp 347 76
= 156 0
imp 349 76
all 350
imp 351 76
v n6
* 5 353
s 354
+ 355 1
s 155
* 357 99
s 358
= 356 359
imp 360 76
all 361
imp 362 76
* 1 359
+ 364 354
= 114 365
imp 366 76
all 367
imp 368 76
imp 369 76
imp 363 370
imp 371 76
imp 282 372
imp 352 373
all 374
all 375
+ 236 1
= 377 335
imp 378 76
all 379
imp 380 76
+ 340 99
= 17 382
imp 383 76
all 384
imp 385 76
imp 386 76
imp 381 387
imp 388 76
imp 389 76
imp 376 390
imp 391 76
imp 392 76
imp 348 393
imp 394 76
imp 395 76
all 396
imp 397 76
imp 398 76
all 399
imp 400 76
= 1 331
imp 401 402
all 403
all 404
+ 331 1
= 406 6
imp 407 76
all 408
imp 409 76
all 410
= 254 17
imp 412 76
all 413
imp 414 76
imp 415 76
imp 253 416
imp 417 76
imp 418 76
all 419
imp 420 76
all 421
all 422
imp 291 282
all 424
all 425
all 426
all 427
imp 282 76
all 429
imp 430 76
all 431
all 432
all 433
s 353
= 156 435
imp 436 76
all 437
imp 438 76
v n7
* 5 440
s 441
+ 442 1
= 443 359
imp 444 76
all 445
imp 446 76
+ 364 441
= 114 448
imp 449 76
all 450
imp 451 76
imp 452 76
imp 447 453
imp 454 76
imp 282 455
imp 439 456
all 457
all 458
s 213
* 460 5
s 461
= 377 462
imp 463 76
all 464
imp 465 76
* 1 462
+ 467 99
= 17 468
imp 469 76
all 470
imp 471 76
imp 472 76
imp 466 473
imp 474 76
imp 475 76
imp 459 476
imp 477 76
imp 478 76
imp 348 479
imp 480 76
imp 481 76
all 482
imp 483 76
imp 484 76
all 485
imp 486 76
= 156 440
imp 488 76
all 489
imp 490 76
v n8
* 5 492
s 493
+ 494 1
= 495 359
imp 496 76
all 497
imp 498 76
+ 364 493
= 114 500
imp 501 76
all 502
imp 503 76
imp 504 76
imp 499 505
imp 506 76
imp 282 507
imp 491 508
all 509
all 510
* 216 5
s 512
= 377 513
imp 514 76
all 515
imp 516 76
* 1 513
+ 518 99
= 17 519
imp 520 76
all 521
imp 522 76
imp 523 76
imp 517 524
imp 525 76
imp 526 76
imp 511 527
imp 528 76
imp 529 76
imp 348 530
imp 531 76
imp 532 76
all 533
imp 534 76
imp 535 76
all 536
imp 537 76
* 1 99
= 5 539
imp 540 76
imp 538 541
imp 542 76
imp 543 76
all 544
imp 545 76
imp 487 546
all 547
all 548
all 549
= 406 5
imp 551 76
all 552
imp 553 76
imp 554 184
all 555
= 7 99
imp 557 76
all 558
imp 559 76
+ 62 1
= 561 99
imp 562 76
imp 560 563
imp 564 76
imp 565 76
all 566
imp 567 76
imp 568 76
all 569
imp 570 76
imp 554 571
all 572
all 573
= 17 0
= 5 0
imp 575 576
= 406 99
imp 578 76
all 579
imp 580 76
= 7 114
imp 582 76
all 583
imp 584 76
* 99 17
+ 586 1
= 587 114
imp 588 76
imp 585 589
imp 590 76
imp 591 76
all 592
imp 593 76
imp 581 594
imp 595 76
imp 577 596
imp 597 76
imp 565 598
all 599
all 600
all 601
all 602
imp 576 178
= 406 17
imp 605 76
all 606
imp 607 76
imp 608 568
imp 609 76
imp 604 610
imp 611 76
imp 612 76
all 613
imp 614 76
all 615
all 616
s 221
= 377 618
imp 619 76
all 620
imp 621 76
* 1 618
+ 623 99
= 17 624
imp 625 76
all 626
imp 627 76
imp 628 76
imp 622 629
imp 630 76
= 156 353
imp 632 76
all 633
imp 634 76
* 155 440
s 636
= 7 637
imp 638 76
all 639
imp 640 76
* 1 637
+ 642 5
= 492 643
imp 644 76
all 645
imp 646 76
imp 647 76
imp 641 648
imp 649 76
imp 650 282
imp 635 651
all 652
all 653
imp 654 76
imp 631 655
imp 656 76
imp 657 76
all 658
imp 659 76
imp 660 76
all 661
imp 662 76
all 663
all 664
all 665
all 666
imp 667 663
all 668
all 669
all 670
all 671
* 331 114
s 673
= 406 674
imp 675 76
all 676
imp 677 76
* 1 674
+ 679 0
= 215 680
imp 681 76
all 682
imp 683 76
imp 684 76
imp 678 685
imp 686 76
s 492
* 688 114
s 689
= 377 690
imp 691 76
all 692
imp 693 76
* 1 690
+ 695 99
= 215 696
imp 697 76
all 698
imp 699 76
imp 700 76
imp 694 701
imp 702 76
v n12
= 214 704
imp 705 76
all 706
imp 707 76
v n10
* 213 709
s 710
= 377 711
imp 712 76
all 713
imp 714 76
v n11
* 1 711
+ 717 99
= 716 718
imp 719 76
all 720
imp 721 76
imp 722 76
imp 715 723
imp 724 76
* 213 492
s 726
= 156 727
imp 728 76
all 729
imp 730 76
v n9
* 1 727
+ 733 17
= 732 734
imp 735 76
all 736
imp 737 76
imp 738 76
imp 731 739
imp 740 76
* 460 492
s 742
= 7 743
imp 744 76
all 745
imp 746 76
* 1 743
+ 748 5
= 732 749
imp 750 76
all 751
imp 752 76
imp 753 76
imp 747 754
imp 755 76
v n13
= 377 757
imp 758 76
all 759
imp 760 76
* 704 5
+ 762 17
= 1 763
imp 764 76
imp 761 765
imp 766 76
imp 756 767
imp 741 768
imp 725 769
imp 708 770
all 771
all 772
all 773
all 774
imp 775 76
imp 703 776
imp 777 76
imp 778 76
imp 687 779
imp 780 76
* 688 353
s 782
= 156 783
imp 784 76
all 785
imp 786 76
* 1 783
+ 788 17
= 440 789
imp 790 76
all 791
imp 792 76
imp 793 76
imp 787 794
imp 795 76
= 156 732
imp 797 76
all 798
imp 799 76
* 492 17
+ 801 5
= 1 802
= 406 335
imp 804 76
all 805
imp 806 76
+ 340 0
= 17 808
imp 809 76
all 810
imp 811 76
imp 812 76
imp 807 813
imp 814 76
s 709
s 816
* 817 5
s 818
= 377 819
imp 820 76
all 821
imp 822 76
* 1 819
+ 824 99
= 17 825
imp 826 76
all 827
imp 828 76
imp 829 76
imp 823 830
imp 831 76
v n14
s 833
= 214 834
imp 835 76
all 836
imp 837 76
* 213 704
s 839
= 377 840
imp 841 76
all 842
imp 843 76
* 1 840
+ 845 99
= 757 846
imp 847 76
all 848
imp 849 76
imp 850 76
imp 844 851
imp 852 76
* 213 215
s 854
= 156 855
imp 856 76
all 857
imp 858 76
* 1 855
+ 860 17
= 353 861
imp 862 76
all 863
imp 864 76
imp 865 76
imp 859 866
imp 867 76
* 460 215
s 869
= 7 870
imp 871 76
all 872
imp 873 76
* 1 870
+ 875 5
= 353 876
imp 877 76
all 878
imp 879 76
imp 880 76
imp 874 881
imp 882 76
v n15
= 377 884
imp 885 76
all 886
imp 887 76
* 833 5
+ 889 17
= 1 890
imp 891 76
imp 888 892
imp 893 76
imp 883 894
imp 868 895
imp 853 896
imp 838 897
all 898
all 899
all 900
all 901
imp 902 76
imp 832 903
imp 904 76
imp 905 76
imp 815 906
imp 907 76
imp 908 76
all 909
imp 910 76
imp 911 76
all 912
imp 913 76
imp 803 914
imp 800 915
imp 796 916
imp 781 917
all 918
all 919
all 920
all 921
all 922
all 923
all 924
all 925
all 926
imp 927 918
all 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
all 936
* 331 17
s 938
= 406 939
imp 940 76
all 941
imp 942 76
* 1 939
+ 944 0
= 99 945
imp 946 76
all 947
imp 948 76
imp 949 76
imp 943 950
imp 951 76
* 688 17
s 953
= 7 954
imp 955 76
all 956
imp 957 76
* 1 954
+ 959 5
= 99 960
imp 961 76
all 962
imp 963 76
imp 964 76
imp 958 965
imp 966 76
* 213 353
s 968
= 156 969
imp 970 76
all 971
imp 972 76
* 1 969
+ 974 17
= 440 975
imp 976 76
all 977
imp 978 76
imp 979 76
imp 973 980
imp 981 76
* 460 353
s 983
= 7 984
imp 985 76
all 986
imp 987 76
* 1 984
+ 989 5
= 440 990
imp 991 76
all 992
imp 993 76
imp 994 76
imp 988 995
imp 996 76
imp 997 767
imp 982 998
imp 725 999
imp 708 1000
all 1001
all 1002
all 1003
all 1004
imp 1005 76
imp 967 1006
imp 1007 76
imp 1008 76
imp 952 1009
imp 1010 76
= 156 709
imp 1012 76
all 1013
imp 1014 76
* 155 492
s 1016
= 7 1017
imp 1018 76
all 1019
imp 1020 76
* 1 1017
+ 1022 5
= 732 1023
imp 1024 76
all 1025
imp 1026 76
imp 1027 76
imp 1021 1028
imp 1029 76
* 155 353
s 1031
= 7 1032
imp 1033 76
all 1034
imp 1035 76
* 1 1032
+ 1037 5
= 440 1038
imp 1039 76
all 1040
imp 1041 76
imp 1042 76
imp 1036 1043
imp 1044 76
imp 1030 1045
imp 1015 1046
all 1047
all 1048
= 377 727
imp 1050 76
all 1051
imp 1052 76
+ 733 99
= 732 1054
imp 1055 76
all 1056
imp 1057 76
imp 1058 76
imp 1053 1059
imp 1060 76
imp 1061 999
imp 708 1062
all 1063
all 1064
all 1065
all 1066
imp 1067 76
imp 967 1068
imp 1069 76
imp 1070 76
imp 952 1071
imp 1072 76
imp 1049 1073
imp 1011 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
imp 1084 1075
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
= 214 513
imp 1095 76
all 1096
imp 1097 76
+ 518 114
= 17 1099
imp 1100 76
all 1101
imp 1102 76
imp 1103 76
imp 1098 1104
imp 1105 76
imp 1106 76
imp 511 1107
imp 1108 76
imp 1109 76
imp 348 1110
imp 1111 76
imp 1112 76
all 1113
imp 1114 76
imp 1115 76
all 1116
imp 1117 76
+ 216 1
s 440
* 1120 5
s 1121
= 1119 1122
imp 1123 76
all 1124
imp 1125 76
* 1 1122
+ 1127 215
= 17 1128
imp 1129 76
all 1130
imp 1131 76
imp 1132 76
imp 1126 1133
imp 1134 76
= 214 716
imp 1136 76
all 1137
imp 1138 76
* 213 440
s 1140
= 377 1141
imp 1142 76
all 1143
imp 1144 76
* 1 1141
+ 1146 99
= 492 1147
imp 1148 76
all 1149
imp 1150 76
imp 1151 76
imp 1145 1152
imp 1153 76
= 377 704
imp 1155 76
all 1156
imp 1157 76
* 716 5
+ 1159 17
= 1 1160
imp 1161 76
imp 1158 1162
imp 1163 76
imp 883 1164
imp 868 1165
imp 1154 1166
imp 1139 1167
all 1168
all 1169
all 1170
all 1171
imp 1172 76
imp 1135 1173
imp 1174 76
imp 1175 76
imp 815 1176
imp 1177 76
imp 1178 76
all 1179
imp 1180 76
imp 1181 76
all 1182
imp 1183 76
imp 1184 76
all 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 209 1190
imp 1118 1191
all 1192
all 1193
all 1194
imp 554 1195
imp 1084 1196
imp 927 1197
imp 667 1198
all 1199
hyp
spec 1199 1 1201
mp 667 1202 1201
mp 927 1203 1201
mp 1084 1204 1201
gen 1205
intro 1206
intro 1207
intro 1208
intro 1209
= 156 1120
imp 1211 76
all 1212
imp 1213 76
imp 1214 508
all 1215
all 1216
s 216
* 1218 5
s 1219
= 214 1220
imp 1221 76
all 1222
imp 1223 76
* 1 1220
+ 1225 114
= 17 1226
imp 1227 76
all 1228
imp 1229 76
imp 1230 76
imp 1224 1231
imp 1232 76
imp 1233 76
imp 1217 1234
imp 1235 76
imp 1236 76
imp 348 1237
imp 1238 76
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
all 1243
imp 1244 76
s 1120
* 1246 5
s 1247
= 1119 1248
imp 1249 76
all 1250
imp 1251 76
* 1 1248
+ 1253 215
= 17 1254
imp 1255 76
all 1256
imp 1257 76
imp 1258 76
imp 1252 1259
imp 1260 76
s 716
= 214 1262
imp 1263 76
all 1264
imp 1265 76
imp 1266 1167
all 1267
all 1268
all 1269
all 1270
imp 1271 76
imp 1261 1272
imp 1273 76
imp 1274 76
imp 815 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
imp 1280 76
all 1281
imp 1282 76
imp 1283 76
all 1284
imp 1285 76
imp 1286 76
all 1287
imp 1288 76
imp 209 1289
imp 1245 1290
all 1291
all 1292
imp 1194 1293
all 1294
imp 352 456
all 1296
all 1297
= 214 335
imp 1299 76
all 1300
imp 1301 76
+ 340 114
= 17 1303
imp 1304 76
all 1305
imp 1306 76
imp 1307 76
imp 1302 1308
imp 1309 76
imp 1310 76
imp 1298 1311
imp 1312 76
imp 1313 76
imp 348 1314
imp 1315 76
imp 1316 76
all 1317
imp 1318 76
imp 1319 76
all 1320
imp 1321 76
= 1119 335
imp 1323 76
all 1324
imp 1325 76
+ 340 215
= 17 1327
imp 1328 76
all 1329
imp 1330 76
imp 1331 76
imp 1326 1332
imp 1333 76
= 214 0
imp 1335 76
all 1336
imp 1337 76
= 377 716
imp 1339 76
all 1340
imp 1341 76
* 709 5
+ 1343 17
= 1 1344
imp 1345 76
imp 1342 1346
imp 1347 76
imp 883 1348
imp 868 1349
imp 1154 1350
imp 1338 1351
all 1352
all 1353
all 1354
all 1355
imp 1356 76
imp 1334 1357
imp 1358 76
imp 1359 76
imp 815 1360
imp 1361 76
imp 1362 76
all 1363
imp 1364 76
imp 1365 76
all 1366
imp 1367 76
imp 1368 76
all 1369
imp 1370 76
imp 1371 76
all 1372
imp 1373 76
imp 209 1374
imp 1322 1375
all 1376
all 1377
ind 1194
= 0 1147
imp 1380 76
all 1381
imp 1382 76
imp 1383 76
imp 1145 1384
imp 1385 76
= 377 709
imp 1387 76
all 1388
imp 1389 76
* 732 5
+ 1391 17
= 1 1392
imp 1393 76
imp 1390 1394
imp 1395 76
imp 883 1396
imp 868 1397
imp 1386 1398
imp 1338 1399
all 1400
all 1401
all 1402
all 1403
imp 1404 76
imp 1310 1405
imp 1406 76
imp 1407 76
imp 815 1408
imp 1409 76
imp 1410 76
all 1411
imp 1412 76
imp 1413 76
all 1414
imp 1415 76
imp 1416 76
all 1417
imp 1418 76
spec 1372 0 1201
* 213 0
s 1421
= 377 1422
imp 1423 76
all 1424
imp 1425 76
* 1 1422
+ 1427 99
= 0 1428
imp 1429 76
all 1430
imp 1431 76
imp 1432 76
imp 1426 1433
imp 1434 76
= 377 732
imp 1436 76
all 1437
imp 1438 76
* 492 5
+ 1440 17
= 1 1441
imp 1442 76
imp 1439 1443
imp 1444 76
imp 883 1445
imp 868 1446
imp 1435 1447
imp 1338 1448
all 1449
all 1450
all 1451
all 1452
imp 1453 76
imp 389 1454
imp 1455 76
imp 1456 76
imp 815 1457
imp 1458 76
imp 1459 76
all 1460
imp 1461 76
imp 1462 76
all 1463
imp 1464 76
spec 1417 0 1201
= 0 808
imp 1467 76
all 1468
imp 1469 76
imp 1470 76
imp 807 1471
imp 1472 76
= 156 335
imp 1474 76
all 1475
imp 1476 76
+ 340 17
= 0 1478
imp 1479 76
all 1480
imp 1481 76
imp 1482 76
imp 1477 1483
imp 1484 76
= 0 861
imp 1486 76
all 1487
imp 1488 76
imp 1489 76
imp 859 1490
imp 1491 76
= 0 876
imp 1493 76
all 1494
imp 1495 76
imp 1496 76
imp 874 1497
imp 1498 76
= 377 492
imp 1500 76
all 1501
imp 1502 76
* 440 5
+ 1504 17
= 1 1505
imp 1506 76
imp 1503 1507
imp 1508 76
imp 1499 1509
imp 1492 1510
imp 1435 1511
imp 1338 1512
all 1513
all 1514
all 1515
all 1516
imp 1517 76
imp 1485 1518
imp 1519 76
imp 1520 76
imp 1473 1521
imp 1522 76
imp 1523 76
all 1524
imp 1525 76
spec 1463 0 1201
* 331 0
s 1528
= 406 1529
imp 1530 76
all 1531
imp 1532 76
* 1 1529
+ 1534 0
= 0 1535
imp 1536 76
all 1537
imp 1538 76
imp 1539 76
imp 1533 1540
imp 1541 76
= 7 1529
imp 1543 76
all 1544
imp 1545 76
+ 1534 5
= 0 1547
imp 1548 76
all 1549
imp 1550 76
imp 1551 76
imp 1546 1552
imp 1553 76
= 156 1422
imp 1555 76
all 1556
imp 1557 76
+ 1427 17
= 0 1559
imp 1560 76
all 1561
imp 1562 76
imp 1563 76
imp 1558 1564
imp 1565 76
* 460 0
s 1567
= 7 1568
imp 1569 76
all 1570
imp 1571 76
* 1 1568
+ 1573 5
= 0 1574
imp 1575 76
all 1576
imp 1577 76
imp 1578 76
imp 1572 1579
imp 1580 76
= 377 440
imp 1582 76
all 1583
imp 1584 76
* 353 5
+ 1586 17
= 1 1587
imp 1588 76
imp 1585 1589
imp 1590 76
imp 1581 1591
imp 1566 1592
imp 1435 1593
imp 1338 1594
all 1595
all 1596
all 1597
all 1598
imp 1599 76
imp 1554 1600
imp 1601 76
imp 1602 76
imp 1542 1603
imp 1604 76
spec 1524 0 1201
imp 1581 1509
imp 1566 1607
imp 1435 1608
imp 1338 1609
all 1610
all 1611
all 1612
all 1613
imp 1614 76
imp 1554 1615
imp 1616 76
imp 1617 76
imp 1542 1618
imp 1619 76
= 1 5
refl 1
law 1622
subst 1621 1 0 1201 1623
imp 1542 1600
imp 1625 76
spec 410 1528 1201
mp 1533 1201 1627
* 0 1529
+ 1629 0
= 0 1630
spec 1537 0 1201
= 1 1630
= 1630 1
+ 0 0
add0 0
law 1636
+ 1 0
= 1630 1638
= 1629 1
* 0 331
spec 49 331 1201
= 1629 48
= 1529 180
mul0 331
law 1645
refl 1529
law 1647
subst 1644 1528 0 1646 1648
refl 1629
law 1650
subst 1643 1529 331 1649 1651
subst 1640 1641 0 1642 1652
refl 1630
law 1654
subst 1639 1629 0 1653 1655
subst 1634 1635 0 1637 1656
subst 1633 1630 0 1657 1655
mp 1631 1632 1658
intro 1659
mp 1539 1628 1660
intro 1661
mp 1542 1201 1662
= 214 114
imp 1664 76
all 1665
imp 1666 76
spec 168 99 1201
= 2 114
imp 1669 76
all 1670
imp 1671 76
= 1119 0
imp 1673 76
all 1674
imp 1675 76
= 1119 5
imp 1677 76
all 1678
imp 1679 76
imp 84 1680
imp 1676 1681
+ 435 1
= 1683 17
imp 1684 76
all 1685
imp 1686 76
= 1683 5
imp 1688 76
all 1689
imp 1690 76
imp 95 1691
imp 1687 1692
all 1693
spec 112 236 1201
spec 1694 0 1695
spec 1682 99 1696
mp 1338 1697 1201
spec 84 99 1201
mp 1672 1698 1699
mp 1667 1668 1700
intro 1701
dne 1702
intro 1703
intro 1704
intro 1705
intro 1706
gen 1707
gen 1708
gen 1709
gen 1710
mp 1599 1663 1711
intro 1712
mp 1626 1663 1713
intro 1714
subst 1620 0 1 1624 1715
mp 1605 1606 1716
intro 1717
mp 1526 1527 1718
intro 1719
mp 1465 1466 1720
intro 1721
mp 1419 1420 1722
intro 1723
intro 1724
= 8 0
imp 1726 76
all 1727
imp 1728 76
spec 201 1 1201
spec 200 0 1730
= 7 331
imp 1732 76
all 1733
imp 1734 76
spec 204 1 1201
spec 203 0 1736
imp 352 508
all 1738
all 1739
imp 1740 390
imp 1741 76
imp 1742 76
imp 348 1743
imp 1744 76
imp 1745 76
all 1746
imp 1747 76
imp 1748 76
all 1749
imp 1750 76
imp 1751 402
spec 404 17 1201
spec 1752 5 1753
mp 1322 1754 1201
subst 173 5 331 1755 1201
mp 1735 1737 1756
mp 1729 1731 1757
spec 84 1 1201
mp 84 1758 1759
mp 178 1725 1760
intro 1761
intro 1762
gen 1763
gen 1764
mp 1378 1379 1765
= 156 492
imp 1767 76
all 1768
imp 1769 76
* 5 732
s 1771
+ 1772 1
= 1773 359
imp 1774 76
all 1775
imp 1776 76
+ 364 1771
= 114 1778
imp 1779 76
all 1780
imp 1781 76
imp 1782 76
imp 1777 1783
imp 1784 76
imp 282 1785
imp 1770 1786
all 1787
all 1788
* 435 5
s 1790
= 377 1791
imp 1792 76
all 1793
imp 1794 76
* 1 1791
+ 1796 99
= 17 1797
imp 1798 76
all 1799
imp 1800 76
imp 1801 76
imp 1795 1802
imp 1803 76
imp 1804 76
imp 1789 1805
imp 1806 76
imp 1807 76
imp 348 1808
imp 1809 76
imp 1810 76
all 1811
imp 1812 76
imp 1813 76
all 1814
imp 1815 76
* 1 114
= 17 1817
imp 1818 76
imp 1816 1819
imp 1820 76
imp 1821 76
all 1822
= 156 688
imp 1824 76
all 1825
imp 1826 76
imp 1827 1786
all 1828
all 1829
s 435
* 1831 5
s 1832
= 377 1833
imp 1834 76
all 1835
imp 1836 76
* 1 1833
+ 1838 99
= 17 1839
imp 1840 76
all 1841
imp 1842 76
imp 1843 76
imp 1837 1844
imp 1845 76
imp 1846 76
imp 1830 1847
imp 1848 76
imp 1849 76
imp 348 1850
imp 1851 76
imp 1852 76
all 1853
imp 1854 76
imp 1855 76
all 1856
imp 1857 76
* 5 709
s 1859
+ 1860 1
= 1861 359
imp 1862 76
all 1863
imp 1864 76
+ 364 1859
= 114 1866
imp 1867 76
all 1868
imp 1869 76
imp 1870 76
imp 1865 1871
imp 1872 76
imp 282 1873
imp 800 1874
all 1875
all 1876
= 377 1122
imp 1878 76
all 1879
imp 1880 76
+ 1127 99
= 17 1882
imp 1883 76
all 1884
imp 1885 76
imp 1886 76
imp 1881 1887
imp 1888 76
imp 1889 76
imp 1877 1890
imp 1891 76
imp 1892 76
imp 348 1893
imp 1894 76
imp 1895 76
all 1896
imp 1897 76
imp 1898 76
all 1899
imp 1900 76
* 1 215
= 5 1902
imp 1903 76
imp 1901 1904
imp 1905 76
imp 1906 76
all 1907
imp 1908 76
imp 1858 1909
imp 439 1874
all 1911
all 1912
imp 1913 476
imp 1914 76
imp 1915 76
imp 348 1916
imp 1917 76
imp 1918 76
all 1919
imp 1920 76
imp 1921 76
all 1922
imp 1923 76
* 5 716
s 1925
+ 1926 1
= 1927 359
imp 1928 76
all 1929
imp 1930 76
+ 364 1925
= 114 1932
imp 1933 76
all 1934
imp 1935 76
imp 1936 76
imp 1931 1937
imp 1938 76
imp 282 1939
imp 491 1940
all 1941
all 1942
imp 1943 527
imp 1944 76
imp 1945 76
imp 348 1946
imp 1947 76
imp 1948 76
all 1949
imp 1950 76
imp 1951 76
all 1952
imp 1953 76
* 1 353
= 5 1955
imp 1956 76
imp 1954 1957
imp 1958 76
imp 1959 76
all 1960
imp 1961 76
imp 1924 1962
all 1963
spec 549 99 1201
spec 1964 17 1965
spec 1910 5 1966
mp 1245 1967 1201
s 688
* 1969 5
s 1970
= 1683 1971
imp 1972 76
all 1973
imp 1974 76
* 1 1971
+ 1976 353
= 17 1977
imp 1978 76
all 1979
imp 1980 76
imp 1981 76
imp 1975 1982
imp 1983 76
s 704
= 214 1985
imp 1986 76
all 1987
imp 1988 76
imp 883 767
imp 868 1990
imp 1154 1991
imp 1989 1992
all 1993
all 1994
all 1995
all 1996
imp 1997 76
imp 1984 1998
imp 1999 76
imp 2000 76
imp 815 2001
imp 2002 76
imp 2003 76
all 2004
imp 2005 76
imp 2006 76
all 2007
imp 2008 76
imp 2009 76
all 2010
imp 2011 76
imp 2012 76
all 2013
imp 2014 76
= 215 0
imp 2016 178
= 406 353
imp 2018 76
all 2019
imp 2020 76
= 7 440
imp 2022 76
all 2023
imp 2024 76
+ 1586 1
= 2026 99
imp 2027 76
imp 2025 2028
imp 2029 76
imp 2030 76
all 2031
imp 2032 76
imp 2021 2033
imp 2034 76
imp 2017 2035
imp 2036 76
imp 2037 76
all 2038
= 561 114
imp 2040 76
imp 560 2041
imp 2042 76
imp 2043 76
all 2044
imp 2045 76
imp 608 2046
imp 2047 76
imp 604 2048
imp 2049 76
imp 2050 76
all 2051
imp 2052 76
spec 616 5 1201
spec 2053 114 2054
+ 1120 1
s 732
s 2057
* 2058 5
s 2059
= 2056 2060
imp 2061 76
all 2062
imp 2063 76
* 1 2060
+ 2065 440
= 17 2066
imp 2067 76
all 2068
imp 2069 76
imp 2070 76
imp 2064 2071
imp 2072 76
s 757
= 214 2074
imp 2075 76
all 2076
imp 2077 76
= 377 833
imp 2079 76
all 2080
imp 2081 76
* 757 5
+ 2083 17
= 1 2084
imp 2085 76
imp 2082 2086
imp 2087 76
imp 883 2088
imp 868 2089
imp 1154 2090
imp 2078 2091
all 2092
all 2093
all 2094
all 2095
imp 2096 76
imp 2073 2097
imp 2098 76
imp 2099 76
imp 815 2100
imp 2101 76
imp 2102 76
all 2103
imp 2104 76
imp 2105 76
all 2106
imp 2107 76
imp 2108 76
all 2109
imp 2110 76
imp 2111 76
all 2112
imp 2113 76
mp 2034 1201 1201
intro 2115
intro 2116
mp 2036 1201 2117
intro 2118
dne 2119
mp 2021 2120 1201
+ 688 1
= 2122 819
imp 2123 76
all 2124
imp 2125 76
+ 824 492
= 17 2127
imp 2128 76
all 2129
imp 2130 76
imp 2131 76
imp 2126 2132
imp 2133 76
imp 1154 896
imp 838 2135
all 2136
all 2137
all 2138
all 2139
imp 2140 76
imp 2134 2141
imp 2142 76
imp 2143 76
imp 815 2144
imp 2145 76
imp 2146 76
all 2147
imp 2148 76
imp 2149 76
all 2150
imp 2151 76
imp 2152 76
all 2153
imp 2154 76
imp 2155 76
all 2156
imp 2157 76
* 816 5
s 2159
= 1683 2160
imp 2161 76
all 2162
imp 2163 76
* 1 2160
+ 2165 353
= 17 2166
imp 2167 76
all 2168
imp 2169 76
imp 2170 76
imp 2164 2171
imp 2172 76
= 214 833
imp 2174 76
all 2175
imp 2176 76
imp 2177 2135
all 2178
all 2179
all 2180
all 2181
imp 2182 76
imp 2173 2183
imp 2184 76
imp 2185 76
imp 815 2186
imp 2187 76
imp 2188 76
all 2189
imp 2190 76
imp 2191 76
all 2192
imp 2193 76
imp 2194 76
all 2195
imp 2196 76
imp 2197 76
all 2198
= 156 99
imp 2200 76
all 2201
imp 2202 76
imp 1015 1940
all 2204
all 2205
* 688 5
s 2207
= 1119 2208
imp 2209 76
all 2210
imp 2211 76
* 1 2208
+ 2213 215
= 17 2214
imp 2215 76
all 2216
imp 2217 76
imp 2218 76
imp 2212 2219
imp 2220 76
imp 2221 76
imp 2206 2222
imp 2223 76
imp 2224 76
imp 348 2225
imp 2226 76
imp 2227 76
all 2228
imp 2229 76
imp 2230 76
all 2231
imp 2232 76
= 156 716
imp 2234 76
all 2235
imp 2236 76
* 5 704
s 2238
+ 2239 1
= 2240 359
imp 2241 76
all 2242
imp 2243 76
+ 364 2238
= 114 2245
imp 2246 76
all 2247
imp 2248 76
imp 2249 76
imp 2244 2250
imp 2251 76
imp 282 2252
imp 2237 2253
all 2254
all 2255
* 2057 5
s 2257
= 1683 2258
imp 2259 76
all 2260
imp 2261 76
* 1 2258
+ 2263 353
= 17 2264
imp 2265 76
all 2266
imp 2267 76
imp 2268 76
imp 2262 2269
imp 2270 76
imp 2271 76
imp 2256 2272
imp 2273 76
imp 2274 76
imp 348 2275
imp 2276 76
imp 2277 76
all 2278
imp 2279 76
imp 2280 76
all 2281
imp 2282 76
* 1262 5
s 2284
= 1119 2285
imp 2286 76
all 2287
imp 2288 76
* 1 2285
+ 2290 215
= 17 2291
imp 2292 76
all 2293
imp 2294 76
imp 2295 76
imp 2289 2296
imp 2297 76
= 214 884
imp 2299 76
all 2300
imp 2301 76
v n16
= 377 2303
imp 2304 76
all 2305
imp 2306 76
* 884 5
+ 2308 17
= 1 2309
imp 2310 76
imp 2307 2311
imp 2312 76
imp 883 2313
imp 868 2314
imp 1154 2315
imp 2302 2316
all 2317
all 2318
all 2319
all 2320
imp 2321 76
imp 2298 2322
imp 2323 76
imp 2324 76
imp 815 2325
imp 2326 76
imp 2327 76
all 2328
imp 2329 76
imp 2330 76
all 2331
imp 2332 76
imp 2333 76
all 2334
imp 2335 76
imp 2336 76
all 2337
imp 2338 76
imp 585 2339
imp 2283 2340
= 156 704
imp 2342 76
all 2343
imp 2344 76
* 5 757
s 2346
+ 2347 1
= 2348 359
imp 2349 76
all 2350
imp 2351 76
+ 364 2346
= 114 2353
imp 2354 76
all 2355
imp 2356 76
imp 2357 76
imp 2352 2358
imp 2359 76
imp 282 2360
imp 2345 2361
all 2362
all 2363
= 214 2160
imp 2365 76
all 2366
imp 2367 76
+ 2165 114
= 17 2369
imp 2370 76
all 2371
imp 2372 76
imp 2373 76
imp 2368 2374
imp 2375 76
imp 2376 76
imp 2364 2377
imp 2378 76
imp 2379 76
imp 348 2380
imp 2381 76
imp 2382 76
all 2383
imp 2384 76
imp 2385 76
all 2386
imp 2387 76
* 1985 5
s 2389
= 1119 2390
imp 2391 76
all 2392
imp 2393 76
* 1 2390
+ 2395 215
= 17 2396
imp 2397 76
all 2398
imp 2399 76
imp 2400 76
imp 2394 2401
imp 2402 76
= 214 2303
imp 2404 76
all 2405
imp 2406 76
v n17
= 377 2408
imp 2409 76
all 2410
imp 2411 76
* 2303 5
+ 2413 17
= 1 2414
imp 2415 76
imp 2412 2416
imp 2417 76
imp 883 2418
imp 868 2419
imp 1154 2420
imp 2407 2421
all 2422
all 2423
all 2424
all 2425
imp 2426 76
imp 2403 2427
imp 2428 76
imp 2429 76
imp 815 2430
imp 2431 76
imp 2432 76
all 2433
imp 2434 76
imp 2435 76
all 2436
imp 2437 76
imp 2438 76
all 2439
imp 2440 76
imp 2441 76
all 2442
imp 2443 76
imp 209 2444
imp 2388 2445
all 2446
spec 2447 17 1201
spec 2341 5 2448
mp 2233 2449 1201
imp 104 76
= 115 5
imp 2452 76
all 2453
imp 2454 76
imp 2455 76
imp 2456 585
spec 211 17 1201
spec 2457 5 2458
* 99 440
+ 2460 1
= 2461 114
imp 2462 76
all 2463
imp 2464 76
= 214 2460
imp 2466 76
all 2467
imp 2468 76
* 114 492
= 1119 2470
imp 2471 76
all 2472
imp 2473 76
+ 2470 1
= 2475 5
imp 2476 76
all 2477
imp 2478 76
imp 2479 1680
imp 2474 2480
* 17 353
spec 1694 2482 1695
spec 2481 99 2483
subst 1680 114 2482 1201 1201
mp 2469 2484 2485
* 17 440
+ 2487 1
= 2488 114
imp 2489 76
all 2490
imp 2491 76
= 2461 2487
imp 2493 76
all 2494
imp 2495 76
* 99 492
= 2475 2497
imp 2498 76
all 2499
imp 2500 76
+ 2497 1
= 2502 5
imp 2503 76
all 2504
imp 2505 76
imp 2506 2479
imp 2501 2507
* 215 732
+ 2509 1
= 2510 17
imp 2511 76
all 2512
imp 2513 76
= 2510 5
imp 2515 76
all 2516
imp 2517 76
imp 95 2518
imp 2514 2519
all 2520
spec 112 2482 1201
spec 2521 354 2522
spec 2508 99 2523
+ 440 1
= 2525 440
imp 2526 76
all 2527
imp 2528 76
+ 492 1
= 2530 5
imp 2531 76
all 2532
imp 2533 76
= 2475 135
imp 2535 76
all 2536
imp 2537 76
imp 2534 2538
imp 119 2539
+ 215 1
= 2541 114
imp 2542 76
all 2543
imp 2544 76
* 215 17
+ 2546 1
* 114 5
= 2547 2548
imp 2549 76
all 2550
imp 2551 76
imp 95 2552
imp 2545 2553
all 2554
+ 353 1
= 2556 99
imp 2557 76
all 2558
imp 2559 76
* 353 17
+ 2561 1
= 2562 135
imp 2563 76
all 2564
imp 2565 76
imp 95 2566
imp 2560 2567
all 2568
all 2569
spec 144 17 1201
spec 2570 5 2571
spec 2555 353 2572
spec 2540 353 2573
mp 104 2574 1201
spec 79 353 1201
mp 2529 2575 2576
mp 2496 2524 2577
* 440 17
+ 2579 0
+ 2580 1
= 2581 114
imp 2582 76
all 2583
imp 2584 76
= 2488 2580
imp 2586 76
all 2587
imp 2588 76
* 492 99
+ 2590 0
= 2502 2591
imp 2592 76
all 2593
imp 2594 76
+ 2591 1
= 2596 5
imp 2597 76
all 2598
imp 2599 76
imp 2600 2506
imp 2595 2601
* 114 732
+ 2603 1
= 2604 17
imp 2605 76
all 2606
imp 2607 76
= 2604 5
imp 2609 76
all 2610
imp 2611 76
imp 95 2612
imp 2608 2613
all 2614
+ 1586 0
spec 112 354 1201
spec 2615 2616 2617
spec 2602 99 2618
= 354 2616
= 2487 1
imp 2621 2506
spec 97 354 1201
spec 2622 2616 2623
= 1 2580
= 2580 1
+ 354 0
add0 354
law 2628
= 2580 1638
* 440 1
* 1 440
= 2631 2632
spec 59 353 1201
spec 2633 5 2634
refl 2616
law 2636
subst 2630 1586 354 2635 2637
subst 2626 2627 354 2629 2638
subst 2625 2616 354 2639 2637
mp 2620 2624 2640
mp 2589 2619 2641
+ 2579 5
+ 2643 1
= 2644 114
imp 2645 76
all 2646
imp 2647 76
= 2581 2643
imp 2649 76
all 2650
imp 2651 76
+ 2590 17
= 2596 2653
imp 2654 76
all 2655
imp 2656 76
+ 2653 1
= 2658 5
imp 2659 76
all 2660
imp 2661 76
imp 2662 2600
imp 2657 2663
* 732 114
+ 2665 0
+ 2666 1
= 2667 17
imp 2668 76
all 2669
imp 2670 76
= 2667 5
imp 2672 76
all 2673
imp 2674 76
imp 95 2675
imp 2671 2676
all 2677
spec 112 2616 1201
spec 2678 2026 2679
spec 2664 99 2680
+ 2579 1
= 2682 2579
imp 2683 76
all 2684
imp 2685 76
+ 2590 1
= 2687 2590
imp 2688 76
all 2689
imp 2690 76
+ 2590 5
= 2596 2692
imp 2693 76
all 2694
imp 2695 76
imp 84 2696
imp 2691 2697
+ 2665 1
= 2699 2665
imp 2700 76
all 2701
imp 2702 76
+ 2665 17
+ 2704 1
+ 2665 5
= 2705 2706
imp 2707 76
all 2708
imp 2709 76
imp 95 2710
imp 2703 2711
all 2712
* 709 215
+ 2714 1
= 2715 99
imp 2716 76
all 2717
imp 2718 76
+ 2714 17
+ 2720 1
= 2721 122
imp 2722 76
all 2723
imp 2724 76
imp 95 2725
imp 2719 2726
all 2727
all 2728
spec 131 1586 1201
spec 2729 1586 2730
spec 2713 0 2731
spec 2698 1 2732
spec 79 1586 1201
mp 2686 2733 2734
mp 84 2735 1759
mp 2652 2681 2736
= 2643 1
imp 2738 2662
spec 97 2026 1201
spec 2739 99 2740
mp 2027 2741 1201
mp 2648 2737 2742
mp 2585 2642 2743
mp 2492 2578 2744
mp 2465 2486 2745
mp 1667 1668 2746
intro 2747
mp 2451 2459 2748
mp 2203 2450 2749
+ 2057 1
s 1262
* 2752 5
s 2753
= 2751 2754
imp 2755 76
all 2756
imp 2757 76
* 1 2754
+ 2759 732
= 17 2760
imp 2761 76
all 2762
imp 2763 76
imp 2764 76
imp 2758 2765
imp 2766 76
s 884
= 214 2768
imp 2769 76
all 2770
imp 2771 76
imp 2772 2316
all 2773
all 2774
all 2775
all 2776
imp 2777 76
imp 2767 2778
imp 2779 76
imp 2780 76
imp 815 2781
imp 2782 76
imp 2783 76
all 2784
imp 2785 76
imp 2786 76
all 2787
imp 2788 76
imp 2789 76
all 2790
imp 2791 76
imp 2792 76
all 2793
imp 2794 76
+ 816 1
s 1985
* 2797 5
s 2798
= 2796 2799
imp 2800 76
all 2801
imp 2802 76
* 1 2799
+ 2804 709
= 17 2805
imp 2806 76
all 2807
imp 2808 76
imp 2809 76
imp 2803 2810
imp 2811 76
s 2303
= 214 2813
imp 2814 76
all 2815
imp 2816 76
imp 2817 2421
all 2818
all 2819
all 2820
all 2821
imp 2822 76
imp 2812 2823
imp 2824 76
imp 2825 76
imp 815 2826
imp 2827 76
imp 2828 76
all 2829
imp 2830 76
imp 2831 76
all 2832
imp 2833 76
imp 2834 76
all 2835
imp 2836 76
imp 2837 76
all 2838
imp 2839 76
+ 1262 1
s 2074
* 2842 5
s 2843
= 2841 2844
imp 2845 76
all 2846
imp 2847 76
* 1 2844
+ 2849 716
= 17 2850
imp 2851 76
all 2852
imp 2853 76
imp 2854 76
imp 2848 2855
imp 2856 76
s 2408
= 214 2858
imp 2859 76
all 2860
imp 2861 76
v n18
= 377 2863
imp 2864 76
all 2865
imp 2866 76
* 2408 5
+ 2868 17
= 1 2869
imp 2870 76
imp 2867 2871
imp 2872 76
imp 883 2873
imp 868 2874
imp 1154 2875
imp 2862 2876
all 2877
all 2878
all 2879
all 2880
imp 2881 76
imp 2857 2882
imp 2883 76
imp 2884 76
imp 815 2885
imp 2886 76
imp 2887 76
all 2888
imp 2889 76
imp 2890 76
all 2891
imp 2892 76
imp 2893 76
all 2894
imp 2895 76
imp 2896 76
all 2897
imp 2898 76
+ 1985 1
s 834
* 2901 5
s 2902
= 2900 2903
imp 2904 76
all 2905
imp 2906 76
* 1 2903
+ 2908 704
= 17 2909
imp 2910 76
all 2911
imp 2912 76
imp 2913 76
imp 2907 2914
imp 2915 76
s 2863
= 214 2917
imp 2918 76
all 2919
imp 2920 76
v n19
= 377 2922
imp 2923 76
all 2924
imp 2925 76
* 2863 5
+ 2927 17
= 1 2928
imp 2929 76
imp 2926 2930
imp 2931 76
imp 883 2932
imp 868 2933
imp 1154 2934
imp 2921 2935
all 2936
all 2937
all 2938
all 2939
imp 2940 76
imp 2916 2941
imp 2942 76
imp 2943 76
imp 815 2944
imp 2945 76
imp 2946 76
all 2947
imp 2948 76
imp 2949 76
all 2950
imp 2951 76
imp 2952 76
all 2953
imp 2954 76
imp 2955 76
all 2956
imp 2957 76
= 2056 2390
imp 2959 76
all 2960
imp 2961 76
+ 2395 440
= 17 2963
imp 2964 76
all 2965
imp 2966 76
imp 2967 76
imp 2962 2968
imp 2969 76
= 156 833
imp 2971 76
all 2972
imp 2973 76
imp 2974 651
all 2975
all 2976
imp 2977 76
imp 2970 2978
imp 2979 76
imp 2980 76
all 2981
imp 2982 76
imp 2983 76
all 2984
* 2074 5
s 2986
= 377 2987
imp 2988 76
all 2989
imp 2990 76
* 1 2987
+ 2992 99
= 17 2993
imp 2994 76
all 2995
imp 2996 76
imp 2997 76
imp 2991 2998
imp 2999 76
= 156 884
imp 3001 76
all 3002
imp 3003 76
imp 1030 282
imp 3004 3005
all 3006
all 3007
imp 3008 76
imp 3000 3009
imp 3010 76
imp 3011 76
all 3012
imp 3013 76
imp 3014 76
all 3015
imp 3016 76
imp 667 3017
* 155 732
s 3019
= 7 3020
imp 3021 76
all 3022
imp 3023 76
* 1 3020
+ 3025 5
= 709 3026
imp 3027 76
all 3028
imp 3029 76
imp 3030 76
imp 3024 3031
imp 3032 76
imp 3033 282
imp 635 3034
all 3035
all 3036
imp 3037 76
imp 631 3038
imp 3039 76
imp 3040 76
all 3041
imp 3042 76
imp 3043 76
all 3044
imp 3045 76
imp 667 3046
all 3047
= 716 643
imp 3049 76
all 3050
imp 3051 76
imp 3052 76
imp 641 3053
imp 3054 76
imp 3055 282
imp 635 3056
all 3057
all 3058
imp 3059 76
imp 631 3060
imp 3061 76
imp 3062 76
all 3063
imp 3064 76
imp 3065 76
all 3066
imp 3067 76
imp 667 3068
all 3069
all 3070
spec 671 99 1201
spec 3071 17 3072
spec 3048 732 3073
spec 3018 114 3074
mp 667 3075 1201
+ 2074 1
s 2768
* 3078 5
s 3079
= 3077 3080
imp 3081 76
all 3082
imp 3083 76
* 1 3080
+ 3085 757
= 17 3086
imp 3087 76
all 3088
imp 3089 76
imp 3090 76
imp 3084 3091
imp 3092 76
s 2922
= 214 3094
imp 3095 76
all 3096
imp 3097 76
v n20
= 377 3099
imp 3100 76
all 3101
imp 3102 76
* 2922 5
+ 3104 17
= 1 3105
imp 3106 76
imp 3103 3107
imp 3108 76
imp 883 3109
imp 868 3110
imp 1154 3111
imp 3098 3112
all 3113
all 3114
all 3115
all 3116
imp 3117 76
imp 3093 3118
imp 3119 76
imp 3120 76
imp 815 3121
imp 3122 76
imp 3123 76
all 3124
imp 3125 76
imp 3126 76
all 3127
imp 3128 76
imp 3129 76
all 3130
imp 3131 76
imp 3132 76
all 3133
imp 3134 76
+ 834 1
s 2813
* 3137 5
s 3138
= 3136 3139
imp 3140 76
all 3141
imp 3142 76
* 1 3139
+ 3144 833
= 17 3145
imp 3146 76
all 3147
imp 3148 76
imp 3149 76
imp 3143 3150
imp 3151 76
s 3099
= 214 3153
imp 3154 76
all 3155
imp 3156 76
v n21
= 377 3158
imp 3159 76
all 3160
imp 3161 76
* 3099 5
+ 3163 17
= 1 3164
imp 3165 76
imp 3162 3166
imp 3167 76
imp 883 3168
imp 868 3169
imp 1154 3170
imp 3157 3171
all 3172
all 3173
all 3174
all 3175
imp 3176 76
imp 3152 3177
imp 3178 76
imp 3179 76
imp 815 3180
imp 3181 76
imp 3182 76
all 3183
imp 3184 76
imp 3185 76
all 3186
imp 3187 76
imp 3188 76
all 3189
imp 3190 76
imp 3191 76
all 3192
imp 3193 76
* 704 440
+ 3195 353
= 732 3196
= 2056 757
imp 3198 76
all 3199
imp 3200 76
* 331 99
s 3202
= 406 3203
imp 3204 76
all 3205
imp 3206 76
* 1 3203
+ 3208 0
= 114 3209
imp 3210 76
all 3211
imp 3212 76
imp 3213 76
imp 3207 3214
imp 3215 76
* 1985 99
s 3217
= 2122 3218
imp 3219 76
all 3220
imp 3221 76
* 1 3218
+ 3223 492
= 114 3224
imp 3225 76
all 3226
imp 3227 76
imp 3228 76
imp 3222 3229
imp 3230 76
= 377 855
imp 3232 76
all 3233
imp 3234 76
+ 860 99
= 353 3236
imp 3237 76
all 3238
imp 3239 76
imp 3240 76
imp 3235 3241
imp 3242 76
= 156 1141
imp 3244 76
all 3245
imp 3246 76
+ 1146 17
= 492 3248
imp 3249 76
all 3250
imp 3251 76
imp 3252 76
imp 3247 3253
imp 3254 76
* 460 440
s 3256
= 7 3257
imp 3258 76
all 3259
imp 3260 76
* 1 3257
+ 3262 5
= 492 3263
imp 3264 76
all 3265
imp 3266 76
imp 3267 76
imp 3261 3268
imp 3269 76
imp 3270 2418
imp 3255 3271
imp 3243 3272
imp 2407 3273
all 3274
all 3275
all 3276
all 3277
imp 3278 76
imp 3231 3279
imp 3280 76
imp 3281 76
imp 3216 3282
imp 3283 76
* 2074 114
s 3285
= 2751 3286
imp 3287 76
all 3288
imp 3289 76
* 1 3286
+ 3291 732
= 215 3292
imp 3293 76
all 3294
imp 3295 76
imp 3296 76
imp 3290 3297
imp 3298 76
= 214 2408
imp 3300 76
all 3301
imp 3302 76
= 377 969
imp 3304 76
all 3305
imp 3306 76
+ 974 99
= 440 3308
imp 3309 76
all 3310
imp 3311 76
imp 3312 76
imp 3307 3313
imp 3314 76
imp 756 2873
imp 741 3316
imp 3315 3317
imp 3303 3318
all 3319
all 3320
all 3321
all 3322
imp 3323 76
imp 3299 3324
imp 3325 76
imp 3326 76
imp 687 3327
imp 3328 76
* 2074 17
s 3330
= 2122 3331
imp 3332 76
all 3333
imp 3334 76
* 1 3331
+ 3336 492
= 99 3337
imp 3338 76
all 3339
imp 3340 76
imp 3341 76
imp 3335 3342
imp 3343 76
= 2122 833
imp 3345 76
all 3346
imp 3347 76
* 757 492
+ 3349 440
= 1 3350
= 377 3080
imp 3352 76
all 3353
imp 3354 76
+ 3085 99
= 17 3356
imp 3357 76
all 3358
imp 3359 76
imp 3360 76
imp 3355 3361
imp 3362 76
imp 1061 3111
imp 3098 3364
all 3365
all 3366
all 3367
all 3368
imp 3369 76
imp 3363 3370
imp 3371 76
imp 3372 76
imp 815 3373
imp 3374 76
imp 3375 76
all 3376
imp 3377 76
imp 3378 76
all 3379
imp 3380 76
imp 3351 3381
imp 3348 3382
imp 3344 3383
imp 3329 3384
imp 927 3385
* 331 215
s 3387
= 406 3388
imp 3389 76
all 3390
imp 3391 76
* 1 3388
+ 3393 0
= 353 3394
imp 3395 76
all 3396
imp 3397 76
imp 3398 76
imp 3392 3399
imp 3400 76
* 834 215
s 3402
= 2796 3403
imp 3404 76
all 3405
imp 3406 76
* 1 3403
+ 3408 709
= 353 3409
imp 3410 76
all 3411
imp 3412 76
imp 3413 76
imp 3407 3414
imp 3415 76
= 214 2863
imp 3417 76
all 3418
imp 3419 76
* 213 732
s 3421
= 156 3422
imp 3423 76
all 3424
imp 3425 76
* 1 3422
+ 3427 17
= 709 3428
imp 3429 76
all 3430
imp 3431 76
imp 3432 76
imp 3426 3433
imp 3434 76
* 460 732
s 3436
= 7 3437
imp 3438 76
all 3439
imp 3440 76
* 1 3437
+ 3442 5
= 709 3443
imp 3444 76
all 3445
imp 3446 76
imp 3447 76
imp 3441 3448
imp 3449 76
imp 3450 2932
imp 3435 3451
imp 1154 3452
imp 3420 3453
all 3454
all 3455
all 3456
all 3457
imp 3458 76
imp 3416 3459
imp 3460 76
imp 3461 76
imp 3401 3462
imp 3463 76
* 834 99
s 3465
= 156 3466
imp 3467 76
all 3468
imp 3469 76
* 1 3466
+ 3471 17
= 114 3472
imp 3473 76
all 3474
imp 3475 76
imp 3476 76
imp 3470 3477
imp 3478 76
* 833 732
+ 3480 5
= 1 3481
= 377 3139
imp 3483 76
all 3484
imp 3485 76
+ 3144 99
= 17 3487
imp 3488 76
all 3489
imp 3490 76
imp 3491 76
imp 3486 3492
imp 3493 76
= 377 3422
imp 3495 76
all 3496
imp 3497 76
+ 3427 99
= 709 3499
imp 3500 76
all 3501
imp 3502 76
imp 3503 76
imp 3498 3504
imp 3505 76
imp 3506 3170
imp 3157 3507
all 3508
all 3509
all 3510
all 3511
imp 3512 76
imp 3494 3513
imp 3514 76
imp 3515 76
imp 815 3516
imp 3517 76
imp 3518 76
all 3519
imp 3520 76
imp 3521 76
all 3522
imp 3523 76
imp 3482 3524
imp 3004 3525
imp 3479 3526
imp 3464 3527
imp 927 3528
all 3529
* 331 353
s 3531
= 406 3532
imp 3533 76
all 3534
imp 3535 76
* 1 3532
+ 3537 0
= 440 3538
imp 3539 76
all 3540
imp 3541 76
imp 3542 76
imp 3536 3543
imp 3544 76
* 2768 353
s 3546
= 377 3547
imp 3548 76
all 3549
imp 3550 76
* 1 3547
+ 3552 99
= 440 3553
imp 3554 76
all 3555
imp 3556 76
imp 3557 76
imp 3551 3558
imp 3559 76
= 214 2922
imp 3561 76
all 3562
imp 3563 76
= 156 711
imp 3565 76
all 3566
imp 3567 76
+ 717 17
= 716 3569
imp 3570 76
all 3571
imp 3572 76
imp 3573 76
imp 3568 3574
imp 3575 76
* 460 709
s 3577
= 7 3578
imp 3579 76
all 3580
imp 3581 76
* 1 3578
+ 3583 5
= 716 3584
imp 3585 76
all 3586
imp 3587 76
imp 3588 76
imp 3582 3589
imp 3590 76
imp 3591 3109
imp 3576 3592
imp 1061 3593
imp 3564 3594
all 3595
all 3596
all 3597
all 3598
imp 3599 76
imp 3560 3600
imp 3601 76
imp 3602 76
imp 3545 3603
imp 3604 76
* 2768 114
s 3606
= 156 3607
imp 3608 76
all 3609
imp 3610 76
* 1 3607
+ 3612 17
= 215 3613
imp 3614 76
all 3615
imp 3616 76
imp 3617 76
imp 3611 3618
imp 3619 76
= 156 2303
imp 3621 76
all 3622
imp 3623 76
* 884 17
+ 3625 5
= 1 3626
s 2858
* 3628 5
s 3629
= 377 3630
imp 3631 76
all 3632
imp 3633 76
* 1 3630
+ 3635 99
= 17 3636
imp 3637 76
all 3638
imp 3639 76
imp 3640 76
imp 3634 3641
imp 3642 76
s 3158
= 214 3644
imp 3645 76
all 3646
imp 3647 76
v n22
= 377 3649
imp 3650 76
all 3651
imp 3652 76
* 3158 5
+ 3654 17
= 1 3655
imp 3656 76
imp 3653 3657
imp 3658 76
imp 883 3659
imp 868 3660
imp 725 3661
imp 3648 3662
all 3663
all 3664
all 3665
all 3666
imp 3667 76
imp 3643 3668
imp 3669 76
imp 3670 76
imp 815 3671
imp 3672 76
imp 3673 76
all 3674
imp 3675 76
imp 3676 76
all 3677
imp 3678 76
imp 3627 3679
imp 3624 3680
imp 3620 3681
imp 3605 3682
imp 927 3683
all 3684
all 3685
= 492 680
imp 3687 76
all 3688
imp 3689 76
imp 3690 76
imp 678 3691
imp 3692 76
* 2813 114
s 3694
= 377 3695
imp 3696 76
all 3697
imp 3698 76
* 1 3695
+ 3700 99
= 492 3701
imp 3702 76
all 3703
imp 3704 76
imp 3705 76
imp 3699 3706
imp 3707 76
= 214 3099
imp 3709 76
all 3710
imp 3711 76
= 704 734
imp 3713 76
all 3714
imp 3715 76
imp 3716 76
imp 731 3717
imp 3718 76
= 704 749
imp 3720 76
all 3721
imp 3722 76
imp 3723 76
imp 747 3724
imp 3725 76
imp 3726 3168
imp 3719 3727
imp 3506 3728
imp 3712 3729
all 3730
all 3731
all 3732
all 3733
imp 3734 76
imp 3708 3735
imp 3736 76
imp 3737 76
imp 3693 3738
imp 3739 76
* 2813 215
s 3741
= 156 3742
imp 3743 76
all 3744
imp 3745 76
* 1 3742
+ 3747 17
= 353 3748
imp 3749 76
all 3750
imp 3751 76
imp 3752 76
imp 3746 3753
imp 3754 76
= 156 2408
imp 3756 76
all 3757
imp 3758 76
* 2303 17
+ 3760 5
= 1 3761
s 2917
* 3763 5
s 3764
= 377 3765
imp 3766 76
all 3767
imp 3768 76
* 1 3765
+ 3770 99
= 17 3771
imp 3772 76
all 3773
imp 3774 76
imp 3775 76
imp 3769 3776
imp 3777 76
s 3649
= 214 3779
imp 3780 76
all 3781
imp 3782 76
* 213 716
s 3784
= 377 3785
imp 3786 76
all 3787
imp 3788 76
* 1 3785
+ 3790 99
= 704 3791
imp 3792 76
all 3793
imp 3794 76
imp 3795 76
imp 3789 3796
imp 3797 76
v n23
= 377 3799
imp 3800 76
all 3801
imp 3802 76
* 3649 5
+ 3804 17
= 1 3805
imp 3806 76
imp 3803 3807
imp 3808 76
imp 883 3809
imp 868 3810
imp 3798 3811
imp 3783 3812
all 3813
all 3814
all 3815
all 3816
imp 3817 76
imp 3778 3818
imp 3819 76
imp 3820 76
imp 815 3821
imp 3822 76
imp 3823 76
all 3824
imp 3825 76
imp 3826 76
all 3827
imp 3828 76
imp 3762 3829
imp 3759 3830
imp 3755 3831
imp 3740 3832
imp 927 3833
all 3834
all 3835
all 3836
* 2858 114
s 3838
= 377 3839
imp 3840 76
all 3841
imp 3842 76
* 1 3839
+ 3844 99
= 215 3845
imp 3846 76
all 3847
imp 3848 76
imp 3849 76
imp 3843 3850
imp 3851 76
= 214 3158
imp 3853 76
all 3854
imp 3855 76
imp 756 3659
imp 741 3857
imp 725 3858
imp 3856 3859
all 3860
all 3861
all 3862
all 3863
imp 3864 76
imp 3852 3865
imp 3866 76
imp 3867 76
imp 687 3868
imp 3869 76
* 2858 353
s 3871
= 156 3872
imp 3873 76
all 3874
imp 3875 76
* 1 3872
+ 3877 17
= 440 3878
imp 3879 76
all 3880
imp 3881 76
imp 3882 76
imp 3876 3883
imp 3884 76
= 156 2863
imp 3886 76
all 3887
imp 3888 76
* 2408 17
+ 3890 5
= 1 3891
s 3094
* 3893 5
s 3894
= 377 3895
imp 3896 76
all 3897
imp 3898 76
* 1 3895
+ 3900 99
= 17 3901
imp 3902 76
all 3903
imp 3904 76
imp 3905 76
imp 3899 3906
imp 3907 76
s 3799
= 214 3909
imp 3910 76
all 3911
imp 3912 76
v n24
= 377 3914
imp 3915 76
all 3916
imp 3917 76
* 3799 5
+ 3919 17
= 1 3920
imp 3921 76
imp 3918 3922
imp 3923 76
imp 883 3924
imp 868 3925
imp 853 3926
imp 3913 3927
all 3928
all 3929
all 3930
all 3931
imp 3932 76
imp 3908 3933
imp 3934 76
imp 3935 76
imp 815 3936
imp 3937 76
imp 3938 76
all 3939
imp 3940 76
imp 3941 76
all 3942
imp 3943 76
imp 3892 3944
imp 3889 3945
imp 3885 3946
imp 3870 3947
imp 927 3948
all 3949
all 3950
all 3951
all 3952
* 2917 114
s 3954
= 377 3955
imp 3956 76
all 3957
imp 3958 76
* 1 3955
+ 3960 99
= 215 3961
imp 3962 76
all 3963
imp 3964 76
imp 3965 76
imp 3959 3966
imp 3967 76
= 214 3649
imp 3969 76
all 3970
imp 3971 76
= 704 718
imp 3973 76
all 3974
imp 3975 76
imp 3976 76
imp 715 3977
imp 3978 76
imp 756 3809
imp 741 3980
imp 3979 3981
imp 3972 3982
all 3983
all 3984
all 3985
all 3986
imp 3987 76
imp 3968 3988
imp 3989 76
imp 3990 76
imp 687 3991
imp 3992 76
* 2917 353
s 3994
= 156 3995
imp 3996 76
all 3997
imp 3998 76
* 1 3995
+ 4000 17
= 492 4001
imp 4002 76
all 4003
imp 4004 76
imp 4005 76
imp 3999 4006
imp 4007 76
= 156 2922
imp 4009 76
all 4010
imp 4011 76
* 2863 17
+ 4013 5
= 1 4014
s 3153
* 4016 5
s 4017
= 377 4018
imp 4019 76
all 4020
imp 4021 76
* 1 4018
+ 4023 99
= 17 4024
imp 4025 76
all 4026
imp 4027 76
imp 4028 76
imp 4022 4029
imp 4030 76
s 3914
= 214 4032
imp 4033 76
all 4034
imp 4035 76
= 833 846
imp 4037 76
all 4038
imp 4039 76
imp 4040 76
imp 844 4041
imp 4042 76
v n25
= 377 4044
imp 4045 76
all 4046
imp 4047 76
* 3914 5
+ 4049 17
= 1 4050
imp 4051 76
imp 4048 4052
imp 4053 76
imp 883 4054
imp 868 4055
imp 4043 4056
imp 4036 4057
all 4058
all 4059
all 4060
all 4061
imp 4062 76
imp 4031 4063
imp 4064 76
imp 4065 76
imp 815 4066
imp 4067 76
imp 4068 76
all 4069
imp 4070 76
imp 4071 76
all 4072
imp 4073 76
imp 4015 4074
imp 4012 4075
imp 4008 4076
imp 3993 4077
imp 927 4078
all 4079
all 4080
all 4081
all 4082
all 4083
* 3094 114
s 4085
= 377 4086
imp 4087 76
all 4088
imp 4089 76
* 1 4086
+ 4091 99
= 215 4092
imp 4093 76
all 4094
imp 4095 76
imp 4096 76
imp 4090 4097
imp 4098 76
= 214 3799
imp 4100 76
all 4101
imp 4102 76
imp 756 3924
imp 741 4104
imp 725 4105
imp 4103 4106
all 4107
all 4108
all 4109
all 4110
imp 4111 76
imp 4099 4112
imp 4113 76
imp 4114 76
imp 687 4115
imp 4116 76
* 3094 353
s 4118
= 156 4119
imp 4120 76
all 4121
imp 4122 76
* 1 4119
+ 4124 17
= 440 4125
imp 4126 76
all 4127
imp 4128 76
imp 4129 76
imp 4123 4130
imp 4131 76
= 156 3099
imp 4133 76
all 4134
imp 4135 76
* 2922 17
+ 4137 5
= 1 4138
s 3644
* 4140 5
s 4141
= 377 4142
imp 4143 76
all 4144
imp 4145 76
* 1 4142
+ 4147 99
= 17 4148
imp 4149 76
all 4150
imp 4151 76
imp 4152 76
imp 4146 4153
imp 4154 76
s 4044
= 214 4156
imp 4157 76
all 4158
imp 4159 76
v n26
= 377 4161
imp 4162 76
all 4163
imp 4164 76
* 4044 5
+ 4166 17
= 1 4167
imp 4168 76
imp 4165 4169
imp 4170 76
imp 883 4171
imp 868 4172
imp 853 4173
imp 4160 4174
all 4175
all 4176
all 4177
all 4178
imp 4179 76
imp 4155 4180
imp 4181 76
imp 4182 76
imp 815 4183
imp 4184 76
imp 4185 76
all 4186
imp 4187 76
imp 4188 76
all 4189
imp 4190 76
imp 4139 4191
imp 4136 4192
imp 4132 4193
imp 4117 4194
imp 927 4195
all 4196
all 4197
all 4198
all 4199
all 4200
all 4201
imp 756 4054
imp 741 4203
imp 725 4204
imp 708 4205
all 4206
all 4207
all 4208
all 4209
imp 4210 76
imp 703 4211
imp 4212 76
imp 4213 76
imp 687 4214
imp 4215 76
= 156 3158
imp 4217 76
all 4218
imp 4219 76
* 3099 17
+ 4221 5
= 1 4222
v n27
= 377 4224
imp 4225 76
all 4226
imp 4227 76
* 4161 5
+ 4229 17
= 1 4230
imp 4231 76
imp 4228 4232
imp 4233 76
imp 883 4234
imp 868 4235
imp 853 4236
imp 838 4237
all 4238
all 4239
all 4240
all 4241
imp 4242 76
imp 832 4243
imp 4244 76
imp 4245 76
imp 815 4246
imp 4247 76
imp 4248 76
all 4249
imp 4250 76
imp 4251 76
all 4252
imp 4253 76
imp 4223 4254
imp 4220 4255
imp 796 4256
imp 4216 4257
imp 927 4258
all 4259
all 4260
all 4261
all 4262
all 4263
all 4264
all 4265
spec 936 704 1201
spec 4266 716 4267
spec 4202 5 4268
spec 4084 1 4269
spec 3953 99 4270
spec 3837 17 4271
spec 3686 440 4272
spec 3530 353 4273
spec 3386 732 4274
mp 927 4275 1201
imp 3506 3272
imp 2407 4277
all 4278
all 4279
all 4280
all 4281
imp 4282 76
imp 3231 4283
imp 4284 76
imp 4285 76
imp 3216 4286
imp 4287 76
= 7 3286
imp 4289 76
all 4290
imp 4291 76
+ 3291 5
= 215 4293
imp 4294 76
all 4295
imp 4296 76
imp 4297 76
imp 4292 4298
imp 4299 76
imp 725 3317
imp 3303 4301
all 4302
all 4303
all 4304
all 4305
imp 4306 76
imp 4300 4307
imp 4308 76
imp 4309 76
imp 687 4310
imp 4311 76
* 155 114
s 4313
= 7 4314
imp 4315 76
all 4316
imp 4317 76
* 1 4314
+ 4319 5
= 215 4320
imp 4321 76
all 4322
imp 4323 76
imp 4324 76
imp 4318 4325
imp 4326 76
imp 1030 4327
imp 3004 4328
all 4329
all 4330
imp 4300 3324
imp 4332 76
imp 4333 76
imp 687 4334
imp 4335 76
imp 4331 4336
imp 4312 4337
imp 1084 4338
= 353 945
imp 4340 76
all 4341
imp 4342 76
imp 4343 76
imp 943 4344
imp 4345 76
* 834 17
s 4347
= 7 4348
imp 4349 76
all 4350
imp 4351 76
* 1 4348
+ 4353 5
= 353 4354
imp 4355 76
all 4356
imp 4357 76
imp 4358 76
imp 4352 4359
imp 4360 76
= 709 975
imp 4362 76
all 4363
imp 4364 76
imp 4365 76
imp 973 4366
imp 4367 76
= 709 990
imp 4369 76
all 4370
imp 4371 76
imp 4372 76
imp 988 4373
imp 4374 76
imp 4375 2932
imp 4368 4376
imp 3798 4377
imp 3420 4378
all 4379
all 4380
all 4381
all 4382
imp 4383 76
imp 4361 4384
imp 4385 76
imp 4386 76
imp 4346 4387
imp 4388 76
* 155 215
s 4390
= 7 4391
imp 4392 76
all 4393
imp 4394 76
* 1 4391
+ 4396 5
= 353 4397
imp 4398 76
all 4399
imp 4400 76
imp 4401 76
imp 4395 4402
imp 4403 76
imp 3033 4404
imp 3624 4405
all 4406
all 4407
imp 1154 4377
imp 3420 4409
all 4410
all 4411
all 4412
all 4413
imp 4414 76
imp 4361 4415
imp 4416 76
imp 4417 76
imp 4346 4418
imp 4419 76
imp 4408 4420
imp 4389 4421
imp 1084 4422
all 4423
* 2768 17
s 4425
= 7 4426
imp 4427 76
all 4428
imp 4429 76
* 1 4426
+ 4431 5
= 99 4432
imp 4433 76
all 4434
imp 4435 76
imp 4436 76
imp 4430 4437
imp 4438 76
imp 997 3109
imp 982 4440
imp 853 4441
imp 3564 4442
all 4443
all 4444
all 4445
all 4446
imp 4447 76
imp 4439 4448
imp 4449 76
imp 4450 76
imp 952 4451
imp 4452 76
* 155 709
s 4454
= 7 4455
imp 4456 76
all 4457
imp 4458 76
* 1 4455
+ 4460 5
= 716 4461
imp 4462 76
all 4463
imp 4464 76
imp 4465 76
imp 4459 4466
imp 4467 76
imp 4468 1045
imp 3759 4469
all 4470
all 4471
imp 1061 4441
imp 3564 4473
all 4474
all 4475
all 4476
all 4477
imp 4478 76
imp 4439 4479
imp 4480 76
imp 4481 76
imp 952 4482
imp 4483 76
imp 4472 4484
imp 4453 4485
imp 1084 4486
all 4487
all 4488
* 2813 17
s 4490
= 7 4491
imp 4492 76
all 4493
imp 4494 76
* 1 4491
+ 4496 5
= 99 4497
imp 4498 76
all 4499
imp 4500 76
imp 4501 76
imp 4495 4502
imp 4503 76
* 213 757
s 4505
= 377 4506
imp 4507 76
all 4508
imp 4509 76
* 1 4506
+ 4511 99
= 833 4512
imp 4513 76
all 4514
imp 4515 76
imp 4516 76
imp 4510 4517
imp 4518 76
imp 997 3168
imp 982 4520
imp 4519 4521
imp 3712 4522
all 4523
all 4524
all 4525
all 4526
imp 4527 76
imp 4504 4528
imp 4529 76
imp 4530 76
imp 952 4531
imp 4532 76
* 155 716
s 4534
= 7 4535
imp 4536 76
all 4537
imp 4538 76
* 1 4535
+ 4540 5
= 704 4541
imp 4542 76
all 4543
imp 4544 76
imp 4545 76
imp 4539 4546
imp 4547 76
= 492 1038
imp 4549 76
all 4550
imp 4551 76
imp 4552 76
imp 1036 4553
imp 4554 76
imp 4548 4555
imp 3889 4556
all 4557
all 4558
= 709 1054
imp 4560 76
all 4561
imp 4562 76
imp 4563 76
imp 1053 4564
imp 4565 76
imp 4566 4521
imp 3712 4567
all 4568
all 4569
all 4570
all 4571
imp 4572 76
imp 4504 4573
imp 4574 76
imp 4575 76
imp 952 4576
imp 4577 76
imp 4559 4578
imp 4533 4579
imp 1084 4580
all 4581
all 4582
all 4583
* 2858 17
s 4585
= 7 4586
imp 4587 76
all 4588
imp 4589 76
* 1 4586
+ 4591 5
= 99 4592
imp 4593 76
all 4594
imp 4595 76
imp 4596 76
imp 4590 4597
imp 4598 76
* 213 833
s 4600
= 377 4601
imp 4602 76
all 4603
imp 4604 76
* 1 4601
+ 4606 99
= 884 4607
imp 4608 76
all 4609
imp 4610 76
imp 4611 76
imp 4605 4612
imp 4613 76
imp 997 3659
imp 982 4615
imp 4614 4616
imp 3856 4617
all 4618
all 4619
all 4620
all 4621
imp 4622 76
imp 4599 4623
imp 4624 76
imp 4625 76
imp 952 4626
imp 4627 76
* 155 704
s 4629
= 7 4630
imp 4631 76
all 4632
imp 4633 76
* 1 4630
+ 4635 5
= 757 4636
imp 4637 76
all 4638
imp 4639 76
imp 4640 76
imp 4634 4641
imp 4642 76
imp 4643 1045
imp 4012 4644
all 4645
all 4646
imp 1061 4616
imp 3856 4648
all 4649
all 4650
all 4651
all 4652
imp 4653 76
imp 4599 4654
imp 4655 76
imp 4656 76
imp 952 4657
imp 4658 76
imp 4647 4659
imp 4628 4660
imp 1084 4661
all 4662
all 4663
all 4664
all 4665
* 2917 17
s 4667
= 7 4668
imp 4669 76
all 4670
imp 4671 76
* 1 4668
+ 4673 5
= 99 4674
imp 4675 76
all 4676
imp 4677 76
imp 4678 76
imp 4672 4679
imp 4680 76
= 2303 718
imp 4682 76
all 4683
imp 4684 76
imp 4685 76
imp 715 4686
imp 4687 76
imp 997 3809
imp 982 4689
imp 4688 4690
imp 3972 4691
all 4692
all 4693
all 4694
all 4695
imp 4696 76
imp 4681 4697
imp 4698 76
imp 4699 76
imp 952 4700
imp 4701 76
= 833 1023
imp 4703 76
all 4704
imp 4705 76
imp 4706 76
imp 1021 4707
imp 4708 76
imp 4709 1045
imp 4136 4710
all 4711
all 4712
imp 1061 4690
imp 3972 4714
all 4715
all 4716
all 4717
all 4718
imp 4719 76
imp 4681 4720
imp 4721 76
imp 4722 76
imp 952 4723
imp 4724 76
imp 4713 4725
imp 4702 4726
imp 1084 4727
all 4728
all 4729
all 4730
all 4731
all 4732
* 3094 17
s 4734
= 7 4735
imp 4736 76
all 4737
imp 4738 76
* 1 4735
+ 4740 5
= 99 4741
imp 4742 76
all 4743
imp 4744 76
imp 4745 76
imp 4739 4746
imp 4747 76
imp 997 3924
imp 982 4749
imp 725 4750
imp 4103 4751
all 4752
all 4753
all 4754
all 4755
imp 4756 76
imp 4748 4757
imp 4758 76
imp 4759 76
imp 952 4760
imp 4761 76
imp 4220 1046
all 4763
all 4764
imp 1061 4750
imp 4103 4766
all 4767
all 4768
all 4769
all 4770
imp 4771 76
imp 4748 4772
imp 4773 76
imp 4774 76
imp 952 4775
imp 4776 76
imp 4765 4777
imp 4762 4778
imp 1084 4779
all 4780
all 4781
all 4782
all 4783
all 4784
all 4785
imp 997 4054
imp 982 4787
imp 725 4788
imp 708 4789
all 4790
all 4791
all 4792
all 4793
imp 4794 76
imp 967 4795
imp 4796 76
imp 4797 76
imp 952 4798
imp 4799 76
imp 1061 4788
imp 708 4801
all 4802
all 4803
all 4804
all 4805
imp 4806 76
imp 967 4807
imp 4808 76
imp 4809 76
imp 952 4810
imp 4811 76
imp 1049 4812
imp 4800 4813
imp 1084 4814
all 4815
all 4816
all 4817
all 4818
all 4819
all 4820
all 4821
spec 1093 704 1201
spec 4822 716 4823
spec 4786 215 4824
spec 4733 114 4825
spec 4666 5 4826
spec 4584 1 4827
spec 4489 99 4828
spec 4424 17 4829
spec 4339 440 4830
mp 1084 4831 1201
mp 4288 4832 1201
mp 2977 4833 1201
mp 3284 4276 4834
mp 2970 4835 1201
mp 3201 4836 1201
refl 3196
law 4838
subst 3351 3196 732 1201 4839
mp 3197 4837 4840
+ 2768 1
= 4842 3630
imp 4843 76
all 4844
imp 4845 76
+ 3635 884
= 17 4847
imp 4848 76
all 4849
imp 4850 76
imp 4851 76
imp 4846 4852
imp 4853 76
imp 1154 3661
imp 3648 4855
all 4856
all 4857
all 4858
all 4859
imp 4860 76
imp 4854 4861
imp 4862 76
imp 4863 76
imp 815 4864
imp 4865 76
imp 4866 76
all 4867
imp 4868 76
imp 4869 76
all 4870
imp 4871 76
imp 4872 76
all 4873
imp 4874 76
imp 4875 76
all 4876
imp 4877 76
+ 2813 1
= 4879 3765
imp 4880 76
all 4881
imp 4882 76
+ 3770 2303
= 17 4884
imp 4885 76
all 4886
imp 4887 76
imp 4888 76
imp 4883 4889
imp 4890 76
imp 1154 3811
imp 3783 4892
all 4893
all 4894
all 4895
all 4896
imp 4897 76
imp 4891 4898
imp 4899 76
imp 4900 76
imp 815 4901
imp 4902 76
imp 4903 76
all 4904
imp 4905 76
imp 4906 76
all 4907
imp 4908 76
imp 4909 76
all 4910
imp 4911 76
imp 4912 76
all 4913
imp 4914 76
= 716 1147
imp 4916 76
all 4917
imp 4918 76
imp 4919 76
imp 1145 4920
imp 4921 76
imp 4922 3661
imp 3648 4923
all 4924
all 4925
all 4926
all 4927
imp 4928 76
imp 4854 4929
imp 4930 76
imp 4931 76
imp 815 4932
imp 4933 76
imp 4934 76
all 4935
imp 4936 76
imp 4937 76
all 4938
imp 4939 76
imp 4940 76
all 4941
imp 4942 76
spec 4913 99 1201
imp 3152 3513
imp 4945 76
imp 4946 76
imp 815 4947
imp 4948 76
imp 4949 76
all 4950
imp 4951 76
imp 4952 76
all 4953
imp 4954 76
spec 4941 17 1201
= 99 808
imp 4957 76
all 4958
imp 4959 76
imp 4960 76
imp 807 4961
imp 4962 76
= 99 3086
imp 4964 76
all 4965
imp 4966 76
imp 4967 76
imp 3084 4968
imp 4969 76
= 440 861
imp 4971 76
all 4972
imp 4973 76
imp 4974 76
imp 859 4975
imp 4976 76
= 440 876
imp 4978 76
all 4979
imp 4980 76
imp 4981 76
imp 874 4982
imp 4983 76
imp 4984 3109
imp 4977 4985
imp 1061 4986
imp 3098 4987
all 4988
all 4989
all 4990
all 4991
imp 4992 76
imp 4970 4993
imp 4994 76
imp 4995 76
imp 4963 4996
imp 4997 76
imp 4998 76
all 4999
imp 5000 76
spec 4953 5 1201
spec 4999 1 1201
mp 2946 5003 1201
intro 5004
mp 5001 5002 5005
intro 5006
mp 4955 4956 5007
intro 5008
mp 4943 4944 5009
intro 5010
mp 4915 1201 5011
intro 5012
gen 5013
mp 2948 1201 5014
intro 5015
dne 5016
mp 4878 1201 5017
intro 5018
gen 5019
mp 2951 4841 5020
intro 5021
dne 5022
intro 5023
mp 2977 1201 1201
intro 5025
intro 5026
mp 2979 1201 5027
intro 5028
dne 5029
mp 2977 5024 5030
intro 5031
mp 2970 1201 1201
intro 5033
intro 5034
mp 2979 1201 5035
intro 5036
dne 5037
mp 2970 5032 5038
intro 5039
mp 2980 5040 1201
mp 3194 1201 5041
intro 5042
gen 5043
mp 2982 1201 5044
intro 5045
dne 5046
mp 3135 1201 5047
intro 5048
gen 5049
mp 2985 3076 5050
intro 5051
dne 5052
mp 2958 1201 5053
intro 5054
gen 5055
mp 2190 1201 5056
intro 5057
dne 5058
mp 2899 1201 5059
intro 5060
gen 5061
mp 2193 1201 5062
intro 5063
dne 5064
mp 2840 1201 5065
intro 5066
gen 5067
mp 2196 1201 5068
intro 5069
dne 5070
mp 2795 1201 5071
intro 5072
gen 5073
mp 2199 2750 5074
intro 5075
dne 5076
intro 5077
mp 2027 1201 1201
intro 5079
intro 5080
mp 2029 1201 5081
intro 5082
dne 5083
mp 2027 5078 5084
intro 5085
mp 2025 1201 1201
intro 5087
intro 5088
mp 2029 1201 5089
intro 5090
dne 5091
mp 2025 5086 5092
intro 5093
mp 2030 5094 1201
mp 2158 1201 5095
intro 5096
gen 5097
mp 2032 2121 5098
intro 5099
dne 5100
mp 2114 1201 5101
intro 5102
gen 5103
mp 2039 2055 5104
intro 5105
dne 5106
intro 5107
mp 1818 1201 1201
intro 5109
intro 5110
mp 1820 1201 5111
intro 5112
dne 5113
mp 1818 5108 5114
intro 5115
mp 1816 1201 1201
intro 5117
intro 5118
mp 1820 1201 5119
intro 5120
dne 5121
mp 1816 5116 5122
intro 5123
mp 1821 5124 1201
mp 2015 1201 5125
intro 5126
gen 5127
mp 1823 1968 5128
intro 5129
dne 5130
intro 5131
intro 5132
gen 5133
gen 5134
intro 5135
gen 5136
mp 1295 1766 5137
intro 5138
intro 5139
intro 5140
intro 5141
gen 5142
mp 1200 1210 5143
intro 5144
* 2057 99
s 5146
= 7 5147
imp 5148 76
all 5149
imp 5150 76
* 1 5147
+ 5152 5
= 114 5153
imp 5154 76
all 5155
imp 5156 76
imp 5157 76
imp 5151 5158
imp 5159 76
= 214 757
imp 5161 76
all 5162
imp 5163 76
imp 3270 2088
imp 3255 5165
imp 3798 5166
imp 5164 5167
all 5168
all 5169
all 5170
all 5171
imp 5172 76
imp 5160 5173
imp 5174 76
imp 5175 76
imp 3216 5176
imp 5177 76
imp 3033 650
imp 2237 5179
all 5180
all 5181
imp 3506 5166
imp 5164 5183
all 5184
all 5185
all 5186
all 5187
imp 5188 76
imp 5160 5189
imp 5190 76
imp 5191 76
imp 3216 5192
imp 5193 76
imp 5182 5194
imp 5178 5195
= 215 945
imp 5197 76
all 5198
imp 5199 76
imp 5200 76
imp 943 5201
imp 5202 76
* 816 17
s 5204
= 7 5205
imp 5206 76
all 5207
imp 5208 76
* 1 5205
+ 5210 5
= 215 5211
imp 5212 76
all 5213
imp 5214 76
imp 5215 76
imp 5209 5216
imp 5217 76
= 732 975
imp 5219 76
all 5220
imp 5221 76
imp 5222 76
imp 973 5223
imp 5224 76
= 732 990
imp 5226 76
all 5227
imp 5228 76
imp 5229 76
imp 988 5230
imp 5231 76
imp 5232 894
imp 5225 5233
imp 853 5234
imp 2177 5235
all 5236
all 5237
all 5238
all 5239
imp 5240 76
imp 5218 5241
imp 5242 76
imp 5243 76
imp 5203 5244
imp 5245 76
imp 4468 1030
imp 2345 5247
all 5248
all 5249
imp 725 5234
imp 2177 5251
all 5252
all 5253
all 5254
all 5255
imp 5256 76
imp 5218 5257
imp 5258 76
imp 5259 76
imp 5203 5260
imp 5261 76
imp 5250 5262
imp 5246 5263
all 5264
* 1262 17
s 5266
= 7 5267
imp 5268 76
all 5269
imp 5270 76
* 1 5267
+ 5272 5
= 99 5273
imp 5274 76
all 5275
imp 5276 76
imp 5277 76
imp 5271 5278
imp 5279 76
imp 997 2313
imp 982 5281
imp 4519 5282
imp 2302 5283
all 5284
all 5285
all 5286
all 5287
imp 5288 76
imp 5280 5289
imp 5290 76
imp 5291 76
imp 952 5292
imp 5293 76
= 156 757
imp 5295 76
all 5296
imp 5297 76
imp 4548 3033
imp 5298 5299
all 5300
all 5301
imp 3798 5282
imp 2302 5303
all 5304
all 5305
all 5306
all 5307
imp 5308 76
imp 5280 5309
imp 5310 76
imp 5311 76
imp 952 5312
imp 5313 76
imp 5302 5314
imp 5294 5315
all 5316
all 5317
* 1985 17
s 5319
= 7 5320
imp 5321 76
all 5322
imp 5323 76
* 1 5320
+ 5325 5
= 99 5326
imp 5327 76
all 5328
imp 5329 76
imp 5330 76
imp 5324 5331
imp 5332 76
imp 997 2418
imp 982 5334
imp 4614 5335
imp 2407 5336
all 5337
all 5338
all 5339
all 5340
imp 5341 76
imp 5333 5342
imp 5343 76
imp 5344 76
imp 952 5345
imp 5346 76
= 716 1038
imp 5348 76
all 5349
imp 5350 76
imp 5351 76
imp 1036 5352
imp 5353 76
imp 4643 5354
imp 2974 5355
all 5356
all 5357
= 757 1054
imp 5359 76
all 5360
imp 5361 76
imp 5362 76
imp 1053 5363
imp 5364 76
imp 5365 5335
imp 2407 5366
all 5367
all 5368
all 5369
all 5370
imp 5371 76
imp 5333 5372
imp 5373 76
imp 5374 76
imp 952 5375
imp 5376 76
imp 5358 5377
imp 5347 5378
all 5379
all 5380
all 5381
= 7 3331
imp 5383 76
all 5384
imp 5385 76
+ 3336 5
= 99 5387
imp 5388 76
all 5389
imp 5390 76
imp 5391 76
imp 5386 5392
imp 5393 76
* 213 884
s 5395
= 377 5396
imp 5397 76
all 5398
imp 5399 76
* 1 5396
+ 5401 99
= 2303 5402
imp 5403 76
all 5404
imp 5405 76
imp 5406 76
imp 5400 5407
imp 5408 76
imp 997 2873
imp 982 5410
imp 5409 5411
imp 3303 5412
all 5413
all 5414
all 5415
all 5416
imp 5417 76
imp 5394 5418
imp 5419 76
imp 5420 76
imp 952 5421
imp 5422 76
* 155 757
s 5424
= 7 5425
imp 5426 76
all 5427
imp 5428 76
* 1 5425
+ 5430 5
= 833 5431
imp 5432 76
all 5433
imp 5434 76
imp 5435 76
imp 5429 5436
imp 5437 76
imp 5438 1045
imp 3004 5439
all 5440
all 5441
imp 1061 5411
imp 3303 5443
all 5444
all 5445
all 5446
all 5447
imp 5448 76
imp 5394 5449
imp 5450 76
imp 5451 76
imp 952 5452
imp 5453 76
imp 5442 5454
imp 5423 5455
all 5456
all 5457
all 5458
all 5459
= 99 4354
imp 5461 76
all 5462
imp 5463 76
imp 5464 76
imp 4352 5465
imp 5466 76
= 2408 718
imp 5468 76
all 5469
imp 5470 76
imp 5471 76
imp 715 5472
imp 5473 76
imp 997 2932
imp 982 5475
imp 5474 5476
imp 3420 5477
all 5478
all 5479
all 5480
all 5481
imp 5482 76
imp 5467 5483
imp 5484 76
imp 5485 76
imp 952 5486
imp 5487 76
= 884 1023
imp 5489 76
all 5490
imp 5491 76
imp 5492 76
imp 1021 5493
imp 5494 76
imp 5495 1045
imp 3624 5496
all 5497
all 5498
imp 1061 5476
imp 3420 5500
all 5501
all 5502
all 5503
all 5504
imp 5505 76
imp 5467 5506
imp 5507 76
imp 5508 76
imp 952 5509
imp 5510 76
imp 5499 5511
imp 5488 5512
all 5513
all 5514
all 5515
all 5516
all 5517
imp 725 4441
imp 3564 5519
all 5520
all 5521
all 5522
all 5523
imp 5524 76
imp 4439 5525
imp 5526 76
imp 5527 76
imp 952 5528
imp 5529 76
imp 3759 1046
all 5531
all 5532
imp 5533 4484
imp 5530 5534
all 5535
all 5536
all 5537
all 5538
all 5539
all 5540
imp 725 4521
imp 708 5542
all 5543
all 5544
all 5545
all 5546
imp 5547 76
imp 967 5548
imp 5549 76
imp 5550 76
imp 952 5551
imp 5552 76
imp 1061 4521
imp 708 5554
all 5555
all 5556
all 5557
all 5558
imp 5559 76
imp 967 5560
imp 5561 76
imp 5562 76
imp 952 5563
imp 5564 76
imp 1049 5565
imp 5553 5566
all 5567
all 5568
all 5569
all 5570
all 5571
all 5572
all 5573
spec 1083 492 1201
spec 5574 440 5575
spec 5541 353 5576
spec 5518 215 5577
spec 5460 114 5578
spec 5382 99 5579
spec 5318 17 5580
spec 5265 5 5581
spec 5196 1 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
gen 5588
gen 5589
gen 5590
gen 5591
gen 5592
mp 1094 5145 5593
intro 5594
* 2057 215
s 5596
= 214 5597
imp 5598 76
all 5599
imp 5600 76
* 1 5597
+ 5602 114
= 353 5603
imp 5604 76
all 5605
imp 5606 76
imp 5607 76
imp 5601 5608
imp 5609 76
imp 3450 2088
imp 3435 5611
imp 3798 5612
imp 5164 5613
all 5614
all 5615
all 5616
all 5617
imp 5618 76
imp 5610 5619
imp 5620 76
imp 5621 76
imp 3401 5622
imp 5623 76
* 2057 440
s 5625
= 377 5626
imp 5627 76
all 5628
imp 5629 76
* 1 5626
+ 5631 99
= 492 5632
imp 5633 76
all 5634
imp 5635 76
imp 5636 76
imp 5630 5637
imp 5638 76
* 732 99
+ 5640 17
= 1 5641
= 377 2754
imp 5643 76
all 5644
imp 5645 76
+ 2759 99
= 17 5647
imp 5648 76
all 5649
imp 5650 76
imp 5651 76
imp 5646 5652
imp 5653 76
imp 4519 2315
imp 2772 5655
all 5656
all 5657
all 5658
all 5659
imp 5660 76
imp 5654 5661
imp 5662 76
imp 5663 76
imp 815 5664
imp 5665 76
imp 5666 76
all 5667
imp 5668 76
imp 5669 76
all 5670
imp 5671 76
imp 5642 5672
imp 1390 5673
imp 5639 5674
imp 5624 5675
* 816 353
s 5677
= 1119 5678
imp 5679 76
all 5680
imp 5681 76
* 1 5678
+ 5683 215
= 440 5684
imp 5685 76
all 5686
imp 5687 76
imp 5688 76
imp 5682 5689
imp 5690 76
imp 3591 894
imp 3576 5692
imp 853 5693
imp 2177 5694
all 5695
all 5696
all 5697
all 5698
imp 5699 76
imp 5691 5700
imp 5701 76
imp 5702 76
imp 3545 5703
imp 5704 76
* 816 492
s 5706
= 156 5707
imp 5708 76
all 5709
imp 5710 76
* 1 5707
+ 5712 17
= 732 5713
imp 5714 76
all 5715
imp 5716 76
imp 5717 76
imp 5711 5718
imp 5719 76
* 709 114
+ 5721 5
= 1 5722
= 377 2799
imp 5724 76
all 5725
imp 5726 76
+ 2804 99
= 17 5728
imp 5729 76
all 5730
imp 5731 76
imp 5732 76
imp 5727 5733
imp 5734 76
imp 4614 2420
imp 2817 5736
all 5737
all 5738
all 5739
all 5740
imp 5741 76
imp 5735 5742
imp 5743 76
imp 5744 76
imp 815 5745
imp 5746 76
imp 5747 76
all 5748
imp 5749 76
imp 5750 76
all 5751
imp 5752 76
imp 5723 5753
imp 2237 5754
imp 5720 5755
imp 5705 5756
all 5757
* 331 440
s 5759
= 406 5760
imp 5761 76
all 5762
imp 5763 76
* 1 5760
+ 5765 0
= 492 5766
imp 5767 76
all 5768
imp 5769 76
imp 5770 76
imp 5764 5771
imp 5772 76
* 1262 440
s 5774
= 377 5775
imp 5776 76
all 5777
imp 5778 76
* 1 5775
+ 5780 99
= 492 5781
imp 5782 76
all 5783
imp 5784 76
imp 5785 76
imp 5779 5786
imp 5787 76
= 156 3785
imp 5789 76
all 5790
imp 5791 76
+ 3790 17
= 704 5793
imp 5794 76
all 5795
imp 5796 76
imp 5797 76
imp 5792 5798
imp 5799 76
* 460 716
s 5801
= 7 5802
imp 5803 76
all 5804
imp 5805 76
* 1 5802
+ 5807 5
= 704 5808
imp 5809 76
all 5810
imp 5811 76
imp 5812 76
imp 5806 5813
imp 5814 76
imp 5815 2313
imp 5800 5816
imp 4519 5817
imp 2302 5818
all 5819
all 5820
all 5821
all 5822
imp 5823 76
imp 5788 5824
imp 5825 76
imp 5826 76
imp 5773 5827
imp 5828 76
* 1262 732
s 5830
= 156 5831
imp 5832 76
all 5833
imp 5834 76
* 1 5831
+ 5836 17
= 709 5837
imp 5838 76
all 5839
imp 5840 76
imp 5841 76
imp 5835 5842
imp 5843 76
* 716 17
+ 5845 5
= 1 5846
= 377 2844
imp 5848 76
all 5849
imp 5850 76
+ 2849 99
= 17 5852
imp 5853 76
all 5854
imp 5855 76
imp 5856 76
imp 5851 5857
imp 5858 76
imp 5409 2875
imp 2862 5860
all 5861
all 5862
all 5863
all 5864
imp 5865 76
imp 5859 5866
imp 5867 76
imp 5868 76
imp 815 5869
imp 5870 76
imp 5871 76
all 5872
imp 5873 76
imp 5874 76
all 5875
imp 5876 76
imp 5847 5877
imp 2345 5878
imp 5844 5879
imp 5829 5880
all 5881
all 5882
= 732 680
imp 5884 76
all 5885
imp 5886 76
imp 5887 76
imp 678 5888
imp 5889 76
* 1985 114
s 5891
= 377 5892
imp 5893 76
all 5894
imp 5895 76
* 1 5892
+ 5897 99
= 732 5898
imp 5899 76
all 5900
imp 5901 76
imp 5902 76
imp 5896 5903
imp 5904 76
= 757 734
imp 5906 76
all 5907
imp 5908 76
imp 5909 76
imp 731 5910
imp 5911 76
= 757 749
imp 5913 76
all 5914
imp 5915 76
imp 5916 76
imp 747 5917
imp 5918 76
imp 5919 2418
imp 5912 5920
imp 4614 5921
imp 2407 5922
all 5923
all 5924
all 5925
all 5926
imp 5927 76
imp 5905 5928
imp 5929 76
imp 5930 76
imp 5890 5931
imp 5932 76
* 1985 709
s 5934
= 156 5935
imp 5936 76
all 5937
imp 5938 76
* 1 5935
+ 5940 17
= 716 5941
imp 5942 76
all 5943
imp 5944 76
imp 5945 76
imp 5939 5946
imp 5947 76
* 704 17
+ 5949 5
= 1 5950
= 377 2903
imp 5952 76
all 5953
imp 5954 76
+ 2908 99
= 17 5956
imp 5957 76
all 5958
imp 5959 76
imp 5960 76
imp 5955 5961
imp 5962 76
* 213 2303
s 5964
= 377 5965
imp 5966 76
all 5967
imp 5968 76
* 1 5965
+ 5970 99
= 2408 5971
imp 5972 76
all 5973
imp 5974 76
imp 5975 76
imp 5969 5976
imp 5977 76
imp 5978 2934
imp 2921 5979
all 5980
all 5981
all 5982
all 5983
imp 5984 76
imp 5963 5985
imp 5986 76
imp 5987 76
imp 815 5988
imp 5989 76
imp 5990 76
all 5991
imp 5992 76
imp 5993 76
all 5994
imp 5995 76
imp 5951 5996
imp 5298 5997
imp 5948 5998
imp 5933 5999
all 6000
all 6001
all 6002
= 377 3286
imp 6004 76
all 6005
imp 6006 76
+ 3291 99
= 215 6008
imp 6009 76
all 6010
imp 6011 76
imp 6012 76
imp 6007 6013
imp 6014 76
imp 5409 3317
imp 3303 6016
all 6017
all 6018
all 6019
all 6020
imp 6021 76
imp 6015 6022
imp 6023 76
imp 6024 76
imp 687 6025
imp 6026 76
* 2074 716
s 6028
= 156 6029
imp 6030 76
all 6031
imp 6032 76
* 1 6029
+ 6034 17
= 704 6035
imp 6036 76
all 6037
imp 6038 76
imp 6039 76
imp 6033 6040
imp 6041 76
* 757 17
+ 6043 5
= 1 6044
* 213 2408
s 6046
= 377 6047
imp 6048 76
all 6049
imp 6050 76
* 1 6047
+ 6052 99
= 2863 6053
imp 6054 76
all 6055
imp 6056 76
imp 6057 76
imp 6051 6058
imp 6059 76
imp 6060 3111
imp 3098 6061
all 6062
all 6063
all 6064
all 6065
imp 6066 76
imp 3363 6067
imp 6068 76
imp 6069 76
imp 815 6070
imp 6071 76
imp 6072 76
all 6073
imp 6074 76
imp 6075 76
all 6076
imp 6077 76
imp 6045 6078
imp 2974 6079
imp 6042 6080
imp 6027 6081
all 6082
all 6083
all 6084
all 6085
* 834 114
s 6087
= 377 6088
imp 6089 76
all 6090
imp 6091 76
* 1 6088
+ 6093 99
= 215 6094
imp 6095 76
all 6096
imp 6097 76
imp 6098 76
imp 6092 6099
imp 6100 76
imp 756 2932
imp 741 6102
imp 5474 6103
imp 3420 6104
all 6105
all 6106
all 6107
all 6108
imp 6109 76
imp 6101 6110
imp 6111 76
imp 6112 76
imp 687 6113
imp 6114 76
* 834 353
s 6116
= 156 6117
imp 6118 76
all 6119
imp 6120 76
* 1 6117
+ 6122 17
= 757 6123
imp 6124 76
all 6125
imp 6126 76
imp 6127 76
imp 6121 6128
imp 6129 76
* 833 17
+ 6131 5
= 1 6132
= 2922 846
imp 6134 76
all 6135
imp 6136 76
imp 6137 76
imp 844 6138
imp 6139 76
imp 6140 3170
imp 3157 6141
all 6142
all 6143
all 6144
all 6145
imp 6146 76
imp 3494 6147
imp 6148 76
imp 6149 76
imp 815 6150
imp 6151 76
imp 6152 76
all 6153
imp 6154 76
imp 6155 76
all 6156
imp 6157 76
imp 6133 6158
imp 3004 6159
imp 6130 6160
imp 6115 6161
all 6162
all 6163
all 6164
all 6165
all 6166
= 377 3607
imp 6168 76
all 6169
imp 6170 76
+ 3612 99
= 215 6172
imp 6173 76
all 6174
imp 6175 76
imp 6176 76
imp 6171 6177
imp 6178 76
imp 756 3109
imp 741 6180
imp 725 6181
imp 3564 6182
all 6183
all 6184
all 6185
all 6186
imp 6187 76
imp 6179 6188
imp 6189 76
imp 6190 76
imp 687 6191
imp 6192 76
= 156 3547
imp 6194 76
all 6195
imp 6196 76
+ 3552 17
= 440 6198
imp 6199 76
all 6200
imp 6201 76
imp 6202 76
imp 6197 6203
imp 6204 76
imp 853 3661
imp 3648 6206
all 6207
all 6208
all 6209
all 6210
imp 6211 76
imp 3643 6212
imp 6213 76
imp 6214 76
imp 815 6215
imp 6216 76
imp 6217 76
all 6218
imp 6219 76
imp 6220 76
all 6221
imp 6222 76
imp 3627 6223
imp 3624 6224
imp 6205 6225
imp 6193 6226
all 6227
all 6228
all 6229
all 6230
all 6231
all 6232
imp 756 3168
imp 741 6234
imp 725 6235
imp 708 6236
all 6237
all 6238
all 6239
all 6240
imp 6241 76
imp 703 6242
imp 6243 76
imp 6244 76
imp 687 6245
imp 6246 76
imp 853 3811
imp 838 6248
all 6249
all 6250
all 6251
all 6252
imp 6253 76
imp 832 6254
imp 6255 76
imp 6256 76
imp 815 6257
imp 6258 76
imp 6259 76
all 6260
imp 6261 76
imp 6262 76
all 6263
imp 6264 76
imp 3762 6265
imp 3759 6266
imp 796 6267
imp 6247 6268
all 6269
all 6270
all 6271
all 6272
all 6273
all 6274
all 6275
spec 926 492 1201
spec 6276 440 6277
spec 6233 353 6278
spec 6167 215 6279
spec 6086 114 6280
spec 6003 99 6281
spec 5883 17 6282
spec 5758 5 6283
spec 5676 1 6284
intro 6285
gen 6286
gen 6287
gen 6288
gen 6289
gen 6290
gen 6291
gen 6292
gen 6293
gen 6294
mp 937 5595 6295
intro 6296
imp 491 3005
all 6298
all 6299
imp 6300 76
imp 526 6301
imp 6302 76
imp 6303 76
all 6304
imp 6305 76
imp 6306 76
all 6307
imp 6308 76
all 3046
all 3068
all 6311
spec 666 99 1201
spec 6312 17 6313
spec 6310 5 6314
spec 6309 1 6315
intro 6316
gen 6317
gen 6318
gen 6319
gen 6320
mp 672 6297 6321
intro 6322
imp 2046 76
all 6324
imp 6325 76
imp 554 6326
spec 573 5 1201
spec 6327 1 6328
= 0 1
imp 6330 76
imp 6331 554
imp 84 6332
spec 197 0 1201
spec 6333 1 6334
mp 84 6335 1759
refl 0
law 6337
subst 178 0 1 1201 6338
mp 178 1201 6339
intro 6340
mp 6331 6336 6341
mp 554 6329 6342
imp 575 178
+ 135 1
= 6345 114
imp 6346 76
imp 585 6347
imp 6348 76
imp 6349 76
all 6350
imp 6351 76
imp 581 6352
imp 6353 76
imp 6344 6354
imp 6355 76
imp 6356 76
all 6357
imp 6358 76
= 99 0
imp 6360 178
= 406 114
imp 6362 76
all 6363
imp 6364 76
= 7 215
imp 6366 76
all 6367
imp 6368 76
+ 2548 1
= 6370 215
imp 6371 76
imp 6369 6372
imp 6373 76
imp 6374 76
all 6375
imp 6376 76
imp 6365 6377
imp 6378 76
imp 6361 6379
imp 6380 76
imp 6381 76
all 6382
imp 6383 76
spec 6382 5 1201
imp 6360 575
* 114 99
+ 6387 1
= 6388 215
imp 6389 76
imp 6369 6390
imp 6391 76
imp 6392 76
all 6393
imp 6394 76
imp 6365 6395
imp 6396 76
imp 6386 6397
imp 6398 76
imp 591 6399
= 114 0
imp 6401 576
= 406 215
imp 6403 76
all 6404
imp 6405 76
= 7 353
imp 6407 76
all 6408
imp 6409 76
= 2547 353
imp 6411 76
imp 6410 6412
imp 6413 76
imp 6414 76
all 6415
imp 6416 76
imp 6406 6417
imp 6418 76
imp 6402 6419
imp 6420 76
imp 6374 6421
all 6422
= 561 353
imp 6424 76
imp 560 6425
imp 6426 76
= 587 440
imp 6428 76
imp 585 6429
imp 6430 76
imp 6431 76
all 6432
imp 6433 76
imp 581 6434
imp 6435 76
imp 577 6436
imp 6437 76
imp 6427 6438
all 6439
all 6440
spec 602 99 1201
spec 6441 17 6442
spec 6423 5 6443
spec 6400 1 6444
mp 565 6445 1201
mp 598 6385 6446
intro 6447
mp 6384 1201 6448
intro 6449
gen 6450
mp 567 1201 6451
intro 6452
dne 6453
mp 6359 1201 6454
intro 6455
gen 6456
mp 570 6343 6457
intro 6458
dne 6459
mp 615 1201 6460
intro 6461
= 0 0
imp 178 6463
* 5 0
+ 6465 1
= 6466 17
imp 6467 76
imp 209 6468
imp 6469 76
imp 6470 76
all 6471
imp 6472 76
imp 554 6473
imp 6474 76
imp 6464 6475
imp 6476 76
spec 613 0 1201
intro 6338
mp 6464 1201 6479
imp 554 6331
spec 176 0 1201
spec 6481 1 6482
mp 554 6483 1201
mp 6330 6484 1624
intro 6485
dne 6486
intro 6487
mp 6474 6480 6488
intro 6489
mp 6477 6478 6490
intro 6491
mp 615 1201 6492
intro 6493
mp 179 6462 6494
intro 6495
dne 6496
gen 6497
gen 6498
mp 617 6323 6499
intro 6500
= 0 17
spec 6481 17 6482
= 406 155
imp 6504 76
all 6505
imp 6506 76
imp 173 554
imp 6507 6508
imp 95 554
imp 608 6510
all 6511
spec 112 331 1201
spec 6512 180 6513
spec 6509 17 6514
imp 84 410
spec 162 0 1201
spec 6516 1 6517
mp 84 6518 1759
mp 410 6515 6519
mp 560 1201 1201
intro 6521
intro 6522
mp 564 1201 6523
intro 6524
dne 6525
mp 560 6520 6526
mp 581 6503 6527
= 1 99
refl 17
law 6530
subst 6529 17 0 1201 6531
mp 6502 6528 6532
intro 6533
dne 6534
intro 6535
mp 577 1201 6536
spec 592 1 1201
mp 565 6538 1201
intro 6539
intro 6540
mp 595 6537 6541
intro 6542
intro 6543
gen 6544
gen 6545
gen 6546
gen 6547
mp 603 6501 6548
intro 6549
spec 555 1 1201
mp 554 6551 1201
imp 6352 76
all 6553
imp 6554 76
= 561 215
imp 6556 76
imp 560 6557
imp 6558 76
imp 6559 76
all 6560
imp 6561 76
imp 6562 76
all 6563
imp 6564 76
= 1 17
refl 5
law 6567
subst 6566 5 180 1201 6568
= 7 155
imp 6570 76
all 6571
imp 6572 76
* 155 1
+ 6574 5
= 6575 114
imp 6576 76
all 6577
imp 6578 76
imp 6579 76
imp 6573 6580
imp 6581 76
imp 6582 76
all 6583
spec 422 1 1201
spec 421 17 6585
= 7 213
imp 6587 76
all 6588
imp 6589 76
* 236 5
+ 6591 1
= 6592 215
imp 6593 76
imp 6590 6594
imp 6595 76
imp 6596 76
all 6597
imp 6598 76
imp 6599 76
all 6600
imp 6601 76
= 7 216
imp 6603 76
all 6604
imp 6605 76
+ 221 1
= 6607 353
imp 6608 76
imp 6606 6609
imp 6610 76
imp 6611 76
all 6612
imp 6613 76
imp 6614 76
all 6615
imp 6616 76
spec 6615 1 1201
imp 240 6577
imp 6619 76
spec 6597 5 1201
mp 240 1201 1201
mp 6576 6622 1201
intro 6623
mp 6620 6621 6624
intro 6625
mp 6599 6618 6626
intro 6627
mp 6617 1201 6628
intro 6629
gen 6630
mp 6578 1201 6631
intro 6632
dne 6633
intro 6634
mp 6579 1201 1201
intro 6636
intro 6637
mp 6581 1201 6638
intro 6639
dne 6640
mp 6579 6635 6641
intro 6642
mp 6573 1201 1201
intro 6644
intro 6645
mp 6581 1201 6646
intro 6647
dne 6648
mp 6573 6643 6649
intro 6650
mp 6582 6651 1201
mp 6602 1201 6652
intro 6653
gen 6654
mp 6584 6586 6655
intro 6656
dne 6657
subst 6565 180 5 6569 6658
mp 6555 1201 6659
intro 6660
gen 6661
mp 183 6552 6662
intro 6663
dne 6664
intro 6665
gen 6666
gen 6667
mp 574 6550 6668
intro 6669
spec 185 1 1201
mp 179 6671 6486
intro 6672
gen 6673
mp 556 6670 6674
intro 6675
imp 1823 76
= 99 1902
imp 6678 76
imp 1901 6679
imp 6680 76
imp 6681 76
all 6682
imp 6683 76
* 216 17
s 6685
= 7 6686
imp 6687 76
all 6688
imp 6689 76
* 1 6686
+ 6691 5
= 99 6692
imp 6693 76
all 6694
imp 6695 76
imp 6696 76
imp 6690 6697
imp 6698 76
imp 6699 76
all 6700
= 215 275
imp 6702 76
all 6703
imp 6704 76
imp 6705 76
imp 273 6706
imp 6707 76
imp 6708 76
all 6709
imp 6710 76
all 6711
spec 433 5 1201
spec 6712 1 6713
spec 431 99 6714
= 377 2208
imp 6716 76
all 6717
imp 6718 76
+ 2213 99
= 17 6720
imp 6721 76
all 6722
imp 6723 76
imp 6724 76
imp 6719 6725
imp 6726 76
imp 6727 76
imp 2206 6728
imp 6729 76
imp 6730 76
imp 348 6731
imp 6732 76
imp 6733 76
all 6734
imp 6735 76
imp 6736 76
all 6737
imp 6738 76
= 114 1955
imp 6740 76
imp 6739 6741
imp 6742 76
imp 6743 76
all 6744
imp 6745 76
spec 6744 1 1201
= 114 341
imp 6748 76
all 6749
imp 6750 76
imp 6751 76
imp 339 6752
imp 6753 76
= 353 275
imp 6755 76
all 6756
imp 6757 76
imp 6758 76
imp 273 6759
imp 6760 76
= 353 1778
imp 6762 76
all 6763
imp 6764 76
imp 6765 76
imp 1777 6766
imp 6767 76
imp 6761 6768
imp 1770 6769
all 6770
all 6771
= 156 1791
imp 6773 76
all 6774
imp 6775 76
+ 1796 17
= 114 6777
imp 6778 76
all 6779
imp 6780 76
imp 6781 76
imp 6776 6782
imp 6783 76
imp 6784 76
imp 6772 6785
imp 6786 76
imp 6787 76
imp 6754 6788
imp 6789 76
imp 6790 76
all 6791
imp 6792 76
spec 1899 17 1201
= 333 939
imp 6795 76
all 6796
imp 6797 76
+ 944 331
= 99 6799
imp 6800 76
all 6801
imp 6802 76
imp 6803 76
imp 6798 6804
imp 6805 76
* 357 114
s 6807
= 495 6808
imp 6809 76
all 6810
imp 6811 76
* 1 6808
+ 6813 493
= 215 6814
imp 6815 76
all 6816
imp 6817 76
imp 6818 76
imp 6812 6819
imp 6820 76
imp 4327 6821
imp 491 6822
all 6823
all 6824
imp 6825 6700
imp 6826 76
imp 6827 76
imp 6806 6828
imp 6829 76
spec 6791 5 1201
mp 6806 1201 1201
= 377 688
imp 6833 76
all 6834
imp 6835 76
* 236 215
s 6837
= 7 6838
imp 6839 76
all 6840
imp 6841 76
* 1 6838
+ 6843 5
= 353 6844
imp 6845 76
all 6846
imp 6847 76
imp 6848 76
imp 6842 6849
imp 6850 76
s 236
* 6852 215
s 6853
= 1773 6854
imp 6855 76
all 6856
imp 6857 76
* 1 6854
+ 6859 1771
= 353 6860
imp 6861 76
all 6862
imp 6863 76
imp 6864 76
imp 6858 6865
imp 6866 76
imp 6851 6867
imp 6836 6868
= 156 2057
imp 6870 76
all 6871
imp 6872 76
* 357 353
s 6874
= 1861 6875
imp 6876 76
all 6877
imp 6878 76
* 1 6875
+ 6880 1859
= 440 6881
imp 6882 76
all 6883
imp 6884 76
imp 6885 76
imp 6879 6886
imp 6887 76
imp 1045 6888
imp 6873 6889
all 6890
spec 6891 5 1201
spec 6869 1 6892
= 2525 1120
imp 6894 76
all 6895
imp 6896 76
= 377 5
imp 6898 76
all 6899
imp 6900 76
imp 2534 6901
imp 1503 6902
= 214 17
imp 6904 76
all 6905
imp 6906 76
= 214 5
imp 6908 76
all 6909
imp 6910 76
imp 95 6911
imp 6907 6912
all 6913
spec 112 6 1201
spec 6914 353 6915
spec 6903 435 6916
mp 491 6917 1201
spec 89 353 1201
mp 6897 6918 6919
mp 1214 6893 6920
mp 4327 6921 1201
intro 6922
intro 6923
gen 6924
gen 6925
mp 6825 1201 6926
mp 6699 6927 1201
intro 6928
mp 6827 6832 6929
intro 6930
mp 6830 6831 6931
intro 6932
mp 6793 6794 6933
intro 6934
mp 1901 1201 6935
* 1218 17
s 6937
= 356 6938
imp 6939 76
all 6940
imp 6941 76
* 1 6938
+ 6943 354
= 99 6944
imp 6945 76
all 6946
imp 6947 76
imp 6948 76
imp 6942 6949
imp 6950 76
= 214 6938
imp 6952 76
all 6953
imp 6954 76
+ 6943 114
= 99 6956
imp 6957 76
all 6958
imp 6959 76
imp 6960 76
imp 6955 6961
imp 6962 76
* 1831 99
s 6964
= 1119 6965
imp 6966 76
all 6967
imp 6968 76
* 1 6965
+ 6970 215
= 114 6971
imp 6972 76
all 6973
imp 6974 76
imp 6975 76
imp 6969 6976
imp 6977 76
= 7 6965
imp 6979 76
all 6980
imp 6981 76
+ 6970 5
= 114 6983
imp 6984 76
all 6985
imp 6986 76
imp 6987 76
imp 6982 6988
imp 6989 76
= 114 1
imp 6990 6991
imp 6978 6992
* 1246 114
s 6994
= 156 6995
imp 6996 76
all 6997
imp 6998 76
* 1 6995
+ 7000 17
= 215 7001
imp 7002 76
all 7003
imp 7004 76
imp 7005 76
imp 6999 7006
imp 7007 76
= 7 6995
imp 7009 76
all 7010
imp 7011 76
+ 7000 5
= 215 7013
imp 7014 76
all 7015
imp 7016 76
imp 7017 76
imp 7012 7018
imp 7019 76
imp 7020 91
imp 7008 7021
all 7022
= 156 6838
imp 7024 76
all 7025
imp 7026 76
+ 6843 17
= 353 7028
imp 7029 76
all 7030
imp 7031 76
imp 7032 76
imp 7027 7033
imp 7034 76
imp 6851 91
imp 7035 7036
all 7037
all 7038
= 440 304
imp 7040 76
all 7041
imp 7042 76
imp 7043 76
imp 302 7044
imp 7045 76
= 440 316
imp 7047 76
all 7048
imp 7049 76
imp 7050 76
imp 315 7051
imp 7052 76
imp 7053 91
imp 7046 7054
all 7055
all 7056
all 7057
spec 329 17 1201
spec 7058 5 7059
spec 7039 213 7060
spec 7023 99 7061
spec 6993 1902 7062
mp 6963 7063 1201
= 1119 216
imp 7065 76
all 7066
imp 7067 76
= 1683 435
imp 7069 76
all 7070
imp 7071 76
* 435 99
s 7073
= 7 7074
imp 7075 76
all 7076
imp 7077 76
* 1 7074
+ 7079 5
= 114 7080
imp 7081 76
all 7082
imp 7083 76
imp 7084 76
imp 7078 7085
imp 7086 76
= 443 6965
imp 7088 76
all 7089
imp 7090 76
+ 6970 441
= 114 7092
imp 7093 76
all 7094
imp 7095 76
imp 7096 76
imp 7091 7097
imp 7098 76
imp 7087 7099
imp 7072 7100
imp 1214 6822
all 7102
spec 7103 114 1201
spec 7101 1 7104
spec 79 213 1201
mp 7068 7105 7106
mp 6699 7107 1201
mp 6951 7064 7108
mp 6678 6936 7109
intro 7110
mp 6681 6747 7111
intro 7112
mp 6746 1201 7113
intro 7114
gen 7115
mp 6701 6715 7116
intro 7117
dne 7118
intro 7119
mp 475 1201 1201
intro 7121
intro 7122
mp 477 1201 7123
intro 7124
dne 7125
mp 475 7120 7126
intro 7127
mp 459 1201 1201
intro 7129
intro 7130
mp 477 1201 7131
intro 7132
dne 7133
mp 459 7128 7134
intro 7135
mp 478 1201 1201
intro 7137
intro 7138
mp 480 1201 7139
intro 7140
dne 7141
mp 478 7136 7142
intro 7143
mp 348 1201 1201
intro 7145
intro 7146
mp 480 1201 7147
intro 7148
dne 7149
mp 348 7144 7150
intro 7151
mp 481 7152 1201
mp 6684 1201 7153
intro 7154
gen 7155
mp 483 1201 7156
intro 7157
dne 7158
mp 6677 1201 7159
intro 7160
gen 7161
mp 486 1201 7162
intro 7163
dne 7164
intro 7165
gen 7166
gen 7167
gen 7168
mp 550 6676 7169
intro 7170
imp 291 76
all 7172
* 298 1
+ 7174 5
= 7175 17
imp 7176 76
all 7177
imp 7178 76
imp 7179 76
imp 315 7180
imp 7181 76
imp 7182 76
all 7183
imp 7184 76
* 180 5
spec 422 7186 1201
spec 7185 17 7187
imp 323 76
all 7189
imp 7190 76
spec 7189 1 1201
= 7175 215
imp 7193 76
all 7194
imp 7195 76
imp 7196 76
imp 315 7197
imp 7198 76
imp 7199 323
* 4391 1
+ 7201 5
= 7202 353
imp 7203 76
all 7204
imp 7205 76
imp 7206 76
imp 4395 7207
imp 7208 76
imp 7209 4404
all 7210
= 284 440
imp 7212 76
all 7213
imp 7214 76
imp 7215 76
imp 273 7216
imp 7217 76
= 440 275
imp 7219 76
all 7220
imp 7221 76
imp 7222 76
imp 273 7223
imp 7224 76
imp 7218 7225
all 7226
all 7227
spec 427 99 1201
spec 7228 17 7229
spec 7211 5 7230
spec 7200 1 7231
mp 291 7232 1201
mp 282 7192 7233
intro 7234
mp 7191 1201 7235
intro 7236
gen 7237
mp 7173 7188 7238
intro 7239
dne 7240
gen 7241
gen 7242
gen 7243
mp 434 7171 7244
intro 7245
mp 273 1201 1201
intro 7247
intro 7248
mp 290 1201 7249
intro 7250
dne 7251
mp 273 1201 7252
mp 288 1201 1201
intro 7254
intro 7255
mp 290 1201 7256
intro 7257
dne 7258
spec 306 1 1201
= 215 1
* 298 5
+ 7262 17
= 7263 42
= 7174 303
spec 59 269 1201
spec 7265 1 7266
refl 284
law 7268
subst 7264 283 274 7267 7269
= 1 7263
subst 7271 284 114 1201 7269
subst 7261 284 275 7270 7272
mp 276 7260 7273
intro 7274
mp 308 1201 7275
intro 7276
gen 7277
mp 287 7259 7278
intro 7279
dne 7280
mp 279 7253 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 428 7246 7288
intro 7289
= 254 155
imp 7291 76
all 7292
imp 7293 76
imp 7294 76
imp 253 7295
imp 7296 76
imp 7297 76
all 7298
imp 7299 76
imp 421 7300
all 7301
= 6575 0
imp 7303 76
all 7304
imp 7305 76
imp 7306 76
imp 6573 7307
imp 7308 76
imp 7309 76
all 7310
imp 7311 76
ind 421
+ 51 0
= 7314 0
imp 7315 76
all 7316
imp 7317 76
imp 7318 76
imp 410 7319
imp 7320 76
spec 7310 0 1201
spec 410 1 1201
mp 410 1201 7323
* 180 0
+ 7325 0
= 7326 0
spec 7316 0 1201
* 6 0
+ 7329 0
= 7330 1
mul0 180
law 7332
add0 7325
law 7334
subst 7331 7325 0 7333 7335
mp 7327 7328 7336
intro 7337
mp 7318 7324 7338
intro 7339
mp 7321 7322 7340
intro 7341
mp 7312 7313 7342
+ 224 5
= 7344 236
imp 7345 76
all 7346
imp 7347 76
imp 7348 76
imp 6590 7349
imp 7350 76
imp 7351 76
all 7352
imp 7353 76
mp 415 1201 1201
intro 7355
intro 7356
mp 417 1201 7357
intro 7358
dne 7359
* 216 1
+ 7361 5
= 7362 213
imp 7363 76
all 7364
imp 7365 76
imp 7366 76
imp 6606 7367
imp 7368 76
imp 7369 76
all 7370
imp 7371 76
= 6 236
imp 7373 76
+ 357 1
= 7375 213
imp 7376 76
all 7377
imp 7378 76
+ 224 155
= 7380 236
imp 7381 76
all 7382
imp 7383 76
imp 7384 76
imp 7379 7385
imp 7386 76
spec 7370 6 1201
= 156 213
imp 7389 76
all 7390
imp 7391 76
= 155 1
imp 7393 76
+ 6852 1
= 7395 5
imp 7396 76
all 7397
imp 7398 76
imp 7394 7399
imp 6901 7400
spec 197 6 1201
spec 7401 236 7402
mp 7392 7403 1201
mp 7374 7404 1201
mp 7379 1201 7405
+ 241 6
= 7407 155
spec 7382 1 1201
+ 221 155
= 7410 1
s 254
+ 221 17
s 7413
= 7414 180
refl 7412
law 7416
subst 7415 254 17 1201 7417
addS 241 5
law 7419
subst 7411 7412 155 7418 7420
mp 7408 7409 7421
intro 7422
mp 7384 7406 7423
intro 7424
mp 7387 7388 7425
intro 7426
mp 7372 1201 7427
intro 7428
= 406 213
imp 7430 76
all 7431
imp 7432 76
+ 224 0
= 7434 236
imp 7435 76
all 7436
imp 7437 76
imp 7438 76
imp 7433 7439
imp 7440 76
spec 7370 0 1201
spec 410 99 1201
mp 7433 1201 7443
* 236 180
+ 7445 0
= 7446 155
spec 7436 180 1201
* 213 6
+ 7449 0
= 7450 1
+ 241 236
+ 221 213
= 7453 1
+ 57 1
+ 57 155
= 7455 7456
= 1 213
= 1 155
refl 6
law 7460
subst 7459 6 236 1201 7461
refl 236
law 7463
subst 7458 236 6 7462 7464
+ 51 6
refl 7466
law 7467
subst 7457 6 236 7465 7468
subst 7454 7407 155 7421 7469
mulS 236 1
law 7471
add0 7445
law 7473
subst 7451 7445 7452 7472 7474
subst 7451 7452 155 7470 7475
mp 7447 7448 7476
intro 7477
mp 7438 7444 7478
intro 7479
mp 7441 7442 7480
intro 7481
mp 7372 1201 7482
intro 7483
mp 7374 7429 7484
intro 7485
dne 7486
mp 7372 1201 7487
intro 7488
gen 7489
mp 414 7360 7490
intro 7491
dne 7492
intro 7493
mp 253 1201 1201
intro 7495
intro 7496
mp 417 1201 7497
intro 7498
dne 7499
mp 253 7494 7500
mp 7354 1201 7501
intro 7502
gen 7503
mp 420 1201 7504
intro 7505
dne 7506
intro 7507
gen 7508
mp 7302 7343 7509
gen 7510
mp 423 7290 7511
intro 7512
gen 6519
mp 411 7513 7514
intro 7515
= 5 331
= 17 331
= 214 939
imp 7519 76
all 7520
imp 7521 76
+ 944 114
= 99 7523
imp 7524 76
all 7525
imp 7526 76
imp 7527 76
imp 7522 7528
imp 7529 76
= 7 939
imp 7531 76
all 7532
imp 7533 76
+ 944 5
= 99 7535
imp 7536 76
all 7537
imp 7538 76
imp 7539 76
imp 7534 7540
imp 7541 76
= 99 1
imp 7542 7543
imp 7530 7544
= 156 3203
imp 7546 76
all 7547
imp 7548 76
+ 3208 17
= 114 7550
imp 7551 76
all 7552
imp 7553 76
imp 7554 76
imp 7549 7555
imp 7556 76
= 7 3203
imp 7558 76
all 7559
imp 7560 76
+ 3208 5
= 114 7562
imp 7563 76
all 7564
imp 7565 76
imp 7566 76
imp 7561 7567
imp 7568 76
imp 7569 91
imp 7557 7570
all 7571
= 353 304
imp 7573 76
all 7574
imp 7575 76
imp 7576 76
imp 302 7577
imp 7578 76
= 353 316
imp 7580 76
all 7581
imp 7582 76
imp 7583 76
imp 315 7584
imp 7585 76
imp 7586 91
imp 7579 7587
all 7588
all 7589
all 7590
spec 329 5 1201
spec 7591 1 7592
spec 327 0 7593
spec 7572 17 7594
spec 7545 331 7595
mp 389 7596 1201
mp 348 7597 1201
intro 7598
mp 389 1201 1201
intro 7600
intro 7601
mp 391 1201 7602
intro 7603
dne 7604
mp 389 7599 7605
intro 7606
mp 376 1201 1201
intro 7608
intro 7609
mp 391 1201 7610
intro 7611
dne 7612
mp 376 7607 7613
intro 7614
mp 392 1201 1201
intro 7616
intro 7617
mp 394 1201 7618
intro 7619
dne 7620
mp 392 7615 7621
intro 7622
mp 394 1201 7147
intro 7624
dne 7625
mp 348 7623 7626
intro 7627
mp 395 7628 1201
mp 7518 1201 7629
intro 7630
gen 7631
mp 397 1201 7632
intro 7633
dne 7634
mp 7517 1201 7635
intro 7636
gen 7637
mp 400 1201 7638
intro 7639
dne 7640
intro 7641
gen 7642
gen 7643
mp 405 7516 7644
intro 7645
+ 7174 17
= 7647 215
imp 7648 76
all 7649
imp 7650 76
imp 7651 76
imp 302 7652
imp 7653 76
* 855 1
+ 7655 99
= 7656 353
imp 7657 76
all 7658
imp 7659 76
imp 7660 76
imp 3235 7661
imp 7662 76
= 7 855
imp 7664 76
all 7665
imp 7666 76
+ 7655 5
= 7668 353
imp 7669 76
all 7670
imp 7671 76
imp 7672 76
imp 7667 7673
imp 7674 76
= 17 1
imp 7675 7676
imp 7663 7677
* 216 353
s 7679
= 156 7680
imp 7681 76
all 7682
imp 7683 76
* 7680 1
+ 7685 17
= 7686 440
imp 7687 76
all 7688
imp 7689 76
imp 7690 76
imp 7684 7691
imp 7692 76
= 7 7680
imp 7694 76
all 7695
imp 7696 76
+ 7685 5
= 7698 440
imp 7699 76
all 7700
imp 7701 76
imp 7702 76
imp 7697 7703
imp 7704 76
imp 7705 91
imp 7693 7706
all 7707
= 242 492
imp 7709 76
all 7710
imp 7711 76
imp 7712 76
imp 240 7713
imp 7714 76
= 254 492
imp 7716 76
all 7717
imp 7718 76
imp 7719 76
imp 253 7720
imp 7721 76
imp 7722 91
imp 7715 7723
all 7724
all 7725
spec 266 114 1201
spec 7726 268 7727
spec 7708 5 7728
spec 7678 1 7729
+ 860 5
= 353 7731
imp 7732 76
all 7733
imp 7734 76
imp 7735 76
imp 7667 7736
imp 7737 76
imp 7738 7675
* 1032 1
+ 7740 5
= 7741 440
imp 7742 76
all 7743
imp 7744 76
imp 7745 76
imp 1036 7746
imp 7747 76
imp 1045 7748
all 7749
= 492 275
imp 7751 76
all 7752
imp 7753 76
imp 7754 76
imp 273 7755
imp 7756 76
= 284 492
imp 7758 76
all 7759
imp 7760 76
imp 7761 76
imp 273 7762
imp 7763 76
imp 7757 7764
all 7765
all 7766
spec 295 114 1201
spec 7767 99 7768
spec 7750 17 7769
spec 7739 5 7770
mp 311 7771 1201
mp 7654 7730 7772
spec 7739 1 7770
mp 323 7774 1201
mp 7199 7773 7775
intro 7776
intro 7777
gen 7778
gen 7779
gen 7780
gen 7781
gen 7782
mp 330 7646 7783
intro 7784
mp 281 1201 7249
intro 7786
dne 7787
mp 273 1201 7788
mp 279 1201 1201
intro 7790
intro 7791
mp 281 1201 7792
intro 7793
dne 7794
spec 7649 1 1201
= 7263 1
= 1 215
refl 114
law 7799
subst 7798 114 275 1201 7800
subst 7797 275 114 7801 7270
mp 285 7796 7802
intro 7803
mp 7651 1201 7804
intro 7805
gen 7806
mp 278 7795 7807
intro 7808
dne 7809
mp 288 7789 7810
intro 7811
intro 7812
gen 7813
gen 7814
gen 7815
gen 7816
mp 296 7785 7817
intro 7818
imp 226 76
all 7820
= 99 17
= 222 7413
+ 1 114
+ 1 99
= 7824 7825
= 114 99
imp 7826 7827
+ 1 215
= 7829 13
= 215 5
imp 7830 7831
all 7832
spec 46 99 1201
spec 7833 17 7834
spec 7828 221 7835
+ 6685 114
= 7837 1
= 353 1
+ 7361 99
+ 6685 99
= 7840 7841
= 8 99
imp 7843 76
all 7844
imp 7845 76
imp 7846 7676
imp 108 7847
spec 201 5 1201
spec 7848 1 7849
= 377 216
imp 7851 76
all 7852
imp 7853 76
= 214 435
imp 7855 76
all 7856
imp 7857 76
+ 512 99
= 7859 353
+ 7361 114
= 7861 353
imp 7862 191
imp 7860 7863
imp 7858 7864
= 1119 1120
imp 7866 76
all 7867
imp 7868 76
+ 1790 114
= 7870 440
* 435 1
+ 7872 215
= 7873 440
imp 7874 191
imp 7871 7875
imp 7869 7876
all 7877
= 1683 688
imp 7879 76
all 7880
imp 7881 76
+ 1121 215
= 7883 492
* 1120 1
+ 7885 17
= 7886 492
imp 7887 191
imp 7884 7888
imp 7882 7889
all 7890
all 7891
= 214 2057
imp 7893 76
all 7894
imp 7895 76
+ 2207 99
= 7897 732
* 688 1
+ 7899 17
= 7900 732
imp 7901 191
imp 7898 7902
imp 7896 7903
all 7904
all 7905
all 7906
= 222 709
= 225 709
imp 7909 191
imp 7908 7910
imp 220 7911
all 7912
all 7913
all 7914
all 7915
spec 234 215 1201
spec 7916 114 7917
spec 7907 17 7918
spec 7892 99 7919
spec 7878 1 7920
spec 7865 5 7921
mp 7854 7922 1201
mp 226 7923 1201
mp 223 7924 1201
mp 95 7850 7925
= 1119 435
imp 7927 76
all 7928
imp 7929 76
= 7837 353
= 7840 353
imp 7932 7846
imp 7931 7933
imp 7930 7934
= 1683 1120
imp 7936 76
all 7937
imp 7938 76
+ 1790 215
= 7940 440
+ 7872 114
= 7942 440
imp 7943 191
imp 7941 7944
imp 7939 7945
all 7946
= 2056 688
imp 7948 76
all 7949
imp 7950 76
+ 1121 353
= 7952 492
imp 7953 7888
imp 7951 7954
all 7955
all 7956
spec 7907 99 7918
spec 7957 17 7958
spec 7947 5 7959
spec 7935 1 7960
mp 220 7961 1201
mp 223 7962 1201
mp 226 7963 1201
mp 191 7926 7964
subst 6566 5 1 7965 6568
subst 1621 1 5 7966 1623
refl 7413
law 7968
subst 7842 5 1 7967 7969
= 1 7859
refl 225
law 7972
subst 7971 225 215 1201 7973
subst 7839 225 7413 7970 7974
subst 7838 215 7413 7975 1201
mp 7823 7836 7976
mp 7822 1201 7977
intro 7978
gen 7979
mp 7821 1201 7980
intro 7981
dne 7982
mp 37 1201 7983
intro 7984
gen 7985
mp 245 1201 7986
intro 7987
dne 7988
intro 7989
mp 258 1201 1201
intro 7991
intro 7992
mp 260 1201 7993
intro 7994
dne 7995
mp 258 7990 7996
intro 7997
mp 260 1201 7497
intro 7999
dne 8000
mp 253 7998 8001
intro 8002
mp 261 8003 1201
intro 8004
mp 246 1201 1201
intro 8006
intro 8007
mp 248 1201 8008
intro 8009
dne 8010
mp 246 8005 8011
intro 8012
intro 6622
intro 8014
mp 248 1201 8015
intro 8016
dne 8017
mp 240 8013 8018
intro 8019
mp 249 8020 1201
intro 8021
intro 8022
gen 8023
gen 8024
gen 8025
gen 8026
mp 267 7819 8027
intro 8028
s 7837
+ 8030 1
= 8031 7837
imp 8032 76
all 8033
imp 8034 76
spec 168 222 1201
+ 7859 1
= 8037 7837
imp 8038 76
all 8039
imp 8040 76
= 8031 7859
imp 8042 76
all 8043
imp 8044 76
+ 7073 215
s 8046
+ 8047 1
* 435 17
+ 8049 114
= 8048 8050
imp 8051 76
all 8052
imp 8053 76
+ 8050 1
= 8055 5
imp 8056 76
all 8057
imp 8058 76
= 8048 5
imp 8060 76
all 8061
imp 8062 76
imp 8059 8063
imp 8054 8064
* 1120 114
+ 8066 353
s 8067
+ 8068 1
= 8069 17
imp 8070 76
all 8071
imp 8072 76
= 8069 5
imp 8074 76
all 8075
imp 8076 76
imp 95 8077
imp 8073 8078
all 8079
s 222
spec 112 8081 1201
spec 8080 225 8082
spec 8065 222 8083
+ 6685 216
+ 8085 1
= 8086 7859
imp 8087 76
all 8088
imp 8089 76
= 8031 8085
imp 8091 76
all 8092
imp 8093 76
+ 7073 435
= 8048 8095
imp 8096 76
all 8097
imp 8098 76
+ 8095 1
= 8100 5
imp 8101 76
all 8102
imp 8103 76
imp 8104 8063
imp 8099 8105
spec 8080 7453 8082
spec 8106 225 8107
+ 6685 213
+ 8109 1
= 8110 8085
imp 8111 76
all 8112
imp 8113 76
= 8031 8109
imp 8115 76
all 8116
imp 8117 76
+ 7073 216
= 8048 8119
imp 8120 76
all 8121
imp 8122 76
+ 8119 1
= 8124 5
imp 8125 76
all 8126
imp 8127 76
imp 8128 8063
imp 8123 8129
+ 221 236
spec 8080 8131 8082
spec 8130 7453 8132
= 8081 8131
= 8030 1
imp 8135 8063
spec 97 8081 1201
spec 8136 8131 8137
= 1 8109
addS 221 99
law 8140
refl 8131
law 8142
subst 8139 8131 8081 8141 8143
mp 8134 8138 8144
mp 8118 8133 8145
+ 6685 1
= 8147 6685
imp 8148 76
all 8149
imp 8150 76
+ 7073 1
= 8152 7073
imp 8153 76
all 8154
imp 8155 76
+ 7073 5
= 8124 8157
imp 8158 76
all 8159
imp 8160 76
imp 1680 8161
imp 8156 8162
+ 8066 1
= 8164 8066
imp 8165 76
all 8166
imp 8167 76
+ 8066 17
+ 8169 1
+ 8066 5
= 8170 8171
imp 8172 76
all 8173
imp 8174 76
imp 95 8175
imp 8168 8176
all 8177
* 688 215
+ 8179 1
= 8180 99
imp 8181 76
all 8182
imp 8183 76
+ 8179 17
+ 8185 1
= 8186 122
imp 8187 76
all 8188
imp 8189 76
imp 95 8190
imp 8184 8191
all 8192
all 8193
spec 131 221 1201
spec 8194 221 8195
spec 8178 236 8196
spec 8163 213 8197
spec 79 221 1201
mp 8151 8198 8199
mp 220 8200 1201
mp 8114 8146 8201
mp 8094 8108 8202
+ 512 1
= 8204 7859
imp 8205 76
all 8206
imp 8207 76
= 8086 512
imp 8209 76
all 8210
imp 8211 76
= 8100 8049
imp 8213 76
all 8214
imp 8215 76
+ 8049 1
= 8217 5
imp 8218 76
all 8219
imp 8220 76
imp 8221 8104
imp 8216 8222
+ 8066 1120
+ 8224 1
= 8225 17
imp 8226 76
all 8227
imp 8228 76
= 8225 5
imp 8230 76
all 8231
imp 8232 76
imp 95 8233
imp 8229 8234
all 8235
spec 112 7453 1201
spec 8236 224 8237
spec 8223 225 8238
* 216 155
+ 8240 1
= 8241 512
imp 8242 76
all 8243
imp 8244 76
= 8086 8240
imp 8246 76
all 8247
imp 8248 76
* 435 236
= 8100 8250
imp 8251 76
all 8252
imp 8253 76
+ 8250 1
= 8255 5
imp 8256 76
all 8257
imp 8258 76
imp 8259 8104
imp 8254 8260
spec 8236 7449 8237
spec 8261 224 8262
= 7453 7449
= 8085 1
imp 8265 8104
spec 97 7453 1201
spec 8266 7449 8267
= 1 8240
mulS 213 5
law 8270
refl 7449
law 8272
subst 8269 7449 7453 8271 8273
mp 8264 8268 8274
mp 8249 8263 8275
= 8255 1790
imp 8277 76
all 8278
imp 8279 76
imp 6901 8280
imp 7072 8281
= 2056 1120
imp 8283 76
all 8284
imp 8285 76
* 1120 17
+ 8287 1
= 8288 1121
imp 8289 76
all 8290
imp 8291 76
imp 95 8292
imp 8286 8293
all 8294
= 2122 99
imp 8296 76
all 8297
imp 8298 76
+ 953 1
= 8300 135
imp 8301 76
all 8302
imp 8303 76
imp 95 8304
imp 8299 8305
all 8306
all 8307
spec 144 213 1201
spec 8308 213 8309
spec 8295 6 8310
spec 8282 1 8311
mp 7068 8312 7106
mp 173 8313 1201
mp 8245 8276 8314
mp 8212 8239 8315
= 225 225
spec 8206 17 1201
mp 8317 8318 7973
intro 8319
mp 8208 8316 8320
mp 8090 8203 8321
mp 8045 8084 8322
= 225 222
= 7859 1
imp 8325 8059
spec 97 225 1201
spec 8326 222 8327
= 1 7837
refl 222
law 8330
subst 8329 222 215 1201 8331
subst 8325 215 222 8332 1201
mp 8324 8328 8333
mp 8041 8323 8334
mp 8035 8036 8335
intro 8336
imp 191 76
spec 211 1 1201
spec 210 5 8339
mp 8338 8340 1201
mp 173 8337 8341
intro 8342
dne 8343
intro 8344
intro 8345
intro 8346
gen 8347
gen 8348
gen 8349
gen 8350
gen 8351
gen 8352
mp 235 8029 8353
intro 8354
imp 1621 76
spec 197 1 1201
spec 196 5 8357
imp 108 76
imp 8359 7846
spec 193 5 1201
spec 8360 1 8361
mp 187 8362 1201
mp 191 8358 8363
imp 7676 108
spec 97 5 1201
spec 8365 1 8366
subst 1621 1 5 1201 1623
mp 91 8367 8368
mp 95 1201 8369
intro 8370
mp 8356 8364 8371
intro 8372
gen 8373
gen 8374
mp 212 8355 8375
intro 8376
+ 17 331
+ 8378 1
+ 5 331
= 8379 8380
imp 8381 76
all 8382
imp 8383 76
+ 114 5
+ 8385 1
= 8386 18
imp 8387 76
all 8388
imp 8389 76
= 115 17
imp 8391 76
all 8392
imp 8393 76
imp 8390 8394
all 8395
spec 153 5 1201
spec 8396 1 8397
spec 151 331 8398
= 156 8380
imp 8400 76
all 8401
imp 8402 76
= 8379 155
imp 8404 76
all 8405
imp 8406 76
+ 99 331
+ 8408 1
= 8409 236
imp 8410 76
all 8411
imp 8412 76
= 8409 5
imp 8414 76
all 8415
imp 8416 76
imp 6901 8417
imp 8413 8418
+ 1 331
+ 114 331
+ 8421 1
= 8422 17
imp 8423 76
all 8424
imp 8425 76
= 8422 5
imp 8427 76
all 8428
imp 8429 76
imp 95 8430
imp 8426 8431
all 8432
spec 112 8380 1201
spec 8433 6 8434
spec 8419 8420 8435
= 8380 6
= 8378 1
imp 8438 8417
spec 97 8380 1201
spec 8439 6 8440
+ 331 5
= 25 42
spec 15 5 1201
spec 8443 331 8444
= 1 8378
+ 5 0
s 8447
+ 17 0
s 8449
= 8450 180
add0 5
law 8452
refl 8448
law 8454
subst 8451 8447 5 8453 8455
addS 5 0
law 8457
subst 8438 8448 6 8456 8458
refl 8380
law 8460
subst 8446 8380 6 8459 8461
subst 7393 8380 8442 8445 8462
subst 7459 6 8442 8463 7461
subst 8438 8442 6 8464 8445
mp 8437 8441 8465
mp 8407 8436 8466
= 7 8380
imp 8468 76
all 8469
imp 8470 76
= 377 155
imp 8472 76
all 8473
imp 8474 76
imp 173 6901
imp 8475 8476
spec 6914 180 6915
spec 8477 8420 8478
mp 160 8479 1201
= 180 8420
= 6 1
imp 8482 173
spec 97 180 1201
spec 8483 8420 8484
= 1 8380
spec 15 1 1201
spec 14 331 8487
refl 8420
law 8489
subst 8486 8420 406 8488 8490
= 8380 1
s 1638
= 8448 180
add0 1
law 8495
refl 8493
law 8497
subst 8494 1638 1 8496 8498
addS 1 0
law 8500
subst 8492 8493 180 8499 8501
subst 8486 8420 180 8502 8490
subst 8482 8420 406 8488 8503
subst 8482 406 8420 8491 8504
mp 8481 8485 8505
mp 8471 8480 8506
mp 8403 8467 8507
mp 8384 8399 8508
intro 8509
gen 8510
gen 8511
mp 205 8377 8512
intro 8513
= 156 17
imp 8515 76
all 8516
imp 8517 76
spec 168 5 1201
= 377 17
imp 8520 76
all 8521
imp 8522 76
imp 95 6901
imp 8523 8524
spec 6914 1 6915
spec 8525 5 8526
imp 7676 76
imp 8528 6901
imp 108 8529
spec 197 5 1201
spec 8530 1 8531
mp 95 8532 1201
mp 174 8533 1201
mp 173 8527 8534
mp 191 8535 1201
mp 8518 8519 8536
intro 8537
dne 8538
intro 8539
intro 8540
gen 8541
gen 8542
mp 202 8514 8543
intro 8544
mp 179 6671 1201
= 214 99
imp 8547 76
all 8548
imp 8549 76
spec 8548 1 1201
+ 213 5
= 8552 1
= 1 120
refl 122
law 8555
subst 8554 122 17 1201 8556
subst 6529 17 122 8557 6531
= 8552 115
+ 331 7825
+ 99 180
+ 114 6
= 1 8562
= 8562 1
+ 99 406
+ 114 8442
= 8566 1
+ 331 100
+ 331 8385
= 8569 406
= 115 7824
spec 15 99 1201
spec 8571 1 8572
refl 8568
law 8574
subst 8570 100 7825 8573 8575
+ 114 406
+ 331 115
= 8577 8578
+ 215 8
+ 5 2541
= 8580 8581
all 8582
spec 34 99 1201
spec 8583 331 8584
spec 8579 1 8585
subst 8567 8568 8560 8576 8586
= 8562 115
refl 8561
law 8589
subst 8588 180 406 8504 8590
subst 8564 8565 8560 8587 8591
subst 8563 8561 8560 8592 8590
+ 331 99
+ 8594 1
+ 331 114
+ 8596 5
= 8597 1
+ 8596 1
= 8599 8578
+ 8442 1
+ 331 8
= 8601 8602
all 8603
spec 23 331 1201
spec 8604 99 8605
spec 8600 1 8606
subst 8598 8568 8560 8576 8607
= 8552 13
= 213 1
spec 8571 331 8572
= 1 8421
= 8421 1
+ 99 0
s 8614
+ 114 0
s 8616
= 8617 180
add0 99
law 8619
refl 8615
law 8621
subst 8618 8614 99 8620 8622
addS 99 0
law 8624
subst 8613 8615 236 8623 8625
refl 8408
law 8627
subst 8612 8408 236 8626 8628
subst 8610 8408 8594 8611 8629
refl 377
law 8631
subst 8609 236 8594 8630 8632
subst 8553 8595 8560 8608 8633
subst 8553 8560 8561 8593 8634
subst 8559 180 5 6569 8635
subst 8553 122 17 8558 8636
mp 8520 8551 8637
intro 8638
mp 8550 1201 8639
intro 8640
gen 8641
mp 183 8546 8642
intro 8643
dne 8644
mp 8523 1201 8645
intro 8646
= 99 100
= 1 8614
add0 17
law 8650
refl 8449
law 8652
subst 8649 8449 17 8651 8653
subst 8648 0 1 1624 8654
subst 7543 25 5 1201 8655
mp 37 1201 8656
intro 8657
dne 8658
mp 8523 1201 8659
intro 8660
mp 179 8647 8661
intro 8662
dne 8663
mp 8523 1201 8664
intro 8665
gen 8666
mp 94 1201 8667
intro 8668
dne 8669
intro 8670
intro 8671
gen 8672
gen 8673
mp 198 8545 8674
intro 8675
imp 173 76
= 8 155
imp 8678 76
all 8679
imp 8680 76
imp 8677 8681
all 8682
imp 193 8683
all 8684
imp 84 76
imp 8686 1729
all 8687
ind 193
mp 84 1201 1759
intro 8690
dne 8691
intro 8692
gen 8693
mp 8688 8689 8694
= 25 236
imp 8696 76
all 8697
imp 8698 76
= 8 213
imp 8700 76
all 8701
imp 8702 76
spec 162 1 1201
spec 161 17 8704
= 8 114
imp 8706 76
all 8707
imp 8708 76
imp 2456 8709
spec 8710 1 1201
= 214 6
imp 8712 76
all 8713
imp 8714 76
imp 2455 8715
spec 162 17 1201
spec 8716 1 8717
mp 108 8718 1201
subst 6911 180 5 6569 8719
mp 8523 1201 8720
intro 8721
mp 8359 8711 8722
mp 7846 8705 8723
subst 8703 180 5 6569 8724
mp 8699 1201 8725
intro 8726
gen 8727
mp 183 8546 8728
intro 8729
dne 8730
mp 8681 1201 8731
intro 8732
= 8 236
imp 8734 76
all 8735
imp 8736 76
spec 84 6 1201
subst 8737 0 1 1624 8738
mp 8681 1201 8739
intro 8740
mp 179 8733 8741
intro 8742
dne 8743
intro 8744
gen 8745
intro 8746
gen 8747
mp 8685 8695 8748
mp 194 8676 8749
intro 8750
= 180 0
imp 8752 76
= 6 180
imp 8754 76
all 8755
imp 8756 76
imp 8753 8757
imp 185 8758
all 8759
imp 6463 76
= 0 180
imp 8762 76
all 8763
imp 8764 76
imp 8761 8765
ind 185
mp 6463 1201 6338
intro 8768
dne 8769
intro 8770
mp 8766 8767 8771
= 180 180
spec 8755 1 1201
refl 180
law 8775
mp 8773 8774 8776
intro 8777
intro 8778
intro 8779
gen 8780
mp 8760 8772 8781
mp 186 8751 8782
intro 8783
mp 173 8527 1201
spec 97 1 1201
spec 96 5 8786
subst 6566 5 1 1201 6568
mp 1621 8787 8788
mp 191 8785 8789
mp 8518 8519 8790
intro 8791
intro 8792
gen 8793
gen 8794
mp 177 8784 8795
intro 8796
nz 1
law 8798
+ 5 180
= 8800 8447
+ 1 6
= 8802 1638
= 6 0
imp 8803 8804
+ 1 155
= 8806 13
= 155 5
imp 8807 8808
all 8809
spec 46 180 1201
spec 8810 0 8811
spec 8805 5 8812
+ 17 6
= 8814 1
+ 155 5
= 8816 1
= 1 8449
refl 8447
law 8819
subst 8818 8447 5 8453 8820
subst 8817 5 8447 8821 1201
+ 331 13
= 1 8816
+ 331 17
+ 8825 5
= 8826 1
+ 331 18
= 8828 406
spec 8443 1 8444
refl 8602
law 8831
subst 8829 8 13 8830 8832
+ 8825 1
+ 331 25
= 8834 8835
spec 8604 5 8605
spec 8836 1 8837
subst 8827 8602 8823 8833 8838
= 8816 13
refl 7
law 8841
subst 8840 6 8442 8463 8842
subst 8817 8601 8823 8839 8843
subst 8824 7 8823 8844 8842
+ 5 406
+ 17 8442
= 8847 1
+ 17 406
= 8849 8835
+ 99 8
+ 5 100
= 8851 8852
all 8853
spec 34 5 1201
spec 8854 331 8855
spec 8850 1 8856
subst 8848 8602 8823 8833 8857
= 8814 25
refl 8800
law 8860
subst 8859 180 406 8504 8861
subst 8815 8846 8823 8858 8862
subst 8815 8823 7 8845 8863
subst 8815 7 8447 8822 8864
mp 8801 8813 8865
mp 8752 8799 8866
mp 76 1201 8867
intro 8868
gen 8869
mp 166 1201 8870
intro 8871
dne 8872
intro 8873
gen 8874
mp 169 8797 8875
intro 8876
spec 8473 1 1201
+ 236 5
= 8879 180
= 1 122
refl 25
law 8882
subst 8881 25 5 1201 8883
subst 6566 5 25 8884 6568
= 8879 1
+ 331 42
s 25
s 122
= 1 8889
= 8889 1
+ 42 331
+ 5 99
+ 8893 331
= 8894 1
+ 1 8825
= 8846 8602
spec 34 1 1201
spec 33 331 8898
spec 8897 17 8899
+ 1 8378
+ 5 8408
= 8902 8
= 100 7825
spec 15 17 1201
spec 8904 331 8905
refl 8901
law 8907
subst 8903 8378 8825 8906 8908
+ 8893 1
= 8910 8852
spec 23 1 1201
spec 22 17 8912
spec 8911 331 8913
subst 8895 8901 8896 8909 8914
subst 8895 8896 8887 8900 8915
s 42
= 1 8894
+ 42 0
s 8919
+ 8893 0
s 8921
= 8922 180
add0 42
law 8924
refl 8920
law 8926
subst 8923 8919 42 8925 8927
addS 42 0
law 8929
subst 8895 8920 8917 8928 8930
refl 8892
law 8932
subst 8918 8892 8917 8931 8933
= 8889 180
spec 8904 1 8905
refl 8888
law 8937
subst 8935 25 42 8936 8938
subst 8891 8917 8892 8934 8939
subst 8891 8892 8887 8916 8940
subst 8890 8888 8887 8941 8938
+ 8594 5
= 8943 1
+ 331 122
= 8945 406
refl 8835
law 8947
subst 8946 25 42 8936 8948
= 8595 8568
spec 8604 17 8605
spec 8950 1 8951
subst 8944 8835 8887 8949 8952
= 8879 13
= 236 1
= 1 8408
= 8408 1
= 8615 180
refl 8450
law 8959
subst 8958 8449 17 8651 8960
addS 17 0
law 8962
subst 8957 8450 155 8961 8963
refl 8378
law 8965
subst 8956 8378 155 8964 8966
subst 8955 8378 8825 8906 8967
refl 156
law 8969
subst 8954 155 8825 8968 8970
subst 8886 8834 8887 8953 8971
subst 8886 8887 8888 8942 8972
subst 8880 25 5 8885 8973
mp 157 8878 8974
intro 8975
mp 8475 1201 8976
intro 8977
gen 8978
mp 94 1201 8979
intro 8980
dne 8981
intro 8982
gen 8983
gen 8984
mp 163 8877 8985
intro 8986
spec 117 1 1201
+ 100 5
= 8989 18
= 8386 100
= 8385 99
imp 8991 8992
+ 215 17
+ 8994 1
= 8995 8
= 8994 5
imp 8996 8997
all 8998
spec 40 100 1201
spec 8999 17 9000
spec 8993 5 9001
+ 8385 17
= 9003 1
+ 1 8893
+ 120 5
= 1 9006
= 9006 1
+ 17 114
+ 9009 5
= 9010 1
+ 5 7825
spec 8854 1 8855
spec 32 99 9013
+ 17 8385
= 9015 25
refl 8852
law 9017
subst 9016 100 7825 8573 9018
+ 9009 1
+ 17 115
= 9020 9021
= 146 8851
all 9023
spec 23 5 1201
spec 9024 99 9025
spec 9022 1 9026
subst 9011 8852 9012 9019 9027
subst 9011 9012 9005 9014 9028
= 9006 13
spec 8571 5 8572
refl 146
law 9032
subst 9030 122 8893 9031 9033
subst 9008 8910 9005 9029 9034
subst 9007 146 9005 9035 9033
+ 7825 5
+ 5 114
+ 9038 17
= 9039 1
+ 1 122
+ 5 120
= 9042 8
refl 9041
law 9044
subst 9043 122 8893 9031 9045
+ 9038 1
+ 5 115
= 9047 9048
spec 22 99 8912
spec 9049 5 9050
subst 9040 9041 9005 9046 9051
= 9003 42
refl 8989
law 9054
subst 9053 100 7825 8573 9055
subst 9004 9037 9005 9052 9056
subst 9004 9005 146 9036 9057
subst 9004 146 18 1201 9058
mp 8990 9002 9059
mp 101 8988 9060
intro 9061
mp 119 1201 9062
intro 9063
gen 9064
mp 149 1201 9065
intro 9066
dne 9067
intro 9068
gen 9069
gen 9070
gen 9071
mp 154 8987 9072
intro 9073
* 215 99
+ 9075 1
= 9076 133
imp 9077 76
all 9078
imp 9079 76
* 353 114
+ 9081 1
= 9082 9075
imp 9083 76
all 9084
imp 9085 76
* 5 99
* 114 1
+ 9087 9088
+ 9075 9089
= 9090 133
spec 9084 9089 1201
* 17 114
+ 9093 57
+ 9081 9094
= 9095 539
+ 215 5
+ 353 17
= 1 9098
refl 9097
law 9100
subst 9099 9097 114 1201 9101
subst 7798 114 9097 9102 7800
* 9098 5
+ 9093 9104
+ 9081 9105
* 9098 1
= 9106 9107
= 1 8385
refl 100
law 9110
subst 9109 100 17 1201 9111
subst 6529 17 100 9112 6531
= 9106 1
* 99 215
+ 9087 9115
+ 1902 9116
+ 57 9117
* 9097 100
* 9098 8385
= 1 9120
= 9120 1
+ 5 215
* 9123 7825
+ 17 353
* 9125 9038
= 9126 1
+ 57 9087
+ 1902 9115
+ 9128 9129
* 5 17
+ 9131 9093
* 114 353
+ 354 9133
+ 9132 9134
= 9135 1
+ 9087 9129
+ 57 9137
+ 9093 9134
+ 9131 9139
+ 9131 1
= 9140 9141
+ 354 1
+ 9093 9143
+ 9093 1
+ 354 9145
= 9144 9146
+ 9115 8
+ 9115 1
+ 5 9149
= 9148 9150
all 9151
spec 34 9087 1201
spec 9152 1902 9153
spec 9147 9115 9154
refl 9138
law 9156
subst 9142 9137 9117 9155 9157
+ 9132 1
+ 9131 9145
= 9159 9160
* 17 99
+ 9162 5
+ 9163 1
+ 9162 8
= 9164 9165
all 9166
spec 23 57 1201
spec 9167 9087 9168
spec 9161 9129 9169
subst 9136 9138 9118 9158 9170
* 5 7825
* 215 7825
+ 9172 9173
* 17 9038
* 353 9038
+ 9175 9176
= 9177 1
+ 9128 9173
+ 9132 9176
= 9180 9159
= 9176 1
* 215 1
+ 9183 9075
+ 1586 9081
= 9185 1
+ 1902 9075
+ 354 9081
= 9188 9143
* 353 1
= 9190 1955
spec 59 215 1201
spec 9191 99 9192
refl 9187
law 9194
subst 9189 9075 9115 9193 9195
+ 1 9081
= 9185 9197
spec 9191 1 9192
refl 9184
law 9200
subst 9198 9183 1902 9199 9201
subst 9186 9187 9129 9196 9202
* 353 8
+ 1586 9190
= 9204 9205
* 440 8
+ 1504 2631
= 9207 9208
all 9209
spec 67 215 1201
spec 9210 1 9211
spec 9206 99 9212
subst 9182 9184 9129 9203 9213
refl 9179
law 9215
subst 9181 9173 9129 9214 9216
+ 1 9176
= 9177 9218
= 9175 1
+ 52 9087
+ 62 9093
+ 1 9093
= 9222 9223
* 1 17
= 63 9225
spec 59 5 1201
spec 9226 1 9227
refl 9221
law 9229
subst 9224 52 57 9228 9230
* 99 8
* 99 1
+ 135 9233
= 9232 9234
all 9235
spec 67 5 1201
spec 9236 1 9237
spec 65 99 9238
subst 9220 9221 9128 9231 9239
refl 9174
law 9241
subst 9219 9172 9128 9240 9242
subst 9178 9179 9130 9217 9243
* 9125 1
+ 63 9190
= 9245 9246
* 122 1
+ 9233 52
= 9248 9249
all 9250
spec 73 5 1201
spec 9251 215 9252
spec 9247 7825 9253
subst 9127 9174 9130 9244 9254
subst 9127 9130 9118 9171 9255
* 9123 100
* 9125 8385
= 9258 9245
refl 9257
law 9260
subst 9259 100 7825 8573 9261
* 1 8385
= 9120 9263
+ 1 353
= 2556 9265
spec 15 215 1201
spec 9266 5 9267
refl 9119
law 9269
subst 9264 9097 9123 9268 9270
subst 9122 9257 9124 9262 9271
subst 9122 9124 9118 9256 9272
subst 9121 9119 9118 9273 9270
+ 1902 9087
+ 57 9275
+ 9115 9276
+ 354 9093
+ 9131 9278
+ 9133 9279
= 9280 1
+ 9115 9275
+ 57 9282
+ 9133 9278
+ 9131 9284
= 9285 9141
= 9284 1
+ 9115 9087
+ 1902 9288
+ 9133 9093
+ 354 9290
= 9291 9143
+ 9133 1
+ 1 9133
= 9293 9294
spec 15 9115 1201
spec 9295 9087 9296
refl 9289
law 9298
subst 9292 9288 9116 9297 9299
+ 9133 9143
+ 354 9293
= 9301 9302
* 215 440
+ 9304 8
+ 9304 1
+ 5 9306
= 9305 9307
all 9308
spec 34 9115 1201
spec 9309 1902 9310
spec 9303 9087 9311
subst 9287 9289 9117 9300 9312
refl 9283
law 9314
subst 9286 9282 9117 9313 9315
+ 9133 9141
+ 9131 9293
= 9317 9318
spec 9309 57 9310
spec 9319 9275 9320
subst 9281 9283 9118 9316 9321
* 9097 1
+ 9087 9323
+ 9115 9324
+ 9133 9105
= 9326 9293
= 9105 1
+ 57 1902
+ 9087 9329
+ 9131 354
+ 9093 9331
= 9332 1
+ 9087 1902
+ 57 9334
+ 9093 354
+ 9131 9336
= 9337 9141
= 9145 9223
spec 15 9087 1201
spec 9339 1902 9340
refl 9335
law 9342
subst 9338 9334 9275 9341 9343
+ 9093 9141
= 9345 9160
spec 9152 57 9153
spec 9346 1902 9347
subst 9333 9335 9276 9344 9348
= 9105 9145
= 9104 1
* 9123 1
* 9125 5
= 9353 1
+ 52 9183
+ 62 1586
= 9356 1
+ 57 9183
+ 9131 1586
= 9359 9141
refl 9358
law 9361
subst 9360 9183 1902 9199 9362
+ 1 1586
= 9356 9364
refl 9355
law 9366
subst 9365 52 57 9228 9367
subst 9357 9358 9329 9363 9368
spec 9247 1 9253
subst 9354 9355 9329 9369 9370
= 9104 57
refl 9323
law 9373
subst 9372 9097 9123 9268 9374
subst 9351 9352 9329 9371 9375
refl 9324
law 9377
subst 9350 9323 9329 9376 9378
subst 9328 9330 9276 9349 9379
refl 9325
law 9381
subst 9327 9324 9276 9380 9382
+ 1 9105
= 9106 9384
+ 9075 9324
refl 9386
law 9387
subst 9385 9075 9115 9193 9388
subst 9114 9325 9277 9383 9389
subst 9114 9277 9118 9322 9390
subst 9114 9118 9119 9274 9391
subst 9108 100 17 9113 9392
subst 9096 9097 114 9103 9393
mp 9091 9092 9394
intro 9395
mp 9086 1201 9396
intro 9397
gen 9398
mp 103 1201 9399
intro 9400
dne 9401
mp 9080 1201 9402
intro 9403
gen 9404
mp 118 1201 9405
intro 9406
dne 9407
intro 9408
intro 9409
gen 9410
gen 9411
gen 9412
gen 9413
mp 145 9074 9414
intro 9415
+ 215 99
+ 9417 1
= 9418 120
imp 9419 76
all 9420
imp 9421 76
+ 353 114
+ 9423 1
= 9424 9417
imp 9425 76
all 9426
imp 9427 76
+ 9417 8
= 9429 120
spec 9426 8 1201
+ 9423 18
= 9432 7825
+ 9098 1
= 9432 9434
= 9432 1
+ 99 215
+ 5 9437
+ 1 9438
+ 9097 100
+ 9098 8385
= 1 9441
= 9441 1
+ 9123 7825
+ 9125 9038
= 9445 1
+ 1 9437
+ 5 9447
spec 32 9437 9013
+ 215 7825
+ 5 9450
+ 353 9038
+ 17 9452
= 9453 25
= 9452 1
+ 1 9417
+ 5 9423
= 9457 8
spec 9266 99 9267
refl 9456
law 9460
subst 9458 9417 9437 9459 9461
+ 353 8
+ 5 2556
= 9463 9464
+ 440 8
+ 5 2525
= 9466 9467
all 9468
spec 34 215 1201
spec 9469 1 9470
spec 9465 99 9471
subst 9455 9456 9447 9462 9472
refl 9451
law 9474
subst 9454 9450 9447 9473 9475
+ 9125 1
+ 17 2556
= 9477 9478
spec 9024 215 9025
spec 9479 7825 9480
subst 9446 9451 9448 9476 9481
subst 9446 9448 9439 9449 9482
+ 9123 100
+ 9125 8385
= 9485 9477
refl 9484
law 9487
subst 9486 100 7825 8573 9488
+ 1 8385
= 9441 9490
refl 9440
law 9492
subst 9491 9097 9123 9268 9493
subst 9443 9484 9444 9489 9494
subst 9443 9444 9439 9483 9495
subst 9442 9440 9439 9496 9493
+ 9437 13
+ 114 353
+ 5 17
+ 9499 9500
= 9501 1
+ 1 9123
+ 99 9503
+ 5 9125
+ 114 9505
= 9506 1
+ 99 9123
+ 1 9508
+ 114 9125
+ 5 9510
= 9511 8
+ 114 25
= 9513 9021
spec 8583 5 8584
spec 9514 215 9515
refl 9509
law 9517
subst 9512 9508 9438 9516 9518
+ 114 8
= 9520 9048
spec 8583 1 8584
spec 9521 9123 9522
subst 9507 9509 9439 9519 9523
+ 215 13
+ 99 9525
+ 353 9500
+ 114 9527
= 9528 115
= 9527 1
+ 1 9097
+ 5 9098
= 9532 8
refl 9531
law 9534
subst 9533 9097 9123 9268 9535
spec 9465 5 9471
subst 9530 9531 9503 9536 9537
refl 9526
law 9539
subst 9529 9525 9503 9538 9540
+ 9499 1
+ 114 2556
= 9542 9543
+ 9097 1
= 9545 8580
all 9546
spec 23 99 1201
spec 9547 215 9548
spec 9544 13 9549
subst 9502 9526 9504 9541 9550
subst 9502 9504 9439 9524 9551
+ 9437 8
+ 9499 18
= 9554 9542
refl 9553
law 9556
subst 9555 8 13 8830 9557
+ 1 18
= 9432 9559
refl 9429
law 9561
subst 9560 9417 9437 9459 9562
subst 9436 9553 9498 9558 9563
subst 9436 9498 9439 9552 9564
subst 9436 9439 9440 9497 9565
subst 9435 100 17 9113 9566
subst 9433 9097 114 9103 9567
mp 9430 9431 9568
intro 9569
mp 9428 1201 9570
intro 9571
gen 9572
mp 103 1201 9573
intro 9574
dne 9575
mp 9422 1201 9576
intro 9577
gen 9578
mp 118 1201 9579
intro 9580
dne 9581
intro 9582
intro 9583
gen 9584
gen 9585
gen 9586
gen 9587
mp 132 9416 9588
intro 9589
= 2541 99
imp 9591 76
all 9592
imp 9593 76
= 9520 17
spec 9592 8 1201
+ 215 18
= 9597 1
= 9597 13
= 1 114
= 1 8994
refl 8385
law 9602
subst 9601 8385 99 1201 9603
refl 99
law 9605
subst 9600 99 8385 9604 9606
+ 1 9038
+ 8994 5
= 1 9609
= 9609 1
+ 17 215
+ 9612 5
= 9613 1
+ 5 7824
spec 32 114 9013
+ 17 9097
= 9617 25
= 2541 7829
spec 15 114 1201
spec 9619 1 9620
refl 9048
law 9622
subst 9618 115 7824 9621 9623
+ 9612 1
+ 17 2541
= 9625 9626
spec 9024 114 9025
spec 9627 1 9628
subst 9614 9048 9615 9624 9629
subst 9614 9615 9608 9616 9630
= 9609 13
spec 9619 5 9620
refl 8386
law 9634
subst 9632 8385 9038 9633 9635
subst 9611 9047 9608 9631 9636
subst 9610 8386 9608 9637 9635
+ 114 13
+ 215 9500
= 9640 1
+ 5 8994
= 9642 8
refl 9490
law 9644
subst 9643 8385 9038 9633 9645
all 9465
spec 34 114 1201
spec 9647 1 9648
spec 8582 5 9649
subst 9641 9490 9608 9646 9650
= 9597 2541
refl 9520
law 9653
subst 9652 8 13 8830 9654
subst 9598 9639 9608 9651 9655
subst 9598 9608 8386 9638 9656
subst 9599 8385 99 9607 9657
subst 9598 100 17 9113 9658
mp 9595 9596 9659
intro 9660
mp 9594 1201 9661
intro 9662
gen 9663
mp 103 1201 9664
intro 9665
dne 9666
mp 8394 1201 9667
intro 9668
gen 9669
mp 103 1201 9670
intro 9671
dne 9672
intro 9673
intro 9674
gen 9675
gen 9676
gen 9677
mp 113 9590 9678
intro 9679
= 8447 1
spec 93 0 1201
= 8449 1
subst 9683 5 1 1201 8453
mp 9681 9682 9684
intro 9685
intro 9686
gen 9687
gen 9688
mp 98 9680 9689
intro 9690
= 8420 180
spec 87 331 1201
= 1 6
subst 9694 180 406 8504 8776
subst 8492 406 180 9695 8488
mp 9692 9693 9696
intro 9697
gen 9698
mp 90 9691 9699
intro 9700
spec 82 1 1201
spec 3 1 1201
mp 3 9702 9703
intro 9704
gen 9705
mp 85 9701 9706
intro 9707
= 1638 1
spec 77 0 1201
mp 9709 9710 8496
intro 9711
gen 9712
mp 80 9708 9713
intro 9714
+ 99 17
* 9716 5
= 9717 1
* 1 18
* 5 9716
= 9720 1
+ 9225 57
+ 9087 9131
= 9723 1
+ 63 57
+ 135 9131
= 9726 6345
spec 59 1 1201
spec 58 5 9728
refl 9725
law 9730
subst 9727 57 52 9729 9731
+ 1 9131
= 9723 9733
spec 58 17 9728
refl 9722
law 9736
subst 9734 9225 63 9735 9737
subst 9724 9725 70 9732 9738
* 5 100
+ 9087 52
= 9740 9741
spec 67 1 1201
spec 66 17 9743
spec 9742 5 9744
subst 9721 9722 70 9739 9745
* 9716 1
* 1 9716
= 9747 9748
spec 59 18 1201
spec 9749 1 9750
subst 9718 9719 70 9746 9751
gen 9752
gen 9753
gen 9754
mp 74 9715 9755
intro 9756
* 17 8800
* 17 180
+ 62 9759
= 9758 9760
imp 65 9761
all 9762
* 5 1638
+ 52 6465
= 9764 9765
ind 65
* 17 8447
= 9768 1
= 62 1
+ 52 0
+ 62 0
= 9772 561
* 17 0
= 1 9774
mul0 5
law 9776
refl 6465
law 9778
subst 9775 6465 0 9777 9779
refl 9771
law 9781
subst 9773 0 6465 9780 9782
= 1 9772
add0 52
law 9785
subst 9784 9771 52 9786 9782
subst 9770 9771 9765 9783 9787
= 9768 63
refl 9764
law 9790
subst 9789 1638 1 8496 9791
subst 9769 52 9765 9788 9792
mp 9766 9767 9793
* 99 8814
= 9795 1
* 17 9
s 18
* 99 9798
= 9799 1
+ 61 17
* 99 18
+ 9802 99
= 9803 1
+ 64 17
+ 586 135
+ 9806 99
= 9807 1
+ 63 17
+ 62 9809
+ 135 99
+ 586 9811
= 9812 587
* 99 6
= 1 9814
mulS 17 1
law 9816
refl 9759
law 9818
subst 9815 9759 9809 9817 9819
refl 9810
law 9821
subst 9813 9809 9759 9820 9822
+ 9806 1
+ 586 6345
= 9824 9825
+ 6387 5
+ 9827 1
+ 6387 8
= 9828 9829
all 9830
spec 23 62 1201
spec 9831 63 9832
spec 9826 17 9833
subst 9808 9810 9760 9823 9834
= 9803 7825
refl 9801
law 9837
subst 9836 61 64 1201 9838
subst 9804 9805 9760 9835 9839
mulS 17 8
law 9841
subst 9800 9801 9760 9840 9842
= 9795 9233
addS 5 1
law 9845
refl 9758
law 9847
subst 9844 8800 9 9846 9848
subst 9796 9797 9760 9843 9849
intro 9850
gen 9851
mp 9763 9794 9852
gen 9853
gen 9854
mp 68 9757 9855
intro 9856
* 5 180
= 9858 7186
imp 58 9859
all 9860
* 1 0
= 9862 48
ind 58
= 6465 1
* 0 5
= 1 9866
spec 49 1 1201
refl 48
law 9869
subst 9867 48 0 9868 9870
mul0 1
law 9872
subst 9865 0 48 9871 9873
mp 9863 9864 9874
* 17 6
= 9876 1
+ 52 5
+ 62 17
= 9879 1
+ 57 5
* 6 17
= 1 9882
spec 55 1 1201
spec 54 5 9884
refl 7186
law 9886
subst 9883 7186 9881 9885 9887
= 9879 42
refl 9878
law 9890
subst 9889 52 57 1201 9891
subst 9880 9881 7186 9888 9892
mulS 5 1
law 9894
subst 9877 9878 7186 9893 9895
intro 9896
gen 9897
mp 9861 9875 9898
gen 9899
mp 60 9857 9900
intro 9901
* 6 180
+ 9858 180
= 9903 9904
imp 54 9905
all 9906
+ 9862 0
= 7325 9908
ind 54
= 7329 1
+ 6465 0
= 1 9912
add0 9862
law 9914
refl 9908
law 9916
subst 9913 9908 9862 9915 9917
= 1 6465
refl 9862
law 9920
subst 9919 9862 0 9873 9921
subst 6330 9862 9908 9918 9922
subst 9911 0 9908 9923 7333
mp 9909 9910 9924
* 155 6
= 9926 1
* 155 5
+ 9928 155
= 9929 1
+ 53 6
+ 62 5
+ 9932 155
= 9933 1
+ 53 5
s 9935
+ 9932 17
s 9937
= 9938 1
+ 9878 1
s 9940
+ 9879 5
s 9942
= 9943 1
+ 9878 180
+ 9879 6
= 9946 8802
= 1 9876
refl 9858
law 9949
subst 9948 9858 9878 9895 9950
refl 9945
law 9952
subst 9947 9878 9858 9951 9953
= 1 9946
addS 9878 1
law 9956
subst 9955 9945 9941 9957 9953
subst 9944 9945 9904 9954 9958
= 9938 180
+ 9932 1
+ 561 5
= 9961 9962
+ 586 5
+ 9964 1
+ 587 5
= 9965 9966
all 9967
spec 29 52 1201
spec 9968 1 9969
spec 9963 5 9970
refl 9936
law 9972
subst 9960 9935 9940 9971 9973
subst 9939 9941 9904 9959 9974
addS 53 5
law 9976
subst 9934 9936 9904 9975 9977
= 9929 8806
subst 9979 51 53 1201 7468
subst 9930 9931 9904 9978 9980
mulS 6 1
law 9982
subst 9927 7466 9904 9981 9983
intro 9984
gen 9985
mp 9907 9925 9986
gen 9987
mp 56 9902 9988
intro 9989
* 0 180
= 9991 0
imp 49 9992
all 9993
* 0 0
= 9995 0
ind 49
mul0 0
law 9998
mp 9996 9997 9999
* 0 6
= 10001 1
+ 48 0
+ 9866 0
= 10004 1
add0 48
law 10006
subst 10005 48 0 1201 10007
mulS 0 1
law 10009
subst 10002 10003 0 10008 10010
intro 10011
gen 10012
mp 9994 10000 10013
mp 50 9990 10014
intro 10015
= 100 25
imp 10017 7822
= 115 8
= 114 5
imp 10019 10020
all 10021
spec 40 17 1201
spec 10022 5 10023
spec 10018 1 10024
= 122 1
= 8893 1
spec 14 5 8487
subst 10027 13 8 10028 1201
subst 10026 42 8 10029 8936
mp 36 10025 10030
intro 10031
gen 10032
gen 10033
gen 10034
mp 47 10016 10035
intro 10036
+ 17 180
= 10038 8800
imp 10039 37
imp 38 10040
all 10041
= 8447 1638
imp 10043 91
ind 38
subst 9683 1638 1 8496 1201
subst 7676 8447 1 10046 8821
intro 10047
mp 10044 10045 10048
= 8888 9
inj 25 8
law 10051
+ 99 6
= 10053 1
subst 10054 8800 9 9846 1201
= 1 10053
addS 17 1
law 10057
refl 10038
law 10059
subst 10056 10038 8888 10058 10060
subst 8891 10038 9 10055 10061
mp 10050 10052 10062
mp 36 1201 10063
intro 10064
intro 10065
gen 10066
mp 10042 10049 10067
gen 10068
gen 10069
mp 41 10037 10070
intro 10071
+ 99 18
= 10073 1
+ 9716 5
= 10075 1
+ 9500 1
+ 17 99
+ 10078 1
+ 17 100
= 10079 10080
spec 9024 17 9025
spec 10081 1 10082
= 10075 13
spec 8904 5 8905
refl 19
law 10086
subst 10084 18 9500 10085 10087
subst 10076 10077 31 10083 10088
= 1 10075
+ 9716 1
+ 99 25
= 10091 10092
= 8386 9520
all 10094
spec 23 17 1201
spec 10095 5 10096
spec 10093 1 10097
subst 10090 19 20 10098 10087
subst 10074 19 31 10089 10099
gen 10100
gen 10101
gen 10102
mp 35 10072 10103
intro 10104
+ 17 13
+ 122 17
= 1 10107
spec 10095 1 10096
spec 9023 5 10109
refl 26
law 10111
subst 10108 26 10106 10110 10112
= 10073 100
refl 20
law 10115
subst 10114 8 13 8830 10116
subst 10074 10106 26 10113 10117
subst 10076 20 26 10118 10098
gen 10119
gen 10120
gen 10121
mp 30 10105 10122
intro 10123
+ 18 180
+ 17 8800
= 10125 10126
imp 21 10127
all 10128
+ 8 0
+ 5 1638
= 10130 10131
ind 21
+ 18 0
= 10134 1
= 18 25
= 1 8447
refl 1638
law 10138
subst 10137 1638 1 8496 10139
refl 8
law 10141
subst 10136 1 1638 10140 10142
add0 8
law 10144
subst 10135 8 10131 10143 10145
mp 10132 10133 10146
+ 9716 6
= 10148 1
s 19
s 10075
= 10151 1
s 20
s 10073
= 10154 1
+ 17 9
+ 99 9798
= 10157 100
= 1 8814
subst 10159 8800 9 9846 8861
refl 10156
law 10161
subst 10158 9 8800 10160 10162
= 1 10157
addS 17 8
law 10165
subst 10164 10156 10153 10166 10162
subst 10155 10156 10126 10163 10167
= 10151 180
refl 10150
law 10170
subst 10169 19 20 1201 10171
subst 10152 10153 10126 10168 10172
addS 18 1
law 10174
subst 10149 10150 10126 10173 10175
intro 10176
gen 10177
mp 10129 10147 10178
gen 10179
gen 10180
mp 24 10124 10181
intro 10182
+ 180 5
= 8800 10184
imp 14 10185
all 10186
= 1638 2
ind 14
+ 0 5
= 1 10190
refl 2
law 10192
subst 10191 2 1 9703 10193
subst 9681 1 2 10194 8496
mp 10188 10189 10195
= 9798 1
s 13
+ 6 17
= 1 10199
spec 11 1 1201
spec 10 5 10201
refl 10184
law 10203
subst 10200 10184 10198 10202 10204
= 9798 180
refl 9
law 10207
subst 10206 8 13 1201 10208
subst 10197 10198 10184 10205 10209
subst 8815 9 10184 10210 9846
intro 10211
gen 10212
mp 10187 10196 10213
gen 10214
mp 16 10183 10215
intro 10216
+ 6 180
s 8800
= 10218 10219
imp 10 10220
all 10221
+ 180 0
= 10223 8493
ind 10
+ 6 0
= 10226 1
subst 8754 1 1638 10140 8776
add0 180
law 10229
subst 10227 180 8493 10228 10230
mp 10224 10225 10231
+ 155 6
= 10233 1
s 7
s 8816
= 10236 1
s 9
s 9798
= 10239 180
refl 10238
law 10241
subst 10240 9 8800 10160 10242
= 10236 180
refl 10235
law 10245
subst 10244 7 9 1201 10246
subst 10237 10238 10219 10243 10247
addS 6 1
law 10249
subst 10234 10235 10219 10248 10250
intro 10251
gen 10252
mp 10222 10232 10253
gen 10254
mp 12 10217 10255
intro 10256
+ 0 180
= 10258 180
imp 3 10259
all 10260
= 1635 0
ind 3
mp 10262 10263 1637
+ 0 6
= 10265 1
s 2
s 10190
= 10268 180
refl 10267
law 10270
subst 10269 2 1 1201 10271
addS 0 1
law 10273
subst 10266 10267 180 10272 10274
intro 10275
gen 10276
mp 10261 10264 10277
mp 4 10257 10278"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n7)) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → ((n8 = ((n0 * n6) + n7)) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n0) → False)) → False) → ((n14 = ((n0 * n13) + n12)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False))))) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False)))))))))))) → (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10))))))))))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n7)))) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → ((n8 = ((n0 * n6) + n7)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n8)))) ∧ (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ n1))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n0)) ∧ (n14 = ((n0 * n13) + n12)))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10))))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))))))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ n1) * n7))) + n8)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10)))))))))))))))))))))))) → (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))))))))))))))))) :=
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
