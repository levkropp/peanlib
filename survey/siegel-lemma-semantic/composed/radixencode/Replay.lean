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
v n4
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n5
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n8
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
s 4
+ 42 2
v n12
= 43 44
imp 45 8
all 46
imp 47 8
v n10
* 42 49
s 50
= 24 51
imp 52 8
all 53
imp 54 8
v n11
* 2 51
+ 57 22
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 55 63
imp 64 8
v n2
s 66
+ 67 2
* 42 25
s 69
= 68 70
imp 71 8
all 72
imp 73 8
v n9
* 2 70
+ 76 66
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
v n1
s 85
+ 86 2
s 42
* 88 25
s 89
= 87 90
imp 91 8
all 92
imp 93 8
* 2 90
+ 95 85
= 75 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 94 101
imp 102 8
v n13
= 24 104
imp 105 8
all 106
imp 107 8
* 44 85
+ 109 66
= 2 110
imp 111 8
imp 108 112
imp 113 8
imp 103 114
imp 84 115
imp 65 116
imp 48 117
all 118
all 119
all 120
all 121
imp 122 8
imp 41 123
imp 124 8
imp 125 8
imp 21 126
imp 127 8
v n6
* 26 129
s 130
= 68 131
imp 132 8
all 133
imp 134 8
v n7
* 2 131
+ 137 66
= 136 138
imp 139 8
all 140
imp 141 8
imp 142 8
imp 135 143
imp 144 8
= 68 75
imp 146 8
all 147
imp 148 8
* 25 66
+ 150 85
= 2 151
* 1 85
s 153
= 3 154
imp 155 8
all 156
imp 157 8
* 2 154
+ 159 0
= 66 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
s 49
s 168
* 169 85
s 170
= 24 171
imp 172 8
all 173
imp 174 8
* 2 171
+ 176 22
= 66 177
imp 178 8
all 179
imp 180 8
imp 181 8
imp 175 182
imp 183 8
v n14
s 185
= 43 186
imp 187 8
all 188
imp 189 8
* 42 44
s 191
= 24 192
imp 193 8
all 194
imp 195 8
* 2 192
+ 197 22
= 104 198
imp 199 8
all 200
imp 201 8
imp 202 8
imp 196 203
imp 204 8
* 42 12
s 206
= 68 207
imp 208 8
all 209
imp 210 8
* 2 207
+ 212 66
= 129 213
imp 214 8
all 215
imp 216 8
imp 217 8
imp 211 218
imp 219 8
* 88 12
s 221
= 87 222
imp 223 8
all 224
imp 225 8
* 2 222
+ 227 85
= 129 228
imp 229 8
all 230
imp 231 8
imp 232 8
imp 226 233
imp 234 8
v n15
= 24 236
imp 237 8
all 238
imp 239 8
* 185 85
+ 241 66
= 2 242
imp 243 8
imp 240 244
imp 245 8
imp 235 246
imp 220 247
imp 205 248
imp 190 249
all 250
all 251
all 252
all 253
imp 254 8
imp 184 255
imp 256 8
imp 257 8
imp 167 258
imp 259 8
imp 260 8
all 261
imp 262 8
imp 263 8
all 264
imp 265 8
imp 152 266
imp 149 267
imp 145 268
imp 128 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
= 68 22
imp 280 8
all 281
imp 282 8
* 67 4
s 284
= 87 285
imp 286 8
all 287
imp 288 8
* 2 285
+ 290 85
= 12 291
imp 292 8
all 293
imp 294 8
imp 295 8
imp 289 296
imp 297 8
= 87 129
imp 299 8
all 300
imp 301 8
imp 298 302
imp 283 303
all 304
all 305
* 1 66
s 307
= 3 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 0
= 22 314
imp 315 8
all 316
imp 317 8
imp 318 8
imp 312 319
imp 320 8
* 42 66
s 322
= 87 323
imp 324 8
all 325
imp 326 8
* 2 323
+ 328 85
= 22 329
imp 330 8
all 331
imp 332 8
imp 333 8
imp 327 334
imp 335 8
= 43 25
imp 337 8
all 338
imp 339 8
* 42 75
s 341
= 24 342
imp 343 8
all 344
imp 345 8
* 2 342
+ 347 22
= 49 348
imp 349 8
all 350
imp 351 8
imp 352 8
imp 346 353
imp 354 8
* 42 129
s 356
= 68 357
imp 358 8
all 359
imp 360 8
* 2 357
+ 362 66
= 136 363
imp 364 8
all 365
imp 366 8
imp 367 8
imp 361 368
imp 369 8
* 88 129
s 371
= 87 372
imp 373 8
all 374
imp 375 8
* 2 372
+ 377 85
= 136 378
imp 379 8
all 380
imp 381 8
imp 382 8
imp 376 383
imp 384 8
= 24 56
imp 386 8
all 387
imp 388 8
* 49 85
+ 390 66
= 2 391
imp 392 8
imp 389 393
imp 394 8
imp 385 395
imp 370 396
imp 355 397
imp 340 398
all 399
all 400
all 401
all 402
imp 403 8
imp 336 404
imp 405 8
imp 406 8
imp 321 407
imp 408 8
imp 409 8
all 410
imp 411 8
imp 412 8
all 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 306 418
all 419
all 420
all 421
all 422
imp 279 423"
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
= 8 5
bot
imp 61 62
all 63
imp 64 62
all 65
= 2 5
imp 67 62
all 68
imp 69 62
all 70
= 8 6
imp 72 62
all 73
imp 74 62
all 75
v n3
+ 77 1
= 78 17
imp 79 62
all 80
imp 81 62
= 25 5
imp 83 62
all 84
imp 85 62
= 78 5
imp 87 62
all 88
imp 89 62
imp 86 90
imp 82 91
all 92
all 93
all 94
s 17
+ 96 1
= 97 6
imp 98 62
all 99
imp 100 62
imp 86 101
all 102
all 103
= 7 5
imp 105 62
all 106
imp 107 62
imp 108 62
all 109
= 1 0
imp 111 62
s 1
= 5 113
imp 114 62
all 115
imp 116 62
imp 112 117
all 118
= 5 1
imp 120 62
= 97 5
imp 122 62
all 123
imp 124 62
imp 121 125
imp 86 126
all 127
all 128
s 0
+ 130 1
= 131 6
imp 132 62
all 133
imp 134 62
all 135
s 77
= 7 137
imp 138 62
all 139
imp 140 62
* 137 1
+ 142 5
= 143 17
imp 144 62
all 145
imp 146 62
imp 147 62
imp 141 148
imp 149 62
imp 150 62
all 151
imp 152 62
all 153
all 154
* 96 77
s 156
= 7 157
imp 158 62
all 159
imp 160 62
* 157 1
+ 162 5
v n4
= 163 164
imp 165 62
all 166
imp 167 62
imp 168 62
imp 161 169
imp 170 62
* 1 157
+ 172 5
= 164 173
imp 174 62
all 175
imp 176 62
imp 177 62
imp 161 178
imp 179 62
imp 171 180
all 181
all 182
all 183
all 184
imp 180 62
all 186
imp 187 62
all 188
all 189
all 190
* 130 164
s 192
= 131 193
imp 194 62
all 195
imp 196 62
v n5
* 1 193
+ 199 0
= 198 200
imp 201 62
all 202
imp 203 62
imp 204 62
imp 197 205
imp 206 62
+ 137 1
v n8
s 209
* 210 164
s 211
= 208 212
imp 213 62
all 214
imp 215 62
* 1 212
+ 217 77
= 198 218
imp 219 62
all 220
imp 221 62
imp 222 62
imp 216 223
imp 224 62
s 164
+ 226 1
v n12
= 227 228
imp 229 62
all 230
imp 231 62
v n10
* 226 233
s 234
= 208 235
imp 236 62
all 237
imp 238 62
v n11
* 1 235
+ 241 77
= 240 242
imp 243 62
all 244
imp 245 62
imp 246 62
imp 239 247
imp 248 62
* 226 209
s 250
= 97 251
imp 252 62
all 253
imp 254 62
v n9
* 1 251
+ 257 17
= 256 258
imp 259 62
all 260
imp 261 62
imp 262 62
imp 255 263
imp 264 62
s 226
* 266 209
s 267
= 7 268
imp 269 62
all 270
imp 271 62
* 1 268
+ 273 5
= 256 274
imp 275 62
all 276
imp 277 62
imp 278 62
imp 272 279
imp 280 62
v n13
= 208 282
imp 283 62
all 284
imp 285 62
* 228 5
+ 287 17
= 1 288
imp 289 62
imp 286 290
imp 291 62
imp 281 292
imp 265 293
imp 249 294
imp 232 295
all 296
all 297
all 298
all 299
imp 300 62
imp 225 301
imp 302 62
imp 303 62
imp 207 304
imp 305 62
v n6
* 210 307
s 308
= 97 309
imp 310 62
all 311
imp 312 62
v n7
* 1 309
+ 315 17
= 314 316
imp 317 62
all 318
imp 319 62
imp 320 62
imp 313 321
imp 322 62
= 97 256
imp 324 62
all 325
imp 326 62
* 209 17
+ 328 5
= 1 329
* 130 5
s 331
= 131 332
imp 333 62
all 334
imp 335 62
* 1 332
+ 337 0
= 17 338
imp 339 62
all 340
imp 341 62
imp 342 62
imp 336 343
imp 344 62
s 233
s 346
* 347 5
s 348
= 208 349
imp 350 62
all 351
imp 352 62
* 1 349
+ 354 77
= 17 355
imp 356 62
all 357
imp 358 62
imp 359 62
imp 353 360
imp 361 62
v n14
s 363
= 227 364
imp 365 62
all 366
imp 367 62
* 226 228
s 369
= 208 370
imp 371 62
all 372
imp 373 62
* 1 370
+ 375 77
= 282 376
imp 377 62
all 378
imp 379 62
imp 380 62
imp 374 381
imp 382 62
* 226 198
s 384
= 97 385
imp 386 62
all 387
imp 388 62
* 1 385
+ 390 17
= 307 391
imp 392 62
all 393
imp 394 62
imp 395 62
imp 389 396
imp 397 62
* 266 198
s 399
= 7 400
imp 401 62
all 402
imp 403 62
* 1 400
+ 405 5
= 307 406
imp 407 62
all 408
imp 409 62
imp 410 62
imp 404 411
imp 412 62
v n15
= 208 414
imp 415 62
all 416
imp 417 62
* 363 5
+ 419 17
= 1 420
imp 421 62
imp 418 422
imp 423 62
imp 413 424
imp 398 425
imp 383 426
imp 368 427
all 428
all 429
all 430
all 431
imp 432 62
imp 362 433
imp 434 62
imp 435 62
imp 345 436
imp 437 62
imp 438 62
all 439
imp 440 62
imp 441 62
all 442
imp 443 62
imp 330 444
imp 327 445
imp 323 446
imp 306 447
all 448
all 449
all 450
all 451
all 452
all 453
all 454
all 455
all 456
imp 457 448
all 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
all 466
= 97 77
imp 468 62
all 469
imp 470 62
* 96 164
s 472
= 7 473
imp 474 62
all 475
imp 476 62
* 1 473
+ 478 5
= 198 479
imp 480 62
all 481
imp 482 62
imp 483 62
imp 477 484
imp 485 62
= 7 307
imp 487 62
all 488
imp 489 62
imp 486 490
imp 471 491
all 492
all 493
* 130 17
s 495
= 131 496
imp 497 62
all 498
imp 499 62
* 1 496
+ 501 0
= 77 502
imp 503 62
all 504
imp 505 62
imp 506 62
imp 500 507
imp 508 62
* 226 17
s 510
= 7 511
imp 512 62
all 513
imp 514 62
* 1 511
+ 516 5
= 77 517
imp 518 62
all 519
imp 520 62
imp 521 62
imp 515 522
imp 523 62
= 227 209
imp 525 62
all 526
imp 527 62
* 226 256
s 529
= 208 530
imp 531 62
all 532
imp 533 62
* 1 530
+ 535 77
= 233 536
imp 537 62
all 538
imp 539 62
imp 540 62
imp 534 541
imp 542 62
* 226 307
s 544
= 97 545
imp 546 62
all 547
imp 548 62
* 1 545
+ 550 17
= 314 551
imp 552 62
all 553
imp 554 62
imp 555 62
imp 549 556
imp 557 62
* 266 307
s 559
= 7 560
imp 561 62
all 562
imp 563 62
* 1 560
+ 565 5
= 314 566
imp 567 62
all 568
imp 569 62
imp 570 62
imp 564 571
imp 572 62
= 208 240
imp 574 62
all 575
imp 576 62
* 233 5
+ 578 17
= 1 579
imp 580 62
imp 577 581
imp 582 62
imp 573 583
imp 558 584
imp 543 585
imp 528 586
all 587
all 588
all 589
all 590
imp 591 62
imp 524 592
imp 593 62
imp 594 62
imp 509 595
imp 596 62
imp 597 62
all 598
imp 599 62
imp 600 62
all 601
imp 602 62
imp 603 62
all 604
imp 605 62
imp 494 606
all 607
imp 457 608
all 609
all 610
all 611
= 307 479
imp 613 62
all 614
imp 615 62
imp 616 62
imp 477 617
imp 618 62
= 7 314
imp 620 62
all 621
imp 622 62
imp 619 623
imp 471 624
all 625
all 626
= 240 536
imp 628 62
all 629
imp 630 62
imp 631 62
imp 534 632
imp 633 62
= 208 228
imp 635 62
all 636
imp 637 62
* 240 5
+ 639 17
= 1 640
imp 641 62
imp 638 642
imp 643 62
imp 573 644
imp 558 645
imp 634 646
imp 528 647
all 648
all 649
all 650
all 651
imp 652 62
imp 524 653
imp 654 62
imp 655 62
imp 509 656
imp 657 62
imp 658 62
all 659
imp 660 62
imp 661 62
all 662
imp 663 62
imp 664 62
all 665
imp 666 62
imp 627 667
all 668
imp 457 669
= 7 209
imp 671 62
all 672
imp 673 62
imp 486 674
imp 471 675
all 676
all 677
imp 573 292
imp 558 679
imp 543 680
imp 528 681
all 682
all 683
all 684
all 685
imp 686 62
imp 524 687
imp 688 62
imp 689 62
imp 509 690
imp 691 62
imp 692 62
all 693
imp 694 62
imp 695 62
all 696
imp 697 62
imp 698 62
all 699
imp 700 62
imp 678 701
all 702
imp 457 703
all 704
hyp
spec 611 17 706
spec 705 5 707
spec 670 1 708
mp 457 709 706
gen 710
gen 711
gen 712
intro 713
intro 714
= 97 137
imp 716 62
all 717
imp 718 62
imp 719 491
all 720
all 721
* 266 17
s 723
= 7 724
imp 725 62
all 726
imp 727 62
* 1 724
+ 729 5
= 77 730
imp 731 62
all 732
imp 733 62
imp 734 62
imp 728 735
imp 736 62
= 227 210
imp 738 62
all 739
imp 740 62
imp 741 586
all 742
all 743
all 744
all 745
imp 746 62
imp 737 747
imp 748 62
imp 749 62
imp 509 750
imp 751 62
imp 752 62
all 753
imp 754 62
imp 755 62
all 756
imp 757 62
imp 758 62
all 759
imp 760 62
imp 722 761
imp 607 762
all 763
= 97 0
imp 765 62
all 766
imp 767 62
= 7 198
imp 769 62
all 770
imp 771 62
imp 180 772
imp 768 773
all 774
all 775
= 7 496
imp 777 62
all 778
imp 779 62
+ 501 5
= 77 781
imp 782 62
all 783
imp 784 62
imp 785 62
imp 780 786
imp 787 62
= 227 0
imp 789 62
all 790
imp 791 62
= 208 251
imp 793 62
all 794
imp 795 62
+ 257 77
= 256 797
imp 798 62
all 799
imp 800 62
imp 801 62
imp 796 802
imp 803 62
= 208 233
imp 805 62
all 806
imp 807 62
* 256 5
+ 809 17
= 1 810
imp 811 62
imp 808 812
imp 813 62
imp 573 814
imp 558 815
imp 804 816
imp 792 817
all 818
all 819
all 820
all 821
imp 822 62
imp 788 823
imp 824 62
imp 825 62
imp 509 826
imp 827 62
imp 828 62
all 829
imp 830 62
imp 831 62
all 832
imp 833 62
imp 834 62
all 835
imp 836 62
imp 776 837
ind 607
= 0 502
imp 840 62
all 841
imp 842 62
imp 843 62
imp 500 844
imp 845 62
= 0 781
imp 847 62
all 848
imp 849 62
imp 850 62
imp 780 851
imp 852 62
* 226 314
s 854
= 208 855
imp 856 62
all 857
imp 858 62
* 1 855
+ 860 77
= 209 861
imp 862 62
all 863
imp 864 62
imp 865 62
imp 859 866
imp 867 62
= 0 551
imp 869 62
all 870
imp 871 62
imp 872 62
imp 549 873
imp 874 62
= 0 566
imp 876 62
all 877
imp 878 62
imp 879 62
imp 564 880
imp 881 62
= 208 256
imp 883 62
all 884
imp 885 62
* 209 5
+ 887 17
= 1 888
imp 889 62
imp 886 890
imp 891 62
imp 882 892
imp 875 893
imp 868 894
imp 792 895
all 896
all 897
all 898
all 899
imp 900 62
imp 853 901
imp 902 62
imp 903 62
imp 846 904
imp 905 62
imp 906 62
all 907
imp 908 62
imp 909 62
all 910
imp 911 62
spec 835 0 706
* 130 0
s 914
= 131 915
imp 916 62
all 917
imp 918 62
* 1 915
+ 920 0
= 0 921
imp 922 62
all 923
imp 924 62
imp 925 62
imp 919 926
imp 927 62
= 7 915
imp 929 62
all 930
imp 931 62
+ 920 5
= 0 933
imp 934 62
all 935
imp 936 62
imp 937 62
imp 932 938
imp 939 62
= 208 545
imp 941 62
all 942
imp 943 62
+ 550 77
= 314 945
imp 946 62
all 947
imp 948 62
imp 949 62
imp 944 950
imp 951 62
* 226 0
s 953
= 97 954
imp 955 62
all 956
imp 957 62
* 1 954
+ 959 17
= 0 960
imp 961 62
all 962
imp 963 62
imp 964 62
imp 958 965
imp 966 62
* 266 0
s 968
= 7 969
imp 970 62
all 971
imp 972 62
* 1 969
+ 974 5
= 0 975
imp 976 62
all 977
imp 978 62
imp 979 62
imp 973 980
imp 981 62
= 208 209
imp 983 62
all 984
imp 985 62
* 314 5
+ 987 17
= 1 988
imp 989 62
imp 986 990
imp 991 62
imp 982 992
imp 967 993
imp 952 994
imp 792 995
all 996
all 997
all 998
all 999
imp 1000 62
imp 940 1001
imp 1002 62
imp 1003 62
imp 928 1004
imp 1005 62
imp 1006 62
all 1007
imp 1008 62
spec 910 0 706
= 208 385
imp 1011 62
all 1012
imp 1013 62
+ 390 77
= 307 1015
imp 1016 62
all 1017
imp 1018 62
imp 1019 62
imp 1014 1020
imp 1021 62
= 208 314
imp 1023 62
all 1024
imp 1025 62
* 307 5
+ 1027 17
= 1 1028
imp 1029 62
imp 1026 1030
imp 1031 62
imp 982 1032
imp 967 1033
imp 1022 1034
imp 792 1035
all 1036
all 1037
all 1038
all 1039
imp 1040 62
imp 928 1041
imp 1042 62
imp 1043 62
imp 928 1044
imp 1045 62
spec 1007 0 706
spec 135 914 706
mp 919 706 1048
* 0 915
+ 1050 0
= 0 1051
spec 923 0 706
= 1 1051
= 1051 1
+ 0 0
add0 0
law 1057
+ 1 0
= 1051 1059
= 1050 1
* 0 130
spec 49 130 706
= 1050 48
= 915 113
mul0 130
law 1066
refl 915
law 1068
subst 1065 914 0 1067 1069
refl 1050
law 1071
subst 1064 915 130 1070 1072
subst 1061 1062 0 1063 1073
refl 1051
law 1075
subst 1060 1050 0 1074 1076
subst 1055 1056 0 1058 1077
subst 1054 1051 0 1078 1076
mp 1052 1053 1079
intro 1080
mp 925 1049 1081
intro 1082
mp 928 706 1083
= 227 164
imp 1085 62
all 1086
imp 1087 62
spec 109 77 706
= 2 164
imp 1090 62
all 1091
imp 1092 62
s 198
+ 1094 1
= 1095 0
imp 1096 62
all 1097
imp 1098 62
= 1095 5
imp 1100 62
all 1101
imp 1102 62
imp 70 1103
imp 1099 1104
s 307
+ 1106 1
= 1107 17
imp 1108 62
all 1109
imp 1110 62
= 1107 5
imp 1112 62
all 1113
imp 1114 62
imp 86 1115
imp 1111 1116
all 1117
spec 94 137 706
spec 1118 0 1119
spec 1105 77 1120
mp 792 1121 706
spec 70 77 706
mp 1093 1122 1123
mp 1088 1089 1124
intro 1125
dne 1126
intro 1127
intro 1128
intro 1129
intro 1130
gen 1131
gen 1132
gen 1133
gen 1134
mp 1040 1084 1135
intro 1136
mp 1043 1084 1137
intro 1138
mp 1046 1047 1139
intro 1140
mp 1009 1010 1141
intro 1142
mp 912 913 1143
intro 1144
intro 1145
mp 838 839 1146
= 208 226
imp 1148 62
all 1149
imp 1150 62
* 137 198
s 1152
= 7 1153
imp 1154 62
all 1155
imp 1156 62
* 1 1153
+ 1158 5
= 307 1159
imp 1160 62
all 1161
imp 1162 62
imp 1163 62
imp 1157 1164
imp 1165 62
imp 1166 623
imp 1151 1167
= 97 1094
imp 1169 62
all 1170
imp 1171 62
* 96 307
s 1173
= 7 1174
imp 1175 62
all 1176
imp 1177 62
* 1 1174
+ 1179 5
= 314 1180
imp 1181 62
all 1182
imp 1183 62
imp 1184 62
imp 1178 1185
imp 1186 62
imp 1187 674
imp 1172 1188
all 1189
spec 1190 5 706
spec 1168 1 1191
= 78 137
imp 1193 62
all 1194
imp 1195 62
= 208 164
imp 1197 62
all 1198
imp 1199 62
+ 164 1
= 1201 5
imp 1202 62
all 1203
imp 1204 62
= 208 5
imp 1206 62
all 1207
imp 1208 62
imp 1205 1209
imp 1200 1210
= 227 17
imp 1212 62
all 1213
imp 1214 62
= 227 5
imp 1216 62
all 1217
imp 1218 62
imp 86 1219
imp 1215 1220
all 1221
spec 94 6 706
spec 1222 17 1223
spec 1211 96 1224
mp 471 1225 706
spec 75 17 706
mp 1196 1226 1227
mp 719 1192 1228
mp 486 1229 706
intro 1230
intro 1231
gen 1232
gen 1233
mp 494 706 1234
s 1094
* 1236 17
s 1237
= 7 1238
imp 1239 62
all 1240
imp 1241 62
* 1 1238
+ 1243 5
= 77 1244
imp 1245 62
all 1246
imp 1247 62
imp 1248 62
imp 1242 1249
imp 1250 62
s 256
= 227 1252
imp 1253 62
all 1254
imp 1255 62
imp 249 646
imp 1256 1257
all 1258
all 1259
all 1260
all 1261
imp 1262 62
imp 1251 1263
imp 1264 62
imp 1265 62
imp 509 1266
imp 1267 62
imp 1268 62
all 1269
imp 1270 62
imp 1271 62
all 1272
imp 1273 62
imp 1274 62
all 1275
imp 1276 62
s 1106
* 1278 17
s 1279
= 7 1280
imp 1281 62
all 1282
imp 1283 62
* 1 1280
+ 1285 5
= 77 1286
imp 1287 62
all 1288
imp 1289 62
imp 1290 62
imp 1284 1291
imp 1292 62
= 227 346
imp 1294 62
all 1295
imp 1296 62
* 226 240
s 1298
= 208 1299
imp 1300 62
all 1301
imp 1302 62
* 1 1299
+ 1304 77
= 228 1305
imp 1306 62
all 1307
imp 1308 62
imp 1309 62
imp 1303 1310
imp 1311 62
imp 1312 680
imp 1297 1313
all 1314
all 1315
all 1316
all 1317
imp 1318 62
imp 1293 1319
imp 1320 62
imp 1321 62
imp 509 1322
imp 1323 62
imp 1324 62
all 1325
imp 1326 62
imp 1327 62
all 1328
imp 1329 62
imp 1330 62
all 1331
imp 1332 62
s 314
s 1334
* 1335 17
s 1336
= 7 1337
imp 1338 62
all 1339
imp 1340 62
* 1 1337
+ 1342 5
= 77 1343
imp 1344 62
all 1345
imp 1346 62
imp 1347 62
imp 1341 1348
imp 1349 62
s 240
= 227 1351
imp 1352 62
all 1353
imp 1354 62
= 208 363
imp 1356 62
all 1357
imp 1358 62
* 282 5
+ 1360 17
= 1 1361
imp 1362 62
imp 1359 1363
imp 1364 62
imp 573 1365
imp 558 1366
imp 383 1367
imp 1355 1368
all 1369
all 1370
all 1371
all 1372
imp 1373 62
imp 1350 1374
imp 1375 62
imp 1376 62
imp 509 1377
imp 1378 62
imp 1379 62
all 1380
imp 1381 62
imp 1382 62
all 1383
imp 1384 62
imp 1385 62
all 1386
imp 1387 62
* 1094 307
s 1389
= 7 1390
imp 1391 62
all 1392
imp 1393 62
* 1 1390
+ 1395 5
= 314 1396
imp 1397 62
all 1398
imp 1399 62
imp 1400 62
imp 1394 1401
imp 1402 62
imp 1403 62
all 1404
* 96 314
s 1406
= 7 1407
imp 1408 62
all 1409
imp 1410 62
* 1 1407
+ 1412 5
= 209 1413
imp 1414 62
all 1415
imp 1416 62
imp 1417 62
imp 1411 1418
imp 1419 62
imp 1420 62
all 1421
imp 1422 62
= 256 173
imp 1424 62
all 1425
imp 1426 62
imp 1427 62
imp 161 1428
imp 1429 62
imp 1430 62
all 1431
imp 1432 62
all 1433
spec 190 198 706
spec 1434 164 1435
spec 1423 77 1436
s 210
* 1438 17
s 1439
= 7 1440
imp 1441 62
all 1442
imp 1443 62
* 1 1440
+ 1445 5
= 77 1446
imp 1447 62
all 1448
imp 1449 62
imp 1450 62
imp 1444 1451
imp 1452 62
s 228
= 227 1454
imp 1455 62
all 1456
imp 1457 62
* 226 282
s 1459
= 208 1460
imp 1461 62
all 1462
imp 1463 62
* 1 1460
+ 1465 77
= 363 1466
imp 1467 62
all 1468
imp 1469 62
imp 1470 62
imp 1464 1471
imp 1472 62
imp 573 424
imp 558 1474
imp 1473 1475
imp 1458 1476
all 1477
all 1478
all 1479
all 1480
imp 1481 62
imp 1453 1482
imp 1483 62
imp 1484 62
imp 509 1485
imp 1486 62
imp 1487 62
all 1488
imp 1489 62
imp 1490 62
all 1491
imp 1492 62
imp 1493 62
all 1494
imp 1495 62
* 233 164
+ 1497 77
s 1498
+ 1499 1
* 1335 5
s 1501
= 1500 1502
imp 1503 62
all 1504
imp 1505 62
* 1 1502
+ 1507 1498
= 17 1508
imp 1509 62
all 1510
imp 1511 62
imp 1512 62
imp 1506 1513
imp 1514 62
imp 413 1365
imp 398 1516
imp 383 1517
imp 1355 1518
all 1519
all 1520
all 1521
all 1522
imp 1523 62
imp 1515 1524
imp 1525 62
imp 1526 62
imp 345 1527
imp 1528 62
imp 1529 62
all 1530
imp 1531 62
imp 1532 62
all 1533
+ 987 1
= 1535 1535
* 130 77
s 1537
= 131 1538
imp 1539 62
all 1540
imp 1541 62
* 1 1538
+ 1543 0
= 164 1544
imp 1545 62
all 1546
imp 1547 62
imp 1548 62
imp 1542 1549
imp 1550 62
* 1094 77
s 1552
= 97 1553
imp 1554 62
all 1555
imp 1556 62
* 1 1553
+ 1558 17
= 164 1559
imp 1560 62
all 1561
imp 1562 62
imp 1563 62
imp 1557 1564
imp 1565 62
= 227 256
imp 1567 62
all 1568
imp 1569 62
= 97 855
imp 1571 62
all 1572
imp 1573 62
+ 860 17
= 209 1575
imp 1576 62
all 1577
imp 1578 62
imp 1579 62
imp 1574 1580
imp 1581 62
* 266 314
s 1583
= 7 1584
imp 1585 62
all 1586
imp 1587 62
* 1 1584
+ 1589 5
= 209 1590
imp 1591 62
all 1592
imp 1593 62
imp 1594 62
imp 1588 1595
imp 1596 62
imp 1597 644
imp 1582 1598
imp 249 1599
imp 1570 1600
all 1601
all 1602
all 1603
all 1604
imp 1605 62
imp 1566 1606
imp 1607 62
imp 1608 62
imp 1551 1609
imp 1610 62
* 1106 164
s 1612
= 208 1613
imp 1614 62
all 1615
imp 1616 62
* 1 1613
+ 1618 77
= 198 1619
imp 1620 62
all 1621
imp 1622 62
imp 1623 62
imp 1617 1624
imp 1625 62
= 227 233
imp 1627 62
all 1628
imp 1629 62
imp 1312 294
imp 1630 1631
all 1632
all 1633
all 1634
all 1635
imp 1636 62
imp 1626 1637
imp 1638 62
imp 1639 62
imp 207 1640
imp 1641 62
* 1106 314
s 1643
= 97 1644
imp 1645 62
all 1646
imp 1647 62
* 1 1644
+ 1649 17
= 209 1650
imp 1651 62
all 1652
imp 1653 62
imp 1654 62
imp 1648 1655
imp 1656 62
* 1438 5
s 1658
= 208 1659
imp 1660 62
all 1661
imp 1662 62
* 1 1659
+ 1664 77
= 17 1665
imp 1666 62
all 1667
imp 1668 62
imp 1669 62
imp 1663 1670
imp 1671 62
imp 1473 426
imp 1458 1673
all 1674
all 1675
all 1676
all 1677
imp 1678 62
imp 1672 1679
imp 1680 62
imp 1681 62
imp 345 1682
imp 1683 62
imp 1684 62
all 1685
imp 1686 62
imp 1687 62
all 1688
imp 1689 62
imp 330 1690
imp 327 1691
imp 1657 1692
imp 1642 1693
imp 457 1694
* 130 198
s 1696
= 131 1697
imp 1698 62
all 1699
imp 1700 62
* 1 1697
+ 1702 0
= 307 1703
imp 1704 62
all 1705
imp 1706 62
imp 1707 62
imp 1701 1708
imp 1709 62
* 1334 198
s 1711
= 227 1712
imp 1713 62
all 1714
imp 1715 62
* 1 1712
+ 1717 164
= 307 1718
imp 1719 62
all 1720
imp 1721 62
imp 1722 62
imp 1716 1723
imp 1724 62
= 227 240
imp 1726 62
all 1727
imp 1728 62
= 97 530
imp 1730 62
all 1731
imp 1732 62
+ 535 17
= 233 1734
imp 1735 62
all 1736
imp 1737 62
imp 1738 62
imp 1733 1739
imp 1740 62
* 266 256
s 1742
= 7 1743
imp 1744 62
all 1745
imp 1746 62
* 1 1743
+ 1748 5
= 233 1749
imp 1750 62
all 1751
imp 1752 62
imp 1753 62
imp 1747 1754
imp 1755 62
imp 1756 1365
imp 1741 1757
imp 383 1758
imp 1729 1759
all 1760
all 1761
all 1762
all 1763
imp 1764 62
imp 1725 1765
imp 1766 62
imp 1767 62
imp 1710 1768
imp 1769 62
* 1334 209
s 1771
= 97 1772
imp 1773 62
all 1774
imp 1775 62
* 1 1772
+ 1777 17
= 256 1778
imp 1779 62
all 1780
imp 1781 62
imp 1782 62
imp 1776 1783
imp 1784 62
= 97 233
imp 1786 62
all 1787
imp 1788 62
* 256 77
+ 1790 5
= 1 1791
s 1252
* 1793 5
s 1794
= 208 1795
imp 1796 62
all 1797
imp 1798 62
* 1 1795
+ 1800 77
= 17 1801
imp 1802 62
all 1803
imp 1804 62
imp 1805 62
imp 1799 1806
imp 1807 62
s 282
= 227 1809
imp 1810 62
all 1811
imp 1812 62
* 226 363
s 1814
= 208 1815
imp 1816 62
all 1817
imp 1818 62
* 1 1815
+ 1820 77
= 414 1821
imp 1822 62
all 1823
imp 1824 62
imp 1825 62
imp 1819 1826
imp 1827 62
v n16
= 208 1829
imp 1830 62
all 1831
imp 1832 62
* 414 5
+ 1834 17
= 1 1835
imp 1836 62
imp 1833 1837
imp 1838 62
imp 413 1839
imp 398 1840
imp 1828 1841
imp 1813 1842
all 1843
all 1844
all 1845
all 1846
imp 1847 62
imp 1808 1848
imp 1849 62
imp 1850 62
imp 345 1851
imp 1852 62
imp 1853 62
all 1854
imp 1855 62
imp 1856 62
all 1857
imp 1858 62
imp 1792 1859
imp 1789 1860
imp 1785 1861
imp 1770 1862
imp 457 1863
all 1864
* 130 307
s 1866
= 131 1867
imp 1868 62
all 1869
imp 1870 62
* 1 1867
+ 1872 0
= 314 1873
imp 1874 62
all 1875
imp 1876 62
imp 1877 62
imp 1871 1878
imp 1879 62
= 208 309
imp 1881 62
all 1882
imp 1883 62
+ 315 77
= 314 1885
imp 1886 62
all 1887
imp 1888 62
imp 1889 62
imp 1884 1890
imp 1891 62
= 97 235
imp 1893 62
all 1894
imp 1895 62
+ 241 17
= 240 1897
imp 1898 62
all 1899
imp 1900 62
imp 1901 62
imp 1896 1902
imp 1903 62
* 266 233
s 1905
= 7 1906
imp 1907 62
all 1908
imp 1909 62
* 1 1906
+ 1911 5
= 240 1912
imp 1913 62
all 1914
imp 1915 62
imp 1916 62
imp 1910 1917
imp 1918 62
imp 1919 424
imp 1904 1920
imp 1473 1921
imp 232 1922
all 1923
all 1924
all 1925
all 1926
imp 1927 62
imp 1892 1928
imp 1929 62
imp 1930 62
imp 1880 1931
imp 1932 62
* 210 256
s 1934
= 97 1935
imp 1936 62
all 1937
imp 1938 62
* 1 1935
+ 1940 17
= 233 1941
imp 1942 62
all 1943
imp 1944 62
imp 1945 62
imp 1939 1946
imp 1947 62
= 97 240
imp 1949 62
all 1950
imp 1951 62
* 233 17
+ 1953 5
= 1 1954
* 226 414
s 1956
= 208 1957
imp 1958 62
all 1959
imp 1960 62
* 1 1957
+ 1962 77
= 1829 1963
imp 1964 62
all 1965
imp 1966 62
imp 1967 62
imp 1961 1968
imp 1969 62
v n17
= 208 1971
imp 1972 62
all 1973
imp 1974 62
* 1829 5
+ 1976 17
= 1 1977
imp 1978 62
imp 1975 1979
imp 1980 62
imp 413 1981
imp 398 1982
imp 1970 1983
imp 368 1984
all 1985
all 1986
all 1987
all 1988
imp 1989 62
imp 362 1990
imp 1991 62
imp 1992 62
imp 345 1993
imp 1994 62
imp 1995 62
all 1996
imp 1997 62
imp 1998 62
all 1999
imp 2000 62
imp 1955 2001
imp 1952 2002
imp 1948 2003
imp 1933 2004
imp 457 2005
all 2006
all 2007
= 209 200
imp 2009 62
all 2010
imp 2011 62
imp 2012 62
imp 197 2013
imp 2014 62
* 1252 164
s 2016
= 208 2017
imp 2018 62
all 2019
imp 2020 62
* 1 2017
+ 2022 77
= 209 2023
imp 2024 62
all 2025
imp 2026 62
imp 2027 62
imp 2021 2028
imp 2029 62
= 227 282
imp 2031 62
all 2032
imp 2033 62
= 228 258
imp 2035 62
all 2036
imp 2037 62
imp 2038 62
imp 255 2039
imp 2040 62
= 228 274
imp 2042 62
all 2043
imp 2044 62
imp 2045 62
imp 272 2046
imp 2047 62
imp 2048 1839
imp 2041 2049
imp 1828 2050
imp 2034 2051
all 2052
all 2053
all 2054
all 2055
imp 2056 62
imp 2030 2057
imp 2058 62
imp 2059 62
imp 2015 2060
imp 2061 62
* 1252 233
s 2063
= 97 2064
imp 2065 62
all 2066
imp 2067 62
* 1 2064
+ 2069 17
= 240 2070
imp 2071 62
all 2072
imp 2073 62
imp 2074 62
imp 2068 2075
imp 2076 62
= 97 228
imp 2078 62
all 2079
imp 2080 62
* 240 17
+ 2082 5
= 1 2083
s 1351
* 2085 5
s 2086
= 208 2087
imp 2088 62
all 2089
imp 2090 62
* 1 2087
+ 2092 77
= 17 2093
imp 2094 62
all 2095
imp 2096 62
imp 2097 62
imp 2091 2098
imp 2099 62
s 414
= 227 2101
imp 2102 62
all 2103
imp 2104 62
* 226 1829
s 2106
= 208 2107
imp 2108 62
all 2109
imp 2110 62
* 1 2107
+ 2112 77
= 1971 2113
imp 2114 62
all 2115
imp 2116 62
imp 2117 62
imp 2111 2118
imp 2119 62
v n18
= 208 2121
imp 2122 62
all 2123
imp 2124 62
* 1971 5
+ 2126 17
= 1 2127
imp 2128 62
imp 2125 2129
imp 2130 62
imp 413 2131
imp 398 2132
imp 2120 2133
imp 2105 2134
all 2135
all 2136
all 2137
all 2138
imp 2139 62
imp 2100 2140
imp 2141 62
imp 2142 62
imp 345 2143
imp 2144 62
imp 2145 62
all 2146
imp 2147 62
imp 2148 62
all 2149
imp 2150 62
imp 2084 2151
imp 2081 2152
imp 2077 2153
imp 2062 2154
imp 457 2155
all 2156
all 2157
all 2158
* 346 164
s 2160
= 208 2161
imp 2162 62
all 2163
imp 2164 62
* 1 2161
+ 2166 77
= 198 2167
imp 2168 62
all 2169
imp 2170 62
imp 2171 62
imp 2165 2172
imp 2173 62
= 227 363
imp 2175 62
all 2176
imp 2177 62
imp 281 1981
imp 265 2179
imp 1970 2180
imp 2178 2181
all 2182
all 2183
all 2184
all 2185
imp 2186 62
imp 2174 2187
imp 2188 62
imp 2189 62
imp 207 2190
imp 2191 62
* 346 240
s 2193
= 97 2194
imp 2195 62
all 2196
imp 2197 62
* 1 2194
+ 2199 17
= 228 2200
imp 2201 62
all 2202
imp 2203 62
imp 2204 62
imp 2198 2205
imp 2206 62
= 97 282
imp 2208 62
all 2209
imp 2210 62
* 228 17
+ 2212 5
= 1 2213
s 1454
* 2215 5
s 2216
= 208 2217
imp 2218 62
all 2219
imp 2220 62
* 1 2217
+ 2222 77
= 17 2223
imp 2224 62
all 2225
imp 2226 62
imp 2227 62
imp 2221 2228
imp 2229 62
s 1829
= 227 2231
imp 2232 62
all 2233
imp 2234 62
* 226 1971
s 2236
= 208 2237
imp 2238 62
all 2239
imp 2240 62
* 1 2237
+ 2242 77
= 2121 2243
imp 2244 62
all 2245
imp 2246 62
imp 2247 62
imp 2241 2248
imp 2249 62
v n19
= 208 2251
imp 2252 62
all 2253
imp 2254 62
* 2121 5
+ 2256 17
= 1 2257
imp 2258 62
imp 2255 2259
imp 2260 62
imp 413 2261
imp 398 2262
imp 2250 2263
imp 2235 2264
all 2265
all 2266
all 2267
all 2268
imp 2269 62
imp 2230 2270
imp 2271 62
imp 2272 62
imp 345 2273
imp 2274 62
imp 2275 62
all 2276
imp 2277 62
imp 2278 62
all 2279
imp 2280 62
imp 2214 2281
imp 2211 2282
imp 2207 2283
imp 2192 2284
imp 457 2285
all 2286
all 2287
all 2288
all 2289
* 1351 164
s 2291
= 208 2292
imp 2293 62
all 2294
imp 2295 62
* 1 2292
+ 2297 77
= 198 2298
imp 2299 62
all 2300
imp 2301 62
imp 2302 62
imp 2296 2303
imp 2304 62
= 227 414
imp 2306 62
all 2307
imp 2308 62
= 1971 242
imp 2310 62
all 2311
imp 2312 62
imp 2313 62
imp 239 2314
imp 2315 62
imp 281 2131
imp 265 2317
imp 2316 2318
imp 2309 2319
all 2320
all 2321
all 2322
all 2323
imp 2324 62
imp 2305 2325
imp 2326 62
imp 2327 62
imp 207 2328
imp 2329 62
* 1351 307
s 2331
= 97 2332
imp 2333 62
all 2334
imp 2335 62
* 1 2332
+ 2337 17
= 282 2338
imp 2339 62
all 2340
imp 2341 62
imp 2342 62
imp 2336 2343
imp 2344 62
= 97 363
imp 2346 62
all 2347
imp 2348 62
* 282 17
+ 2350 5
= 1 2351
s 1809
* 2353 5
s 2354
= 208 2355
imp 2356 62
all 2357
imp 2358 62
* 1 2355
+ 2360 77
= 17 2361
imp 2362 62
all 2363
imp 2364 62
imp 2365 62
imp 2359 2366
imp 2367 62
s 1971
= 227 2369
imp 2370 62
all 2371
imp 2372 62
= 2251 376
imp 2374 62
all 2375
imp 2376 62
imp 2377 62
imp 374 2378
imp 2379 62
v n20
= 208 2381
imp 2382 62
all 2383
imp 2384 62
* 2251 5
+ 2386 17
= 1 2387
imp 2388 62
imp 2385 2389
imp 2390 62
imp 413 2391
imp 398 2392
imp 2380 2393
imp 2373 2394
all 2395
all 2396
all 2397
all 2398
imp 2399 62
imp 2368 2400
imp 2401 62
imp 2402 62
imp 345 2403
imp 2404 62
imp 2405 62
all 2406
imp 2407 62
imp 2408 62
all 2409
imp 2410 62
imp 2352 2411
imp 2349 2412
imp 2345 2413
imp 2330 2414
imp 457 2415
all 2416
all 2417
all 2418
all 2419
all 2420
* 1454 164
s 2422
= 208 2423
imp 2424 62
all 2425
imp 2426 62
* 1 2423
+ 2428 77
= 198 2429
imp 2430 62
all 2431
imp 2432 62
imp 2433 62
imp 2427 2434
imp 2435 62
= 227 1829
imp 2437 62
all 2438
imp 2439 62
imp 281 2261
imp 265 2441
imp 249 2442
imp 2440 2443
all 2444
all 2445
all 2446
all 2447
imp 2448 62
imp 2436 2449
imp 2450 62
imp 2451 62
imp 207 2452
imp 2453 62
* 1454 307
s 2455
= 97 2456
imp 2457 62
all 2458
imp 2459 62
* 1 2456
+ 2461 17
= 314 2462
imp 2463 62
all 2464
imp 2465 62
imp 2466 62
imp 2460 2467
imp 2468 62
= 97 414
imp 2470 62
all 2471
imp 2472 62
* 363 17
+ 2474 5
= 1 2475
s 364
* 2477 5
s 2478
= 208 2479
imp 2480 62
all 2481
imp 2482 62
* 1 2479
+ 2484 77
= 17 2485
imp 2486 62
all 2487
imp 2488 62
imp 2489 62
imp 2483 2490
imp 2491 62
s 2121
= 227 2493
imp 2494 62
all 2495
imp 2496 62
v n21
= 208 2498
imp 2499 62
all 2500
imp 2501 62
* 2381 5
+ 2503 17
= 1 2504
imp 2505 62
imp 2502 2506
imp 2507 62
imp 413 2508
imp 398 2509
imp 383 2510
imp 2497 2511
all 2512
all 2513
all 2514
all 2515
imp 2516 62
imp 2492 2517
imp 2518 62
imp 2519 62
imp 345 2520
imp 2521 62
imp 2522 62
all 2523
imp 2524 62
imp 2525 62
all 2526
imp 2527 62
imp 2476 2528
imp 2473 2529
imp 2469 2530
imp 2454 2531
imp 457 2532
all 2533
all 2534
all 2535
all 2536
all 2537
all 2538
imp 281 2391
imp 265 2540
imp 249 2541
imp 232 2542
all 2543
all 2544
all 2545
all 2546
imp 2547 62
imp 225 2548
imp 2549 62
imp 2550 62
imp 207 2551
imp 2552 62
= 97 1829
imp 2554 62
all 2555
imp 2556 62
* 414 17
+ 2558 5
= 1 2559
v n22
= 208 2561
imp 2562 62
all 2563
imp 2564 62
* 2498 5
+ 2566 17
= 1 2567
imp 2568 62
imp 2565 2569
imp 2570 62
imp 413 2571
imp 398 2572
imp 383 2573
imp 368 2574
all 2575
all 2576
all 2577
all 2578
imp 2579 62
imp 362 2580
imp 2581 62
imp 2582 62
imp 345 2583
imp 2584 62
imp 2585 62
all 2586
imp 2587 62
imp 2588 62
all 2589
imp 2590 62
imp 2560 2591
imp 2557 2592
imp 323 2593
imp 2553 2594
imp 457 2595
all 2596
all 2597
all 2598
all 2599
all 2600
all 2601
all 2602
spec 466 314 706
spec 2603 164 2604
spec 2539 307 2605
spec 2421 198 2606
spec 2290 77 2607
spec 2159 17 2608
spec 2008 5 2609
spec 1865 1 2610
spec 1695 1535 2611
mp 457 2612 706
mp 1611 2613 706
mp 1403 2614 706
mp 674 2615 706
refl 1535
law 2617
mp 1536 2616 2618
* 1793 17
s 2620
= 7 2621
imp 2622 62
all 2623
imp 2624 62
* 1 2621
+ 2626 5
= 77 2627
imp 2628 62
all 2629
imp 2630 62
imp 2631 62
imp 2625 2632
imp 2633 62
imp 573 1839
imp 558 2635
imp 1828 2636
imp 1813 2637
all 2638
all 2639
all 2640
all 2641
imp 2642 62
imp 2634 2643
imp 2644 62
imp 2645 62
imp 509 2646
imp 2647 62
imp 2648 62
all 2649
imp 2650 62
imp 2651 62
all 2652
imp 2653 62
imp 2654 62
all 2655
imp 2656 62
* 347 17
s 2658
= 7 2659
imp 2660 62
all 2661
imp 2662 62
* 1 2659
+ 2664 5
= 77 2665
imp 2666 62
all 2667
imp 2668 62
imp 2669 62
imp 2663 2670
imp 2671 62
imp 573 1981
imp 558 2673
imp 1970 2674
imp 368 2675
all 2676
all 2677
all 2678
all 2679
imp 2680 62
imp 2672 2681
imp 2682 62
imp 2683 62
imp 509 2684
imp 2685 62
imp 2686 62
all 2687
imp 2688 62
imp 2689 62
all 2690
imp 2691 62
imp 2692 62
all 2693
imp 2694 62
= 164 502
imp 2696 62
all 2697
imp 2698 62
imp 2699 62
imp 500 2700
imp 2701 62
= 164 2627
imp 2703 62
all 2704
imp 2705 62
imp 2706 62
imp 2625 2707
imp 2708 62
= 209 551
imp 2710 62
all 2711
imp 2712 62
imp 2713 62
imp 549 2714
imp 2715 62
= 209 566
imp 2717 62
all 2718
imp 2719 62
imp 2720 62
imp 564 2721
imp 2722 62
imp 2723 1839
imp 2716 2724
imp 1828 2725
imp 1813 2726
all 2727
all 2728
all 2729
all 2730
imp 2731 62
imp 2709 2732
imp 2733 62
imp 2734 62
imp 2702 2735
imp 2736 62
imp 2737 62
all 2738
imp 2739 62
imp 2740 62
all 2741
imp 2742 62
spec 2693 5 706
spec 2741 1 706
+ 1790 17
spec 1488 2746 706
mp 1529 2747 706
intro 2748
mp 1490 2745 2749
intro 2750
mp 2743 2744 2751
intro 2752
mp 2695 706 2753
intro 2754
gen 2755
mp 1531 706 2756
intro 2757
dne 2758
mp 2657 706 2759
intro 2760
gen 2761
mp 1534 2619 2762
intro 2763
dne 2764
intro 2765
= 1095 1094
imp 2767 62
all 2768
imp 2769 62
= 1107 1106
imp 2771 62
all 2772
imp 2773 62
= 7 1644
imp 2775 62
all 2776
imp 2777 62
+ 1649 5
= 209 2779
imp 2780 62
all 2781
imp 2782 62
imp 2783 62
imp 2778 2784
imp 2785 62
= 7 256
imp 2787 62
all 2788
imp 2789 62
imp 2786 2790
imp 2774 2791
= 97 1334
imp 2793 62
all 2794
imp 2795 62
* 96 209
s 2797
= 7 2798
imp 2799 62
all 2800
imp 2801 62
* 1 2798
+ 2803 5
= 256 2804
imp 2805 62
all 2806
imp 2807 62
imp 2808 62
imp 2802 2809
imp 2810 62
= 7 233
imp 2812 62
all 2813
imp 2814 62
imp 2811 2815
imp 2796 2816
all 2817
spec 2818 164 706
spec 2792 1 2819
spec 65 226 706
mp 2770 2820 2821
mp 1403 2822 706
mp 674 2766 2823
mp 1496 706 2824
intro 2825
gen 2826
mp 1405 1437 2827
intro 2828
dne 2829
mp 1388 706 2830
intro 2831
gen 2832
mp 599 706 2833
intro 2834
dne 2835
mp 1333 706 2836
intro 2837
gen 2838
mp 602 706 2839
intro 2840
dne 2841
mp 1277 706 2842
intro 2843
gen 2844
mp 605 1235 2845
intro 2846
dne 2847
intro 2848
intro 2849
gen 2850
mp 764 1147 2851
intro 2852
gen 2853
gen 2854
gen 2855
mp 612 715 2856
intro 2857
* 1252 198
s 2859
= 227 2860
imp 2861 62
all 2862
imp 2863 62
* 1 2860
+ 2865 164
= 307 2866
imp 2867 62
all 2868
imp 2869 62
imp 2870 62
imp 2864 2871
imp 2872 62
imp 1312 1758
imp 2034 2874
all 2875
all 2876
all 2877
all 2878
imp 2879 62
imp 2873 2880
imp 2881 62
imp 2882 62
imp 1710 2883
imp 2884 62
* 1252 314
s 2886
= 208 2887
imp 2888 62
all 2889
imp 2890 62
* 1 2887
+ 2892 77
= 209 2893
imp 2894 62
all 2895
imp 2896 62
imp 2897 62
imp 2891 2898
imp 2899 62
= 1 2746
imp 1473 1841
imp 2105 2902
all 2903
all 2904
all 2905
all 2906
imp 2907 62
imp 2100 2908
imp 2909 62
imp 2910 62
imp 345 2911
imp 2912 62
imp 2913 62
all 2914
imp 2915 62
imp 2916 62
all 2917
imp 2918 62
imp 2901 2919
imp 808 2920
imp 2900 2921
imp 2885 2922
* 346 307
s 2924
= 1095 2925
imp 2926 62
all 2927
imp 2928 62
* 1 2925
+ 2930 198
= 314 2931
imp 2932 62
all 2933
imp 2934 62
imp 2935 62
imp 2929 2936
imp 2937 62
imp 383 1921
imp 2178 2939
all 2940
all 2941
all 2942
all 2943
imp 2944 62
imp 2938 2945
imp 2946 62
imp 2947 62
imp 1880 2948
imp 2949 62
* 346 209
s 2951
= 97 2952
imp 2953 62
all 2954
imp 2955 62
* 1 2952
+ 2957 17
= 256 2958
imp 2959 62
all 2960
imp 2961 62
imp 2962 62
imp 2956 2963
imp 2964 62
+ 1497 5
= 1 2966
imp 1828 1983
imp 2235 2968
all 2969
all 2970
all 2971
all 2972
imp 2973 62
imp 2230 2974
imp 2975 62
imp 2976 62
imp 345 2977
imp 2978 62
imp 2979 62
all 2980
imp 2981 62
imp 2982 62
all 2983
imp 2984 62
imp 2967 2985
imp 1952 2986
imp 2965 2987
imp 2950 2988
all 2989
* 130 314
s 2991
= 131 2992
imp 2993 62
all 2994
imp 2995 62
* 1 2992
+ 2997 0
= 209 2998
imp 2999 62
all 3000
imp 3001 62
imp 3002 62
imp 2996 3003
imp 3004 62
* 1351 314
s 3006
= 208 3007
imp 3008 62
all 3009
imp 3010 62
* 1 3007
+ 3012 77
= 209 3013
imp 3014 62
all 3015
imp 3016 62
imp 3017 62
imp 3011 3018
imp 3019 62
= 97 1299
imp 3021 62
all 3022
imp 3023 62
+ 1304 17
= 228 3025
imp 3026 62
all 3027
imp 3028 62
imp 3029 62
imp 3024 3030
imp 3031 62
* 266 240
s 3033
= 7 3034
imp 3035 62
all 3036
imp 3037 62
* 1 3034
+ 3039 5
= 228 3040
imp 3041 62
all 3042
imp 3043 62
imp 3044 62
imp 3038 3045
imp 3046 62
imp 3047 1839
imp 3032 3048
imp 1473 3049
imp 2309 3050
all 3051
all 3052
all 3053
all 3054
imp 3055 62
imp 3020 3056
imp 3057 62
imp 3058 62
imp 3005 3059
imp 3060 62
* 1351 256
s 3062
= 97 3063
imp 3064 62
all 3065
imp 3066 62
* 1 3063
+ 3068 17
= 233 3069
imp 3070 62
all 3071
imp 3072 62
imp 3073 62
imp 3067 3074
imp 3075 62
imp 1970 2133
imp 2373 3077
all 3078
all 3079
all 3080
all 3081
imp 3082 62
imp 2368 3083
imp 3084 62
imp 3085 62
imp 345 3086
imp 3087 62
imp 3088 62
all 3089
imp 3090 62
imp 3091 62
all 3092
imp 3093 62
imp 2084 3094
imp 2081 3095
imp 3076 3096
imp 3061 3097
all 3098
all 3099
= 256 200
imp 3101 62
all 3102
imp 3103 62
imp 3104 62
imp 197 3105
imp 3106 62
= 256 2429
imp 3108 62
all 3109
imp 3110 62
imp 3111 62
imp 2427 3112
imp 3113 62
= 282 258
imp 3115 62
all 3116
imp 3117 62
imp 3118 62
imp 255 3119
imp 3120 62
= 282 274
imp 3122 62
all 3123
imp 3124 62
imp 3125 62
imp 272 3126
imp 3127 62
imp 3128 1981
imp 3121 3129
imp 1828 3130
imp 2440 3131
all 3132
all 3133
all 3134
all 3135
imp 3136 62
imp 3114 3137
imp 3138 62
imp 3139 62
imp 3107 3140
imp 3141 62
* 1454 233
s 3143
= 97 3144
imp 3145 62
all 3146
imp 3147 62
* 1 3144
+ 3149 17
= 240 3150
imp 3151 62
all 3152
imp 3153 62
imp 3154 62
imp 3148 3155
imp 3156 62
imp 2120 2263
imp 2497 3158
all 3159
all 3160
all 3161
all 3162
imp 3163 62
imp 2492 3164
imp 3165 62
imp 3166 62
imp 345 3167
imp 3168 62
imp 3169 62
all 3170
imp 3171 62
imp 3172 62
all 3173
imp 3174 62
imp 2214 3175
imp 2211 3176
imp 3157 3177
imp 3142 3178
all 3179
all 3180
all 3181
* 1809 164
s 3183
= 208 3184
imp 3185 62
all 3186
imp 3187 62
* 1 3184
+ 3189 77
= 198 3190
imp 3191 62
all 3192
imp 3193 62
imp 3194 62
imp 3188 3195
imp 3196 62
= 227 1971
imp 3198 62
all 3199
imp 3200 62
imp 1970 2318
imp 3201 3202
all 3203
all 3204
all 3205
all 3206
imp 3207 62
imp 3197 3208
imp 3209 62
imp 3210 62
imp 207 3211
imp 3212 62
* 1809 240
s 3214
= 97 3215
imp 3216 62
all 3217
imp 3218 62
* 1 3215
+ 3220 17
= 228 3221
imp 3222 62
all 3223
imp 3224 62
imp 3225 62
imp 3219 3226
imp 3227 62
s 2101
* 3229 5
s 3230
= 208 3231
imp 3232 62
all 3233
imp 3234 62
* 1 3231
+ 3236 77
= 17 3237
imp 3238 62
all 3239
imp 3240 62
imp 3241 62
imp 3235 3242
imp 3243 62
s 2251
= 227 3245
imp 3246 62
all 3247
imp 3248 62
imp 2250 2393
imp 3249 3250
all 3251
all 3252
all 3253
all 3254
imp 3255 62
imp 3244 3256
imp 3257 62
imp 3258 62
imp 345 3259
imp 3260 62
imp 3261 62
all 3262
imp 3263 62
imp 3264 62
all 3265
imp 3266 62
imp 2352 3267
imp 2349 3268
imp 3228 3269
imp 3213 3270
all 3271
all 3272
all 3273
all 3274
* 364 164
s 3276
= 208 3277
imp 3278 62
all 3279
imp 3280 62
* 1 3277
+ 3282 77
= 198 3283
imp 3284 62
all 3285
imp 3286 62
imp 3287 62
imp 3281 3288
imp 3289 62
= 227 2121
imp 3291 62
all 3292
imp 3293 62
imp 2316 2442
imp 3294 3295
all 3296
all 3297
all 3298
all 3299
imp 3300 62
imp 3290 3301
imp 3302 62
imp 3303 62
imp 207 3304
imp 3305 62
* 364 307
s 3307
= 97 3308
imp 3309 62
all 3310
imp 3311 62
* 1 3308
+ 3313 17
= 282 3314
imp 3315 62
all 3316
imp 3317 62
imp 3318 62
imp 3312 3319
imp 3320 62
s 2231
* 3322 5
s 3323
= 208 3324
imp 3325 62
all 3326
imp 3327 62
* 1 3324
+ 3329 77
= 17 3330
imp 3331 62
all 3332
imp 3333 62
imp 3334 62
imp 3328 3335
imp 3336 62
s 2381
= 227 3338
imp 3339 62
all 3340
imp 3341 62
imp 2380 2510
imp 3342 3343
all 3344
all 3345
all 3346
all 3347
imp 3348 62
imp 3337 3349
imp 3350 62
imp 3351 62
imp 345 3352
imp 3353 62
imp 3354 62
all 3355
imp 3356 62
imp 3357 62
all 3358
imp 3359 62
imp 2476 3360
imp 2473 3361
imp 3321 3362
imp 3306 3363
all 3364
all 3365
all 3366
all 3367
all 3368
* 2101 164
s 3370
= 208 3371
imp 3372 62
all 3373
imp 3374 62
* 1 3371
+ 3376 77
= 198 3377
imp 3378 62
all 3379
imp 3380 62
imp 3381 62
imp 3375 3382
imp 3383 62
= 227 2251
imp 3385 62
all 3386
imp 3387 62
imp 3388 2542
all 3389
all 3390
all 3391
all 3392
imp 3393 62
imp 3384 3394
imp 3395 62
imp 3396 62
imp 207 3397
imp 3398 62
* 2101 307
s 3400
= 97 3401
imp 3402 62
all 3403
imp 3404 62
* 1 3401
+ 3406 17
= 314 3407
imp 3408 62
all 3409
imp 3410 62
imp 3411 62
imp 3405 3412
imp 3413 62
s 2369
* 3415 5
s 3416
= 208 3417
imp 3418 62
all 3419
imp 3420 62
* 1 3417
+ 3422 77
= 17 3423
imp 3424 62
all 3425
imp 3426 62
imp 3427 62
imp 3421 3428
imp 3429 62
s 2498
= 227 3431
imp 3432 62
all 3433
imp 3434 62
imp 3435 2574
all 3436
all 3437
all 3438
all 3439
imp 3440 62
imp 3430 3441
imp 3442 62
imp 3443 62
imp 345 3444
imp 3445 62
imp 3446 62
all 3447
imp 3448 62
imp 3449 62
all 3450
imp 3451 62
imp 2560 3452
imp 2557 3453
imp 3414 3454
imp 3399 3455
all 3456
all 3457
all 3458
all 3459
all 3460
all 3461
imp 281 2508
imp 265 3463
imp 249 3464
imp 232 3465
all 3466
all 3467
all 3468
all 3469
imp 3470 62
imp 225 3471
imp 3472 62
imp 3473 62
imp 207 3474
imp 3475 62
= 97 1971
imp 3477 62
all 3478
imp 3479 62
* 1829 17
+ 3481 5
= 1 3482
v n23
= 208 3484
imp 3485 62
all 3486
imp 3487 62
* 2561 5
+ 3489 17
= 1 3490
imp 3491 62
imp 3488 3492
imp 3493 62
imp 413 3494
imp 398 3495
imp 383 3496
imp 368 3497
all 3498
all 3499
all 3500
all 3501
imp 3502 62
imp 362 3503
imp 3504 62
imp 3505 62
imp 345 3506
imp 3507 62
imp 3508 62
all 3509
imp 3510 62
imp 3511 62
all 3512
imp 3513 62
imp 3483 3514
imp 3480 3515
imp 323 3516
imp 3476 3517
all 3518
all 3519
all 3520
all 3521
all 3522
all 3523
all 3524
spec 456 209 706
spec 3525 314 3526
spec 3462 307 3527
spec 3369 198 3528
spec 3275 164 3529
spec 3182 77 3530
spec 3100 17 3531
spec 2990 5 3532
spec 2923 1 3533
intro 3534
gen 3535
gen 3536
gen 3537
gen 3538
gen 3539
gen 3540
gen 3541
gen 3542
gen 3543
mp 467 2858 3544
intro 3545
imp 171 62
all 3547
* 137 164
s 3549
= 7 3550
imp 3551 62
all 3552
imp 3553 62
* 3550 1
+ 3555 5
= 3556 17
imp 3557 62
all 3558
imp 3559 62
imp 3560 62
imp 3554 3561
imp 3562 62
imp 3563 62
all 3564
imp 3565 62
* 113 5
spec 154 3567 706
spec 3566 17 3568
* 1 3550
+ 3570 5
= 198 3571
imp 3572 62
all 3573
imp 3574 62
imp 3575 62
imp 3554 3576
imp 3577 62
imp 3578 62
all 3579
imp 3580 62
spec 3579 1 706
= 3556 198
imp 3583 62
all 3584
imp 3585 62
imp 3586 62
imp 3554 3587
imp 3588 62
imp 3589 3578
* 96 198
s 3591
= 7 3592
imp 3593 62
all 3594
imp 3595 62
* 3592 1
+ 3597 5
= 3598 307
imp 3599 62
all 3600
imp 3601 62
imp 3602 62
imp 3596 3603
imp 3604 62
* 1 3592
+ 3606 5
= 307 3607
imp 3608 62
all 3609
imp 3610 62
imp 3611 62
imp 3596 3612
imp 3613 62
imp 3605 3614
all 3615
= 163 314
imp 3617 62
all 3618
imp 3619 62
imp 3620 62
imp 161 3621
imp 3622 62
= 314 173
imp 3624 62
all 3625
imp 3626 62
imp 3627 62
imp 161 3628
imp 3629 62
imp 3623 3630
all 3631
all 3632
spec 184 77 706
spec 3633 17 3634
spec 3616 5 3635
spec 3590 1 3636
mp 171 3637 706
mp 180 3582 3638
intro 3639
mp 3581 706 3640
intro 3641
gen 3642
mp 3548 3569 3643
intro 3644
dne 3645
gen 3646
gen 3647
gen 3648
mp 191 3546 3649
intro 3650
mp 161 706 706
intro 3652
intro 3653
mp 170 706 3654
intro 3655
dne 3656
mp 161 706 3657
mp 168 706 706
intro 3659
intro 3660
mp 170 706 3661
intro 3662
dne 3663
+ 3570 17
= 198 3665
imp 3666 62
all 3667
imp 3668 62
spec 3667 1 706
= 198 1
* 3550 5
+ 3672 17
= 3673 42
= 3555 3570
spec 59 157 706
spec 3675 1 3676
refl 163
law 3678
subst 3674 162 172 3677 3679
= 1 3673
subst 3681 163 164 706 3679
subst 3671 163 173 3680 3682
mp 174 3670 3683
intro 3684
mp 3669 706 3685
intro 3686
gen 3687
mp 167 3664 3688
intro 3689
dne 3690
mp 177 3658 3691
intro 3692
intro 3693
gen 3694
gen 3695
gen 3696
gen 3697
mp 185 3651 3698
intro 3699
= 143 96
imp 3701 62
all 3702
imp 3703 62
imp 3704 62
imp 141 3705
imp 3706 62
imp 3707 62
all 3708
imp 3709 62
imp 153 3710
all 3711
= 7 96
imp 3713 62
all 3714
imp 3715 62
* 96 1
+ 3717 5
= 3718 0
imp 3719 62
all 3720
imp 3721 62
imp 3722 62
imp 3716 3723
imp 3724 62
imp 3725 62
all 3726
imp 3727 62
ind 153
+ 51 0
= 3730 0
imp 3731 62
all 3732
imp 3733 62
imp 3734 62
imp 135 3735
imp 3736 62
spec 3726 0 706
spec 135 1 706
mp 135 706 3739
* 113 0
+ 3741 0
= 3742 0
spec 3732 0 706
* 6 0
+ 3745 0
= 3746 1
mul0 113
law 3748
add0 3741
law 3750
subst 3747 3741 0 3749 3751
mp 3743 3744 3752
intro 3753
mp 3734 3740 3754
intro 3755
mp 3737 3738 3756
intro 3757
mp 3728 3729 3758
= 7 226
imp 3760 62
all 3761
imp 3762 62
* 226 1
+ 3764 5
= 3765 137
imp 3766 62
all 3767
imp 3768 62
imp 3769 62
imp 3763 3770
imp 3771 62
imp 3772 62
all 3773
imp 3774 62
mp 147 706 706
intro 3776
intro 3777
mp 149 706 3778
intro 3779
dne 3780
= 7 1094
imp 3782 62
all 3783
imp 3784 62
* 1094 1
+ 3786 5
= 3787 226
imp 3788 62
all 3789
imp 3790 62
imp 3791 62
imp 3785 3792
imp 3793 62
imp 3794 62
all 3795
imp 3796 62
= 6 137
imp 3798 62
s 96
+ 3800 1
= 3801 226
imp 3802 62
all 3803
imp 3804 62
+ 3764 96
= 3806 137
imp 3807 62
all 3808
imp 3809 62
imp 3810 62
imp 3805 3811
imp 3812 62
spec 3795 6 706
= 97 226
imp 3815 62
all 3816
imp 3817 62
= 96 1
imp 3819 62
s 137
+ 3821 1
= 3822 5
imp 3823 62
all 3824
imp 3825 62
imp 3820 3826
imp 1209 3827
spec 128 6 706
spec 3828 137 3829
mp 3818 3830 706
mp 3799 3831 706
mp 3805 706 3832
+ 142 6
= 3834 96
spec 3808 1 706
* 226 5
+ 3837 96
= 3838 1
s 143
+ 3837 17
s 3841
= 3842 113
refl 3840
law 3844
subst 3843 143 17 706 3845
addS 142 5
law 3847
subst 3839 3840 96 3846 3848
mp 3835 3836 3849
intro 3850
mp 3810 3833 3851
intro 3852
mp 3813 3814 3853
intro 3854
mp 3797 706 3855
intro 3856
= 131 226
imp 3858 62
all 3859
imp 3860 62
+ 3764 0
= 3862 137
imp 3863 62
all 3864
imp 3865 62
imp 3866 62
imp 3861 3867
imp 3868 62
spec 3795 0 706
spec 135 77 706
mp 3861 706 3871
* 137 113
+ 3873 0
= 3874 96
spec 3864 113 706
* 226 6
+ 3877 0
= 3878 1
+ 142 137
+ 3837 226
= 3881 1
+ 57 1
+ 57 96
= 3883 3884
= 1 226
= 1 96
refl 6
law 3888
subst 3887 6 137 706 3889
refl 137
law 3891
subst 3886 137 6 3890 3892
+ 51 6
refl 3894
law 3895
subst 3885 6 137 3893 3896
subst 3882 3834 96 3849 3897
mulS 137 1
law 3899
add0 3873
law 3901
subst 3879 3873 3880 3900 3902
subst 3879 3880 96 3898 3903
mp 3875 3876 3904
intro 3905
mp 3866 3872 3906
intro 3907
mp 3869 3870 3908
intro 3909
mp 3797 706 3910
intro 3911
mp 3799 3857 3912
intro 3913
dne 3914
mp 3797 706 3915
intro 3916
gen 3917
mp 146 3781 3918
intro 3919
dne 3920
intro 3921
mp 141 706 706
intro 3923
intro 3924
mp 149 706 3925
intro 3926
dne 3927
mp 141 3922 3928
mp 3775 706 3929
intro 3930
gen 3931
mp 152 706 3932
intro 3933
dne 3934
intro 3935
gen 3936
mp 3712 3759 3937
gen 3938
mp 155 3700 3939
intro 3940
imp 70 135
spec 103 0 706
spec 3942 1 3943
spec 70 1 706
mp 70 3944 3945
gen 3946
mp 136 3941 3947
intro 3948
= 208 17
imp 3950 62
all 3951
imp 3952 62
spec 118 1 706
mp 112 3954 706
= 227 77
imp 3956 62
all 3957
imp 3958 62
spec 3957 1 706
+ 226 5
= 3961 1
+ 77 5
= 1 77
+ 164 17
= 1 3965
refl 3963
law 3967
subst 3966 3963 17 706 3968
refl 17
law 3970
subst 3964 17 3963 3969 3971
= 3961 1201
= 1 17
refl 5
law 3975
subst 3974 5 113 706 3976
+ 1 77
+ 130 3978
+ 77 113
+ 164 6
= 1 3981
= 3981 1
+ 77 131
+ 130 5
+ 164 3985
= 3986 1
+ 130 78
+ 164 5
+ 130 3989
= 3990 131
+ 1 164
= 1201 3992
spec 15 77 706
spec 3993 1 3994
refl 3988
law 3996
subst 3991 78 3978 3995 3997
+ 164 131
+ 130 1201
= 3999 4000
+ 198 8
+ 198 1
+ 5 4003
= 4002 4004
all 4005
spec 34 77 706
spec 4006 130 4007
spec 4001 1 4008
subst 3987 3988 3979 3998 4009
= 3981 1201
= 6 1
+ 1 130
spec 15 1 706
spec 14 130 4014
+ 5 130
= 1 4016
= 4016 1
s 1059
+ 5 0
s 4020
= 4021 113
add0 1
law 4023
refl 4019
law 4025
subst 4022 1059 1 4024 4026
addS 1 0
law 4028
subst 4018 4019 113 4027 4029
refl 4013
law 4031
subst 4017 4013 113 4030 4032
subst 4012 4013 131 4015 4033
refl 3980
law 4035
subst 4011 113 131 4034 4036
subst 3983 3984 3979 4010 4037
subst 3982 3980 3979 4038 4036
+ 130 77
+ 4040 1
+ 130 164
+ 4042 5
= 4043 1
+ 4042 1
= 4045 4000
+ 3985 1
+ 130 8
= 4047 4048
all 4049
spec 23 130 706
spec 4050 77 4051
spec 4046 1 4052
subst 4044 3988 3979 3998 4053
= 3961 13
= 226 1
+ 77 130
spec 3993 130 3994
+ 164 130
= 1 4059
= 4059 1
+ 77 0
s 4062
+ 164 0
s 4064
= 4065 113
add0 77
law 4067
refl 4063
law 4069
subst 4066 4062 77 4068 4070
addS 77 0
law 4072
subst 4061 4063 137 4071 4073
refl 4057
law 4075
subst 4060 4057 137 4074 4076
subst 4056 4057 4040 4058 4077
refl 208
law 4079
subst 4055 137 4040 4078 4080
subst 3962 4041 3979 4054 4081
subst 3962 3979 3980 4039 4082
subst 3973 113 5 3977 4083
subst 3962 3963 17 3972 4084
mp 3950 3960 4085
intro 4086
mp 3959 706 4087
intro 4088
gen 4089
mp 116 3955 4090
intro 4091
dne 4092
mp 3953 706 4093
intro 4094
= 77 1
= 77 78
= 1 5
refl 1
law 4099
subst 4098 1 0 706 4100
= 1 4062
+ 17 0
add0 17
law 4104
refl 4103
law 4106
subst 4102 4103 17 4105 4107
subst 4097 0 1 4101 4108
subst 4096 25 5 706 4109
mp 37 706 4110
intro 4111
dne 4112
mp 3953 706 4113
intro 4114
mp 112 4095 4115
intro 4116
dne 4117
mp 3953 706 4118
intro 4119
gen 4120
mp 85 706 4121
intro 4122
dne 4123
intro 4124
intro 4125
gen 4126
gen 4127
mp 129 3949 4128
intro 4129
= 113 0
imp 4131 62
= 6 113
imp 4133 62
all 4134
imp 4135 62
imp 4132 4136
imp 118 4137
all 4138
= 0 0
imp 4140 62
= 0 113
imp 4142 62
all 4143
imp 4144 62
imp 4141 4145
ind 118
refl 0
law 4148
mp 4140 706 4149
intro 4150
dne 4151
intro 4152
mp 4146 4147 4153
= 113 113
spec 4134 1 706
refl 113
law 4157
mp 4155 4156 4158
intro 4159
intro 4160
intro 4161
gen 4162
mp 4139 4154 4163
mp 119 4130 4164
intro 4165
nz 1
law 4167
+ 5 113
= 4169 4020
+ 1 6
= 4171 1059
= 6 0
imp 4172 4173
+ 1 96
= 4175 13
= 96 5
imp 4176 4177
all 4178
spec 46 113 706
spec 4179 0 4180
spec 4174 5 4181
+ 17 6
= 4183 1
+ 96 5
= 4185 1
= 1 4103
add0 5
law 4188
refl 4020
law 4190
subst 4187 4020 5 4189 4191
subst 4186 5 4020 4192 706
+ 130 13
= 1 4185
+ 130 17
+ 4196 5
= 4197 1
+ 130 18
= 4199 131
= 25 42
spec 15 5 706
spec 4201 1 4202
refl 4048
law 4204
subst 4200 8 13 4203 4205
+ 4196 1
+ 130 25
= 4207 4208
spec 4050 5 4051
spec 4209 1 4210
subst 4198 4048 4194 4206 4211
= 4185 13
spec 4201 130 4202
+ 17 130
= 1 4215
= 4215 1
s 4103
= 4218 113
refl 4021
law 4220
subst 4219 4020 5 4189 4221
addS 5 0
law 4223
subst 4217 4021 6 4222 4224
refl 4016
law 4226
subst 4216 4016 6 4225 4227
subst 3819 4016 3985 4214 4228
refl 7
law 4230
subst 4213 6 3985 4229 4231
subst 4186 4047 4194 4212 4232
subst 4195 7 4194 4233 4231
+ 5 131
+ 17 3985
= 4236 1
+ 17 131
= 4238 4208
+ 77 8
+ 5 78
= 4240 4241
all 4242
spec 34 5 706
spec 4243 130 4244
spec 4239 1 4245
subst 4237 4048 4194 4206 4246
= 4183 25
refl 4169
law 4249
subst 4248 113 131 4034 4250
subst 4184 4235 4194 4247 4251
subst 4184 4194 7 4234 4252
subst 4184 7 4020 4193 4253
mp 4170 4182 4254
mp 4131 4168 4255
mp 62 706 4256
intro 4257
gen 4258
mp 107 706 4259
intro 4260
dne 4261
intro 4262
gen 4263
mp 110 4166 4264
intro 4265
= 208 96
imp 4267 62
all 4268
imp 4269 62
spec 4268 1 706
+ 137 5
= 4272 113
= 1 3963
refl 25
law 4275
subst 4274 25 5 706 4276
subst 3974 5 25 4277 3976
= 4272 1
+ 130 42
s 25
s 3963
= 1 4282
= 4282 1
+ 42 130
+ 5 77
+ 4286 130
= 4287 1
+ 1 4196
= 4235 4048
spec 34 1 706
spec 33 130 4291
spec 4290 17 4292
+ 1 4215
+ 5 4057
= 4295 8
= 78 3978
spec 15 17 706
spec 4297 130 4298
refl 4294
law 4300
subst 4296 4215 4196 4299 4301
+ 4286 1
= 4303 4241
spec 23 1 706
spec 22 17 4305
spec 4304 130 4306
subst 4288 4294 4289 4302 4307
subst 4288 4289 4280 4293 4308
s 42
= 1 4287
+ 42 0
s 4312
+ 4286 0
s 4314
= 4315 113
add0 42
law 4317
refl 4313
law 4319
subst 4316 4312 42 4318 4320
addS 42 0
law 4322
subst 4288 4313 4310 4321 4323
refl 4285
law 4325
subst 4311 4285 4310 4324 4326
= 4282 113
spec 4297 1 4298
refl 4281
law 4330
subst 4328 25 42 4329 4331
subst 4284 4310 4285 4327 4332
subst 4284 4285 4280 4309 4333
subst 4283 4281 4280 4334 4331
+ 4040 5
= 4336 1
+ 130 3963
= 4338 131
refl 4208
law 4340
subst 4339 25 42 4329 4341
= 4041 3988
spec 4050 17 4051
spec 4343 1 4344
subst 4337 4208 4280 4342 4345
= 4272 13
= 137 1
= 1 4057
= 4057 1
= 4063 113
refl 4218
law 4352
subst 4351 4103 17 4105 4353
addS 17 0
law 4355
subst 4350 4218 96 4354 4356
refl 4215
law 4358
subst 4349 4215 96 4357 4359
subst 4348 4215 4196 4299 4360
refl 97
law 4362
subst 4347 96 4196 4361 4363
subst 4279 4207 4280 4346 4364
subst 4279 4280 4281 4335 4365
subst 4273 25 5 4278 4366
mp 98 4271 4367
intro 4368
mp 4270 706 4369
intro 4370
gen 4371
mp 85 706 4372
intro 4373
dne 4374
intro 4375
gen 4376
gen 4377
mp 104 4266 4378
intro 4379
= 1201 17
imp 4381 62
all 4382
imp 4383 62
= 4003 77
imp 4385 62
all 4386
imp 4387 62
+ 164 8
= 4389 17
spec 4386 8 706
+ 198 18
= 4392 1
= 1 3989
refl 78
law 4395
subst 4394 78 17 706 4396
subst 3964 17 78 4397 3971
= 4392 13
= 1 164
+ 198 17
= 1 4401
refl 3989
law 4403
subst 4402 3989 77 706 4404
refl 77
law 4406
subst 4400 77 3989 4405 4407
+ 5 164
+ 1 4409
+ 3989 1
+ 4401 5
= 1 4412
= 4412 1
+ 4409 1
+ 17 198
+ 4416 5
= 4417 1
+ 5 3992
spec 4243 1 4244
spec 32 164 4420
+ 5 1201
+ 198 5
+ 17 4423
= 4424 25
+ 1 198
= 4003 4426
spec 15 164 706
spec 4427 1 4428
refl 4422
law 4430
subst 4425 1201 3992 4429 4431
+ 4416 1
+ 17 4003
= 4433 4434
+ 3963 1
= 4436 4240
all 4437
spec 23 5 706
spec 4438 164 4439
spec 4435 1 4440
subst 4418 4422 4419 4432 4441
subst 4418 4419 4410 4421 4442
= 4412 13
spec 4427 5 4428
refl 4411
law 4446
subst 4444 3989 4409 4445 4447
subst 4414 4415 4410 4443 4448
subst 4413 4411 4410 4449 4447
+ 164 13
+ 5 17
+ 198 4452
= 4453 1
+ 1 3989
+ 5 4401
= 4456 8
refl 4455
law 4458
subst 4457 3989 4409 4445 4459
+ 307 8
+ 307 1
+ 5 4462
= 4461 4463
all 4464
spec 34 164 706
spec 4465 1 4466
spec 4005 5 4467
subst 4454 4455 4410 4460 4468
= 4392 4003
refl 4389
law 4471
subst 4470 8 13 4203 4472
subst 4393 4451 4410 4469 4473
subst 4393 4410 4411 4450 4474
subst 4399 3989 77 4408 4475
subst 4393 78 17 4398 4476
mp 4390 4391 4477
intro 4478
mp 4388 706 4479
intro 4480
gen 4481
mp 81 706 4482
intro 4483
dne 4484
mp 4384 706 4485
intro 4486
gen 4487
mp 81 706 4488
intro 4489
dne 4490
intro 4491
intro 4492
gen 4493
gen 4494
gen 4495
mp 95 4380 4496
intro 4497
= 4013 113
spec 73 130 706
= 1 6
subst 4501 113 131 4034 4158
subst 4018 131 113 4502 4015
mp 4499 4500 4503
intro 4504
gen 4505
mp 76 4498 4506
intro 4507
spec 68 1 706
spec 3 1 706
mp 3 4509 4510
intro 4511
gen 4512
mp 71 4508 4513
intro 4514
= 1059 1
spec 63 0 706
mp 4516 4517 4024
intro 4518
gen 4519
mp 66 4515 4520
intro 4521
* 5 113
= 4523 3567
imp 58 4524
all 4525
* 1 0
= 4527 48
ind 58
* 5 0
= 4530 1
* 0 5
= 1 4532
spec 49 1 706
refl 48
law 4535
subst 4533 48 0 4534 4536
mul0 1
law 4538
subst 4531 0 48 4537 4539
mp 4528 4529 4540
* 17 6
= 4542 1
+ 52 5
* 17 5
+ 4545 17
= 4546 1
+ 57 5
* 6 17
= 1 4549
spec 55 1 706
spec 54 5 4551
refl 3567
law 4553
subst 4550 3567 4548 4552 4554
= 4546 42
refl 4544
law 4557
subst 4556 52 57 706 4558
subst 4547 4548 3567 4555 4559
mulS 5 1
law 4561
subst 4543 4544 3567 4560 4562
intro 4563
gen 4564
mp 4526 4541 4565
gen 4566
mp 60 4522 4567
intro 4568
* 6 113
+ 4523 113
= 4570 4571
imp 54 4572
all 4573
+ 4527 0
= 3741 4575
ind 54
= 3745 1
= 0 1
+ 4530 0
= 1 4580
add0 4527
law 4582
refl 4575
law 4584
subst 4581 4575 4527 4583 4585
= 1 4530
refl 4527
law 4588
subst 4587 4527 0 4539 4589
subst 4579 4527 4575 4586 4590
subst 4578 0 4575 4591 3749
mp 4576 4577 4592
* 96 6
= 4594 1
* 96 5
+ 4596 96
= 4597 1
+ 53 6
+ 4545 5
+ 4600 96
= 4601 1
+ 53 5
s 4603
+ 4600 17
s 4605
= 4606 1
+ 4544 1
s 4608
+ 4546 5
s 4610
= 4611 1
+ 4544 113
+ 4546 6
= 4614 4171
= 1 4542
refl 4523
law 4617
subst 4616 4523 4544 4562 4618
refl 4613
law 4620
subst 4615 4544 4523 4619 4621
= 1 4614
addS 4544 1
law 4624
subst 4623 4613 4609 4625 4621
subst 4612 4613 4571 4622 4626
= 4606 113
+ 4600 1
+ 4545 1
+ 4630 5
= 4629 4631
* 77 17
+ 4633 5
+ 4634 1
+ 4633 1
+ 4636 5
= 4635 4637
all 4638
spec 29 52 706
spec 4639 1 4640
spec 4632 5 4641
refl 4604
law 4643
subst 4628 4603 4608 4642 4644
subst 4607 4609 4571 4627 4645
addS 53 5
law 4647
subst 4602 4604 4571 4646 4648
= 4597 4175
subst 4650 51 53 706 3896
subst 4598 4599 4571 4649 4651
mulS 6 1
law 4653
subst 4595 3894 4571 4652 4654
intro 4655
gen 4656
mp 4574 4593 4657
gen 4658
mp 56 4569 4659
intro 4660
* 0 113
= 4662 0
imp 49 4663
all 4664
* 0 0
= 4666 0
ind 49
mul0 0
law 4669
mp 4667 4668 4670
* 0 6
= 4672 1
+ 48 0
+ 4532 0
= 4675 1
add0 48
law 4677
subst 4676 48 0 706 4678
mulS 0 1
law 4680
subst 4673 4674 0 4679 4681
intro 4682
gen 4683
mp 4665 4671 4684
mp 50 4661 4685
intro 4686
= 78 25
= 77 17
imp 4688 4689
= 1201 8
= 164 5
imp 4691 4692
all 4693
spec 40 17 706
spec 4694 5 4695
spec 4690 1 4696
= 3963 1
= 4286 1
spec 14 5 4014
subst 4699 13 8 4700 706
subst 4698 42 8 4701 4329
mp 36 4697 4702
intro 4703
gen 4704
gen 4705
gen 4706
mp 47 4687 4707
intro 4708
+ 17 113
= 4710 4169
imp 4711 37
imp 38 4712
all 4713
= 4020 1059
imp 4715 120
ind 38
= 17 1
= 4103 1
subst 4719 1059 1 4024 706
subst 4718 4020 1 4720 4192
intro 4721
mp 4716 4717 4722
= 4281 9
inj 25 8
law 4725
+ 77 6
= 4727 1
addS 5 1
law 4729
subst 4728 4169 9 4730 706
= 1 4727
addS 17 1
law 4733
refl 4710
law 4735
subst 4732 4710 4281 4734 4736
subst 4284 4710 9 4731 4737
mp 4724 4726 4738
mp 36 706 4739
intro 4740
intro 4741
gen 4742
mp 4714 4723 4743
gen 4744
gen 4745
mp 41 4709 4746
intro 4747
+ 77 18
= 4749 1
+ 77 17
+ 4751 5
= 4752 1
+ 4452 1
+ 17 77
+ 4755 1
+ 17 78
= 4756 4757
spec 4438 17 4439
spec 4758 1 4759
= 4752 13
spec 4297 5 4298
refl 19
law 4763
subst 4761 18 4452 4762 4764
subst 4753 4754 31 4760 4765
= 1 4752
+ 4751 1
+ 77 25
= 4768 4769
= 4411 4389
all 4771
spec 23 17 706
spec 4772 5 4773
spec 4770 1 4774
subst 4767 19 20 4775 4764
subst 4750 19 31 4766 4776
gen 4777
gen 4778
gen 4779
mp 35 4748 4780
intro 4781
+ 17 13
+ 3963 17
= 1 4784
spec 4772 1 4773
spec 4437 5 4786
refl 26
law 4788
subst 4785 26 4783 4787 4789
= 4749 78
refl 20
law 4792
subst 4791 8 13 4203 4793
subst 4750 4783 26 4790 4794
subst 4753 20 26 4795 4775
gen 4796
gen 4797
gen 4798
mp 30 4782 4799
intro 4800
+ 18 113
+ 17 4169
= 4802 4803
imp 21 4804
all 4805
+ 8 0
+ 5 1059
= 4807 4808
ind 21
+ 18 0
= 4811 1
= 18 25
= 1 4020
refl 1059
law 4815
subst 4814 1059 1 4024 4816
refl 8
law 4818
subst 4813 1 1059 4817 4819
add0 8
law 4821
subst 4812 8 4808 4820 4822
mp 4809 4810 4823
+ 4751 6
= 4825 1
s 19
s 4752
= 4828 1
s 20
s 4749
= 4831 1
+ 17 9
s 18
+ 77 4834
= 4835 78
= 1 4183
subst 4837 4169 9 4730 4250
refl 4833
law 4839
subst 4836 9 4169 4838 4840
= 1 4835
addS 17 8
law 4843
subst 4842 4833 4830 4844 4840
subst 4832 4833 4803 4841 4845
= 4828 113
refl 4827
law 4848
subst 4847 19 20 706 4849
subst 4829 4830 4803 4846 4850
addS 18 1
law 4852
subst 4826 4827 4803 4851 4853
intro 4854
gen 4855
mp 4806 4824 4856
gen 4857
gen 4858
mp 24 4801 4859
intro 4860
+ 113 5
= 4169 4862
imp 14 4863
all 4864
= 1059 2
ind 14
= 4020 1
+ 0 5
= 1 4869
refl 2
law 4871
subst 4870 2 1 4510 4872
subst 4868 1 2 4873 4024
mp 4866 4867 4874
= 4834 1
s 13
+ 6 17
= 1 4878
spec 11 1 706
spec 10 5 4880
refl 4862
law 4882
subst 4879 4862 4877 4881 4883
= 4834 113
refl 9
law 4886
subst 4885 8 13 706 4887
subst 4876 4877 4862 4884 4888
subst 4184 9 4862 4889 4730
intro 4890
gen 4891
mp 4865 4875 4892
gen 4893
mp 16 4861 4894
intro 4895
+ 6 113
s 4169
= 4897 4898
imp 10 4899
all 4900
+ 113 0
= 4902 4019
ind 10
+ 6 0
= 4905 1
subst 4133 1 1059 4817 4158
add0 113
law 4908
subst 4906 113 4019 4907 4909
mp 4903 4904 4910
+ 96 6
= 4912 1
s 7
s 4185
= 4915 1
s 9
s 4834
= 4918 113
refl 4917
law 4920
subst 4919 9 4169 4838 4921
= 4915 113
refl 4914
law 4924
subst 4923 7 9 706 4925
subst 4916 4917 4898 4922 4926
addS 6 1
law 4928
subst 4913 4914 4898 4927 4929
intro 4930
gen 4931
mp 4901 4911 4932
gen 4933
mp 12 4896 4934
intro 4935
+ 0 113
= 4937 113
imp 3 4938
all 4939
= 1056 0
ind 3
mp 4941 4942 1058
+ 0 6
= 4944 1
s 2
s 4869
= 4947 113
refl 4946
law 4949
subst 4948 2 1 706 4950
addS 0 1
law 4952
subst 4945 4946 113 4951 4953
intro 4954
gen 4955
mp 4940 4943 4956
mp 4 4936 4957"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → ((n12 = ((n0 * n11) + n10)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n7)) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → ((n8 = ((n0 * n6) + n7)) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ n1)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n15 : Nat, ((n9 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n0) → False)) → False) → ((n14 = ((n0 * n13) + n12)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n4) * n2))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n3) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n11 : Nat, ((n1 = ((n11 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → ((n10 = ((n0 * n9) + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (n12 = ((n0 * n11) + n10))))))))))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n7)))) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → ((n8 = ((n0 * n6) + n7)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n8)))) ∧ (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ n1))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n15 : Nat, (n9 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n0)) ∧ (n14 = ((n0 * n13) + n12)))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n4) * n2))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n3) * n5))) + n6)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n11 : Nat, (n1 = ((n11 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) ∧ (n10 = ((n0 * n9) + n8)))))))))))))))))))))) :=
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
