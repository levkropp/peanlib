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
v n3
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n4
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n1
s 22
+ 23 2
v n7
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 12
+ 43 2
v n11
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 4
+ 51 2
v n9
* 43 53
s 54
= 52 55
imp 56 8
all 57
imp 58 8
v n10
* 2 55
+ 61 4
= 60 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 59 67
imp 68 8
v n2
s 70
+ 71 2
* 43 25
s 73
= 72 74
imp 75 8
all 76
imp 77 8
v n8
* 2 74
+ 80 70
= 79 81
imp 82 8
all 83
imp 84 8
imp 85 8
imp 78 86
imp 87 8
s 43
* 89 25
s 90
= 24 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 22
= 79 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
v n12
= 52 105
imp 106 8
all 107
imp 108 8
* 45 22
+ 110 70
= 2 111
imp 112 8
imp 109 113
imp 114 8
imp 104 115
imp 88 116
imp 69 117
imp 50 118
all 119
all 120
all 121
all 122
imp 123 8
imp 42 124
imp 125 8
imp 126 8
imp 21 127
imp 128 8
* 26 4
s 130
= 72 131
imp 132 8
all 133
imp 134 8
* 2 131
+ 136 70
= 12 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 135 142
imp 143 8
= 44 45
imp 145 8
all 146
imp 147 8
imp 148 118
all 149
all 150
all 151
all 152
imp 153 8
imp 144 154
imp 155 8
imp 156 8
imp 21 157
imp 158 8
imp 144 159
imp 129 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
v n5
* 1 170
s 171
= 3 172
imp 173 8
all 174
imp 175 8
v n6
* 2 172
+ 178 0
= 177 179
imp 180 8
all 181
imp 182 8
imp 183 8
imp 176 184
imp 185 8
* 46 170
s 187
= 72 188
imp 189 8
all 190
imp 191 8
* 2 188
+ 193 70
= 177 194
imp 195 8
all 196
imp 197 8
imp 198 8
imp 192 199
imp 200 8
v n15
= 44 202
imp 203 8
all 204
imp 205 8
v n13
* 43 207
s 208
= 52 209
imp 210 8
all 211
imp 212 8
v n14
* 2 209
+ 215 4
= 214 216
imp 217 8
all 218
imp 219 8
imp 220 8
imp 213 221
imp 222 8
= 72 55
imp 224 8
all 225
imp 226 8
+ 61 70
= 60 228
imp 229 8
all 230
imp 231 8
imp 232 8
imp 227 233
imp 234 8
* 89 53
s 236
= 24 237
imp 238 8
all 239
imp 240 8
* 2 237
+ 242 22
= 60 243
imp 244 8
all 245
imp 246 8
imp 247 8
imp 241 248
imp 249 8
v n16
= 52 251
imp 252 8
all 253
imp 254 8
* 202 22
+ 256 70
= 2 257
imp 258 8
imp 255 259
imp 260 8
imp 250 261
imp 235 262
imp 223 263
imp 206 264
all 265
all 266
all 267
all 268
imp 269 8
imp 201 270
imp 271 8
imp 272 8
imp 186 273
imp 274 8
* 46 4
s 276
= 24 277
imp 278 8
all 279
imp 280 8
* 2 277
+ 282 22
= 12 283
imp 284 8
all 285
imp 286 8
imp 287 8
imp 281 288
imp 289 8
* 43 45
s 291
= 52 292
imp 293 8
all 294
imp 295 8
* 2 292
+ 297 4
= 105 298
imp 299 8
all 300
imp 301 8
imp 302 8
imp 296 303
imp 304 8
imp 104 261
imp 88 306
imp 305 307
imp 206 308
all 309
all 310
all 311
all 312
imp 313 8
imp 290 314
imp 315 8
imp 316 8
imp 21 317
imp 318 8
= 52 214
imp 320 8
all 321
imp 322 8
* 51 105
s 324
= 72 325
imp 326 8
all 327
imp 328 8
* 2 325
+ 330 70
= 207 331
imp 332 8
all 333
imp 334 8
imp 335 8
imp 329 336
imp 337 8
* 51 60
s 339
= 24 340
imp 341 8
all 342
imp 343 8
* 2 340
+ 345 22
= 45 346
imp 347 8
all 348
imp 349 8
imp 350 8
imp 344 351
imp 352 8
= 22 2
imp 353 354
imp 338 355
imp 323 356
all 357
all 358
all 359
imp 360 354
imp 319 361
imp 275 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
all 373
all 374
imp 169 375"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
= 329 6
imp 330 89
all 331
imp 332 89
all 333
= 252 17
imp 335 89
all 336
imp 337 89
imp 338 89
imp 251 339
imp 340 89
imp 341 89
all 342
imp 343 89
all 344
all 345
imp 289 280
all 347
all 348
all 349
all 350
imp 280 89
all 352
imp 353 89
all 354
all 355
all 356
* 51 112
s 358
= 329 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 0
= 127 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
v n7
s 373
s 374
* 375 112
s 376
= 7 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 5
= 127 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
v n11
s 391
= 212 392
imp 393 89
all 394
imp 395 89
+ 234 1
v n9
* 211 398
s 399
= 397 400
imp 401 89
all 402
imp 403 89
v n10
* 1 400
+ 406 112
= 405 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 404 412
imp 413 89
* 211 373
s 415
= 160 416
imp 417 89
all 418
imp 419 89
v n8
* 1 416
+ 422 17
= 421 423
imp 424 89
all 425
imp 426 89
imp 427 89
imp 420 428
imp 429 89
s 211
* 431 373
s 432
= 7 433
imp 434 89
all 435
imp 436 89
* 1 433
+ 438 5
= 421 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 437 444
imp 445 89
v n12
= 397 447
imp 448 89
all 449
imp 450 89
* 391 5
+ 452 17
= 1 453
imp 454 89
imp 451 455
imp 456 89
imp 446 457
imp 430 458
imp 414 459
imp 396 460
all 461
all 462
all 463
all 464
imp 465 89
imp 390 466
imp 467 89
imp 468 89
imp 372 469
imp 470 89
* 374 112
s 472
= 160 473
imp 474 89
all 475
imp 476 89
* 1 473
+ 478 17
= 127 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 477 484
imp 485 89
= 212 391
imp 487 89
all 488
imp 489 89
imp 490 460
all 491
all 492
all 493
all 494
imp 495 89
imp 486 496
imp 497 89
imp 498 89
imp 372 499
imp 500 89
imp 486 501
imp 471 502
all 503
all 504
all 505
all 506
all 507
all 508
all 509
all 510
imp 511 503
all 512
all 513
all 514
all 515
all 516
all 517
all 518
all 519
* 51 213
s 521
= 329 522
imp 523 89
all 524
imp 525 89
v n6
* 1 522
+ 528 0
= 527 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 526 534
imp 535 89
* 392 213
s 537
= 160 538
imp 539 89
all 540
imp 541 89
* 1 538
+ 543 17
= 527 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 542 549
imp 550 89
v n15
= 212 552
imp 553 89
all 554
imp 555 89
v n13
* 211 557
s 558
= 397 559
imp 560 89
all 561
imp 562 89
v n14
* 1 559
+ 565 112
= 564 566
imp 567 89
all 568
imp 569 89
imp 570 89
imp 563 571
imp 572 89
= 160 400
imp 574 89
all 575
imp 576 89
+ 406 17
= 405 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 577 583
imp 584 89
* 431 398
s 586
= 7 587
imp 588 89
all 589
imp 590 89
* 1 587
+ 592 5
= 405 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 591 598
imp 599 89
v n16
= 397 601
imp 602 89
all 603
imp 604 89
* 552 5
+ 606 17
= 1 607
imp 608 89
imp 605 609
imp 610 89
imp 600 611
imp 585 612
imp 573 613
imp 556 614
all 615
all 616
all 617
all 618
imp 619 89
imp 551 620
imp 621 89
imp 622 89
imp 536 623
imp 624 89
* 392 112
s 626
= 7 627
imp 628 89
all 629
imp 630 89
* 1 627
+ 632 5
= 127 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
* 211 391
s 641
= 397 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 112
= 447 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 446 611
imp 430 656
imp 655 657
imp 556 658
all 659
all 660
all 661
all 662
imp 663 89
imp 640 664
imp 665 89
imp 666 89
imp 372 667
imp 668 89
= 397 564
imp 670 89
all 671
imp 672 89
* 234 447
s 674
= 160 675
imp 676 89
all 677
imp 678 89
* 1 675
+ 680 17
= 557 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 679 686
imp 687 89
* 234 405
s 689
= 7 690
imp 691 89
all 692
imp 693 89
* 1 690
+ 695 5
= 391 696
imp 697 89
all 698
imp 699 89
imp 700 89
imp 694 701
imp 702 89
imp 703 104
imp 688 704
imp 673 705
all 706
all 707
all 708
imp 709 104
imp 669 710
imp 625 711
all 712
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
imp 511 723
all 724
hyp
spec 724 1 726
mp 511 727 726
gen 728
intro 729
intro 730
s 392
* 732 213
s 733
= 160 734
imp 735 89
all 736
imp 737 89
* 1 734
+ 739 17
= 527 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
s 552
= 212 748
imp 749 89
all 750
imp 751 89
imp 752 614
all 753
all 754
all 755
all 756
imp 757 89
imp 747 758
imp 759 89
imp 760 89
imp 536 761
imp 762 89
* 732 112
s 764
= 7 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 5
= 127 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
imp 752 658
all 779
all 780
all 781
all 782
imp 783 89
imp 778 784
imp 785 89
imp 786 89
imp 372 787
imp 788 89
s 564
= 397 790
imp 791 89
all 792
imp 793 89
imp 794 705
all 795
all 796
all 797
imp 798 104
imp 789 799
imp 763 800
all 801
all 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
imp 722 811
all 812
= 160 522
imp 814 89
all 815
imp 816 89
+ 528 17
= 527 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 817 823
imp 824 89
= 212 0
imp 826 89
all 827
imp 828 89
= 397 552
imp 830 89
all 831
imp 832 89
* 564 5
+ 834 17
= 1 835
imp 836 89
imp 833 837
imp 838 89
imp 600 839
imp 585 840
imp 573 841
imp 829 842
all 843
all 844
all 845
all 846
imp 847 89
imp 825 848
imp 849 89
imp 850 89
imp 536 851
imp 852 89
= 7 359
imp 854 89
all 855
imp 856 89
+ 364 5
= 127 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 857 863
imp 864 89
imp 446 839
imp 430 866
imp 655 867
imp 829 868
all 869
all 870
all 871
all 872
imp 873 89
imp 865 874
imp 875 89
imp 876 89
imp 372 877
imp 878 89
= 397 0
imp 880 89
all 881
imp 882 89
imp 883 705
all 884
all 885
all 886
imp 887 104
imp 879 888
imp 853 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
ind 722
= 17 1
= 1 5
* 51 127
s 904
= 160 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 17
= 213 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
= 7 905
imp 919 89
all 920
imp 921 89
+ 910 5
= 213 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 922 928
imp 929 89
imp 930 104
imp 918 931
= 7 522
imp 933 89
all 934
imp 935 89
+ 528 5
= 527 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 104
imp 825 945
all 946
* 234 527
s 948
= 160 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 17
= 373 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
= 7 949
imp 963 89
all 964
imp 965 89
+ 954 5
= 373 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 974 104
imp 962 975
all 976
all 977
= 421 302
imp 979 89
all 980
imp 981 89
imp 982 89
imp 300 983
imp 984 89
= 421 314
imp 986 89
all 987
imp 988 89
imp 989 89
imp 313 990
imp 991 89
imp 992 104
imp 985 993
all 994
all 995
all 996
spec 327 112 726
spec 997 17 998
spec 978 0 999
spec 947 1 1000
spec 932 0 1001
mp 865 1002 726
mp 372 1003 726
refl 1
law 1005
subst 903 1 0 1004 1006
* 51 527
s 1008
= 397 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 112
= 373 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
= 7 1009
imp 1023 89
all 1024
imp 1025 89
+ 1014 5
= 373 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 1034 902
imp 1022 1035
* 51 373
s 1037
= 160 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 17
= 421 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
= 7 1038
imp 1052 89
all 1053
imp 1054 89
+ 1043 5
= 421 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 104
imp 1051 1064
all 1065
* 234 421
s 1067
= 160 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 17
= 398 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
= 7 1068
imp 1082 89
all 1083
imp 1084 89
+ 1073 5
= 398 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 104
imp 1081 1094
all 1095
all 1096
= 405 302
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 300 1102
imp 1103 89
= 405 314
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 313 1109
imp 1110 89
imp 1111 104
imp 1104 1112
all 1113
all 1114
all 1115
spec 327 213 726
spec 1116 127 1117
spec 1097 0 1118
spec 1066 5 1119
spec 1036 0 1120
mp 825 1121 726
mp 536 1122 726
subst 902 0 1 1007 1123
intro 1124
mp 873 726 726
intro 1126
intro 1127
mp 875 726 1128
intro 1129
dne 1130
mp 873 1125 1131
intro 1132
mp 865 726 726
intro 1134
intro 1135
mp 875 726 1136
intro 1137
dne 1138
mp 865 1133 1139
intro 1140
mp 876 726 726
intro 1142
intro 1143
mp 878 726 1144
intro 1145
dne 1146
mp 876 1141 1147
intro 1148
mp 372 726 726
intro 1150
intro 1151
mp 878 726 1152
intro 1153
dne 1154
mp 372 1149 1155
intro 1156
mp 879 1157 726
intro 1158
mp 847 726 726
intro 1160
intro 1161
mp 849 726 1162
intro 1163
dne 1164
mp 847 1159 1165
intro 1166
mp 825 726 726
intro 1168
intro 1169
mp 849 726 1170
intro 1171
dne 1172
mp 825 1167 1173
intro 1174
mp 850 726 726
intro 1176
intro 1177
mp 852 726 1178
intro 1179
dne 1180
mp 850 1175 1181
intro 1182
mp 536 726 726
intro 1184
intro 1185
mp 852 726 1186
intro 1187
dne 1188
mp 536 1183 1189
intro 1190
mp 853 1191 726
intro 1192
intro 1193
intro 1194
gen 1195
gen 1196
gen 1197
gen 1198
gen 1199
gen 1200
gen 1201
gen 1202
gen 1203
gen 1204
mp 900 901 1205
s 447
* 1207 527
s 1208
= 7 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 5
= 373 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
all 1223
* 159 373
s 1225
= 7 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 5
= 421 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
= 398 273
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 271 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
all 1252
spec 356 213 726
spec 1253 127 1254
spec 1242 405 1255
s 557
* 1257 213
s 1258
= 7 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 5
= 527 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
all 1273
* 159 527
s 1275
= 7 1276
imp 1277 89
all 1278
imp 1279 89
* 1 1276
+ 1281 5
= 373 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1280 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
= 421 273
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 271 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
all 1302
spec 356 127 726
spec 1303 112 1304
spec 1292 391 1305
= 112 17
* 790 447
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 557 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 89
all 1323
* 159 557
s 1325
= 7 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 5
= 564 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
= 552 273
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 271 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
all 1352
spec 356 391 726
spec 1353 405 1354
spec 1342 447 1355
= 127 112
* 748 391
s 1358
= 7 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 5
= 447 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
imp 1372 89
all 1373
* 159 447
s 1375
= 7 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 5
= 557 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
= 564 273
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 271 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
all 1402
spec 356 405 726
spec 1403 398 1404
spec 1392 557 1405
= 213 127
= 160 601
imp 1408 89
all 1409
imp 1410 89
* 552 112
+ 1412 5
= 213 1413
imp 1414 89
imp 1411 1415
imp 1416 89
= 7 601
imp 1418 89
all 1419
imp 1420 89
* 552 17
+ 1422 1
= 127 1423
imp 1424 89
imp 1421 1425
imp 1426 89
= 527 1
* 601 127
+ 1429 17
= 1430 1
= 1 213
refl 127
law 1433
subst 1432 127 1423 726 1434
+ 1422 5
* 601 112
+ 1437 17
+ 1437 1
= 1438 1439
refl 1436
law 1441
subst 1440 5 1 726 1442
* 601 1
+ 1444 17
= 1430 1445
refl 1413
law 1447
subst 1446 112 17 726 1448
subst 1431 1436 1423 1443 1449
subst 1431 1423 127 1435 1450
subst 1428 1413 127 1451 726
intro 1452
mp 1424 726 726
intro 1454
intro 1455
mp 1426 726 1456
intro 1457
dne 1458
mp 1424 1453 1459
intro 1460
mp 1421 726 726
intro 1462
intro 1463
mp 1426 726 1464
intro 1465
dne 1466
mp 1421 1461 1467
intro 1468
+ 214 1
s 748
* 1471 373
s 1472
= 1470 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 213
= 421 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
* 748 373
s 1487
= 397 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 112
= 421 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
+ 748 1
= 1502 748
imp 1503 89
all 1504
imp 1505 89
s 601
+ 1507 1
= 1508 1507
imp 1509 89
all 1510
imp 1511 89
* 1507 447
s 1513
= 160 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 17
= 557 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
* 1507 421
s 1528
= 212 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 127
= 398 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
s 1507
* 1543 421
s 1544
= 7 1545
imp 1546 89
all 1547
imp 1548 89
* 1 1545
+ 1550 5
= 398 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1549 1556
imp 1557 89
v n17
= 160 1559
imp 1560 89
all 1561
imp 1562 89
+ 1437 5
= 1 1564
imp 1565 89
imp 1563 1566
imp 1567 89
imp 1558 1568
imp 1542 1569
imp 1527 1570
imp 1512 1571
s 1559
+ 1573 1
= 1574 1573
imp 1575 89
all 1576
imp 1577 89
* 1573 557
s 1579
= 397 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 112
= 564 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
* 1573 398
s 1594
= 160 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 17
= 405 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
s 1573
* 1609 398
s 1610
= 7 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 5
= 405 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
v n18
= 397 1625
imp 1626 89
all 1627
imp 1628 89
* 1559 5
+ 1630 17
= 1 1631
imp 1632 89
imp 1629 1633
imp 1634 89
imp 1624 1635
imp 1608 1636
imp 1593 1637
imp 1578 1638
all 1639
s 1625
+ 1641 1
= 1642 1641
imp 1643 89
all 1644
imp 1645 89
* 1641 564
s 1647
= 397 1648
imp 1649 89
all 1650
imp 1651 89
* 1 1648
+ 1653 112
= 552 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
* 1641 405
s 1662
= 160 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 17
= 391 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
s 1641
* 1677 405
s 1678
= 7 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 5
= 391 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
v n19
= 397 1693
imp 1694 89
all 1695
imp 1696 89
* 1625 5
+ 1698 17
= 1 1699
imp 1700 89
imp 1697 1701
imp 1702 89
imp 1692 1703
imp 1676 1704
imp 1661 1705
imp 1646 1706
all 1707
all 1708
s 1693
= 212 1710
imp 1711 89
all 1712
imp 1713 89
* 211 552
s 1715
= 397 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 112
= 601 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
= 160 642
imp 1730 89
all 1731
imp 1732 89
+ 647 17
= 447 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
* 431 391
s 1742
= 7 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 5
= 447 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
v n20
= 397 1757
imp 1758 89
all 1759
imp 1760 89
* 1693 5
+ 1762 17
= 1 1763
imp 1764 89
imp 1761 1765
imp 1766 89
imp 1756 1767
imp 1741 1768
imp 1729 1769
imp 1714 1770
all 1771
all 1772
all 1773
spec 1774 564 726
spec 1709 1 1775
spec 1640 17 1776
spec 1572 127 1777
spec 92 790 726
mp 1506 1778 1779
mp 1372 1780 726
mp 1501 1781 726
mp 1486 1782 726
mp 1427 1469 1783
intro 1784
mp 1414 726 726
intro 1786
intro 1787
mp 1416 726 1788
intro 1789
dne 1790
mp 1414 1785 1791
intro 1792
mp 1411 726 726
intro 1794
intro 1795
mp 1416 726 1796
intro 1797
dne 1798
mp 1411 1793 1799
intro 1800
s 527
+ 1802 1
* 1471 398
s 1804
= 1803 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 527
= 405 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
* 748 398
s 1819
= 212 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 127
= 405 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
* 748 557
s 1834
= 160 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 17
= 564 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
* 1507 564
s 1849
= 397 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 112
= 552 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
* 1507 405
s 1864
= 1470 1865
imp 1866 89
all 1867
imp 1868 89
* 1 1865
+ 1870 213
= 391 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
* 1543 405
s 1879
= 7 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 5
= 391 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
= 397 1559
imp 1894 89
all 1895
imp 1896 89
= 1 1430
imp 1898 89
imp 1897 1899
imp 1900 89
imp 1893 1901
imp 1878 1902
imp 1863 1903
imp 1512 1904
* 1573 552
s 1906
= 212 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 127
= 601 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
* 1573 391
s 1921
= 160 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 17
= 447 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
* 1609 391
s 1936
= 7 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 5
= 447 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
= 212 1625
imp 1951 89
all 1952
imp 1953 89
+ 1630 112
= 1 1955
imp 1956 89
imp 1954 1957
imp 1958 89
imp 1950 1959
imp 1935 1960
imp 1920 1961
imp 1578 1962
all 1963
* 1641 601
s 1965
= 397 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 112
= 1559 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
* 1641 447
s 1980
= 160 1981
imp 1982 89
all 1983
imp 1984 89
* 1 1981
+ 1986 17
= 557 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1985 1992
imp 1993 89
* 1677 447
s 1995
= 7 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 5
= 557 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 1703
imp 1994 2010
imp 1979 2011
imp 1646 2012
all 2013
all 2014
* 211 1559
s 2016
= 397 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 112
= 1625 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
= 160 559
imp 2031 89
all 2032
imp 2033 89
+ 565 17
= 564 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
* 431 557
s 2043
= 7 2044
imp 2045 89
all 2046
imp 2047 89
* 1 2044
+ 2049 5
= 564 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
imp 2057 1767
imp 2042 2058
imp 2030 2059
imp 1714 2060
all 2061
all 2062
all 2063
spec 2064 564 726
spec 2015 5 2065
spec 1964 112 2066
spec 1905 213 2067
mp 1506 2068 1779
mp 1848 2069 726
mp 1833 2070 726
mp 1818 2071 726
mp 1417 1801 2072
intro 2073
= 7 1514
imp 2075 89
all 2076
imp 2077 89
+ 1519 5
= 557 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2078 2084
imp 2085 89
imp 2086 902
imp 1863 2087
imp 1512 2088
= 160 1907
imp 2090 89
all 2091
imp 2092 89
+ 1912 17
= 601 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
= 7 1580
imp 2102 89
all 2103
imp 2104 89
+ 1585 5
= 564 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 104
imp 2101 2114
imp 1578 2115
all 2116
= 397 1641
imp 2118 89
all 2119
imp 2120 89
* 234 601
s 2122
= 160 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 17
= 1559 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
* 234 564
s 2137
= 7 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 5
= 552 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2151 104
imp 2136 2152
imp 2121 2153
all 2154
all 2155
spec 2156 564 726
spec 2117 5 2157
spec 2089 1 2158
mp 1506 2159 1779
mp 1848 2160 726
mp 1372 2161 726
mp 104 2074 2162
intro 2163
imp 1629 2153
all 2165
all 2166
all 2167
= 329 1038
imp 2169 89
all 2170
imp 2171 89
+ 1043 0
= 421 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
= 212 1693
imp 2181 89
all 2182
imp 2183 89
imp 2184 1770
all 2185
all 2186
all 2187
all 2188
imp 2189 89
imp 1501 2190
imp 2191 89
imp 2192 89
imp 2180 2193
imp 2194 89
* 51 398
s 2196
= 329 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 0
= 405 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
imp 2184 2060
all 2211
all 2212
all 2213
all 2214
imp 2215 89
imp 1833 2216
imp 2217 89
imp 2218 89
imp 2210 2219
imp 2220 89
* 51 405
s 2222
= 329 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 0
= 391 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
= 212 1757
imp 2237 89
all 2238
imp 2239 89
* 211 1625
s 2241
= 397 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 112
= 1693 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
* 211 564
s 2256
= 160 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 17
= 552 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
* 431 564
s 2271
= 7 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 5
= 552 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
v n21
= 397 2286
imp 2287 89
all 2288
imp 2289 89
* 1757 5
+ 2291 17
= 1 2292
imp 2293 89
imp 2290 2294
imp 2295 89
imp 2285 2296
imp 2270 2297
imp 2255 2298
imp 2240 2299
all 2300
all 2301
all 2302
all 2303
imp 2304 89
imp 1878 2305
imp 2306 89
imp 2307 89
imp 2236 2308
imp 2309 89
* 51 421
s 2311
= 329 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 0
= 398 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
= 7 1529
imp 2326 89
all 2327
imp 2328 89
+ 1534 5
= 398 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
* 211 601
s 2338
= 397 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 112
= 1559 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
* 211 447
s 2353
= 160 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 17
= 557 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
* 431 447
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 5
= 557 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2382 2296
imp 2367 2383
imp 2352 2384
imp 2240 2385
all 2386
all 2387
all 2388
all 2389
imp 2390 89
imp 2337 2391
imp 2392 89
imp 2393 89
imp 2325 2394
imp 2395 89
* 234 1559
s 2397
= 160 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 17
= 1625 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
* 234 552
s 2412
= 7 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 5
= 601 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
imp 2426 104
imp 2411 2427
imp 1697 2428
all 2429
all 2430
all 2431
= 127 1
imp 2432 2433
imp 2396 2434
imp 2310 2435
* 51 391
s 2437
= 329 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 0
= 447 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
= 212 2286
imp 2452 89
all 2453
imp 2454 89
* 211 1693
s 2456
= 397 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 112
= 1757 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
= 160 1716
imp 2471 89
all 2472
imp 2473 89
+ 1721 17
= 601 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
* 431 552
s 2483
= 7 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 5
= 601 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
v n22
= 397 2498
imp 2499 89
all 2500
imp 2501 89
* 2286 5
+ 2503 17
= 1 2504
imp 2505 89
imp 2502 2506
imp 2507 89
imp 2497 2508
imp 2482 2509
imp 2470 2510
imp 2455 2511
all 2512
all 2513
all 2514
all 2515
imp 2516 89
imp 1935 2517
imp 2518 89
imp 2519 89
imp 2451 2520
imp 2521 89
= 7 1595
imp 2523 89
all 2524
imp 2525 89
+ 1600 5
= 405 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
imp 2057 2508
imp 2042 2535
imp 2030 2536
imp 2455 2537
all 2538
all 2539
all 2540
all 2541
imp 2542 89
imp 2534 2543
imp 2544 89
imp 2545 89
imp 2210 2546
imp 2547 89
* 234 1625
s 2549
= 160 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 17
= 1693 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
= 7 2123
imp 2564 89
all 2565
imp 2566 89
+ 2128 5
= 1559 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 2575 104
imp 2563 2576
imp 1761 2577
all 2578
all 2579
all 2580
imp 2581 104
imp 2548 2582
imp 2522 2583
all 2584
* 51 447
s 2586
= 329 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 0
= 557 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
= 212 2498
imp 2601 89
all 2602
imp 2603 89
* 211 1757
s 2605
= 397 2606
imp 2607 89
all 2608
imp 2609 89
* 1 2606
+ 2611 112
= 2286 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2610 2617
imp 2618 89
= 160 2339
imp 2620 89
all 2621
imp 2622 89
+ 2344 17
= 1559 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
* 431 601
s 2632
= 7 2633
imp 2634 89
all 2635
imp 2636 89
* 1 2633
+ 2638 5
= 1559 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
v n23
= 397 2647
imp 2648 89
all 2649
imp 2650 89
* 2498 5
+ 2652 17
= 1 2653
imp 2654 89
imp 2651 2655
imp 2656 89
imp 2646 2657
imp 2631 2658
imp 2619 2659
imp 2604 2660
all 2661
all 2662
all 2663
all 2664
imp 2665 89
imp 1994 2666
imp 2667 89
imp 2668 89
imp 2600 2669
imp 2670 89
= 391 365
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 363 2676
imp 2677 89
* 1641 112
s 2679
= 7 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 5
= 391 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
= 552 423
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 420 2698
imp 2699 89
= 552 439
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 437 2705
imp 2706 89
imp 2707 2657
imp 2700 2708
imp 2255 2709
imp 2604 2710
all 2711
all 2712
all 2713
all 2714
imp 2715 89
imp 2693 2716
imp 2717 89
imp 2718 89
imp 2678 2719
imp 2720 89
* 234 1693
s 2722
= 160 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 17
= 1757 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
= 7 2398
imp 2737 89
all 2738
imp 2739 89
+ 2403 5
= 1625 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
imp 2748 104
imp 2736 2749
imp 2290 2750
all 2751
all 2752
all 2753
imp 2754 104
imp 2721 2755
imp 2671 2756
all 2757
all 2758
* 51 557
s 2760
= 329 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 0
= 564 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
* 1710 557
s 2775
= 160 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 17
= 564 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
= 212 2647
imp 2790 89
all 2791
imp 2792 89
* 211 2286
s 2794
= 397 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 112
= 2498 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
= 160 2017
imp 2809 89
all 2810
imp 2811 89
+ 2022 17
= 1625 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
* 431 1559
s 2821
= 7 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 5
= 1625 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
v n24
= 397 2836
imp 2837 89
all 2838
imp 2839 89
* 2647 5
+ 2841 17
= 1 2842
imp 2843 89
imp 2840 2844
imp 2845 89
imp 2835 2846
imp 2820 2847
imp 2808 2848
imp 2793 2849
all 2850
all 2851
all 2852
all 2853
imp 2854 89
imp 2789 2855
imp 2856 89
imp 2857 89
imp 2774 2858
imp 2859 89
* 1710 112
s 2861
= 7 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 5
= 127 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
imp 446 2846
imp 430 2876
imp 2470 2877
imp 2793 2878
all 2879
all 2880
all 2881
all 2882
imp 2883 89
imp 2875 2884
imp 2885 89
imp 2886 89
imp 372 2887
imp 2888 89
* 234 1757
s 2890
= 160 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 17
= 2286 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
= 7 2550
imp 2905 89
all 2906
imp 2907 89
+ 2555 5
= 1693 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
imp 2916 104
imp 2904 2917
imp 2502 2918
all 2919
all 2920
all 2921
imp 2922 104
imp 2889 2923
imp 2860 2924
all 2925
all 2926
all 2927
= 552 529
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 526 2933
imp 2934 89
s 1757
* 2936 213
s 2937
= 160 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 17
= 552 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
= 212 2836
imp 2952 89
all 2953
imp 2954 89
* 211 2498
s 2956
= 397 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 112
= 2647 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
= 1693 578
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 577 2975
imp 2976 89
= 1693 593
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 591 2982
imp 2983 89
v n25
= 397 2985
imp 2986 89
all 2987
imp 2988 89
* 2836 5
+ 2990 17
= 1 2991
imp 2992 89
imp 2989 2993
imp 2994 89
imp 2984 2995
imp 2977 2996
imp 2970 2997
imp 2955 2998
all 2999
all 3000
all 3001
all 3002
imp 3003 89
imp 2951 3004
imp 3005 89
imp 3006 89
imp 2935 3007
imp 3008 89
* 2936 112
s 3010
= 7 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 5
= 127 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 446 2995
imp 430 3025
imp 2619 3026
imp 2955 3027
all 3028
all 3029
all 3030
all 3031
imp 3032 89
imp 3024 3033
imp 3034 89
imp 3035 89
imp 372 3036
imp 3037 89
* 234 2286
s 3039
= 160 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 17
= 2498 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
= 7 2723
imp 3054 89
all 3055
imp 3056 89
+ 2728 5
= 1757 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 104
imp 3053 3066
imp 2651 3067
all 3068
all 3069
all 3070
imp 3071 104
imp 3038 3072
imp 3009 3073
all 3074
all 3075
all 3076
all 3077
s 2286
* 3079 213
s 3080
= 160 3081
imp 3082 89
all 3083
imp 3084 89
* 1 3081
+ 3086 17
= 527 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3085 3092
imp 3093 89
= 212 2985
imp 3095 89
all 3096
imp 3097 89
* 211 2647
s 3099
= 397 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 112
= 2836 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
v n26
= 397 3114
imp 3115 89
all 3116
imp 3117 89
* 2985 5
+ 3119 17
= 1 3120
imp 3121 89
imp 3118 3122
imp 3123 89
imp 600 3124
imp 585 3125
imp 3113 3126
imp 3098 3127
all 3128
all 3129
all 3130
all 3131
imp 3132 89
imp 3094 3133
imp 3134 89
imp 3135 89
imp 536 3136
imp 3137 89
* 3079 112
s 3139
= 7 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 5
= 127 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 446 3124
imp 430 3154
imp 2808 3155
imp 3098 3156
all 3157
all 3158
all 3159
all 3160
imp 3161 89
imp 3153 3162
imp 3163 89
imp 3164 89
imp 372 3165
imp 3166 89
* 234 2498
s 3168
= 160 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 17
= 2647 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
= 7 2891
imp 3183 89
all 3184
imp 3185 89
+ 2896 5
= 2286 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 104
imp 3182 3195
imp 2840 3196
all 3197
all 3198
all 3199
imp 3200 104
imp 3167 3201
imp 3138 3202
all 3203
all 3204
all 3205
all 3206
all 3207
s 2498
* 3209 213
s 3210
= 160 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 17
= 527 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
= 212 3114
imp 3225 89
all 3226
imp 3227 89
* 211 2836
s 3229
= 397 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 112
= 2985 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
v n27
= 397 3244
imp 3245 89
all 3246
imp 3247 89
* 3114 5
+ 3249 17
= 1 3250
imp 3251 89
imp 3248 3252
imp 3253 89
imp 600 3254
imp 585 3255
imp 3243 3256
imp 3228 3257
all 3258
all 3259
all 3260
all 3261
imp 3262 89
imp 3224 3263
imp 3264 89
imp 3265 89
imp 536 3266
imp 3267 89
* 3209 112
s 3269
= 7 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 5
= 127 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
= 2647 648
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 646 3288
imp 3289 89
imp 446 3254
imp 430 3291
imp 3290 3292
imp 3228 3293
all 3294
all 3295
all 3296
all 3297
imp 3298 89
imp 3283 3299
imp 3300 89
imp 3301 89
imp 372 3302
imp 3303 89
* 234 2647
s 3305
= 160 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 17
= 2836 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
= 2498 696
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 694 3324
imp 3325 89
imp 3326 104
imp 3319 3327
imp 2989 3328
all 3329
all 3330
all 3331
imp 3332 104
imp 3304 3333
imp 3268 3334
all 3335
all 3336
all 3337
all 3338
all 3339
all 3340
s 2647
* 3342 213
s 3343
= 160 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 17
= 527 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
= 212 3244
imp 3358 89
all 3359
imp 3360 89
* 211 2985
s 3362
= 397 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 112
= 3114 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
v n28
= 397 3377
imp 3378 89
all 3379
imp 3380 89
* 3244 5
+ 3382 17
= 1 3383
imp 3384 89
imp 3381 3385
imp 3386 89
imp 600 3387
imp 585 3388
imp 3376 3389
imp 3361 3390
all 3391
all 3392
all 3393
all 3394
imp 3395 89
imp 3357 3396
imp 3397 89
imp 3398 89
imp 536 3399
imp 3400 89
* 3342 112
s 3402
= 7 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 5
= 127 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
imp 446 3387
imp 430 3417
imp 655 3418
imp 3361 3419
all 3420
all 3421
all 3422
all 3423
imp 3424 89
imp 3416 3425
imp 3426 89
imp 3427 89
imp 372 3428
imp 3429 89
* 234 2836
s 3431
= 160 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 17
= 2985 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 704
imp 3118 3446
all 3447
all 3448
all 3449
imp 3450 104
imp 3430 3451
imp 3401 3452
all 3453
all 3454
all 3455
all 3456
all 3457
all 3458
all 3459
s 2836
* 3461 213
s 3462
= 160 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 17
= 527 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
= 212 3377
imp 3477 89
all 3478
imp 3479 89
= 3244 566
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 563 3485
imp 3486 89
v n29
= 397 3488
imp 3489 89
all 3490
imp 3491 89
* 3377 5
+ 3493 17
= 1 3494
imp 3495 89
imp 3492 3496
imp 3497 89
imp 600 3498
imp 585 3499
imp 3487 3500
imp 3480 3501
all 3502
all 3503
all 3504
all 3505
imp 3506 89
imp 3476 3507
imp 3508 89
imp 3509 89
imp 536 3510
imp 3511 89
* 3461 112
s 3513
= 7 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 5
= 127 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 446 3498
imp 430 3528
imp 655 3529
imp 3480 3530
all 3531
all 3532
all 3533
all 3534
imp 3535 89
imp 3527 3536
imp 3537 89
imp 3538 89
imp 372 3539
imp 3540 89
= 3114 681
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 679 3546
imp 3547 89
imp 3548 704
imp 3248 3549
all 3550
all 3551
all 3552
imp 3553 104
imp 3541 3554
imp 3512 3555
all 3556
all 3557
all 3558
all 3559
all 3560
all 3561
all 3562
all 3563
s 2985
* 3565 213
s 3566
= 160 3567
imp 3568 89
all 3569
imp 3570 89
* 1 3567
+ 3572 17
= 527 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3571 3578
imp 3579 89
= 212 3488
imp 3581 89
all 3582
imp 3583 89
v n30
= 397 3585
imp 3586 89
all 3587
imp 3588 89
* 3488 5
+ 3590 17
= 1 3591
imp 3592 89
imp 3589 3593
imp 3594 89
imp 600 3595
imp 585 3596
imp 573 3597
imp 3584 3598
all 3599
all 3600
all 3601
all 3602
imp 3603 89
imp 3580 3604
imp 3605 89
imp 3606 89
imp 536 3607
imp 3608 89
* 3565 112
s 3610
= 7 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 5
= 127 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
imp 446 3595
imp 430 3625
imp 655 3626
imp 3584 3627
all 3628
all 3629
all 3630
all 3631
imp 3632 89
imp 3624 3633
imp 3634 89
imp 3635 89
imp 372 3636
imp 3637 89
imp 3381 705
all 3639
all 3640
all 3641
imp 3642 104
imp 3638 3643
imp 3609 3644
all 3645
all 3646
all 3647
all 3648
all 3649
all 3650
all 3651
all 3652
all 3653
spec 3654 557 726
spec 3564 447 3655
spec 3460 391 3656
spec 3341 405 3657
spec 3208 398 3658
spec 3078 421 3659
spec 2928 373 3660
spec 2759 527 3661
spec 2585 112 3662
spec 2436 17 3663
all 2064
imp 3665 89
imp 1818 3666
imp 3667 89
imp 3668 89
imp 2210 3669
imp 3670 89
= 212 2936
imp 3672 89
all 3673
imp 3674 89
imp 3675 2299
all 3676
all 3677
all 3678
all 3679
imp 3680 89
imp 1893 3681
imp 3682 89
imp 3683 89
imp 2236 3684
imp 3685 89
imp 1878 2310
imp 3686 3687
imp 511 3688
= 212 3079
imp 3690 89
all 3691
imp 3692 89
imp 3693 2511
all 3694
all 3695
all 3696
all 3697
imp 3698 89
imp 1950 3699
imp 3700 89
imp 3701 89
imp 2451 3702
imp 3703 89
imp 1935 2522
imp 3704 3705
imp 511 3706
all 3707
= 557 365
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 363 3713
imp 3714 89
* 1677 112
s 3716
= 7 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 5
= 557 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
= 212 3209
imp 3731 89
all 3732
imp 3733 89
= 1559 423
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 420 3739
imp 3740 89
= 1559 439
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 437 3746
imp 3747 89
imp 3748 2657
imp 3741 3749
imp 2619 3750
imp 3734 3751
all 3752
all 3753
all 3754
all 3755
imp 3756 89
imp 3730 3757
imp 3758 89
imp 3759 89
imp 3715 3760
imp 3761 89
= 160 2680
imp 3763 89
all 3764
imp 3765 89
+ 2685 17
= 557 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 2604 3751
all 3775
all 3776
all 3777
all 3778
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 89
imp 3715 3783
imp 3784 89
imp 3774 3785
imp 3762 3786
imp 511 3787
all 3788
all 3789
s 1710
* 3791 112
s 3792
= 7 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 5
= 127 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
= 212 3342
imp 3807 89
all 3808
imp 3809 89
imp 2808 2877
imp 3810 3811
all 3812
all 3813
all 3814
all 3815
imp 3816 89
imp 3806 3817
imp 3818 89
imp 3819 89
imp 372 3820
imp 3821 89
= 160 2862
imp 3823 89
all 3824
imp 3825 89
+ 2867 17
= 127 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 2793 3811
all 3835
all 3836
all 3837
all 3838
imp 3839 89
imp 3834 3840
imp 3841 89
imp 3842 89
imp 372 3843
imp 3844 89
imp 3834 3845
imp 3822 3846
imp 511 3847
all 3848
all 3849
all 3850
s 2936
* 3852 112
s 3853
= 7 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 5
= 127 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
= 212 3461
imp 3868 89
all 3869
imp 3870 89
= 2647 407
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 404 3876
imp 3877 89
imp 3878 3026
imp 3871 3879
all 3880
all 3881
all 3882
all 3883
imp 3884 89
imp 3867 3885
imp 3886 89
imp 3887 89
imp 372 3888
imp 3889 89
= 160 3011
imp 3891 89
all 3892
imp 3893 89
+ 3016 17
= 127 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3894 3900
imp 3901 89
imp 2955 3879
all 3903
all 3904
all 3905
all 3906
imp 3907 89
imp 3902 3908
imp 3909 89
imp 3910 89
imp 372 3911
imp 3912 89
imp 3902 3913
imp 3890 3914
imp 511 3915
all 3916
all 3917
all 3918
all 3919
s 3079
* 3921 112
s 3922
= 7 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 5
= 127 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
= 212 3565
imp 3937 89
all 3938
imp 3939 89
imp 414 3155
imp 3940 3941
all 3942
all 3943
all 3944
all 3945
imp 3946 89
imp 3936 3947
imp 3948 89
imp 3949 89
imp 372 3950
imp 3951 89
= 160 3140
imp 3953 89
all 3954
imp 3955 89
+ 3145 17
= 127 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3098 3941
all 3965
all 3966
all 3967
all 3968
imp 3969 89
imp 3964 3970
imp 3971 89
imp 3972 89
imp 372 3973
imp 3974 89
imp 3964 3975
imp 3952 3976
imp 511 3977
all 3978
all 3979
all 3980
all 3981
all 3982
imp 414 3292
imp 396 3984
all 3985
all 3986
all 3987
all 3988
imp 3989 89
imp 390 3990
imp 3991 89
imp 3992 89
imp 372 3993
imp 3994 89
imp 490 3984
all 3996
all 3997
all 3998
all 3999
imp 4000 89
imp 486 4001
imp 4002 89
imp 4003 89
imp 372 4004
imp 4005 89
imp 486 4006
imp 3995 4007
imp 511 4008
all 4009
all 4010
all 4011
all 4012
all 4013
all 4014
spec 519 552 726
spec 4015 564 4016
spec 3983 557 4017
spec 3920 447 4018
spec 3851 398 4019
spec 3790 421 4020
spec 3708 112 4021
spec 3689 213 4022
mp 511 4023 726
mp 3671 4024 726
mp 1833 4025 726
mp 2221 3664 4026
all 1774
imp 4028 89
imp 1486 4029
imp 4030 89
imp 4031 89
imp 2180 4032
imp 4033 89
imp 3675 2385
all 4035
all 4036
all 4037
all 4038
imp 4039 89
imp 1558 4040
imp 4041 89
imp 4042 89
imp 2325 4043
imp 4044 89
imp 1542 2391
imp 4046 89
imp 4047 89
imp 2325 4048
imp 4049 89
imp 1542 4050
imp 4045 4051
imp 511 4052
imp 3693 2537
all 4054
all 4055
all 4056
all 4057
imp 4058 89
imp 1624 4059
imp 4060 89
imp 4061 89
imp 2210 4062
imp 4063 89
imp 1608 2543
imp 4065 89
imp 4066 89
imp 2210 4067
imp 4068 89
imp 1608 4069
imp 4064 4070
imp 511 4071
all 4072
= 391 3723
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 3721 4078
imp 4079 89
imp 3734 2710
all 4081
all 4082
all 4083
all 4084
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 2678 4089
imp 4090 89
= 391 3767
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 3766 4096
imp 4097 89
imp 4098 2716
imp 4099 89
imp 4100 89
imp 2678 4101
imp 4102 89
imp 4098 4103
imp 4091 4104
imp 511 4105
all 4106
all 4107
imp 3810 2878
all 4109
all 4110
all 4111
all 4112
imp 4113 89
imp 3806 4114
imp 4115 89
imp 4116 89
imp 372 4117
imp 4118 89
imp 3834 2884
imp 4120 89
imp 4121 89
imp 372 4122
imp 4123 89
imp 3834 4124
imp 4119 4125
imp 511 4126
all 4127
all 4128
all 4129
= 2286 407
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 404 4135
imp 4136 89
imp 4137 3026
imp 3871 4138
all 4139
all 4140
all 4141
all 4142
imp 4143 89
imp 3867 4144
imp 4145 89
imp 4146 89
imp 372 4147
imp 4148 89
imp 2955 4138
all 4150
all 4151
all 4152
all 4153
imp 4154 89
imp 3902 4155
imp 4156 89
imp 4157 89
imp 372 4158
imp 4159 89
imp 3902 4160
imp 4149 4161
imp 511 4162
all 4163
all 4164
all 4165
all 4166
spec 3983 391 4017
spec 4167 405 4168
spec 4130 373 4169
spec 4108 527 4170
spec 4073 17 4171
spec 4053 127 4172
mp 511 4173 726
mp 4034 4174 726
mp 1501 4175 726
mp 2195 4027 4176
= 7 1716
imp 4178 89
all 4179
imp 4180 89
+ 1721 5
= 601 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 902
imp 2030 4190
imp 1714 4191
= 1470 2936
imp 4193 89
all 4194
imp 4195 89
* 214 1625
s 4197
= 160 4198
imp 4199 89
all 4200
imp 4201 89
* 1 4198
+ 4203 17
= 1693 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4202 4209
imp 4210 89
* 214 601
s 4212
= 7 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 5
= 1559 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 4226 104
imp 4211 4227
imp 4196 4228
all 4229
= 397 3079
imp 4231 89
all 4232
imp 4233 89
imp 4234 2750
all 4235
all 4236
spec 4237 17 726
spec 4230 5 4238
spec 4192 1 4239
+ 1625 1
= 4241 1641
imp 4242 89
all 4243
imp 4244 89
+ 1693 1
= 4246 5
imp 4247 89
all 4248
imp 4249 89
= 212 5
imp 4251 89
all 4252
imp 4253 89
imp 4250 4254
imp 2184 4255
= 1470 17
imp 4257 89
all 4258
imp 4259 89
= 1470 5
imp 4261 89
all 4262
imp 4263 89
imp 108 4264
imp 4260 4265
all 4266
spec 125 159 726
spec 4267 1559 4268
spec 4256 1573 4269
mp 1629 4270 726
spec 102 1559 726
mp 4245 4271 4272
mp 2121 4240 4273
mp 2136 4274 726
mp 2151 4275 726
intro 4276
intro 4277
intro 4278
gen 4279
gen 4280
gen 4281
mp 2168 4177 4282
mp 1307 2164 4283
mp 1407 726 4284
intro 4285
gen 4286
mp 1374 1406 4287
intro 4288
dne 4289
mp 1357 726 4290
intro 4291
gen 4292
mp 1324 1356 4293
intro 4294
dne 4295
mp 1307 726 4296
intro 4297
gen 4298
mp 1274 1306 4299
intro 4300
dne 4301
mp 37 726 4302
intro 4303
gen 4304
mp 1224 1256 4305
intro 4306
dne 4307
intro 4308
mp 783 726 726
intro 4310
intro 4311
mp 785 726 4312
intro 4313
dne 4314
mp 783 4309 4315
intro 4316
mp 778 726 726
intro 4318
intro 4319
mp 785 726 4320
intro 4321
dne 4322
mp 778 4317 4323
intro 4324
mp 786 726 726
intro 4326
intro 4327
mp 788 726 4328
intro 4329
dne 4330
mp 786 4325 4331
intro 4332
mp 788 726 1152
intro 4334
dne 4335
mp 372 4333 4336
intro 4337
mp 789 4338 726
intro 4339
mp 757 726 726
intro 4341
intro 4342
mp 759 726 4343
intro 4344
dne 4345
mp 757 4340 4346
intro 4347
mp 747 726 726
intro 4349
intro 4350
mp 759 726 4351
intro 4352
dne 4353
mp 747 4348 4354
intro 4355
mp 760 726 726
intro 4357
intro 4358
mp 762 726 4359
intro 4360
dne 4361
mp 760 4356 4362
intro 4363
mp 762 726 1186
intro 4365
dne 4366
mp 536 4364 4367
intro 4368
mp 763 4369 726
intro 4370
intro 4371
intro 4372
gen 4373
gen 4374
gen 4375
gen 4376
gen 4377
gen 4378
gen 4379
gen 4380
gen 4381
gen 4382
intro 4383
gen 4384
mp 813 1206 4385
intro 4386
gen 4387
mp 725 731 4388
intro 4389
= 329 905
imp 4391 89
all 4392
imp 4393 89
+ 910 0
= 213 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
s 421
s 4403
* 4404 127
s 4405
= 7 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 5
= 213 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 212 1207
imp 4420 89
all 4421
imp 4422 89
* 211 405
s 4424
= 397 4425
imp 4426 89
all 4427
imp 4428 89
* 1 4425
+ 4430 112
= 391 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4429 4436
imp 4437 89
* 211 421
s 4439
= 160 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 17
= 398 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
* 431 421
s 4454
= 7 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 5
= 398 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
= 397 557
imp 4469 89
all 4470
imp 4471 89
* 447 5
+ 4473 17
= 1 4474
imp 4475 89
imp 4472 4476
imp 4477 89
imp 4468 4478
imp 4453 4479
imp 4438 4480
imp 4423 4481
all 4482
all 4483
all 4484
all 4485
imp 4486 89
imp 4419 4487
imp 4488 89
imp 4489 89
imp 4402 4490
imp 4491 89
* 4403 127
s 4493
= 397 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 112
= 213 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
= 212 447
imp 4508 89
all 4509
imp 4510 89
imp 4511 4481
all 4512
all 4513
all 4514
all 4515
imp 4516 89
imp 4507 4517
imp 4518 89
imp 4519 89
imp 4402 4520
imp 4521 89
imp 4507 4522
imp 4492 4523
s 398
s 4525
* 4526 213
s 4527
= 7 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 5
= 527 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
= 212 1257
imp 4542 89
all 4543
imp 4544 89
* 557 5
+ 4546 17
= 1 4547
imp 4548 89
imp 673 4549
imp 4550 89
imp 600 4551
imp 585 4552
imp 655 4553
imp 4545 4554
all 4555
all 4556
all 4557
all 4558
imp 4559 89
imp 4541 4560
imp 4561 89
imp 4562 89
imp 536 4563
imp 4564 89
* 4525 213
s 4566
= 160 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 17
= 527 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
= 212 557
imp 4581 89
all 4582
imp 4583 89
imp 4584 4554
all 4585
all 4586
all 4587
all 4588
imp 4589 89
imp 4580 4590
imp 4591 89
imp 4592 89
imp 536 4593
imp 4594 89
imp 4580 4595
imp 4565 4596
all 4597
= 373 365
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 363 4603
imp 4604 89
s 405
s 4606
* 4607 112
s 4608
= 7 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 5
= 373 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
= 212 790
imp 4623 89
all 4624
imp 4625 89
= 397 2354
imp 4627 89
all 4628
imp 4629 89
+ 2359 112
= 557 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
= 391 423
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 420 4643
imp 4644 89
= 391 439
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 437 4650
imp 4651 89
imp 4652 839
imp 4645 4653
imp 4638 4654
imp 4626 4655
all 4656
all 4657
all 4658
all 4659
imp 4660 89
imp 4622 4661
imp 4662 89
imp 4663 89
imp 4605 4664
imp 4665 89
* 4606 112
s 4667
= 160 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 17
= 373 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
= 212 564
imp 4682 89
all 4683
imp 4684 89
imp 4685 4655
all 4686
all 4687
all 4688
all 4689
imp 4690 89
imp 4681 4691
imp 4692 89
imp 4693 89
imp 4605 4694
imp 4695 89
imp 4681 4696
imp 4666 4697
all 4698
all 4699
imp 573 657
imp 752 4701
all 4702
all 4703
all 4704
all 4705
imp 4706 89
imp 778 4707
imp 4708 89
imp 4709 89
imp 372 4710
imp 4711 89
= 160 627
imp 4713 89
all 4714
imp 4715 89
+ 632 17
= 127 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
imp 556 4701
all 4725
all 4726
all 4727
all 4728
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4732 89
imp 372 4733
imp 4734 89
imp 4724 4735
imp 4712 4736
all 4737
all 4738
all 4739
s 1207
* 4741 112
s 4742
= 7 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 5
= 127 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
= 212 1507
imp 4757 89
all 4758
imp 4759 89
= 552 407
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 404 4765
imp 4766 89
* 601 5
+ 4768 17
= 1 4769
imp 4770 89
imp 1897 4771
imp 4772 89
imp 446 4773
imp 430 4774
imp 4767 4775
imp 4760 4776
all 4777
all 4778
all 4779
all 4780
imp 4781 89
imp 4756 4782
imp 4783 89
imp 4784 89
imp 372 4785
imp 4786 89
* 1207 112
s 4788
= 160 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 17
= 127 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 212 601
imp 4803 89
all 4804
imp 4805 89
imp 4806 4776
all 4807
all 4808
all 4809
all 4810
imp 4811 89
imp 4802 4812
imp 4813 89
imp 4814 89
imp 372 4815
imp 4816 89
imp 4802 4817
imp 4787 4818
all 4819
all 4820
all 4821
all 4822
s 1257
* 4824 112
s 4825
= 7 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 5
= 127 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
= 212 1573
imp 4840 89
all 4841
imp 4842 89
imp 446 1635
imp 430 4844
imp 414 4845
imp 4843 4846
all 4847
all 4848
all 4849
all 4850
imp 4851 89
imp 4839 4852
imp 4853 89
imp 4854 89
imp 372 4855
imp 4856 89
* 1257 112
s 4858
= 160 4859
imp 4860 89
all 4861
imp 4862 89
* 1 4859
+ 4864 17
= 127 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4863 4870
imp 4871 89
= 212 1559
imp 4873 89
all 4874
imp 4875 89
imp 4876 4846
all 4877
all 4878
all 4879
all 4880
imp 4881 89
imp 4872 4882
imp 4883 89
imp 4884 89
imp 372 4885
imp 4886 89
imp 4872 4887
imp 4857 4888
all 4889
all 4890
all 4891
all 4892
all 4893
imp 446 1703
imp 430 4895
imp 414 4896
imp 396 4897
all 4898
all 4899
all 4900
all 4901
imp 4902 89
imp 390 4903
imp 4904 89
imp 4905 89
imp 372 4906
imp 4907 89
imp 490 4897
all 4909
all 4910
all 4911
all 4912
imp 4913 89
imp 486 4914
imp 4915 89
imp 4916 89
imp 372 4917
imp 4918 89
imp 486 4919
imp 4908 4920
all 4921
all 4922
all 4923
all 4924
all 4925
all 4926
spec 510 373 726
spec 4927 527 4928
spec 4894 213 4929
spec 4823 127 4930
spec 4740 112 4931
spec 4700 17 4932
spec 4598 5 4933
spec 4524 1 4934
intro 4935
gen 4936
gen 4937
gen 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
mp 520 4390 4944
intro 4945
imp 289 89
all 4947
* 296 1
+ 4949 5
= 4950 17
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 313 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
* 176 5
spec 345 4961 726
spec 4960 17 4962
imp 321 89
all 4964
imp 4965 89
spec 4964 1 726
= 4950 213
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 313 4972
imp 4973 89
imp 4974 321
* 159 213
s 4976
= 7 4977
imp 4978 89
all 4979
imp 4980 89
* 4977 1
+ 4982 5
= 4983 527
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
* 1 4977
+ 4991 5
= 527 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4981 4997
imp 4998 89
imp 4990 4999
all 5000
= 282 373
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 271 5006
imp 5007 89
= 373 273
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 271 5013
imp 5014 89
imp 5008 5015
all 5016
all 5017
spec 350 112 726
spec 5018 17 5019
spec 5001 5 5020
spec 4975 1 5021
mp 289 5022 726
mp 280 4967 5023
intro 5024
mp 4966 726 5025
intro 5026
gen 5027
mp 4948 4963 5028
intro 5029
dne 5030
gen 5031
gen 5032
gen 5033
mp 357 4946 5034
intro 5035
mp 271 726 726
intro 5037
intro 5038
mp 288 726 5039
intro 5040
dne 5041
mp 271 726 5042
mp 286 726 726
intro 5044
intro 5045
mp 288 726 5046
intro 5047
dne 5048
spec 304 1 726
= 213 1
* 296 5
+ 5052 17
= 5053 42
= 4949 301
spec 66 267 726
spec 5055 1 5056
refl 282
law 5058
subst 5054 281 272 5057 5059
= 1 5053
subst 5061 282 127 726 5059
subst 5051 282 273 5060 5062
mp 274 5050 5063
intro 5064
mp 306 726 5065
intro 5066
gen 5067
mp 285 5049 5068
intro 5069
dne 5070
mp 277 5043 5071
intro 5072
intro 5073
gen 5074
gen 5075
gen 5076
gen 5077
mp 351 5036 5078
intro 5079
= 252 159
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 251 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 344 5090
all 5091
= 7 159
imp 5093 89
all 5094
imp 5095 89
* 159 1
+ 5097 5
= 5098 0
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
ind 344
+ 58 0
= 5110 0
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 333 5115
imp 5116 89
spec 5106 0 726
spec 333 1 726
mp 333 726 5119
* 176 0
+ 5121 0
= 5122 0
spec 5112 0 726
* 6 0
+ 5125 0
= 5126 1
mul0 176
law 5128
add0 5121
law 5130
subst 5127 5121 0 5129 5131
mp 5123 5124 5132
intro 5133
mp 5114 5120 5134
intro 5135
mp 5117 5118 5136
intro 5137
mp 5108 5109 5138
= 7 211
imp 5140 89
all 5141
imp 5142 89
+ 222 5
= 5144 234
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
mp 338 726 726
intro 5155
intro 5156
mp 340 726 5157
intro 5158
dne 5159
= 7 214
imp 5161 89
all 5162
imp 5163 89
* 214 1
+ 5165 5
= 5166 211
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
= 6 234
imp 5177 89
s 159
+ 5179 1
= 5180 211
imp 5181 89
all 5182
imp 5183 89
+ 222 159
= 5185 234
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
spec 5174 6 726
= 160 211
imp 5194 89
all 5195
imp 5196 89
= 397 5
imp 5198 89
all 5199
imp 5200 89
= 159 1
imp 5202 89
s 234
+ 5204 1
= 5205 5
imp 5206 89
all 5207
imp 5208 89
imp 5203 5209
imp 5201 5210
spec 198 6 726
spec 5211 234 5212
mp 5197 5213 726
mp 5178 5214 726
mp 5184 726 5215
+ 239 6
= 5217 159
spec 5187 1 726
+ 219 159
= 5220 1
s 252
+ 219 17
s 5223
= 5224 176
refl 5222
law 5226
subst 5225 252 17 726 5227
addS 239 5
law 5229
subst 5221 5222 159 5228 5230
mp 5218 5219 5231
intro 5232
mp 5189 5216 5233
intro 5234
mp 5192 5193 5235
intro 5236
mp 5176 726 5237
intro 5238
= 329 211
imp 5240 89
all 5241
imp 5242 89
+ 222 0
= 5244 234
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
spec 5174 0 726
spec 333 112 726
mp 5243 726 5253
* 234 176
+ 5255 0
= 5256 159
spec 5246 176 726
* 211 6
+ 5259 0
= 5260 1
+ 239 234
+ 219 211
= 5263 1
+ 64 1
+ 64 159
= 5265 5266
= 1 211
= 1 159
refl 6
law 5270
subst 5269 6 234 726 5271
refl 234
law 5273
subst 5268 234 6 5272 5274
+ 58 6
refl 5276
law 5277
subst 5267 6 234 5275 5278
subst 5264 5217 159 5231 5279
mulS 234 1
law 5281
add0 5255
law 5283
subst 5261 5255 5262 5282 5284
subst 5261 5262 159 5280 5285
mp 5257 5258 5286
intro 5287
mp 5248 5254 5288
intro 5289
mp 5251 5252 5290
intro 5291
mp 5176 726 5292
intro 5293
mp 5178 5239 5294
intro 5295
dne 5296
mp 5176 726 5297
intro 5298
gen 5299
mp 337 5160 5300
intro 5301
dne 5302
intro 5303
mp 251 726 726
intro 5305
intro 5306
mp 340 726 5307
intro 5308
dne 5309
mp 251 5304 5310
mp 5154 726 5311
intro 5312
gen 5313
mp 343 726 5314
intro 5315
dne 5316
intro 5317
gen 5318
mp 5092 5139 5319
gen 5320
mp 346 5080 5321
intro 5322
imp 97 333
spec 166 0 726
spec 5324 1 5325
spec 97 1 726
mp 97 5326 5327
gen 5328
mp 334 5323 5329
intro 5330
+ 4949 17
= 5332 213
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 300 5337
imp 5338 89
* 211 213
s 5340
= 397 5341
imp 5342 89
all 5343
imp 5344 89
* 5341 1
+ 5346 112
= 5347 527
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
= 7 5341
imp 5355 89
all 5356
imp 5357 89
+ 5346 5
= 5359 527
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 902
imp 5354 5367
* 214 527
s 5369
= 160 5370
imp 5371 89
all 5372
imp 5373 89
* 5370 1
+ 5375 17
= 5376 373
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
= 7 5370
imp 5384 89
all 5385
imp 5386 89
+ 5375 5
= 5388 373
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5387 5393
imp 5394 89
imp 5395 104
imp 5383 5396
all 5397
= 240 421
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 238 5403
imp 5404 89
= 252 421
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 251 5410
imp 5411 89
imp 5412 104
imp 5405 5413
all 5414
all 5415
spec 264 127 726
spec 5416 266 5417
spec 5398 5 5418
spec 5368 1 5419
* 1 5341
+ 5421 5
= 527 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5358 5427
imp 5428 89
imp 5429 5366
* 1276 1
+ 5431 5
= 5432 373
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 1280 5437
imp 5438 89
imp 1289 5439
all 5440
= 282 421
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 271 5446
imp 5447 89
imp 1299 5448
all 5449
all 5450
spec 293 127 726
spec 5451 112 5452
spec 5441 17 5453
spec 5430 5 5454
mp 309 5455 726
mp 5339 5420 5456
spec 5430 1 5454
mp 321 5458 726
mp 4974 5457 5459
intro 5460
intro 5461
gen 5462
gen 5463
gen 5464
gen 5465
gen 5466
mp 328 5331 5467
intro 5468
mp 279 726 5039
intro 5470
dne 5471
mp 271 726 5472
mp 277 726 726
intro 5474
intro 5475
mp 279 726 5476
intro 5477
dne 5478
spec 5334 1 726
= 5053 1
subst 1432 127 273 726 1434
subst 5481 273 127 5482 5060
mp 283 5480 5483
intro 5484
mp 5336 726 5485
intro 5486
gen 5487
mp 276 5479 5488
intro 5489
dne 5490
mp 286 5473 5491
intro 5492
intro 5493
gen 5494
gen 5495
gen 5496
gen 5497
mp 294 5469 5498
intro 5499
imp 224 89
all 5501
= 220 5223
+ 1 127
+ 1 112
= 5504 5505
imp 5506 1357
+ 1 213
= 5508 13
= 213 5
imp 5509 5510
all 5511
spec 46 112 726
spec 5512 17 5513
spec 5507 219 5514
* 214 17
+ 5516 127
= 5517 1
+ 5165 112
+ 5516 112
= 5519 5520
= 1 17
= 8 112
imp 5523 89
all 5524
imp 5525 89
imp 5526 902
imp 121 5527
spec 202 5 726
spec 5528 1 5529
= 397 214
imp 5531 89
all 5532
imp 5533 89
= 212 1802
imp 5535 89
all 5536
imp 5537 89
* 214 5
+ 5539 112
= 5540 527
+ 5165 127
= 5542 527
imp 5543 187
imp 5541 5544
imp 5538 5545
= 1470 374
imp 5547 89
all 5548
imp 5549 89
* 1802 5
+ 5551 127
= 5552 373
* 1802 1
+ 5554 213
= 5555 373
imp 5556 187
imp 5553 5557
imp 5550 5558
all 5559
= 1803 4403
imp 5561 89
all 5562
imp 5563 89
* 374 5
+ 5565 213
= 5566 421
* 374 1
+ 5568 17
= 5569 421
imp 5570 187
imp 5567 5571
imp 5564 5572
all 5573
all 5574
= 212 4525
imp 5576 89
all 5577
imp 5578 89
* 4403 5
+ 5580 112
= 5581 398
* 4403 1
+ 5583 17
= 5584 398
imp 5585 187
imp 5582 5586
imp 5579 5587
all 5588
all 5589
all 5590
= 220 405
= 223 405
imp 5593 187
imp 5592 5594
imp 218 5595
all 5596
all 5597
all 5598
all 5599
spec 232 213 726
spec 5600 127 5601
spec 5591 17 5602
spec 5575 112 5603
spec 5560 1 5604
spec 5546 5 5605
mp 5534 5606 726
mp 224 5607 726
mp 221 5608 726
mp 108 5530 5609
= 1470 1802
imp 5611 89
all 5612
imp 5613 89
= 5517 527
= 5519 527
imp 5616 5526
imp 5615 5617
imp 5614 5618
= 1803 374
imp 5620 89
all 5621
imp 5622 89
+ 5551 213
= 5624 373
+ 5554 127
= 5626 373
imp 5627 187
imp 5625 5628
imp 5623 5629
all 5630
+ 374 1
= 5632 4403
imp 5633 89
all 5634
imp 5635 89
+ 5565 527
= 5637 421
imp 5638 5571
imp 5636 5639
all 5640
all 5641
spec 5591 112 5602
spec 5642 17 5643
spec 5631 5 5644
spec 5619 1 5645
mp 218 5646 726
mp 221 5647 726
mp 224 5648 726
mp 187 5610 5649
refl 5
law 5651
subst 5522 5 1 5650 5652
subst 903 1 5 5653 1006
refl 5223
law 5655
subst 5521 5 1 5654 5656
= 1 5540
refl 223
law 5659
subst 5658 223 213 726 5660
subst 1428 223 5223 5657 5661
subst 5518 213 5223 5662 726
mp 5503 5515 5663
mp 1307 726 5664
intro 5665
gen 5666
mp 5502 726 5667
intro 5668
dne 5669
mp 37 726 5670
intro 5671
gen 5672
mp 243 726 5673
intro 5674
dne 5675
intro 5676
mp 256 726 726
intro 5678
intro 5679
mp 258 726 5680
intro 5681
dne 5682
mp 256 5677 5683
intro 5684
mp 258 726 5307
intro 5686
dne 5687
mp 251 5685 5688
intro 5689
mp 259 5690 726
intro 5691
mp 244 726 726
intro 5693
intro 5694
mp 246 726 5695
intro 5696
dne 5697
mp 244 5692 5698
intro 5699
mp 238 726 726
intro 5701
intro 5702
mp 246 726 5703
intro 5704
dne 5705
mp 238 5700 5706
intro 5707
mp 247 5708 726
intro 5709
intro 5710
gen 5711
gen 5712
gen 5713
gen 5714
mp 265 5500 5715
intro 5716
s 5517
+ 5718 1
= 5719 5517
imp 5720 89
all 5721
imp 5722 89
spec 172 220 726
+ 5540 1
= 5725 5517
imp 5726 89
all 5727
imp 5728 89
= 5719 5540
imp 5730 89
all 5731
imp 5732 89
* 1802 112
+ 5734 213
s 5735
+ 5736 1
* 1802 17
+ 5738 127
= 5737 5739
imp 5740 89
all 5741
imp 5742 89
+ 5739 1
= 5744 5
imp 5745 89
all 5746
imp 5747 89
= 5737 5
imp 5749 89
all 5750
imp 5751 89
imp 5748 5752
imp 5743 5753
* 374 127
+ 5755 527
s 5756
+ 5757 1
= 5758 17
imp 5759 89
all 5760
imp 5761 89
= 5758 5
imp 5763 89
all 5764
imp 5765 89
imp 108 5766
imp 5762 5767
all 5768
s 220
spec 125 5770 726
spec 5769 223 5771
spec 5754 220 5772
+ 5516 214
+ 5774 1
= 5775 5540
imp 5776 89
all 5777
imp 5778 89
= 5719 5774
imp 5780 89
all 5781
imp 5782 89
+ 5734 1802
= 5737 5784
imp 5785 89
all 5786
imp 5787 89
+ 5784 1
= 5789 5
imp 5790 89
all 5791
imp 5792 89
imp 5793 5752
imp 5788 5794
spec 5769 5263 5771
spec 5795 223 5796
+ 5516 211
+ 5798 1
= 5799 5774
imp 5800 89
all 5801
imp 5802 89
= 5719 5798
imp 5804 89
all 5805
imp 5806 89
+ 5734 214
= 5737 5808
imp 5809 89
all 5810
imp 5811 89
+ 5808 1
= 5813 5
imp 5814 89
all 5815
imp 5816 89
imp 5817 5752
imp 5812 5818
+ 219 234
spec 5769 5820 5771
spec 5819 5263 5821
= 5770 5820
= 5718 1
imp 5824 5752
spec 110 5770 726
spec 5825 5820 5826
= 1 5798
addS 219 112
law 5829
refl 5820
law 5831
subst 5828 5820 5770 5830 5832
mp 5823 5827 5833
mp 5807 5822 5834
+ 5516 1
= 5836 5516
imp 5837 89
all 5838
imp 5839 89
+ 5734 1
= 5841 5734
imp 5842 89
all 5843
imp 5844 89
+ 5734 5
= 5813 5846
imp 5847 89
all 5848
imp 5849 89
imp 4264 5850
imp 5845 5851
+ 5755 1
= 5853 5755
imp 5854 89
all 5855
imp 5856 89
+ 5755 17
+ 5858 1
+ 5755 5
= 5859 5860
imp 5861 89
all 5862
imp 5863 89
imp 108 5864
imp 5857 5865
all 5866
* 4403 213
+ 5868 1
= 5869 112
imp 5870 89
all 5871
imp 5872 89
+ 5868 17
+ 5874 1
= 5875 135
imp 5876 89
all 5877
imp 5878 89
imp 108 5879
imp 5873 5880
all 5881
all 5882
spec 144 219 726
spec 5883 219 5884
spec 5867 234 5885
spec 5852 211 5886
spec 92 219 726
mp 5840 5887 5888
mp 218 5889 726
mp 5803 5835 5890
mp 5783 5797 5891
+ 5539 1
= 5893 5540
imp 5894 89
all 5895
imp 5896 89
= 5775 5539
imp 5898 89
all 5899
imp 5900 89
= 5789 5738
imp 5902 89
all 5903
imp 5904 89
+ 5738 1
= 5906 5
imp 5907 89
all 5908
imp 5909 89
imp 5910 5793
imp 5905 5911
+ 5755 374
+ 5913 1
= 5914 17
imp 5915 89
all 5916
imp 5917 89
= 5914 5
imp 5919 89
all 5920
imp 5921 89
imp 108 5922
imp 5918 5923
all 5924
spec 125 5263 726
spec 5925 222 5926
spec 5912 223 5927
* 214 159
+ 5929 1
= 5930 5539
imp 5931 89
all 5932
imp 5933 89
= 5775 5929
imp 5935 89
all 5936
imp 5937 89
* 1802 234
= 5789 5939
imp 5940 89
all 5941
imp 5942 89
+ 5939 1
= 5944 5
imp 5945 89
all 5946
imp 5947 89
imp 5948 5793
imp 5943 5949
spec 5925 5259 5926
spec 5950 222 5951
= 5263 5259
= 5774 1
imp 5954 5793
spec 110 5263 726
spec 5955 5259 5956
= 1 5929
mulS 211 5
law 5959
refl 5259
law 5961
subst 5958 5259 5263 5960 5962
mp 5953 5957 5963
mp 5938 5952 5964
= 1470 214
imp 5966 89
all 5967
imp 5968 89
= 1803 1802
imp 5970 89
all 5971
imp 5972 89
= 5944 5551
imp 5974 89
all 5975
imp 5976 89
imp 5201 5977
imp 5973 5978
= 5632 374
imp 5980 89
all 5981
imp 5982 89
* 374 17
+ 5984 1
= 5985 5565
imp 5986 89
all 5987
imp 5988 89
imp 108 5989
imp 5983 5990
all 5991
+ 4403 1
= 5993 112
imp 5994 89
all 5995
imp 5996 89
* 4403 17
+ 5998 1
= 5999 148
imp 6000 89
all 6001
imp 6002 89
imp 108 6003
imp 5997 6004
all 6005
all 6006
spec 157 211 726
spec 6007 211 6008
spec 5992 6 6009
spec 5979 1 6010
spec 92 211 726
mp 5969 6011 6012
mp 195 6013 726
mp 5934 5965 6014
mp 5901 5928 6015
= 223 223
spec 5895 17 726
mp 6017 6018 5660
intro 6019
mp 5897 6016 6020
mp 5779 5892 6021
mp 5733 5773 6022
= 223 220
= 5540 1
imp 6025 5748
spec 110 223 726
spec 6026 220 6027
= 1 5517
refl 220
law 6030
subst 6029 220 213 726 6031
subst 6025 213 220 6032 726
mp 6024 6028 6033
mp 5729 6023 6034
mp 5723 5724 6035
intro 6036
imp 187 89
spec 209 1 726
spec 208 5 6039
mp 6038 6040 726
mp 195 6037 6041
intro 6042
dne 6043
intro 6044
intro 6045
intro 6046
gen 6047
gen 6048
gen 6049
gen 6050
gen 6051
gen 6052
mp 233 5717 6053
intro 6054
imp 903 89
spec 198 1 726
spec 197 5 6057
imp 121 89
imp 6059 5526
spec 189 5 726
spec 6060 1 6061
mp 183 6062 726
mp 187 6058 6063
imp 902 121
spec 110 5 726
spec 6065 1 6066
subst 903 1 5 726 1006
mp 104 6067 6068
mp 108 726 6069
intro 6070
mp 6056 6064 6071
intro 6072
gen 6073
gen 6074
mp 210 6055 6075
intro 6076
= 160 17
imp 6078 89
all 6079
imp 6080 89
spec 172 5 726
= 397 17
imp 6083 89
all 6084
imp 6085 89
imp 108 5201
imp 6086 6087
= 212 17
imp 6089 89
all 6090
imp 6091 89
imp 108 4254
imp 6092 6093
all 6094
spec 125 6 726
spec 6095 1 6096
spec 6088 5 6097
imp 902 89
imp 6099 5201
imp 121 6100
spec 198 5 726
spec 6101 1 6102
mp 108 6103 726
mp 191 6104 726
mp 195 6098 6105
mp 187 6106 726
mp 6081 6082 6107
intro 6108
dne 6109
intro 6110
intro 6111
gen 6112
gen 6113
mp 203 6077 6114
intro 6115
spec 181 1 726
mp 175 6117 726
= 212 112
imp 6119 89
all 6120
imp 6121 89
spec 6120 1 726
+ 211 5
= 6124 1
= 1 112
= 1 133
refl 135
law 6128
subst 6127 135 17 726 6129
refl 17
law 6131
subst 6126 17 135 6130 6132
= 6124 128
subst 5522 5 176 726 5652
+ 51 5505
+ 112 176
+ 127 6
= 1 6138
= 6138 1
+ 112 329
+ 51 5
+ 127 6142
= 6143 1
+ 51 113
+ 127 5
+ 51 6146
= 6147 329
= 128 5504
spec 15 112 726
spec 6149 1 6150
refl 6145
law 6152
subst 6148 113 5505 6151 6153
+ 127 329
+ 51 128
= 6155 6156
+ 213 8
+ 213 1
+ 5 6159
= 6158 6160
all 6161
spec 34 112 726
spec 6162 51 6163
spec 6157 1 6164
subst 6144 6145 6136 6154 6165
= 6138 128
= 6 1
+ 1 51
spec 15 1 726
spec 14 51 6170
+ 5 51
= 1 6172
= 6172 1
+ 1 0
s 6175
+ 5 0
s 6177
= 6178 176
add0 1
law 6180
refl 6176
law 6182
subst 6179 6175 1 6181 6183
addS 1 0
law 6185
subst 6174 6176 176 6184 6186
refl 6169
law 6188
subst 6173 6169 176 6187 6189
subst 6168 6169 329 6171 6190
refl 6137
law 6192
subst 6167 176 329 6191 6193
subst 6140 6141 6136 6166 6194
subst 6139 6137 6136 6195 6193
+ 51 112
+ 6197 1
+ 51 127
+ 6199 5
= 6200 1
+ 6199 1
= 6202 6156
+ 6142 1
+ 51 8
= 6204 6205
all 6206
spec 23 51 726
spec 6207 112 6208
spec 6203 1 6209
subst 6201 6145 6136 6154 6210
= 6124 13
= 211 1
+ 112 51
spec 6149 51 6150
+ 127 51
= 1 6216
= 6216 1
+ 112 0
s 6219
+ 127 0
s 6221
= 6222 176
add0 112
law 6224
refl 6220
law 6226
subst 6223 6219 112 6225 6227
addS 112 0
law 6229
subst 6218 6220 234 6228 6230
refl 6214
law 6232
subst 6217 6214 234 6231 6233
subst 6213 6214 6197 6215 6234
refl 397
law 6236
subst 6212 234 6197 6235 6237
subst 6125 6198 6136 6211 6238
subst 6125 6136 6137 6196 6239
subst 6134 176 5 6135 6240
subst 6125 135 17 6133 6241
mp 6083 6123 6242
intro 6243
mp 6122 726 6244
intro 6245
gen 6246
mp 179 6118 6247
intro 6248
dne 6249
mp 6086 726 6250
intro 6251
= 112 1
= 112 113
subst 903 1 0 726 1006
= 1 6219
+ 17 0
add0 17
law 6258
refl 6257
law 6260
subst 6256 6257 17 6259 6261
subst 6254 0 1 6255 6262
subst 6253 25 5 726 6263
mp 37 726 6264
intro 6265
dne 6266
mp 6086 726 6267
intro 6268
mp 175 6252 6269
intro 6270
dne 6271
mp 6086 726 6272
intro 6273
gen 6274
mp 107 726 6275
intro 6276
dne 6277
intro 6278
intro 6279
gen 6280
gen 6281
mp 199 6116 6282
intro 6283
imp 195 89
= 8 159
imp 6286 89
all 6287
imp 6288 89
imp 6285 6289
all 6290
imp 189 6291
all 6292
imp 97 89
= 8 0
imp 6295 89
all 6296
imp 6297 89
imp 6294 6298
all 6299
ind 189
mp 97 726 5327
intro 6302
dne 6303
intro 6304
gen 6305
mp 6300 6301 6306
= 25 234
imp 6308 89
all 6309
imp 6310 89
= 8 211
imp 6312 89
all 6313
imp 6314 89
spec 166 1 726
spec 165 17 6316
= 128 5
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
= 8 127
imp 6323 89
all 6324
imp 6325 89
imp 6322 6326
spec 6327 1 726
= 212 6
imp 6329 89
all 6330
imp 6331 89
imp 6321 6332
spec 166 17 726
spec 6333 1 6334
mp 121 6335 726
subst 4254 176 5 6135 6336
mp 6086 726 6337
intro 6338
mp 6059 6328 6339
mp 5526 6317 6340
subst 6315 176 5 6135 6341
mp 6311 726 6342
intro 6343
gen 6344
mp 179 6118 6345
intro 6346
dne 6347
mp 6289 726 6348
intro 6349
= 8 234
imp 6351 89
all 6352
imp 6353 89
spec 97 6 726
subst 6354 0 1 6255 6355
mp 6289 726 6356
intro 6357
mp 175 6350 6358
intro 6359
dne 6360
intro 6361
gen 6362
intro 6363
gen 6364
mp 6293 6307 6365
mp 190 6284 6366
intro 6367
= 176 0
imp 6369 89
= 6 176
imp 6371 89
all 6372
imp 6373 89
imp 6370 6374
imp 181 6375
all 6376
= 0 0
imp 6378 89
= 0 176
imp 6380 89
all 6381
imp 6382 89
imp 6379 6383
ind 181
refl 0
law 6386
mp 6378 726 6387
intro 6388
dne 6389
intro 6390
mp 6384 6385 6391
= 176 176
spec 6372 1 726
refl 176
law 6395
mp 6393 6394 6396
intro 6397
intro 6398
intro 6399
gen 6400
mp 6377 6392 6401
mp 182 6368 6402
intro 6403
nz 1
law 6405
+ 5 176
= 6407 6177
+ 1 6
= 6409 6175
= 6 0
imp 6410 6411
+ 1 159
= 6413 13
= 159 5
imp 6414 6415
all 6416
spec 46 176 726
spec 6417 0 6418
spec 6412 5 6419
+ 17 6
= 6421 1
+ 159 5
= 6423 1
= 1 6257
add0 5
law 6426
refl 6177
law 6428
subst 6425 6177 5 6427 6429
subst 6424 5 6177 6430 726
+ 51 13
= 1 6423
+ 51 17
+ 6434 5
= 6435 1
+ 51 18
= 6437 329
= 25 42
spec 15 5 726
spec 6439 1 6440
refl 6205
law 6442
subst 6438 8 13 6441 6443
+ 6434 1
+ 51 25
= 6445 6446
spec 6207 5 6208
spec 6447 1 6448
subst 6436 6205 6432 6444 6449
= 6423 13
spec 6439 51 6440
+ 17 51
= 1 6453
= 6453 1
s 6257
= 6456 176
refl 6178
law 6458
subst 6457 6177 5 6427 6459
addS 5 0
law 6461
subst 6455 6178 6 6460 6462
refl 6172
law 6464
subst 6454 6172 6 6463 6465
subst 5202 6172 6142 6452 6466
refl 7
law 6468
subst 6451 6 6142 6467 6469
subst 6424 6204 6432 6450 6470
subst 6433 7 6432 6471 6469
+ 5 329
+ 17 6142
= 6474 1
+ 17 329
= 6476 6446
+ 112 8
+ 5 113
= 6478 6479
all 6480
spec 34 5 726
spec 6481 51 6482
spec 6477 1 6483
subst 6475 6205 6432 6444 6484
= 6421 25
refl 6407
law 6487
subst 6486 176 329 6191 6488
subst 6422 6473 6432 6485 6489
subst 6422 6432 7 6472 6490
subst 6422 7 6177 6431 6491
mp 6408 6420 6492
mp 6369 6406 6493
mp 89 726 6494
intro 6495
gen 6496
mp 170 726 6497
intro 6498
dne 6499
intro 6500
gen 6501
mp 173 6404 6502
intro 6503
= 397 159
imp 6505 89
all 6506
imp 6507 89
spec 6506 1 726
+ 234 5
= 6510 176
= 1 135
refl 25
law 6513
subst 6512 25 5 726 6514
subst 5522 5 25 6515 5652
= 6510 1
+ 51 42
s 25
s 135
= 1 6520
= 6520 1
+ 42 51
+ 5 112
+ 6524 51
= 6525 1
+ 1 6434
= 6473 6205
spec 34 1 726
spec 33 51 6529
spec 6528 17 6530
+ 1 6453
+ 5 6214
= 6533 8
= 113 5505
spec 15 17 726
spec 6535 51 6536
refl 6532
law 6538
subst 6534 6453 6434 6537 6539
+ 6524 1
= 6541 6479
spec 23 1 726
spec 22 17 6543
spec 6542 51 6544
subst 6526 6532 6527 6540 6545
subst 6526 6527 6518 6531 6546
s 42
= 1 6525
+ 42 0
s 6550
+ 6524 0
s 6552
= 6553 176
add0 42
law 6555
refl 6551
law 6557
subst 6554 6550 42 6556 6558
addS 42 0
law 6560
subst 6526 6551 6548 6559 6561
refl 6523
law 6563
subst 6549 6523 6548 6562 6564
= 6520 176
spec 6535 1 6536
refl 6519
law 6568
subst 6566 25 42 6567 6569
subst 6522 6548 6523 6565 6570
subst 6522 6523 6518 6547 6571
subst 6521 6519 6518 6572 6569
+ 6197 5
= 6574 1
+ 51 135
= 6576 329
refl 6446
law 6578
subst 6577 25 42 6567 6579
= 6198 6145
spec 6207 17 6208
spec 6581 1 6582
subst 6575 6446 6518 6580 6583
= 6510 13
= 234 1
= 1 6214
= 6214 1
= 6220 176
refl 6456
law 6590
subst 6589 6257 17 6259 6591
addS 17 0
law 6593
subst 6588 6456 159 6592 6594
refl 6453
law 6596
subst 6587 6453 159 6595 6597
subst 6586 6453 6434 6537 6598
refl 160
law 6600
subst 6585 159 6434 6599 6601
subst 6517 6445 6518 6584 6602
subst 6517 6518 6519 6573 6603
subst 6511 25 5 6516 6604
mp 161 6509 6605
intro 6606
mp 6508 726 6607
intro 6608
gen 6609
mp 107 726 6610
intro 6611
dne 6612
intro 6613
gen 6614
gen 6615
mp 167 6504 6616
intro 6617
* 213 112
+ 6619 1
= 6620 146
imp 6621 89
all 6622
imp 6623 89
* 527 127
+ 6625 1
= 6626 6619
imp 6627 89
all 6628
imp 6629 89
* 5 112
* 127 1
+ 6631 6632
+ 6619 6633
= 6634 146
spec 6628 6633 726
* 17 127
+ 6637 64
+ 6625 6638
* 1 112
= 6639 6640
+ 213 5
+ 527 17
= 1 6643
refl 6642
law 6645
subst 6644 6642 127 726 6646
subst 1432 127 6642 6647 1434
* 6643 5
+ 6637 6649
+ 6625 6650
* 6643 1
= 6651 6652
= 1 6146
refl 113
law 6655
subst 6654 113 17 726 6656
subst 6126 17 113 6657 6132
= 6651 1
* 1 213
* 112 213
+ 6631 6661
+ 6660 6662
+ 64 6663
* 6642 113
* 6643 6146
= 1 6666
= 6666 1
+ 5 213
* 6669 5505
+ 17 527
+ 5 127
* 6671 6672
= 6673 1
+ 64 6631
+ 6660 6661
+ 6675 6676
* 5 17
+ 6678 6637
* 5 527
* 127 527
+ 6680 6681
+ 6679 6682
= 6683 1
+ 6631 6676
+ 64 6685
+ 6637 6682
+ 6678 6687
+ 6678 1
= 6688 6689
+ 6680 1
+ 6637 6691
+ 6637 1
+ 6680 6693
= 6692 6694
+ 6661 8
+ 6661 1
+ 5 6697
= 6696 6698
all 6699
spec 34 6631 726
spec 6700 6660 6701
spec 6695 6661 6702
refl 6686
law 6704
subst 6690 6685 6663 6703 6705
+ 6679 1
+ 6678 6693
= 6707 6708
* 17 112
+ 6710 5
+ 6711 1
+ 6710 8
= 6712 6713
all 6714
spec 23 64 726
spec 6715 6631 6716
spec 6709 6676 6717
subst 6684 6686 6664 6706 6718
* 5 5505
* 213 5505
+ 6720 6721
* 17 6672
* 527 6672
+ 6723 6724
= 6725 1
+ 6675 6721
+ 6679 6724
= 6728 6707
= 6724 1
* 213 1
+ 6731 6619
* 527 5
+ 6733 6625
= 6734 1
+ 6660 6619
+ 6680 6625
= 6737 6691
* 527 1
* 1 527
= 6739 6740
spec 66 213 726
spec 6741 112 6742
refl 6736
law 6744
subst 6738 6619 6661 6743 6745
+ 1 6625
= 6734 6747
spec 6741 1 6742
refl 6732
law 6750
subst 6748 6731 6660 6749 6751
subst 6735 6736 6676 6746 6752
* 527 8
+ 6733 6739
= 6754 6755
* 373 8
* 373 5
* 373 1
+ 6758 6759
= 6757 6760
all 6761
spec 74 213 726
spec 6762 1 6763
spec 6756 112 6764
subst 6730 6732 6676 6753 6765
refl 6727
law 6767
subst 6729 6721 6676 6766 6768
+ 1 6724
= 6725 6770
= 6723 1
+ 59 6631
+ 69 6637
+ 1 6637
= 6774 6775
* 1 17
= 70 6777
spec 66 5 726
spec 6778 1 6779
refl 6773
law 6781
subst 6776 59 64 6780 6782
* 112 8
* 112 1
+ 148 6785
= 6784 6786
all 6787
spec 74 5 726
spec 6788 1 6789
spec 72 112 6790
subst 6772 6773 6675 6783 6791
refl 6722
law 6793
subst 6771 6720 6675 6792 6794
subst 6726 6727 6677 6769 6795
* 6671 1
+ 70 6739
= 6797 6798
* 135 1
+ 6785 59
= 6800 6801
all 6802
spec 80 5 726
spec 6803 213 6804
spec 6799 5505 6805
subst 6674 6722 6677 6796 6806
subst 6674 6677 6664 6719 6807
* 6669 113
* 6671 6146
= 6810 6797
refl 6809
law 6812
subst 6811 113 5505 6151 6813
* 1 6146
= 6666 6815
+ 527 1
+ 1 527
= 6817 6818
spec 15 213 726
spec 6819 5 6820
refl 6665
law 6822
subst 6816 6642 6669 6821 6823
subst 6668 6809 6670 6814 6824
subst 6668 6670 6664 6808 6825
subst 6667 6665 6664 6826 6823
+ 6660 6631
+ 64 6828
+ 6661 6829
+ 6680 6637
+ 6678 6831
+ 6681 6832
= 6833 1
+ 6661 6828
+ 64 6835
+ 6681 6831
+ 6678 6837
= 6838 6689
= 6837 1
+ 6661 6631
+ 6660 6841
+ 6681 6637
+ 6680 6843
= 6844 6691
+ 6681 1
+ 1 6681
= 6846 6847
spec 15 6661 726
spec 6848 6631 6849
refl 6842
law 6851
subst 6845 6841 6662 6850 6852
+ 6681 6691
+ 6680 6846
= 6854 6855
* 213 373
+ 6857 8
+ 6857 1
+ 5 6859
= 6858 6860
all 6861
spec 34 6661 726
spec 6862 6660 6863
spec 6856 6631 6864
subst 6840 6842 6663 6853 6865
refl 6836
law 6867
subst 6839 6835 6663 6866 6868
+ 6681 6689
+ 6678 6846
= 6870 6871
spec 6862 64 6863
spec 6872 6828 6873
subst 6834 6836 6664 6869 6874
* 6642 1
+ 6631 6876
+ 6661 6877
+ 6681 6650
= 6879 6846
= 6650 1
+ 64 6660
+ 6631 6882
+ 6678 6680
+ 6637 6884
= 6885 1
+ 6631 6660
+ 64 6887
+ 6637 6680
+ 6678 6889
= 6890 6689
= 6693 6775
spec 15 6631 726
spec 6892 6660 6893
refl 6888
law 6895
subst 6891 6887 6828 6894 6896
+ 6637 6689
= 6898 6708
spec 6700 64 6701
spec 6899 6660 6900
subst 6886 6888 6829 6897 6901
= 6650 6693
= 6649 1
* 6669 1
* 6671 5
= 6906 1
+ 59 6731
+ 69 6733
= 6909 1
+ 64 6731
+ 6678 6733
= 6912 6689
refl 6911
law 6914
subst 6913 6731 6660 6749 6915
+ 1 6733
= 6909 6917
refl 6908
law 6919
subst 6918 59 64 6780 6920
subst 6910 6911 6882 6916 6921
spec 6799 1 6805
subst 6907 6908 6882 6922 6923
= 6649 64
refl 6876
law 6926
subst 6925 6642 6669 6821 6927
subst 6904 6905 6882 6924 6928
refl 6877
law 6930
subst 6903 6876 6882 6929 6931
subst 6881 6883 6829 6902 6932
refl 6878
law 6934
subst 6880 6877 6829 6933 6935
+ 1 6650
= 6651 6937
+ 6619 6877
refl 6939
law 6940
subst 6938 6619 6661 6743 6941
subst 6659 6878 6830 6936 6942
subst 6659 6830 6664 6875 6943
subst 6659 6664 6665 6827 6944
subst 6653 113 17 6658 6945
subst 6641 6642 127 6648 6946
mp 6635 6636 6947
intro 6948
mp 6630 726 6949
intro 6950
gen 6951
mp 116 726 6952
intro 6953
dne 6954
mp 6624 726 6955
intro 6956
gen 6957
mp 131 726 6958
intro 6959
dne 6960
intro 6961
intro 6962
gen 6963
gen 6964
gen 6965
gen 6966
mp 158 6618 6967
intro 6968
+ 213 112
+ 6970 1
= 6971 133
imp 6972 89
all 6973
imp 6974 89
+ 527 127
+ 6976 1
= 6977 6970
imp 6978 89
all 6979
imp 6980 89
+ 6970 8
= 6982 133
spec 6979 8 726
+ 6976 18
= 6985 5505
+ 6643 1
= 6985 6987
= 6985 1
+ 112 213
+ 5 6990
+ 1 6991
+ 6642 113
+ 6643 6146
= 1 6994
= 6994 1
+ 6669 5505
+ 6671 6672
= 6998 1
+ 1 6990
+ 5 7000
spec 6481 1 6482
spec 32 6990 7002
+ 213 5505
+ 5 7004
+ 527 6672
+ 17 7006
= 7007 25
= 7006 1
+ 1 6970
+ 5 6976
= 7011 8
spec 6819 112 6820
refl 7010
law 7014
subst 7012 6970 6990 7013 7015
+ 527 8
+ 5 6817
= 7017 7018
+ 373 8
+ 373 1
+ 5 7021
= 7020 7022
all 7023
spec 34 213 726
spec 7024 1 7025
spec 7019 112 7026
subst 7009 7010 7000 7016 7027
refl 7005
law 7029
subst 7008 7004 7000 7028 7030
+ 6671 1
+ 17 6817
= 7032 7033
+ 135 1
= 7035 6478
all 7036
spec 23 5 726
spec 7037 213 7038
spec 7034 5505 7039
subst 6999 7005 7001 7031 7040
subst 6999 7001 6992 7003 7041
+ 6669 113
+ 6671 6146
= 7044 7032
refl 7043
law 7046
subst 7045 113 5505 6151 7047
+ 1 6146
= 6994 7049
refl 6993
law 7051
subst 7050 6642 6669 6821 7052
subst 6996 7043 6997 7048 7053
subst 6996 6997 6992 7042 7054
subst 6995 6993 6992 7055 7052
+ 6990 13
+ 127 527
+ 5 17
+ 7058 7059
= 7060 1
+ 1 6669
+ 112 7062
+ 5 6671
+ 127 7064
= 7065 1
+ 112 6669
+ 1 7067
+ 127 6671
+ 5 7069
= 7070 8
+ 127 25
+ 17 128
= 7072 7073
spec 6162 5 6163
spec 7074 213 7075
refl 7068
law 7077
subst 7071 7067 6991 7076 7078
+ 127 8
+ 5 128
= 7080 7081
spec 6162 1 6163
spec 7082 6669 7083
subst 7066 7068 6992 7079 7084
+ 213 13
+ 112 7086
+ 527 7059
+ 127 7088
= 7089 128
= 7088 1
+ 1 6642
+ 5 6643
= 7093 8
refl 7092
law 7095
subst 7094 6642 6669 6821 7096
spec 7019 5 7026
subst 7091 7092 7062 7097 7098
refl 7087
law 7100
subst 7090 7086 7062 7099 7101
+ 7058 1
+ 127 6817
= 7103 7104
+ 6642 1
= 7106 6158
all 7107
spec 23 112 726
spec 7108 213 7109
spec 7105 13 7110
subst 7061 7087 7063 7102 7111
subst 7061 7063 6992 7085 7112
+ 6990 8
+ 7058 18
= 7115 7103
refl 7114
law 7117
subst 7116 8 13 6441 7118
+ 1 18
= 6985 7120
refl 6982
law 7122
subst 7121 6970 6990 7013 7123
subst 6989 7114 7057 7119 7124
subst 6989 7057 6992 7113 7125
subst 6989 6992 6993 7056 7126
subst 6988 113 17 6658 7127
subst 6986 6642 127 6648 7128
mp 6983 6984 7129
intro 7130
mp 6981 726 7131
intro 7132
gen 7133
mp 116 726 7134
intro 7135
dne 7136
mp 6975 726 7137
intro 7138
gen 7139
mp 131 726 7140
intro 7141
dne 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
gen 7148
mp 145 6969 7149
intro 7150
= 128 17
imp 7152 89
all 7153
imp 7154 89
= 6159 112
imp 7156 89
all 7157
imp 7158 89
= 7080 17
spec 7157 8 726
+ 213 18
= 7162 1
= 7162 13
= 1 127
+ 213 17
= 1 7166
refl 6146
law 7168
subst 7167 6146 112 726 7169
refl 112
law 7171
subst 7165 112 6146 7170 7172
+ 1 6672
+ 6146 1
+ 7166 5
= 1 7176
= 7176 1
+ 6672 1
+ 17 213
+ 7180 5
= 7181 1
+ 5 5504
spec 32 127 7002
+ 17 6642
= 7185 25
= 6159 5508
spec 15 127 726
spec 7187 1 7188
refl 7081
law 7190
subst 7186 128 5504 7189 7191
+ 7180 1
+ 17 6159
= 7193 7194
spec 7037 127 7038
spec 7195 1 7196
subst 7182 7081 7183 7192 7197
subst 7182 7183 7174 7184 7198
= 7176 13
spec 7187 5 7188
refl 7175
law 7202
subst 7200 6146 6672 7201 7203
subst 7178 7179 7174 7199 7204
subst 7177 7175 7174 7205 7203
+ 127 13
+ 213 7059
= 7208 1
+ 5 7166
= 7210 8
refl 7049
law 7212
subst 7211 6146 6672 7201 7213
all 7019
spec 34 127 726
spec 7215 1 7216
spec 6161 5 7217
subst 7209 7049 7174 7214 7218
= 7162 6159
refl 7080
law 7221
subst 7220 8 13 6441 7222
subst 7163 7207 7174 7219 7223
subst 7163 7174 7175 7206 7224
subst 7164 6146 112 7173 7225
subst 7163 113 17 6658 7226
mp 7160 7161 7227
intro 7228
mp 7159 726 7229
intro 7230
gen 7231
mp 116 726 7232
intro 7233
dne 7234
mp 7155 726 7235
intro 7236
gen 7237
mp 116 726 7238
intro 7239
dne 7240
intro 7241
intro 7242
gen 7243
gen 7244
gen 7245
mp 126 7151 7246
intro 7247
= 6177 1
spec 106 0 726
= 6257 1
subst 7251 5 1 726 6427
mp 7249 7250 7252
intro 7253
intro 7254
gen 7255
gen 7256
mp 111 7248 7257
intro 7258
= 6169 176
spec 100 51 726
= 1 6
subst 7262 176 329 6191 6396
subst 6174 329 176 7263 6171
mp 7260 7261 7264
intro 7265
gen 7266
mp 103 7259 7267
intro 7268
spec 95 1 726
spec 3 1 726
mp 3 7270 7271
intro 7272
gen 7273
mp 98 7269 7274
intro 7275
= 6175 1
spec 90 0 726
mp 7277 7278 6181
intro 7279
gen 7280
mp 93 7276 7281
intro 7282
* 69 176
* 5 176
* 17 7285
= 7284 7286
imp 84 7287
all 7288
* 59 0
* 1 0
* 5 7291
= 7290 7292
ind 84
* 69 0
= 7295 1
= 0 1
* 5 0
* 17 0
= 7299 70
= 1 7298
mul0 1
law 7302
refl 7291
law 7304
subst 7301 7291 0 7303 7305
refl 7298
law 7307
subst 7300 0 7291 7306 7308
= 1 7299
mul0 5
law 7311
subst 7310 7298 0 7312 7308
subst 7297 7298 7292 7309 7313
mul0 59
law 7315
subst 7296 0 7292 7314 7316
mp 7293 7294 7317
* 112 17
* 7319 6
= 7320 1
+ 82 69
* 7319 5
+ 7323 7319
= 7324 1
+ 83 69
* 112 69
+ 7327 7319
= 7328 1
+ 59 5
* 17 7330
+ 69 17
* 112 7332
= 7333 6785
* 17 6
= 1 7335
mulS 5 1
law 7337
refl 7285
law 7339
subst 7336 7285 7330 7338 7340
refl 7331
law 7342
subst 7334 7330 7285 7341 7343
= 1 7333
+ 69 1
* 112 7346
+ 7327 6785
= 7347 7348
* 127 8
* 127 5
+ 7351 6632
= 7350 7352
all 7353
spec 74 17 726
spec 7354 59 7355
spec 7349 5 7356
subst 7345 7331 7326 7357 7343
subst 7329 7331 7286 7344 7358
+ 1 7319
= 7324 7360
refl 7322
law 7362
subst 7361 82 83 726 7363
subst 7325 7326 7286 7359 7364
mulS 69 1
law 7366
subst 7321 7322 7286 7365 7367
intro 7368
gen 7369
mp 7289 7318 7370
gen 7371
gen 7372
mp 87 7283 7373
intro 7374
+ 112 17
* 7376 5
= 7377 1
* 1 18
* 5 7376
= 7380 1
+ 6777 64
+ 6631 6678
= 7383 1
+ 70 64
+ 148 6678
+ 148 1
= 7386 7387
spec 66 1 726
spec 65 5 7389
refl 7385
law 7391
subst 7388 64 59 7390 7392
+ 1 6678
= 7383 7394
spec 65 17 7389
refl 7382
law 7397
subst 7395 6777 70 7396 7398
subst 7384 7385 77 7393 7399
* 5 113
+ 6631 59
= 7401 7402
spec 74 1 726
spec 73 17 7404
spec 7403 5 7405
subst 7381 7382 77 7400 7406
* 7376 1
* 1 7376
= 7408 7409
spec 66 18 726
spec 7410 1 7411
subst 7378 7379 77 7407 7412
gen 7413
gen 7414
gen 7415
mp 81 7375 7416
intro 7417
* 17 6407
* 17 176
+ 69 7420
= 7419 7421
imp 72 7422
all 7423
* 5 6175
+ 59 7298
= 7425 7426
ind 72
* 17 6177
= 7429 1
= 69 1
+ 59 0
+ 69 0
= 7433 7346
refl 7432
law 7435
subst 7434 0 7298 7313 7436
= 1 7433
add0 59
law 7439
subst 7438 7432 59 7440 7436
subst 7431 7432 7426 7437 7441
= 7429 70
refl 7425
law 7444
subst 7443 6175 1 6181 7445
subst 7430 59 7426 7442 7446
mp 7427 7428 7447
* 112 6421
= 7449 1
* 17 9
s 18
* 112 7452
= 7453 1
+ 68 17
* 112 18
+ 7456 112
= 7457 1
+ 71 17
+ 7319 148
+ 7460 112
= 7461 1
+ 70 17
+ 69 7463
+ 148 112
+ 7319 7465
+ 7319 1
= 7466 7467
* 112 6
= 1 7469
mulS 17 1
law 7471
refl 7420
law 7473
subst 7470 7420 7463 7472 7474
refl 7464
law 7476
subst 7468 7463 7420 7475 7477
+ 7460 1
+ 7319 7387
= 7479 7480
* 127 112
+ 7482 5
+ 7483 1
+ 7482 8
= 7484 7485
all 7486
spec 23 69 726
spec 7487 70 7488
spec 7481 17 7489
subst 7462 7464 7421 7478 7490
= 7457 5505
refl 7455
law 7493
subst 7492 68 71 726 7494
subst 7458 7459 7421 7491 7495
mulS 17 8
law 7497
subst 7454 7455 7421 7496 7498
= 7449 6785
addS 5 1
law 7501
refl 7419
law 7503
subst 7500 6407 9 7502 7504
subst 7450 7451 7421 7499 7505
intro 7506
gen 7507
mp 7424 7448 7508
gen 7509
gen 7510
mp 75 7418 7511
intro 7512
= 7285 4961
imp 65 7514
all 7515
= 7291 48
ind 65
= 7298 1
* 0 5
= 1 7520
spec 49 1 726
refl 48
law 7523
subst 7521 48 0 7522 7524
subst 7519 0 48 7525 7303
mp 7517 7518 7526
= 7335 1
= 7332 1
+ 64 5
* 6 17
= 1 7531
spec 62 1 726
spec 61 5 7533
refl 4961
law 7535
subst 7532 4961 7530 7534 7536
= 7332 42
refl 7330
law 7539
subst 7538 59 64 726 7540
subst 7529 7530 4961 7537 7541
subst 7528 7330 4961 7542 7338
intro 7543
gen 7544
mp 7516 7527 7545
gen 7546
mp 67 7513 7547
intro 7548
* 6 176
+ 7285 176
= 7550 7551
imp 61 7552
all 7553
+ 7291 0
= 5121 7555
ind 61
= 5125 1
+ 7298 0
= 1 7559
add0 7291
law 7561
refl 7555
law 7563
subst 7560 7555 7291 7562 7564
subst 7297 7291 7555 7565 7306
subst 7558 0 7555 7566 5129
mp 7556 7557 7567
* 159 6
= 7569 1
* 159 5
+ 7571 159
= 7572 1
+ 60 6
+ 69 5
+ 7575 159
= 7576 1
+ 60 5
s 7578
+ 7575 17
s 7580
= 7581 1
+ 7330 1
s 7583
+ 7332 5
s 7585
= 7586 1
+ 7330 176
+ 7332 6
= 7589 6409
refl 7588
law 7591
subst 7590 7330 7285 7341 7592
= 1 7589
addS 7330 1
law 7595
subst 7594 7588 7584 7596 7592
subst 7587 7588 7551 7593 7597
= 7581 176
+ 7575 1
+ 7346 5
= 7600 7601
+ 7319 5
+ 7603 1
+ 7467 5
= 7604 7605
all 7606
spec 29 59 726
spec 7607 1 7608
spec 7602 5 7609
refl 7579
law 7611
subst 7599 7578 7583 7610 7612
subst 7582 7584 7551 7598 7613
addS 60 5
law 7615
subst 7577 7579 7551 7614 7616
= 7572 6413
subst 7618 58 60 726 5278
subst 7573 7574 7551 7617 7619
mulS 6 1
law 7621
subst 7570 5276 7551 7620 7622
intro 7623
gen 7624
mp 7554 7568 7625
gen 7626
mp 63 7549 7627
intro 7628
* 51 176
= 7630 176
imp 56 7631
all 7632
* 51 0
= 7634 0
ind 56
mul0 51
law 7637
mp 7635 7636 7638
* 51 6
= 7640 1
+ 55 51
* 51 5
+ 7643 51
= 7644 1
+ 55 0
s 7646
+ 7643 0
s 7648
= 7649 1
s 55
s 7643
= 7652 176
refl 7651
law 7654
subst 7653 55 1 726 7655
= 7649 176
add0 55
law 7658
refl 7647
law 7660
subst 7657 7646 55 7659 7661
subst 7650 7651 176 7656 7662
addS 55 0
law 7664
subst 7645 7647 176 7663 7665
mulS 51 1
law 7667
subst 7641 7642 176 7666 7668
intro 7669
gen 7670
mp 7633 7639 7671
mp 57 7629 7672
intro 7673
* 5 51
= 7675 1
+ 7291 1
+ 7298 5
= 7678 1
= 7678 13
refl 7677
law 7681
subst 7680 7291 0 7303 7682
subst 7679 2 1 7271 7683
mulS 1 0
law 7685
subst 7676 7677 1 7684 7686
gen 7687
mp 54 7674 7688
intro 7689
* 0 176
= 7691 0
imp 49 7692
all 7693
* 0 0
= 7695 0
ind 49
mul0 0
law 7698
mp 7696 7697 7699
* 0 6
= 7701 1
+ 48 0
+ 7520 0
= 7704 1
add0 48
law 7706
subst 7705 48 0 726 7707
mulS 0 1
law 7709
subst 7702 7703 0 7708 7710
intro 7711
gen 7712
mp 7694 7700 7713
mp 50 7690 7714
intro 7715
= 113 25
imp 7717 1307
= 128 8
= 127 5
imp 7719 7720
all 7721
spec 40 17 726
spec 7722 5 7723
spec 7718 1 7724
= 135 1
= 6524 1
spec 14 5 6170
subst 7727 13 8 7728 726
subst 7726 42 8 7729 6567
mp 36 7725 7730
intro 7731
gen 7732
gen 7733
gen 7734
mp 47 7716 7735
intro 7736
+ 17 176
= 7738 6407
imp 7739 37
imp 38 7740
all 7741
= 6177 6175
imp 7743 104
ind 38
subst 7251 6175 1 6181 726
subst 902 6177 1 7746 6430
intro 7747
mp 7744 7745 7748
= 6519 9
inj 25 8
law 7751
+ 112 6
= 7753 1
subst 7754 6407 9 7502 726
= 1 7753
addS 17 1
law 7757
refl 7738
law 7759
subst 7756 7738 6519 7758 7760
subst 6522 7738 9 7755 7761
mp 7750 7752 7762
mp 36 726 7763
intro 7764
intro 7765
gen 7766
mp 7742 7749 7767
gen 7768
gen 7769
mp 41 7737 7770
intro 7771
+ 112 18
= 7773 1
+ 7376 5
= 7775 1
+ 7059 1
+ 17 112
+ 7778 1
+ 17 113
= 7779 7780
spec 7037 17 7038
spec 7781 1 7782
= 7775 13
spec 6535 5 6536
refl 19
law 7786
subst 7784 18 7059 7785 7787
subst 7776 7777 31 7783 7788
= 1 7775
+ 7376 1
+ 112 25
= 7791 7792
= 7175 7080
all 7794
spec 23 17 726
spec 7795 5 7796
spec 7793 1 7797
subst 7790 19 20 7798 7787
subst 7774 19 31 7789 7799
gen 7800
gen 7801
gen 7802
mp 35 7772 7803
intro 7804
+ 17 13
+ 135 17
= 1 7807
spec 7795 1 7796
spec 7036 5 7809
refl 26
law 7811
subst 7808 26 7806 7810 7812
= 7773 113
refl 20
law 7815
subst 7814 8 13 6441 7816
subst 7774 7806 26 7813 7817
subst 7776 20 26 7818 7798
gen 7819
gen 7820
gen 7821
mp 30 7805 7822
intro 7823
+ 18 176
+ 17 6407
= 7825 7826
imp 21 7827
all 7828
+ 8 0
+ 5 6175
= 7830 7831
ind 21
+ 18 0
= 7834 1
= 18 25
= 1 6177
refl 6175
law 7838
subst 7837 6175 1 6181 7839
refl 8
law 7841
subst 7836 1 6175 7840 7842
add0 8
law 7844
subst 7835 8 7831 7843 7845
mp 7832 7833 7846
+ 7376 6
= 7848 1
s 19
s 7775
= 7851 1
s 20
s 7773
= 7854 1
+ 17 9
+ 112 7452
= 7857 113
= 1 6421
subst 7859 6407 9 7502 6488
refl 7856
law 7861
subst 7858 9 6407 7860 7862
= 1 7857
addS 17 8
law 7865
subst 7864 7856 7853 7866 7862
subst 7855 7856 7826 7863 7867
= 7851 176
refl 7850
law 7870
subst 7869 19 20 726 7871
subst 7852 7853 7826 7868 7872
addS 18 1
law 7874
subst 7849 7850 7826 7873 7875
intro 7876
gen 7877
mp 7829 7847 7878
gen 7879
gen 7880
mp 24 7824 7881
intro 7882
+ 176 5
= 6407 7884
imp 14 7885
all 7886
= 6175 2
ind 14
+ 0 5
= 1 7890
refl 2
law 7892
subst 7891 2 1 7271 7893
subst 7249 1 2 7894 6181
mp 7888 7889 7895
= 7452 1
s 13
+ 6 17
= 1 7899
spec 11 1 726
spec 10 5 7901
refl 7884
law 7903
subst 7900 7884 7898 7902 7904
= 7452 176
refl 9
law 7907
subst 7906 8 13 726 7908
subst 7897 7898 7884 7905 7909
subst 6422 9 7884 7910 7502
intro 7911
gen 7912
mp 7887 7896 7913
gen 7914
mp 16 7883 7915
intro 7916
+ 6 176
s 6407
= 7918 7919
imp 10 7920
all 7921
+ 176 0
= 7923 6176
ind 10
+ 6 0
= 7926 1
subst 6371 1 6175 7840 6396
add0 176
law 7929
subst 7927 176 6176 7928 7930
mp 7924 7925 7931
+ 159 6
= 7933 1
s 7
s 6423
= 7936 1
s 9
s 7452
= 7939 176
refl 7938
law 7941
subst 7940 9 6407 7860 7942
= 7936 176
refl 7935
law 7945
subst 7944 7 9 726 7946
subst 7937 7938 7919 7943 7947
addS 6 1
law 7949
subst 7934 7935 7919 7948 7950
intro 7951
gen 7952
mp 7922 7932 7953
gen 7954
mp 12 7917 7955
intro 7956
+ 0 176
= 7958 176
imp 3 7959
all 7960
+ 0 0
= 7962 0
ind 3
add0 0
law 7965
mp 7963 7964 7966
+ 0 6
= 7968 1
s 2
s 7890
= 7971 176
refl 7970
law 7973
subst 7972 2 1 726 7974
addS 0 1
law 7976
subst 7969 7970 176 7975 7977
intro 7978
gen 7979
mp 7961 7967 7980
mp 4 7957 7981"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n0) → False)) → False) → ((n11 = ((n0 * n10) + n9)) → False)) → False))))))))) → False)) → False) → False)) → False))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) → False)) → False) → (((∀ n16 : Nat, ((n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n0) → False)) → False) → ((n15 = ((n0 * n14) + n13)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)) → False)) → False) → False)) → False) → (n13 = n14))))))) → (n10 = n11))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n6)))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n0)) ∧ (n11 = ((n0 * n10) + n9))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n1) * n7))) + n10)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ n12) * n7))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n7)))) ∧ (∃ n16 : Nat, (n6 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n7))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n1) * n9))) + n11)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n12) * n9))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n0)) ∧ (n15 = ((n0 * n14) + n13))))))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n12) * n5))) + n14)))) → (n13 = n14))))))) → (n10 = n11))))))))))))))))) :=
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
