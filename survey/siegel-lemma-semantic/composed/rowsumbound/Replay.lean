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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n11
= 12 13
imp 14 6
all 15
imp 16 6
v n2
s 18
+ 19 2
* 0 13
+ 21 10
s 22
v n14
* 23 24
s 25
= 20 26
imp 27 6
all 28
imp 29 6
v n15
* 2 26
+ 32 18
= 31 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 30 38
imp 39 6
v n1
s 41
+ 42 2
v n12
* 23 44
s 45
= 43 46
imp 47 6
all 48
imp 49 6
v n13
* 2 46
+ 52 41
= 51 53
imp 54 6
all 55
imp 56 6
imp 57 6
imp 50 58
imp 59 6
+ 18 41
+ 61 2
v n5
= 62 63
imp 64 6
all 65
imp 66 6
* 41 2
z
= 68 69
imp 70 6
imp 67 71
imp 72 6
imp 60 73
imp 40 74
imp 17 75
imp 9 76
all 77
all 78
all 79
all 80
s 4
+ 82 2
= 83 18
imp 84 6
all 85
imp 86 6
v n9
= 20 88
imp 89 6
all 90
imp 91 6
* 19 4
s 93
= 43 94
imp 95 6
all 96
imp 97 6
v n7
* 2 94
+ 100 41
= 99 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 98 106
imp 107 6
s 63
= 43 109
imp 110 6
all 111
imp 112 6
imp 108 113
imp 92 114
all 115
all 116
+ 18 2
= 118 88
imp 119 6
all 120
imp 121 6
s 69
+ 123 2
* 123 41
s 125
= 124 126
imp 127 6
all 128
imp 129 6
* 2 126
+ 131 69
= 18 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 130 137
imp 138 6
* 1 41
s 140
= 12 141
imp 142 6
all 143
imp 144 6
* 2 141
+ 146 10
= 18 147
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
= 43 63
imp 155 6
all 156
imp 157 6
* 11 0
s 159
= 20 160
imp 161 6
all 162
imp 163 6
* 2 160
+ 165 18
= 63 166
imp 167 6
all 168
imp 169 6
imp 170 6
imp 164 171
imp 172 6
v n17
v n18
* 174 175
+ 176 99
s 177
v n21
* 178 179
s 180
= 3 181
imp 182 6
all 183
imp 184 6
v n22
* 2 181
+ 187 0
= 186 188
imp 189 6
all 190
imp 191 6
imp 192 6
imp 185 193
imp 194 6
v n19
* 178 196
s 197
= 12 198
imp 199 6
all 200
imp 201 6
v n20
* 2 198
+ 204 10
= 203 205
imp 206 6
all 207
imp 208 6
imp 209 6
imp 202 210
imp 211 6
s 99
* 213 31
s 214
= 20 215
imp 216 6
all 217
imp 218 6
v n16
* 2 215
+ 221 18
= 220 222
imp 223 6
all 224
imp 225 6
imp 226 6
imp 219 227
imp 228 6
= 118 24
imp 230 6
all 231
imp 232 6
+ 41 2
= 234 51
imp 233 235
+ 24 2
= 237 18
imp 238 6
all 239
imp 240 6
= 2 69
imp 241 242
imp 243 6
imp 236 244
imp 245 6
* 10 41
* 18 2
+ 247 248
= 0 249
imp 250 6
imp 246 251
imp 252 6
imp 253 6
imp 229 254
imp 255 6
imp 256 6
imp 212 257
imp 258 6
imp 259 6
imp 195 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 265 6
all 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
s 61
+ 275 2
s 11
* 277 0
s 278
= 276 279
imp 280 6
all 281
imp 282 6
* 2 279
+ 284 61
= 63 285
imp 286 6
all 287
imp 288 6
imp 289 6
imp 283 290
imp 291 6
imp 292 6
imp 274 293
imp 294 6
imp 295 6
imp 173 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 158 304
all 305
imp 306 6
imp 154 307
imp 308 6
imp 309 6
imp 139 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 6
all 316
imp 317 6
* 10 63
* 18 319
= 234 320
imp 321 6
all 322
imp 323 6
imp 318 324
imp 122 325
all 326
all 327
imp 117 328
imp 87 329
imp 81 330
all 331
all 332
all 333
all 334
all 335
all 336
all 337
all 338
all 339
all 340
all 341"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 1 0
imp 174 80
s 1
= 5 176
imp 177 80
all 178
imp 179 80
imp 175 180
all 181
imp 99 80
= 8 17
imp 184 80
all 185
imp 186 80
imp 183 187
all 188
all 189
imp 95 80
= 160 5
imp 192 80
all 193
imp 194 80
imp 191 195
imp 99 196
all 197
all 198
imp 187 95
imp 99 200
all 201
all 202
= 7 17
imp 204 80
all 205
imp 206 80
imp 183 207
all 208
all 209
s 118
+ 211 1
v n5
s 213
= 212 214
imp 215 80
all 216
imp 217 80
* 211 5
+ 219 103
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
s 103
= 160 234
imp 235 80
all 236
imp 237 80
* 234 1
+ 239 17
= 240 118
imp 241 80
all 242
imp 243 80
imp 244 80
imp 238 245
imp 246 80
= 7 234
imp 248 80
all 249
imp 250 80
+ 239 5
= 252 118
imp 253 80
all 254
imp 255 80
imp 256 80
imp 251 257
imp 258 80
imp 259 95
imp 247 260
all 261
all 262
all 263
all 264
* 159 103
s 266
= 7 267
imp 268 80
all 269
imp 270 80
* 1 267
+ 272 5
= 118 273
imp 274 80
all 275
imp 276 80
imp 277 80
imp 271 278
imp 279 80
* 267 1
+ 281 5
= 282 118
imp 283 80
all 284
imp 285 80
imp 286 80
imp 271 287
imp 288 80
imp 280 289
all 290
all 291
all 292
all 293
* 234 118
s 295
= 160 296
imp 297 80
all 298
imp 299 80
* 1 296
+ 301 17
= 213 302
imp 303 80
all 304
imp 305 80
imp 306 80
imp 300 307
imp 308 80
= 7 296
imp 310 80
all 311
imp 312 80
+ 301 5
= 213 314
imp 315 80
all 316
imp 317 80
imp 318 80
imp 313 319
imp 320 80
imp 321 95
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 80
all 333
imp 334 80
* 1 331
+ 336 0
= 17 337
imp 338 80
all 339
imp 340 80
imp 341 80
imp 335 342
imp 343 80
+ 234 1
= 345 331
imp 346 80
all 347
imp 348 80
+ 336 103
= 17 350
imp 351 80
all 352
imp 353 80
imp 354 80
imp 349 355
imp 356 80
= 7 0
imp 358 80
all 359
imp 360 80
v n14
v n15
* 362 363
v n7
+ 364 365
s 366
v n18
* 367 368
s 369
= 212 370
imp 371 80
all 372
imp 373 80
v n19
* 1 370
+ 376 118
= 375 377
imp 378 80
all 379
imp 380 80
imp 381 80
imp 374 382
imp 383 80
v n16
* 367 385
s 386
= 345 387
imp 388 80
all 389
imp 390 80
v n17
* 1 387
+ 393 103
= 392 394
imp 395 80
all 396
imp 397 80
imp 398 80
imp 391 399
imp 400 80
s 365
v n12
* 402 403
s 404
= 160 405
imp 406 80
all 407
imp 408 80
v n13
* 1 405
+ 411 17
= 410 412
imp 413 80
all 414
imp 415 80
imp 416 80
imp 409 417
imp 418 80
v n11
= 25 420
imp 421 80
all 422
imp 423 80
v n10
= 8 425
imp 424 426
+ 420 1
= 428 17
imp 429 80
all 430
imp 431 80
imp 432 174
imp 433 80
imp 427 434
imp 435 80
+ 139 67
= 118 437
imp 438 80
imp 436 439
imp 440 80
imp 441 80
imp 419 442
imp 443 80
imp 444 80
imp 401 445
imp 446 80
imp 447 80
imp 384 448
imp 449 80
imp 450 80
all 451
imp 452 80
imp 453 80
all 454
imp 455 80
imp 456 80
all 457
imp 458 80
imp 459 80
all 460
imp 461 80
s 18
+ 463 1
s 234
* 465 118
s 466
= 464 467
imp 468 80
all 469
imp 470 80
* 1 467
+ 472 18
= 213 473
imp 474 80
all 475
imp 476 80
imp 477 80
imp 471 478
imp 479 80
imp 480 80
imp 462 481
imp 482 80
imp 483 80
imp 309 484
imp 485 80
imp 486 80
all 487
imp 488 80
imp 489 80
all 490
imp 491 80
imp 361 492
all 493
imp 494 80
imp 357 495
imp 496 80
imp 497 80
imp 344 498
imp 499 80
imp 500 80
all 501
imp 502 80
imp 503 80
all 504
imp 505 80
imp 506 174
all 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
s 211
* 518 5
s 519
= 345 520
imp 521 80
all 522
imp 523 80
* 1 520
+ 525 103
= 17 526
imp 527 80
all 528
imp 529 80
imp 530 80
imp 524 531
imp 532 80
= 7 214
imp 534 80
all 535
imp 536 80
* 363 385
+ 538 365
s 539
* 540 375
s 541
= 212 542
imp 543 80
all 544
imp 545 80
v n20
* 1 542
+ 548 118
= 547 549
imp 550 80
all 551
imp 552 80
imp 553 80
imp 546 554
imp 555 80
* 540 392
s 557
= 345 558
imp 559 80
all 560
imp 561 80
* 1 558
+ 563 103
= 368 564
imp 565 80
all 566
imp 567 80
imp 568 80
imp 562 569
imp 570 80
* 402 410
s 572
= 160 573
imp 574 80
all 575
imp 576 80
* 1 573
+ 578 17
= 362 579
imp 580 80
all 581
imp 582 80
imp 583 80
imp 577 584
imp 585 80
= 25 403
imp 587 80
all 588
imp 589 80
= 8 420
imp 590 591
+ 403 1
= 593 17
imp 594 80
all 595
imp 596 80
imp 597 174
imp 598 80
imp 592 599
imp 600 80
imp 601 439
imp 602 80
imp 603 80
imp 586 604
imp 605 80
imp 606 80
imp 571 607
imp 608 80
imp 609 80
imp 556 610
imp 611 80
imp 612 80
all 613
imp 614 80
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
imp 621 80
all 622
imp 623 80
imp 624 481
imp 625 80
imp 626 80
imp 309 627
imp 628 80
imp 629 80
all 630
imp 631 80
imp 632 80
all 633
imp 634 80
imp 537 635
all 636
imp 637 80
imp 533 638
imp 639 80
imp 640 80
imp 344 641
imp 642 80
imp 643 80
all 644
imp 645 80
imp 646 80
all 647
imp 648 80
v n6
s 650
* 651 5
s 652
= 212 653
imp 654 80
all 655
imp 656 80
* 1 653
+ 658 118
= 17 659
imp 660 80
all 661
imp 662 80
imp 663 80
imp 657 664
imp 665 80
= 7 365
imp 667 80
all 668
imp 669 80
* 392 368
+ 671 365
s 672
v n21
* 673 674
s 675
= 212 676
imp 677 80
all 678
imp 679 80
v n22
* 1 676
+ 682 118
= 681 683
imp 684 80
all 685
imp 686 80
imp 687 80
imp 680 688
imp 689 80
* 673 375
s 691
= 345 692
imp 693 80
all 694
imp 695 80
* 1 692
+ 697 103
= 547 698
imp 699 80
all 700
imp 701 80
imp 702 80
imp 696 703
imp 704 80
* 402 363
s 706
= 160 707
imp 708 80
all 709
imp 710 80
* 1 707
+ 712 17
= 385 713
imp 714 80
all 715
imp 716 80
imp 717 80
imp 711 718
imp 719 80
= 25 362
imp 721 80
all 722
imp 723 80
= 8 410
imp 724 725
+ 362 1
= 727 17
imp 728 80
all 729
imp 730 80
imp 731 174
imp 732 80
imp 726 733
imp 734 80
imp 735 439
imp 736 80
imp 737 80
imp 720 738
imp 739 80
imp 740 80
imp 705 741
imp 742 80
imp 743 80
imp 690 744
imp 745 80
imp 746 80
all 747
imp 748 80
imp 749 80
all 750
imp 751 80
imp 752 80
all 753
imp 754 80
imp 755 80
all 756
imp 757 80
imp 758 481
imp 759 80
imp 760 80
imp 309 761
imp 762 80
imp 763 80
all 764
imp 765 80
imp 766 80
all 767
imp 768 80
imp 670 769
all 770
imp 771 80
imp 666 772
imp 773 80
imp 774 80
imp 344 775
imp 776 80
imp 777 80
all 778
imp 779 80
imp 780 80
all 781
imp 782 80
* 403 410
v n8
+ 784 785
s 786
* 787 385
s 788
= 212 789
imp 790 80
all 791
imp 792 80
* 1 789
+ 794 118
= 392 795
imp 796 80
all 797
imp 798 80
imp 799 80
imp 793 800
imp 801 80
* 787 362
s 803
= 345 804
imp 805 80
all 806
imp 807 80
* 1 804
+ 809 103
= 363 810
imp 811 80
all 812
imp 813 80
imp 814 80
imp 808 815
imp 816 80
s 785
* 818 425
s 819
= 160 820
imp 821 80
all 822
imp 823 80
* 1 820
+ 825 17
= 420 826
imp 827 80
all 828
imp 829 80
imp 830 80
imp 824 831
imp 832 80
v n9
= 25 834
imp 835 80
all 836
imp 837 80
= 8 785
imp 838 839
+ 834 1
= 841 17
imp 842 80
all 843
imp 844 80
imp 845 174
imp 846 80
imp 840 847
imp 848 80
imp 849 439
imp 850 80
imp 851 80
imp 833 852
imp 853 80
imp 854 80
imp 817 855
imp 856 80
imp 857 80
imp 802 858
imp 859 80
imp 860 80
all 861
imp 862 80
imp 863 80
all 864
imp 865 80
imp 866 80
all 867
imp 868 80
imp 869 80
all 870
imp 871 80
= 17 8
imp 873 80
imp 872 874
imp 875 80
imp 876 80
imp 783 877
imp 878 80
imp 879 80
all 880
imp 881 80
imp 882 80
all 883
imp 884 80
imp 649 885
all 886
all 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
imp 164 99
all 898
all 899
= 212 785
imp 901 80
all 902
imp 903 80
= 345 410
imp 905 80
all 906
imp 907 80
* 118 410
+ 909 103
s 910
* 911 385
s 912
= 160 913
imp 914 80
all 915
imp 916 80
* 1 913
+ 918 17
= 392 919
imp 920 80
all 921
imp 922 80
imp 923 80
imp 917 924
imp 925 80
* 911 362
s 927
= 7 928
imp 929 80
all 930
imp 931 80
* 1 928
+ 933 5
= 363 934
imp 935 80
all 936
imp 937 80
imp 938 80
imp 932 939
imp 940 80
= 19 365
imp 942 80
all 943
imp 944 80
= 56 0
imp 946 80
imp 945 947
imp 948 80
imp 941 949
imp 926 950
imp 908 951
imp 904 952
all 953
all 954
all 955
all 956
+ 818 1
= 958 118
imp 959 80
all 960
imp 961 80
= 160 420
imp 963 80
all 964
imp 965 80
* 159 785
s 967
= 7 968
imp 969 80
all 970
imp 971 80
* 1 968
+ 973 5
= 834 974
imp 975 80
all 976
imp 977 80
imp 978 80
imp 972 979
imp 980 80
= 7 402
imp 982 80
all 983
imp 984 80
imp 981 985
imp 966 986
all 987
all 988
= 160 834
imp 990 80
all 991
imp 992 80
+ 784 650
s 994
* 995 385
s 996
= 212 997
imp 998 80
all 999
imp 1000 80
* 1 997
+ 1002 118
= 392 1003
imp 1004 80
all 1005
imp 1006 80
imp 1007 80
imp 1001 1008
imp 1009 80
* 995 362
s 1011
= 345 1012
imp 1013 80
all 1014
imp 1015 80
* 1 1012
+ 1017 103
= 363 1018
imp 1019 80
all 1020
imp 1021 80
imp 1022 80
imp 1016 1023
imp 1024 80
* 651 425
s 1026
= 160 1027
imp 1028 80
all 1029
imp 1030 80
* 1 1027
+ 1032 17
= 420 1033
imp 1034 80
all 1035
imp 1036 80
imp 1037 80
imp 1031 1038
imp 1039 80
imp 1040 852
imp 1041 80
imp 1042 80
imp 1025 1043
imp 1044 80
imp 1045 80
imp 1010 1046
imp 1047 80
imp 1048 80
all 1049
imp 1050 80
imp 1051 80
all 1052
imp 1053 80
imp 1054 80
all 1055
imp 1056 80
imp 1057 80
all 1058
imp 1059 80
* 103 213
= 8 1061
imp 1062 80
all 1063
imp 1064 80
imp 1060 1065
imp 993 1066
imp 989 1067
imp 962 1068
imp 957 1069
all 1070
all 1071
all 1072
all 1073
all 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
= 212 650
imp 1084 80
all 1085
imp 1086 80
= 345 420
imp 1088 80
all 1089
imp 1090 80
* 118 420
+ 1092 103
s 1093
* 1094 362
s 1095
= 160 1096
imp 1097 80
all 1098
imp 1099 80
* 1 1096
+ 1101 17
= 363 1102
imp 1103 80
all 1104
imp 1105 80
imp 1106 80
imp 1100 1107
imp 1108 80
* 1094 403
s 1110
= 7 1111
imp 1112 80
all 1113
imp 1114 80
* 1 1111
+ 1116 5
= 410 1117
imp 1118 80
all 1119
imp 1120 80
imp 1121 80
imp 1115 1122
imp 1123 80
= 19 213
imp 1125 80
all 1126
imp 1127 80
imp 1128 947
imp 1129 80
imp 1124 1130
imp 1109 1131
imp 1091 1132
imp 1087 1133
all 1134
all 1135
all 1136
all 1137
+ 651 1
= 1139 17
imp 1140 80
all 1141
imp 1142 80
* 159 650
s 1144
= 7 1145
imp 1146 80
all 1147
imp 1148 80
* 1 1145
+ 1150 5
= 365 1151
imp 1152 80
all 1153
imp 1154 80
imp 1155 80
imp 1149 1156
imp 1157 80
imp 1158 537
imp 993 1159
all 1160
all 1161
s 219
= 345 1163
imp 1164 80
all 1165
imp 1166 80
* 1 1163
+ 1168 103
= 17 1169
imp 1170 80
all 1171
imp 1172 80
imp 1173 80
imp 1167 1174
imp 1175 80
= 7 213
imp 1177 80
all 1178
imp 1179 80
imp 1180 769
all 1181
imp 1182 80
imp 1176 1183
imp 1184 80
imp 1185 80
imp 344 1186
imp 1187 80
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
all 1192
imp 1193 80
* 17 1061
= 8 1195
imp 1196 80
all 1197
imp 1198 80
imp 1194 1199
imp 838 1200
all 1201
all 1202
imp 1162 1203
imp 1143 1204
imp 1138 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
hyp
intro 1218
imp 537 769
all 1220
imp 1221 80
imp 533 1222
imp 1223 80
imp 1224 80
imp 344 1225
imp 1226 80
imp 1227 80
all 1228
imp 1229 80
imp 1230 80
all 1231
imp 1232 80
* 159 1061
= 8 1234
imp 1235 80
all 1236
imp 1237 80
imp 1233 1238
imp 993 1239
all 1240
imp 1202 1241
all 1242
= 2 785
imp 1244 80
all 1245
imp 1246 80
* 385 392
+ 1248 365
s 1249
* 1250 547
s 1251
= 212 1252
imp 1253 80
all 1254
imp 1255 80
* 1 1252
+ 1257 118
= 674 1258
imp 1259 80
all 1260
imp 1261 80
imp 1262 80
imp 1256 1263
imp 1264 80
* 1250 368
s 1266
= 345 1267
imp 1268 80
all 1269
imp 1270 80
* 1 1267
+ 1272 103
= 375 1273
imp 1274 80
all 1275
imp 1276 80
imp 1277 80
imp 1271 1278
imp 1279 80
* 402 362
s 1281
= 160 1282
imp 1283 80
all 1284
imp 1285 80
* 1 1282
+ 1287 17
= 363 1288
imp 1289 80
all 1290
imp 1291 80
imp 1292 80
imp 1286 1293
imp 1294 80
= 25 410
imp 1296 80
all 1297
imp 1298 80
= 8 403
imp 1299 1300
+ 410 1
= 1302 17
imp 1303 80
all 1304
imp 1305 80
imp 1306 174
imp 1307 80
imp 1301 1308
imp 1309 80
imp 1310 439
imp 1311 80
imp 1312 80
imp 1295 1313
imp 1314 80
imp 1315 80
imp 1280 1316
imp 1317 80
imp 1318 80
imp 1265 1319
imp 1320 80
imp 1321 80
all 1322
imp 1323 80
imp 1324 80
all 1325
imp 1326 80
imp 1327 80
all 1328
imp 1329 80
imp 1330 80
all 1331
imp 1332 80
imp 1333 481
imp 1334 80
imp 1335 80
imp 309 1336
imp 1337 80
imp 1338 80
all 1339
imp 1340 80
imp 1341 80
all 1342
imp 1343 80
imp 361 1344
all 1345
imp 1346 80
imp 357 1347
imp 1348 80
imp 1349 80
imp 344 1350
imp 1351 80
imp 1352 80
all 1353
imp 1354 80
imp 1355 80
all 1356
imp 1357 80
* 17 118
* 0 1359
= 8 1360
imp 1361 80
all 1362
imp 1363 80
imp 1358 1364
imp 1247 1365
all 1366
ind 1202
* 0 1061
= 8 1369
imp 1370 80
all 1371
imp 1372 80
= 1 5
imp 361 769
all 1375
imp 1376 80
imp 357 1377
imp 1378 80
imp 1379 80
imp 344 1380
imp 1381 80
imp 1382 80
all 1383
imp 1384 80
imp 1385 80
all 1386
imp 1387 80
imp 1388 174
* 368 375
+ 1390 365
s 1391
* 1392 681
s 1393
= 212 1394
imp 1395 80
all 1396
imp 1397 80
v n23
* 1 1394
+ 1400 118
= 1399 1401
imp 1402 80
all 1403
imp 1404 80
imp 1405 80
imp 1398 1406
imp 1407 80
* 1392 547
s 1409
= 345 1410
imp 1411 80
all 1412
imp 1413 80
* 1 1410
+ 1415 103
= 674 1416
imp 1417 80
all 1418
imp 1419 80
imp 1420 80
imp 1414 1421
imp 1422 80
* 402 385
s 1424
= 160 1425
imp 1426 80
all 1427
imp 1428 80
* 1 1425
+ 1430 17
= 392 1431
imp 1432 80
all 1433
imp 1434 80
imp 1435 80
imp 1429 1436
imp 1437 80
imp 1438 442
imp 1439 80
imp 1440 80
imp 1423 1441
imp 1442 80
imp 1443 80
imp 1408 1444
imp 1445 80
imp 1446 80
all 1447
imp 1448 80
imp 1449 80
all 1450
imp 1451 80
imp 1452 80
all 1453
imp 1454 80
imp 1455 80
all 1456
imp 1457 80
imp 1458 481
imp 1459 80
imp 1460 80
imp 309 1461
imp 1462 80
imp 1463 80
all 1464
imp 1465 80
imp 1466 80
all 1467
imp 1468 80
imp 361 1469
all 1470
imp 1471 80
imp 357 1472
imp 1473 80
imp 1474 80
imp 344 1475
imp 1476 80
imp 1477 80
all 1478
imp 1479 80
imp 1480 80
all 1481
imp 1482 80
imp 1483 174
all 1484
* 375 547
+ 1486 365
s 1487
* 1488 1399
s 1489
= 212 1490
imp 1491 80
all 1492
imp 1493 80
v n24
* 1 1490
+ 1496 118
= 1495 1497
imp 1498 80
all 1499
imp 1500 80
imp 1501 80
imp 1494 1502
imp 1503 80
* 1488 674
s 1505
= 345 1506
imp 1507 80
all 1508
imp 1509 80
* 1 1506
+ 1511 103
= 681 1512
imp 1513 80
all 1514
imp 1515 80
imp 1516 80
imp 1510 1517
imp 1518 80
= 368 412
imp 1520 80
all 1521
imp 1522 80
imp 1523 80
imp 409 1524
imp 1525 80
imp 1526 442
imp 1527 80
imp 1528 80
imp 1519 1529
imp 1530 80
imp 1531 80
imp 1504 1532
imp 1533 80
imp 1534 80
all 1535
imp 1536 80
imp 1537 80
all 1538
imp 1539 80
imp 1540 80
all 1541
imp 1542 80
imp 1543 80
all 1544
imp 1545 80
imp 1546 481
imp 1547 80
imp 1548 80
imp 309 1549
imp 1550 80
imp 1551 80
all 1552
imp 1553 80
imp 1554 80
all 1555
imp 1556 80
imp 361 1557
all 1558
imp 1559 80
imp 357 1560
imp 1561 80
imp 1562 80
imp 344 1563
imp 1564 80
imp 1565 80
all 1566
imp 1567 80
imp 1568 80
all 1569
imp 1570 80
imp 1571 174
all 1572
all 1573
* 547 674
+ 1575 365
s 1576
* 1577 1495
s 1578
= 212 1579
imp 1580 80
all 1581
imp 1582 80
v n25
* 1 1579
+ 1585 118
= 1584 1586
imp 1587 80
all 1588
imp 1589 80
imp 1590 80
imp 1583 1591
imp 1592 80
* 1577 681
s 1594
= 345 1595
imp 1596 80
all 1597
imp 1598 80
* 1 1595
+ 1600 103
= 1399 1601
imp 1602 80
all 1603
imp 1604 80
imp 1605 80
imp 1599 1606
imp 1607 80
imp 1608 445
imp 1609 80
imp 1610 80
imp 1593 1611
imp 1612 80
imp 1613 80
all 1614
imp 1615 80
imp 1616 80
all 1617
imp 1618 80
imp 1619 80
all 1620
imp 1621 80
imp 1622 80
all 1623
imp 1624 80
imp 1625 481
imp 1626 80
imp 1627 80
imp 309 1628
imp 1629 80
imp 1630 80
all 1631
imp 1632 80
imp 1633 80
all 1634
imp 1635 80
imp 361 1636
all 1637
imp 1638 80
imp 357 1639
imp 1640 80
imp 1641 80
imp 344 1642
imp 1643 80
imp 1644 80
all 1645
imp 1646 80
imp 1647 80
all 1648
imp 1649 80
imp 1650 174
all 1651
all 1652
all 1653
* 362 681
+ 1655 365
s 1656
* 1657 1584
s 1658
= 212 1659
imp 1660 80
all 1661
imp 1662 80
v n26
* 1 1659
+ 1665 118
= 1664 1666
imp 1667 80
all 1668
imp 1669 80
imp 1670 80
imp 1663 1671
imp 1672 80
* 1657 1399
s 1674
= 345 1675
imp 1676 80
all 1677
imp 1678 80
* 1 1675
+ 1680 103
= 1495 1681
imp 1682 80
all 1683
imp 1684 80
imp 1685 80
imp 1679 1686
imp 1687 80
imp 1688 445
imp 1689 80
imp 1690 80
imp 1673 1691
imp 1692 80
imp 1693 80
all 1694
imp 1695 80
imp 1696 80
all 1697
imp 1698 80
imp 1699 80
all 1700
imp 1701 80
imp 1702 80
all 1703
imp 1704 80
imp 1705 481
imp 1706 80
imp 1707 80
imp 309 1708
imp 1709 80
imp 1710 80
all 1711
imp 1712 80
imp 1713 80
all 1714
imp 1715 80
imp 361 1716
all 1717
imp 1718 80
imp 357 1719
imp 1720 80
imp 1721 80
imp 344 1722
imp 1723 80
imp 1724 80
all 1725
imp 1726 80
imp 1727 80
all 1728
imp 1729 80
imp 1730 174
all 1731
all 1732
all 1733
all 1734
* 367 1664
s 1736
= 212 1737
imp 1738 80
all 1739
imp 1740 80
v n27
* 1 1737
+ 1743 118
= 1742 1744
imp 1745 80
all 1746
imp 1747 80
imp 1748 80
imp 1741 1749
imp 1750 80
* 367 1495
s 1752
= 345 1753
imp 1754 80
all 1755
imp 1756 80
* 1 1753
+ 1758 103
= 1584 1759
imp 1760 80
all 1761
imp 1762 80
imp 1763 80
imp 1757 1764
imp 1765 80
imp 1766 445
imp 1767 80
imp 1768 80
imp 1751 1769
imp 1770 80
imp 1771 80
all 1772
imp 1773 80
imp 1774 80
all 1775
imp 1776 80
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
all 1781
imp 1782 80
imp 1783 481
imp 1784 80
imp 1785 80
imp 309 1786
imp 1787 80
imp 1788 80
all 1789
imp 1790 80
imp 1791 80
all 1792
imp 1793 80
imp 361 1794
all 1795
imp 1796 80
imp 357 1797
imp 1798 80
imp 1799 80
imp 344 1800
imp 1801 80
imp 1802 80
all 1803
imp 1804 80
imp 1805 80
all 1806
imp 1807 80
imp 1808 174
all 1809
all 1810
all 1811
all 1812
all 1813
* 367 1742
s 1815
= 212 1816
imp 1817 80
all 1818
imp 1819 80
v n28
* 1 1816
+ 1822 118
= 1821 1823
imp 1824 80
all 1825
imp 1826 80
imp 1827 80
imp 1820 1828
imp 1829 80
= 1664 394
imp 1831 80
all 1832
imp 1833 80
imp 1834 80
imp 391 1835
imp 1836 80
imp 1837 445
imp 1838 80
imp 1839 80
imp 1830 1840
imp 1841 80
imp 1842 80
all 1843
imp 1844 80
imp 1845 80
all 1846
imp 1847 80
imp 1848 80
all 1849
imp 1850 80
imp 1851 80
all 1852
imp 1853 80
imp 1854 481
imp 1855 80
imp 1856 80
imp 309 1857
imp 1858 80
imp 1859 80
all 1860
imp 1861 80
imp 1862 80
all 1863
imp 1864 80
imp 361 1865
all 1866
imp 1867 80
imp 357 1868
imp 1869 80
imp 1870 80
imp 344 1871
imp 1872 80
imp 1873 80
all 1874
imp 1875 80
imp 1876 80
all 1877
imp 1878 80
imp 1879 174
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
* 367 1821
s 1887
= 212 1888
imp 1889 80
all 1890
imp 1891 80
v n29
* 1 1888
+ 1894 118
= 1893 1895
imp 1896 80
all 1897
imp 1898 80
imp 1899 80
imp 1892 1900
imp 1901 80
imp 1902 448
imp 1903 80
imp 1904 80
all 1905
imp 1906 80
imp 1907 80
all 1908
imp 1909 80
imp 1910 80
all 1911
imp 1912 80
imp 1913 80
all 1914
imp 1915 80
imp 1916 481
imp 1917 80
imp 1918 80
imp 309 1919
imp 1920 80
imp 1921 80
all 1922
imp 1923 80
imp 1924 80
all 1925
imp 1926 80
imp 361 1927
all 1928
imp 1929 80
imp 357 1930
imp 1931 80
imp 1932 80
imp 344 1933
imp 1934 80
imp 1935 80
all 1936
imp 1937 80
imp 1938 80
all 1939
imp 1940 80
imp 1941 174
all 1942
all 1943
all 1944
all 1945
all 1946
all 1947
all 1948
v n30
= 1950 377
imp 1951 80
all 1952
imp 1953 80
imp 1954 80
imp 374 1955
imp 1956 80
imp 1957 448
imp 1958 80
imp 1959 80
all 1960
imp 1961 80
imp 1962 80
all 1963
imp 1964 80
imp 1965 80
all 1966
imp 1967 80
imp 1968 80
all 1969
imp 1970 80
imp 1971 481
imp 1972 80
imp 1973 80
imp 309 1974
imp 1975 80
imp 1976 80
all 1977
imp 1978 80
imp 1979 80
all 1980
imp 1981 80
imp 361 1982
all 1983
imp 1984 80
imp 357 1985
imp 1986 80
imp 1987 80
imp 344 1988
imp 1989 80
imp 1990 80
all 1991
imp 1992 80
imp 1993 80
all 1994
imp 1995 80
imp 1996 174
all 1997
all 1998
all 1999
all 2000
all 2001
all 2002
all 2003
all 2004
spec 516 420 1218
spec 2005 425 2006
spec 1949 834 2007
spec 1886 785 2008
spec 1814 365 2009
spec 1735 650 2010
spec 1654 213 2011
spec 1574 118 2012
spec 1485 103 2013
spec 1389 1 2014
mp 1358 2015 1218
refl 1
law 2017
subst 1374 1 0 2016 2018
= 2 1360
imp 2020 80
all 2021
imp 2022 80
= 2 0
imp 2024 80
all 2025
imp 2026 80
imp 88 88
imp 2027 2028
* 5 103
* 0 2030
= 2 17
imp 2032 80
all 2033
imp 2034 80
imp 99 88
imp 2035 2036
all 2037
spec 116 0 1218
spec 2038 0 2039
spec 2029 2031 2040
= 0 0
= 0 1
imp 2043 88
spec 101 0 1218
spec 2044 0 2045
refl 0
law 2047
mp 2042 2046 2048
mp 2027 2041 2049
spec 83 0 1218
mp 2027 2041 2051
= 0 2031
spec 2044 2031 2045
= 1 1360
spec 49 2030 1218
refl 2031
law 2057
subst 2055 2031 0 2056 2058
mp 2053 2054 2059
mp 2023 2052 2060
mp 2023 2050 2061
subst 1373 0 1 2019 2062
intro 2063
intro 2064
gen 2065
mp 1367 1368 2066
* 402 392
s 2068
= 160 2069
imp 2070 80
all 2071
imp 2072 80
* 1 2069
+ 2074 17
= 368 2075
imp 2076 80
all 2077
imp 2078 80
imp 2079 80
imp 2073 2080
imp 2081 80
= 25 385
imp 2083 80
all 2084
imp 2085 80
= 8 363
imp 2086 2087
+ 385 1
= 2089 17
imp 2090 80
all 2091
imp 2092 80
imp 2093 174
imp 2094 80
imp 2088 2095
imp 2096 80
imp 2097 439
imp 2098 80
imp 2099 80
imp 2082 2100
imp 2101 80
imp 2102 80
imp 1519 2103
imp 2104 80
imp 2105 80
imp 1504 2106
imp 2107 80
imp 2108 80
all 2109
imp 2110 80
imp 2111 80
all 2112
imp 2113 80
imp 2114 80
all 2115
imp 2116 80
imp 2117 80
all 2118
imp 2119 80
imp 2120 481
imp 2121 80
imp 2122 80
imp 309 2123
imp 2124 80
imp 2125 80
all 2126
imp 2127 80
imp 2128 80
all 2129
imp 2130 80
imp 670 2131
all 2132
imp 2133 80
imp 666 2134
imp 2135 80
imp 2136 80
imp 344 2137
imp 2138 80
imp 2139 80
all 2140
imp 2141 80
imp 2142 80
all 2143
imp 2144 80
+ 364 785
s 2146
* 2147 368
s 2148
= 212 2149
imp 2150 80
all 2151
imp 2152 80
* 1 2149
+ 2154 118
= 375 2155
imp 2156 80
all 2157
imp 2158 80
imp 2159 80
imp 2153 2160
imp 2161 80
* 2147 385
s 2163
= 345 2164
imp 2165 80
all 2166
imp 2167 80
* 1 2164
+ 2169 103
= 392 2170
imp 2171 80
all 2172
imp 2173 80
imp 2174 80
imp 2168 2175
imp 2176 80
* 818 403
s 2178
= 160 2179
imp 2180 80
all 2181
imp 2182 80
* 1 2179
+ 2184 17
= 410 2185
imp 2186 80
all 2187
imp 2188 80
imp 2189 80
imp 2183 2190
imp 2191 80
imp 2192 442
imp 2193 80
imp 2194 80
imp 2177 2195
imp 2196 80
imp 2197 80
imp 2162 2198
imp 2199 80
imp 2200 80
all 2201
imp 2202 80
imp 2203 80
all 2204
imp 2205 80
imp 2206 80
all 2207
imp 2208 80
imp 2209 80
all 2210
imp 2211 80
imp 2212 874
imp 2213 80
imp 2214 80
imp 2145 2215
imp 2216 80
imp 2217 80
all 2218
imp 2219 80
imp 2220 80
all 2221
s 214
* 2223 5
s 2224
= 345 2225
imp 2226 80
all 2227
imp 2228 80
* 1 2225
+ 2230 103
= 17 2231
imp 2232 80
all 2233
imp 2234 80
imp 2235 80
imp 2229 2236
imp 2237 80
= 7 651
imp 2239 80
all 2240
imp 2241 80
= 25 363
imp 2243 80
all 2244
imp 2245 80
= 8 362
imp 2246 2247
+ 363 1
= 2249 17
imp 2250 80
all 2251
imp 2252 80
imp 2253 174
imp 2254 80
imp 2248 2255
imp 2256 80
imp 2257 439
imp 2258 80
imp 2259 80
imp 1438 2260
imp 2261 80
imp 2262 80
imp 1423 2263
imp 2264 80
imp 2265 80
imp 1408 2266
imp 2267 80
imp 2268 80
all 2269
imp 2270 80
imp 2271 80
all 2272
imp 2273 80
imp 2274 80
all 2275
imp 2276 80
imp 2277 80
all 2278
imp 2279 80
imp 2280 481
imp 2281 80
imp 2282 80
imp 309 2283
imp 2284 80
imp 2285 80
all 2286
imp 2287 80
imp 2288 80
all 2289
imp 2290 80
imp 2242 2291
all 2292
imp 2293 80
imp 2238 2294
imp 2295 80
imp 2296 80
imp 344 2297
imp 2298 80
imp 2299 80
all 2300
imp 2301 80
imp 2302 80
all 2303
imp 2304 80
* 402 5
s 2306
= 212 2307
imp 2308 80
all 2309
imp 2310 80
* 1 2307
+ 2312 118
= 17 2313
imp 2314 80
all 2315
imp 2316 80
imp 2317 80
imp 2311 2318
imp 2319 80
= 7 785
imp 2321 80
all 2322
imp 2323 80
* 402 368
s 2325
= 160 2326
imp 2327 80
all 2328
imp 2329 80
* 1 2326
+ 2331 17
= 375 2332
imp 2333 80
all 2334
imp 2335 80
imp 2336 80
imp 2330 2337
imp 2338 80
= 25 392
imp 2340 80
all 2341
imp 2342 80
= 8 385
imp 2343 2344
+ 392 1
= 2346 17
imp 2347 80
all 2348
imp 2349 80
imp 2350 174
imp 2351 80
imp 2345 2352
imp 2353 80
imp 2354 439
imp 2355 80
imp 2356 80
imp 2339 2357
imp 2358 80
imp 2359 80
imp 1608 2360
imp 2361 80
imp 2362 80
imp 1593 2363
imp 2364 80
imp 2365 80
all 2366
imp 2367 80
imp 2368 80
all 2369
imp 2370 80
imp 2371 80
all 2372
imp 2373 80
imp 2374 80
all 2375
imp 2376 80
imp 2377 481
imp 2378 80
imp 2379 80
imp 309 2380
imp 2381 80
imp 2382 80
all 2383
imp 2384 80
imp 2385 80
all 2386
imp 2387 80
imp 2324 2388
all 2389
imp 2390 80
imp 2320 2391
imp 2392 80
imp 2393 80
imp 344 2394
imp 2395 80
imp 2396 80
all 2397
imp 2398 80
imp 2399 80
all 2400
imp 2401 80
+ 538 834
s 2403
* 2404 375
s 2405
= 212 2406
imp 2407 80
all 2408
imp 2409 80
* 1 2406
+ 2411 118
= 547 2412
imp 2413 80
all 2414
imp 2415 80
imp 2416 80
imp 2410 2417
imp 2418 80
* 2404 392
s 2420
= 345 2421
imp 2422 80
all 2423
imp 2424 80
* 1 2421
+ 2426 103
= 368 2427
imp 2428 80
all 2429
imp 2430 80
imp 2431 80
imp 2425 2432
imp 2433 80
s 834
* 2435 410
s 2436
= 160 2437
imp 2438 80
all 2439
imp 2440 80
* 1 2437
+ 2442 17
= 362 2443
imp 2444 80
all 2445
imp 2446 80
imp 2447 80
imp 2441 2448
imp 2449 80
imp 2450 604
imp 2451 80
imp 2452 80
imp 2434 2453
imp 2454 80
imp 2455 80
imp 2419 2456
imp 2457 80
imp 2458 80
all 2459
imp 2460 80
imp 2461 80
all 2462
imp 2463 80
imp 2464 80
all 2465
imp 2466 80
imp 2467 80
all 2468
imp 2469 80
imp 2470 874
imp 2471 80
imp 2472 80
imp 2402 2473
imp 2474 80
imp 2475 80
all 2476
imp 2477 80
imp 2478 80
all 2479
imp 2480 80
imp 2305 2481
imp 537 2131
all 2483
imp 2484 80
imp 533 2485
imp 2486 80
imp 2487 80
imp 344 2488
imp 2489 80
imp 2490 80
all 2491
imp 2492 80
imp 2493 80
all 2494
imp 2495 80
* 674 681
+ 2497 365
s 2498
* 2499 1584
s 2500
= 212 2501
imp 2502 80
all 2503
imp 2504 80
* 1 2501
+ 2506 118
= 1664 2507
imp 2508 80
all 2509
imp 2510 80
imp 2511 80
imp 2505 2512
imp 2513 80
* 2499 1399
s 2515
= 345 2516
imp 2517 80
all 2518
imp 2519 80
* 1 2516
+ 2521 103
= 1495 2522
imp 2523 80
all 2524
imp 2525 80
imp 2526 80
imp 2520 2527
imp 2528 80
* 402 375
s 2530
= 160 2531
imp 2532 80
all 2533
imp 2534 80
* 1 2531
+ 2536 17
= 547 2537
imp 2538 80
all 2539
imp 2540 80
imp 2541 80
imp 2535 2542
imp 2543 80
= 25 368
imp 2545 80
all 2546
imp 2547 80
= 8 392
imp 2548 2549
+ 368 1
= 2551 17
imp 2552 80
all 2553
imp 2554 80
imp 2555 174
imp 2556 80
imp 2550 2557
imp 2558 80
imp 2559 439
imp 2560 80
imp 2561 80
imp 2544 2562
imp 2563 80
imp 2564 80
imp 2529 2565
imp 2566 80
imp 2567 80
imp 2514 2568
imp 2569 80
imp 2570 80
all 2571
imp 2572 80
imp 2573 80
all 2574
imp 2575 80
imp 2576 80
all 2577
imp 2578 80
imp 2579 80
all 2580
imp 2581 80
imp 2582 481
imp 2583 80
imp 2584 80
imp 309 2585
imp 2586 80
imp 2587 80
all 2588
imp 2589 80
imp 2590 80
all 2591
imp 2592 80
imp 670 2593
all 2594
imp 2595 80
imp 666 2596
imp 2597 80
imp 2598 80
imp 344 2599
imp 2600 80
imp 2601 80
all 2602
imp 2603 80
imp 2604 80
all 2605
imp 2606 80
+ 1248 785
s 2608
* 2609 547
s 2610
= 212 2611
imp 2612 80
all 2613
imp 2614 80
* 1 2611
+ 2616 118
= 674 2617
imp 2618 80
all 2619
imp 2620 80
imp 2621 80
imp 2615 2622
imp 2623 80
* 2609 368
s 2625
= 345 2626
imp 2627 80
all 2628
imp 2629 80
* 1 2626
+ 2631 103
= 375 2632
imp 2633 80
all 2634
imp 2635 80
imp 2636 80
imp 2630 2637
imp 2638 80
* 818 362
s 2640
= 160 2641
imp 2642 80
all 2643
imp 2644 80
* 1 2641
+ 2646 17
= 363 2647
imp 2648 80
all 2649
imp 2650 80
imp 2651 80
imp 2645 2652
imp 2653 80
imp 2654 1313
imp 2655 80
imp 2656 80
imp 2639 2657
imp 2658 80
imp 2659 80
imp 2624 2660
imp 2661 80
imp 2662 80
all 2663
imp 2664 80
imp 2665 80
all 2666
imp 2667 80
imp 2668 80
all 2669
imp 2670 80
imp 2671 80
all 2672
imp 2673 80
imp 2674 874
imp 2675 80
imp 2676 80
imp 2607 2677
imp 2678 80
imp 2679 80
all 2680
imp 2681 80
imp 2682 80
all 2683
imp 2684 80
imp 2496 2685
all 2686
imp 2339 604
imp 2688 80
imp 2689 80
imp 1608 2690
imp 2691 80
imp 2692 80
imp 1593 2693
imp 2694 80
imp 2695 80
all 2696
imp 2697 80
imp 2698 80
all 2699
imp 2700 80
imp 2701 80
all 2702
imp 2703 80
imp 2704 80
all 2705
imp 2706 80
imp 2707 481
imp 2708 80
imp 2709 80
imp 309 2710
imp 2711 80
imp 2712 80
all 2713
imp 2714 80
imp 2715 80
all 2716
imp 2717 80
imp 537 2718
all 2719
imp 2720 80
imp 533 2721
imp 2722 80
imp 2723 80
imp 344 2724
imp 2725 80
imp 2726 80
all 2727
imp 2728 80
imp 2729 80
all 2730
imp 2731 80
* 681 1399
+ 2733 365
s 2734
* 2735 1664
s 2736
= 212 2737
imp 2738 80
all 2739
imp 2740 80
* 1 2737
+ 2742 118
= 1742 2743
imp 2744 80
all 2745
imp 2746 80
imp 2747 80
imp 2741 2748
imp 2749 80
* 2735 1495
s 2751
= 345 2752
imp 2753 80
all 2754
imp 2755 80
* 1 2752
+ 2757 103
= 1584 2758
imp 2759 80
all 2760
imp 2761 80
imp 2762 80
imp 2756 2763
imp 2764 80
* 402 547
s 2766
= 160 2767
imp 2768 80
all 2769
imp 2770 80
* 1 2767
+ 2772 17
= 674 2773
imp 2774 80
all 2775
imp 2776 80
imp 2777 80
imp 2771 2778
imp 2779 80
imp 2780 738
imp 2781 80
imp 2782 80
imp 2765 2783
imp 2784 80
imp 2785 80
imp 2750 2786
imp 2787 80
imp 2788 80
all 2789
imp 2790 80
imp 2791 80
all 2792
imp 2793 80
imp 2794 80
all 2795
imp 2796 80
imp 2797 80
all 2798
imp 2799 80
imp 2800 481
imp 2801 80
imp 2802 80
imp 309 2803
imp 2804 80
imp 2805 80
all 2806
imp 2807 80
imp 2808 80
all 2809
imp 2810 80
imp 670 2811
all 2812
imp 2813 80
imp 666 2814
imp 2815 80
imp 2816 80
imp 344 2817
imp 2818 80
imp 2819 80
all 2820
imp 2821 80
imp 2822 80
all 2823
imp 2824 80
+ 671 785
s 2826
* 2827 674
s 2828
= 212 2829
imp 2830 80
all 2831
imp 2832 80
* 1 2829
+ 2834 118
= 681 2835
imp 2836 80
all 2837
imp 2838 80
imp 2839 80
imp 2833 2840
imp 2841 80
* 2827 375
s 2843
= 345 2844
imp 2845 80
all 2846
imp 2847 80
* 1 2844
+ 2849 103
= 547 2850
imp 2851 80
all 2852
imp 2853 80
imp 2854 80
imp 2848 2855
imp 2856 80
* 818 363
s 2858
= 160 2859
imp 2860 80
all 2861
imp 2862 80
* 1 2859
+ 2864 17
= 385 2865
imp 2866 80
all 2867
imp 2868 80
imp 2869 80
imp 2863 2870
imp 2871 80
imp 2872 852
imp 2873 80
imp 2874 80
imp 2857 2875
imp 2876 80
imp 2877 80
imp 2842 2878
imp 2879 80
imp 2880 80
all 2881
imp 2882 80
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
all 2887
imp 2888 80
imp 2889 80
all 2890
imp 2891 80
imp 2892 874
imp 2893 80
imp 2894 80
imp 2825 2895
imp 2896 80
imp 2897 80
all 2898
imp 2899 80
imp 2900 80
all 2901
imp 2902 80
imp 2732 2903
all 2904
all 2905
= 547 579
imp 2907 80
all 2908
imp 2909 80
imp 2910 80
imp 577 2911
imp 2912 80
imp 2913 604
imp 2914 80
imp 2915 80
imp 2529 2916
imp 2917 80
imp 2918 80
imp 2514 2919
imp 2920 80
imp 2921 80
all 2922
imp 2923 80
imp 2924 80
all 2925
imp 2926 80
imp 2927 80
all 2928
imp 2929 80
imp 2930 80
all 2931
imp 2932 80
imp 2933 481
imp 2934 80
imp 2935 80
imp 309 2936
imp 2937 80
imp 2938 80
all 2939
imp 2940 80
imp 2941 80
all 2942
imp 2943 80
imp 537 2944
all 2945
imp 2946 80
imp 533 2947
imp 2948 80
imp 2949 80
imp 344 2950
imp 2951 80
imp 2952 80
all 2953
imp 2954 80
imp 2955 80
all 2956
imp 2957 80
* 1399 1495
+ 2959 365
s 2960
* 2961 1742
s 2962
= 212 2963
imp 2964 80
all 2965
imp 2966 80
* 1 2963
+ 2968 118
= 1821 2969
imp 2970 80
all 2971
imp 2972 80
imp 2973 80
imp 2967 2974
imp 2975 80
* 2961 1584
s 2977
= 345 2978
imp 2979 80
all 2980
imp 2981 80
* 1 2978
+ 2983 103
= 1664 2984
imp 2985 80
all 2986
imp 2987 80
imp 2988 80
imp 2982 2989
imp 2990 80
= 681 713
imp 2992 80
all 2993
imp 2994 80
imp 2995 80
imp 711 2996
imp 2997 80
imp 2998 738
imp 2999 80
imp 3000 80
imp 2991 3001
imp 3002 80
imp 3003 80
imp 2976 3004
imp 3005 80
imp 3006 80
all 3007
imp 3008 80
imp 3009 80
all 3010
imp 3011 80
imp 3012 80
all 3013
imp 3014 80
imp 3015 80
all 3016
imp 3017 80
imp 3018 481
imp 3019 80
imp 3020 80
imp 309 3021
imp 3022 80
imp 3023 80
all 3024
imp 3025 80
imp 3026 80
all 3027
imp 3028 80
imp 670 3029
all 3030
imp 3031 80
imp 666 3032
imp 3033 80
imp 3034 80
imp 344 3035
imp 3036 80
imp 3037 80
all 3038
imp 3039 80
imp 3040 80
all 3041
imp 3042 80
+ 1390 785
s 3044
* 3045 681
s 3046
= 212 3047
imp 3048 80
all 3049
imp 3050 80
* 1 3047
+ 3052 118
= 1399 3053
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
imp 3051 3058
imp 3059 80
* 3045 547
s 3061
= 345 3062
imp 3063 80
all 3064
imp 3065 80
* 1 3062
+ 3067 103
= 674 3068
imp 3069 80
all 3070
imp 3071 80
imp 3072 80
imp 3066 3073
imp 3074 80
= 392 826
imp 3076 80
all 3077
imp 3078 80
imp 3079 80
imp 824 3080
imp 3081 80
imp 3082 852
imp 3083 80
imp 3084 80
imp 3075 3085
imp 3086 80
imp 3087 80
imp 3060 3088
imp 3089 80
imp 3090 80
all 3091
imp 3092 80
imp 3093 80
all 3094
imp 3095 80
imp 3096 80
all 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
imp 3102 874
imp 3103 80
imp 3104 80
imp 3043 3105
imp 3106 80
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
all 3111
imp 3112 80
imp 2958 3113
all 3114
all 3115
all 3116
imp 2765 607
imp 3118 80
imp 3119 80
imp 2750 3120
imp 3121 80
imp 3122 80
all 3123
imp 3124 80
imp 3125 80
all 3126
imp 3127 80
imp 3128 80
all 3129
imp 3130 80
imp 3131 80
all 3132
imp 3133 80
imp 3134 481
imp 3135 80
imp 3136 80
imp 309 3137
imp 3138 80
imp 3139 80
all 3140
imp 3141 80
imp 3142 80
all 3143
imp 3144 80
imp 537 3145
all 3146
imp 3147 80
imp 533 3148
imp 3149 80
imp 3150 80
imp 344 3151
imp 3152 80
imp 3153 80
all 3154
imp 3155 80
imp 3156 80
all 3157
imp 3158 80
* 1495 1584
+ 3160 365
s 3161
* 3162 1821
s 3163
= 212 3164
imp 3165 80
all 3166
imp 3167 80
* 1 3164
+ 3169 118
= 1893 3170
imp 3171 80
all 3172
imp 3173 80
imp 3174 80
imp 3168 3175
imp 3176 80
* 3162 1664
s 3178
= 345 3179
imp 3180 80
all 3181
imp 3182 80
* 1 3179
+ 3184 103
= 1742 3185
imp 3186 80
all 3187
imp 3188 80
imp 3189 80
imp 3183 3190
imp 3191 80
imp 3192 741
imp 3193 80
imp 3194 80
imp 3177 3195
imp 3196 80
imp 3197 80
all 3198
imp 3199 80
imp 3200 80
all 3201
imp 3202 80
imp 3203 80
all 3204
imp 3205 80
imp 3206 80
all 3207
imp 3208 80
imp 3209 481
imp 3210 80
imp 3211 80
imp 309 3212
imp 3213 80
imp 3214 80
all 3215
imp 3216 80
imp 3217 80
all 3218
imp 3219 80
imp 670 3220
all 3221
imp 3222 80
imp 666 3223
imp 3224 80
imp 3225 80
imp 344 3226
imp 3227 80
imp 3228 80
all 3229
imp 3230 80
imp 3231 80
all 3232
imp 3233 80
+ 1486 785
s 3235
* 3236 1399
s 3237
= 212 3238
imp 3239 80
all 3240
imp 3241 80
* 1 3238
+ 3243 118
= 1495 3244
imp 3245 80
all 3246
imp 3247 80
imp 3248 80
imp 3242 3249
imp 3250 80
* 3236 674
s 3252
= 345 3253
imp 3254 80
all 3255
imp 3256 80
* 1 3253
+ 3258 103
= 681 3259
imp 3260 80
all 3261
imp 3262 80
imp 3263 80
imp 3257 3264
imp 3265 80
imp 3266 855
imp 3267 80
imp 3268 80
imp 3251 3269
imp 3270 80
imp 3271 80
all 3272
imp 3273 80
imp 3274 80
all 3275
imp 3276 80
imp 3277 80
all 3278
imp 3279 80
imp 3280 80
all 3281
imp 3282 80
imp 3283 874
imp 3284 80
imp 3285 80
imp 3234 3286
imp 3287 80
imp 3288 80
all 3289
imp 3290 80
imp 3291 80
all 3292
imp 3293 80
imp 3159 3294
all 3295
all 3296
all 3297
all 3298
* 363 1495
+ 3300 365
s 3301
* 3302 1742
s 3303
= 212 3304
imp 3305 80
all 3306
imp 3307 80
* 1 3304
+ 3309 118
= 1821 3310
imp 3311 80
all 3312
imp 3313 80
imp 3314 80
imp 3308 3315
imp 3316 80
* 3302 1584
s 3318
= 345 3319
imp 3320 80
all 3321
imp 3322 80
* 1 3319
+ 3324 103
= 1664 3325
imp 3326 80
all 3327
imp 3328 80
imp 3329 80
imp 3323 3330
imp 3331 80
imp 3332 607
imp 3333 80
imp 3334 80
imp 3317 3335
imp 3336 80
imp 3337 80
all 3338
imp 3339 80
imp 3340 80
all 3341
imp 3342 80
imp 3343 80
all 3344
imp 3345 80
imp 3346 80
all 3347
imp 3348 80
imp 3349 481
imp 3350 80
imp 3351 80
imp 309 3352
imp 3353 80
imp 3354 80
all 3355
imp 3356 80
imp 3357 80
all 3358
imp 3359 80
imp 537 3360
all 3361
imp 3362 80
imp 533 3363
imp 3364 80
imp 3365 80
imp 344 3366
imp 3367 80
imp 3368 80
all 3369
imp 3370 80
imp 3371 80
all 3372
imp 3373 80
* 392 1664
+ 3375 365
s 3376
* 3377 1893
s 3378
= 212 3379
imp 3380 80
all 3381
imp 3382 80
* 1 3379
+ 3384 118
= 1950 3385
imp 3386 80
all 3387
imp 3388 80
imp 3389 80
imp 3383 3390
imp 3391 80
* 3377 1742
s 3393
= 345 3394
imp 3395 80
all 3396
imp 3397 80
* 1 3394
+ 3399 103
= 1821 3400
imp 3401 80
all 3402
imp 3403 80
imp 3404 80
imp 3398 3405
imp 3406 80
imp 3407 741
imp 3408 80
imp 3409 80
imp 3392 3410
imp 3411 80
imp 3412 80
all 3413
imp 3414 80
imp 3415 80
all 3416
imp 3417 80
imp 3418 80
all 3419
imp 3420 80
imp 3421 80
all 3422
imp 3423 80
imp 3424 481
imp 3425 80
imp 3426 80
imp 309 3427
imp 3428 80
imp 3429 80
all 3430
imp 3431 80
imp 3432 80
all 3433
imp 3434 80
imp 670 3435
all 3436
imp 3437 80
imp 666 3438
imp 3439 80
imp 3440 80
imp 344 3441
imp 3442 80
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
all 3447
imp 3448 80
* 403 674
+ 3450 785
s 3451
* 3452 1495
s 3453
= 212 3454
imp 3455 80
all 3456
imp 3457 80
* 1 3454
+ 3459 118
= 1584 3460
imp 3461 80
all 3462
imp 3463 80
imp 3464 80
imp 3458 3465
imp 3466 80
* 3452 681
s 3468
= 345 3469
imp 3470 80
all 3471
imp 3472 80
* 1 3469
+ 3474 103
= 1399 3475
imp 3476 80
all 3477
imp 3478 80
imp 3479 80
imp 3473 3480
imp 3481 80
imp 3482 855
imp 3483 80
imp 3484 80
imp 3467 3485
imp 3486 80
imp 3487 80
all 3488
imp 3489 80
imp 3490 80
all 3491
imp 3492 80
imp 3493 80
all 3494
imp 3495 80
imp 3496 80
all 3497
imp 3498 80
imp 3499 874
imp 3500 80
imp 3501 80
imp 3449 3502
imp 3503 80
imp 3504 80
all 3505
imp 3506 80
imp 3507 80
all 3508
imp 3509 80
imp 3374 3510
all 3511
all 3512
all 3513
all 3514
all 3515
* 540 1821
s 3517
= 212 3518
imp 3519 80
all 3520
imp 3521 80
* 1 3518
+ 3523 118
= 1893 3524
imp 3525 80
all 3526
imp 3527 80
imp 3528 80
imp 3522 3529
imp 3530 80
* 540 1664
s 3532
= 345 3533
imp 3534 80
all 3535
imp 3536 80
* 1 3533
+ 3538 103
= 1742 3539
imp 3540 80
all 3541
imp 3542 80
imp 3543 80
imp 3537 3544
imp 3545 80
imp 3546 607
imp 3547 80
imp 3548 80
imp 3531 3549
imp 3550 80
imp 3551 80
all 3552
imp 3553 80
imp 3554 80
all 3555
imp 3556 80
imp 3557 80
all 3558
imp 3559 80
imp 3560 80
all 3561
imp 3562 80
imp 3563 481
imp 3564 80
imp 3565 80
imp 309 3566
imp 3567 80
imp 3568 80
all 3569
imp 3570 80
imp 3571 80
all 3572
imp 3573 80
imp 537 3574
all 3575
imp 3576 80
imp 533 3577
imp 3578 80
imp 3579 80
imp 344 3580
imp 3581 80
imp 3582 80
all 3583
imp 3584 80
imp 3585 80
all 3586
imp 3587 80
* 673 1950
s 3589
= 212 3590
imp 3591 80
all 3592
imp 3593 80
v n31
* 1 3590
+ 3596 118
= 3595 3597
imp 3598 80
all 3599
imp 3600 80
imp 3601 80
imp 3594 3602
imp 3603 80
* 673 1821
s 3605
= 345 3606
imp 3607 80
all 3608
imp 3609 80
* 1 3606
+ 3611 103
= 1893 3612
imp 3613 80
all 3614
imp 3615 80
imp 3616 80
imp 3610 3617
imp 3618 80
imp 3619 741
imp 3620 80
imp 3621 80
imp 3604 3622
imp 3623 80
imp 3624 80
all 3625
imp 3626 80
imp 3627 80
all 3628
imp 3629 80
imp 3630 80
all 3631
imp 3632 80
imp 3633 80
all 3634
imp 3635 80
imp 3636 481
imp 3637 80
imp 3638 80
imp 309 3639
imp 3640 80
imp 3641 80
all 3642
imp 3643 80
imp 3644 80
all 3645
imp 3646 80
imp 670 3647
all 3648
imp 3649 80
imp 666 3650
imp 3651 80
imp 3652 80
imp 344 3653
imp 3654 80
imp 3655 80
all 3656
imp 3657 80
imp 3658 80
all 3659
imp 3660 80
* 787 1584
s 3662
= 212 3663
imp 3664 80
all 3665
imp 3666 80
* 1 3663
+ 3668 118
= 1664 3669
imp 3670 80
all 3671
imp 3672 80
imp 3673 80
imp 3667 3674
imp 3675 80
* 787 1399
s 3677
= 345 3678
imp 3679 80
all 3680
imp 3681 80
* 1 3678
+ 3683 103
= 1495 3684
imp 3685 80
all 3686
imp 3687 80
imp 3688 80
imp 3682 3689
imp 3690 80
imp 3691 855
imp 3692 80
imp 3693 80
imp 3676 3694
imp 3695 80
imp 3696 80
all 3697
imp 3698 80
imp 3699 80
all 3700
imp 3701 80
imp 3702 80
all 3703
imp 3704 80
imp 3705 80
all 3706
imp 3707 80
imp 3708 874
imp 3709 80
imp 3710 80
imp 3661 3711
imp 3712 80
imp 3713 80
all 3714
imp 3715 80
imp 3716 80
all 3717
imp 3718 80
imp 3588 3719
all 3720
all 3721
all 3722
all 3723
all 3724
all 3725
* 540 1893
s 3727
= 212 3728
imp 3729 80
all 3730
imp 3731 80
* 1 3728
+ 3733 118
= 1950 3734
imp 3735 80
all 3736
imp 3737 80
imp 3738 80
imp 3732 3739
imp 3740 80
= 1821 564
imp 3742 80
all 3743
imp 3744 80
imp 3745 80
imp 562 3746
imp 3747 80
imp 3748 607
imp 3749 80
imp 3750 80
imp 3741 3751
imp 3752 80
imp 3753 80
all 3754
imp 3755 80
imp 3756 80
all 3757
imp 3758 80
imp 3759 80
all 3760
imp 3761 80
imp 3762 80
all 3763
imp 3764 80
imp 3765 481
imp 3766 80
imp 3767 80
imp 309 3768
imp 3769 80
imp 3770 80
all 3771
imp 3772 80
imp 3773 80
all 3774
imp 3775 80
imp 537 3776
all 3777
imp 3778 80
imp 533 3779
imp 3780 80
imp 3781 80
imp 344 3782
imp 3783 80
imp 3784 80
all 3785
imp 3786 80
imp 3787 80
all 3788
imp 3789 80
* 673 3595
s 3791
= 212 3792
imp 3793 80
all 3794
imp 3795 80
v n32
* 1 3792
+ 3798 118
= 3797 3799
imp 3800 80
all 3801
imp 3802 80
imp 3803 80
imp 3796 3804
imp 3805 80
= 1950 698
imp 3807 80
all 3808
imp 3809 80
imp 3810 80
imp 696 3811
imp 3812 80
imp 3813 741
imp 3814 80
imp 3815 80
imp 3806 3816
imp 3817 80
imp 3818 80
all 3819
imp 3820 80
imp 3821 80
all 3822
imp 3823 80
imp 3824 80
all 3825
imp 3826 80
imp 3827 80
all 3828
imp 3829 80
imp 3830 481
imp 3831 80
imp 3832 80
imp 309 3833
imp 3834 80
imp 3835 80
all 3836
imp 3837 80
imp 3838 80
all 3839
imp 3840 80
imp 670 3841
all 3842
imp 3843 80
imp 666 3844
imp 3845 80
imp 3846 80
imp 344 3847
imp 3848 80
imp 3849 80
all 3850
imp 3851 80
imp 3852 80
all 3853
imp 3854 80
* 787 1664
s 3856
= 212 3857
imp 3858 80
all 3859
imp 3860 80
* 1 3857
+ 3862 118
= 1742 3863
imp 3864 80
all 3865
imp 3866 80
imp 3867 80
imp 3861 3868
imp 3869 80
= 1584 810
imp 3871 80
all 3872
imp 3873 80
imp 3874 80
imp 808 3875
imp 3876 80
imp 3877 855
imp 3878 80
imp 3879 80
imp 3870 3880
imp 3881 80
imp 3882 80
all 3883
imp 3884 80
imp 3885 80
all 3886
imp 3887 80
imp 3888 80
all 3889
imp 3890 80
imp 3891 80
all 3892
imp 3893 80
imp 3894 874
imp 3895 80
imp 3896 80
imp 3855 3897
imp 3898 80
imp 3899 80
all 3900
imp 3901 80
imp 3902 80
all 3903
imp 3904 80
imp 3790 3905
all 3906
all 3907
all 3908
all 3909
all 3910
all 3911
all 3912
* 540 1950
s 3914
= 212 3915
imp 3916 80
all 3917
imp 3918 80
* 1 3915
+ 3920 118
= 3595 3921
imp 3922 80
all 3923
imp 3924 80
imp 3925 80
imp 3919 3926
imp 3927 80
imp 3928 610
imp 3929 80
imp 3930 80
all 3931
imp 3932 80
imp 3933 80
all 3934
imp 3935 80
imp 3936 80
all 3937
imp 3938 80
imp 3939 80
all 3940
imp 3941 80
imp 3942 481
imp 3943 80
imp 3944 80
imp 309 3945
imp 3946 80
imp 3947 80
all 3948
imp 3949 80
imp 3950 80
all 3951
imp 3952 80
imp 537 3953
all 3954
imp 3955 80
imp 533 3956
imp 3957 80
imp 3958 80
imp 344 3959
imp 3960 80
imp 3961 80
all 3962
imp 3963 80
imp 3964 80
all 3965
imp 3966 80
* 673 3797
s 3968
= 212 3969
imp 3970 80
all 3971
imp 3972 80
v n33
* 1 3969
+ 3975 118
= 3974 3976
imp 3977 80
all 3978
imp 3979 80
imp 3980 80
imp 3973 3981
imp 3982 80
imp 3983 744
imp 3984 80
imp 3985 80
all 3986
imp 3987 80
imp 3988 80
all 3989
imp 3990 80
imp 3991 80
all 3992
imp 3993 80
imp 3994 80
all 3995
imp 3996 80
imp 3997 481
imp 3998 80
imp 3999 80
imp 309 4000
imp 4001 80
imp 4002 80
all 4003
imp 4004 80
imp 4005 80
all 4006
imp 4007 80
imp 670 4008
all 4009
imp 4010 80
imp 666 4011
imp 4012 80
imp 4013 80
imp 344 4014
imp 4015 80
imp 4016 80
all 4017
imp 4018 80
imp 4019 80
all 4020
imp 4021 80
* 787 1742
s 4023
= 212 4024
imp 4025 80
all 4026
imp 4027 80
* 1 4024
+ 4029 118
= 1821 4030
imp 4031 80
all 4032
imp 4033 80
imp 4034 80
imp 4028 4035
imp 4036 80
imp 4037 858
imp 4038 80
imp 4039 80
all 4040
imp 4041 80
imp 4042 80
all 4043
imp 4044 80
imp 4045 80
all 4046
imp 4047 80
imp 4048 80
all 4049
imp 4050 80
imp 4051 874
imp 4052 80
imp 4053 80
imp 4022 4054
imp 4055 80
imp 4056 80
all 4057
imp 4058 80
imp 4059 80
all 4060
imp 4061 80
imp 3967 4062
all 4063
all 4064
all 4065
all 4066
all 4067
all 4068
all 4069
all 4070
= 3797 549
imp 4072 80
all 4073
imp 4074 80
imp 4075 80
imp 546 4076
imp 4077 80
imp 4078 610
imp 4079 80
imp 4080 80
all 4081
imp 4082 80
imp 4083 80
all 4084
imp 4085 80
imp 4086 80
all 4087
imp 4088 80
imp 4089 80
all 4090
imp 4091 80
imp 4092 481
imp 4093 80
imp 4094 80
imp 309 4095
imp 4096 80
imp 4097 80
all 4098
imp 4099 80
imp 4100 80
all 4101
imp 4102 80
imp 537 4103
all 4104
imp 4105 80
imp 533 4106
imp 4107 80
imp 4108 80
imp 344 4109
imp 4110 80
imp 4111 80
all 4112
imp 4113 80
imp 4114 80
all 4115
imp 4116 80
v n34
= 4118 683
imp 4119 80
all 4120
imp 4121 80
imp 4122 80
imp 680 4123
imp 4124 80
imp 4125 744
imp 4126 80
imp 4127 80
all 4128
imp 4129 80
imp 4130 80
all 4131
imp 4132 80
imp 4133 80
all 4134
imp 4135 80
imp 4136 80
all 4137
imp 4138 80
imp 4139 481
imp 4140 80
imp 4141 80
imp 309 4142
imp 4143 80
imp 4144 80
all 4145
imp 4146 80
imp 4147 80
all 4148
imp 4149 80
imp 670 4150
all 4151
imp 4152 80
imp 666 4153
imp 4154 80
imp 4155 80
imp 344 4156
imp 4157 80
imp 4158 80
all 4159
imp 4160 80
imp 4161 80
all 4162
imp 4163 80
= 1893 795
imp 4165 80
all 4166
imp 4167 80
imp 4168 80
imp 793 4169
imp 4170 80
imp 4171 858
imp 4172 80
imp 4173 80
all 4174
imp 4175 80
imp 4176 80
all 4177
imp 4178 80
imp 4179 80
all 4180
imp 4181 80
imp 4182 80
all 4183
imp 4184 80
imp 4185 874
imp 4186 80
imp 4187 80
imp 4164 4188
imp 4189 80
imp 4190 80
all 4191
imp 4192 80
imp 4193 80
all 4194
imp 4195 80
imp 4117 4196
all 4197
all 4198
all 4199
all 4200
all 4201
all 4202
all 4203
all 4204
all 4205
spec 896 403 1218
spec 4206 420 4207
spec 4071 425 4208
spec 3913 834 4209
spec 3726 785 4210
spec 3516 365 4211
spec 3299 650 4212
spec 3117 213 4213
spec 2906 118 4214
spec 2687 5 4215
spec 2482 1 4216
mp 1233 4217 1218
* 118 650
* 234 4219
= 25 4220
imp 4221 80
all 4222
imp 4223 80
* 213 365
* 211 4225
= 104 4226
imp 4227 80
all 4228
imp 4229 80
= 19 4226
imp 4231 80
all 4232
imp 4233 80
= 104 18
imp 4235 80
all 4236
imp 4237 80
+ 103 17
= 119 4239
imp 4240 80
all 4241
imp 4242 80
+ 4239 1
= 4244 5
imp 4245 80
all 4246
imp 4247 80
= 119 5
imp 4249 80
all 4250
imp 4251 80
imp 4248 4252
imp 4243 4253
+ 213 1
= 4255 17
imp 4256 80
all 4257
imp 4258 80
= 4255 5
imp 4260 80
all 4261
imp 4262 80
imp 99 4263
imp 4259 4264
all 4265
spec 116 17 1218
spec 4266 8 4267
spec 4254 4220 4268
= 103 1
imp 4270 4252
spec 101 17 1218
spec 4271 8 4272
mp 873 4273 1218
mp 4238 4269 4274
* 118 4225
+ 4276 4225
+ 4277 1
= 4278 4226
imp 4279 80
all 4280
imp 4281 80
= 19 4277
imp 4283 80
all 4284
imp 4285 80
* 650 785
* 213 4287
+ 4288 4287
= 4244 4289
imp 4290 80
all 4291
imp 4292 80
+ 4289 1
= 4294 5
imp 4295 80
all 4296
imp 4297 80
imp 4298 4248
imp 4293 4299
+ 118 103
+ 4301 1
= 4302 17
imp 4303 80
all 4304
imp 4305 80
= 4302 5
imp 4307 80
all 4308
imp 4309 80
imp 99 4310
imp 4306 4311
all 4312
* 103 4219
+ 4314 4219
spec 116 8 1218
spec 4313 4315 4316
spec 4300 4220 4317
= 8 4225
imp 4319 80
all 4320
imp 4321 80
= 25 4276
imp 4323 80
all 4324
imp 4325 80
= 104 4288
imp 4327 80
all 4328
imp 4329 80
+ 4288 5
= 4244 4331
imp 4332 80
all 4333
imp 4334 80
imp 99 4335
imp 4330 4336
* 365 834
* 650 4338
= 119 4339
imp 4340 80
all 4341
imp 4342 80
+ 4339 5
= 125 4344
imp 4345 80
all 4346
imp 4347 80
imp 99 4348
imp 4343 4349
all 4350
= 4255 103
imp 4352 80
all 4353
imp 4354 80
+ 213 17
+ 4356 1
= 4357 126
imp 4358 80
all 4359
imp 4360 80
imp 99 4361
imp 4355 4362
all 4363
all 4364
spec 135 5 1218
spec 4365 4314 4366
spec 4351 1 4367
spec 4337 4219 4368
= 119 420
imp 4370 80
all 4371
imp 4372 80
= 4255 403
imp 4374 80
all 4375
imp 4376 80
= 345 2307
imp 4378 80
all 4379
imp 4380 80
+ 2312 103
= 17 4382
imp 4383 80
all 4384
imp 4385 80
imp 4386 80
imp 4381 4387
imp 4388 80
imp 4389 2391
imp 4390 80
imp 4391 80
imp 344 4392
imp 4393 80
imp 4394 80
all 4395
imp 4396 80
imp 4397 80
all 4398
imp 4399 80
= 8 4288
imp 4401 80
all 4402
imp 4403 80
imp 4400 4404
imp 4377 4405
spec 4406 5 1218
= 212 420
imp 4408 80
all 4409
imp 4410 80
= 119 211
imp 4412 80
all 4413
imp 4414 80
= 4255 214
imp 4416 80
all 4417
imp 4418 80
+ 214 1
= 4420 5
imp 4421 80
all 4422
imp 4423 80
imp 4424 4263
imp 4419 4425
+ 650 1
= 4427 17
imp 4428 80
all 4429
imp 4430 80
= 4427 5
imp 4432 80
all 4433
imp 4434 80
imp 99 4435
imp 4431 4436
all 4437
spec 116 103 1218
spec 4438 234 4439
spec 4426 425 4440
spec 93 103 1218
mp 4415 4441 4442
mp 4411 4443 1218
mp 4373 4407 4444
mp 2145 4445 1218
mp 4326 4369 4446
= 160 410
imp 4448 80
all 4449
imp 4450 80
* 159 425
s 4452
= 7 4453
imp 4454 80
all 4455
imp 4456 80
* 1 4453
+ 4458 5
= 420 4459
imp 4460 80
all 4461
imp 4462 80
imp 4463 80
imp 4457 4464
imp 4465 80
= 7 2435
imp 4467 80
all 4468
imp 4469 80
imp 4466 4470
imp 4451 4471
all 4472
all 4473
s 425
+ 4475 1
= 4476 650
imp 4477 80
all 4478
imp 4479 80
= 212 425
imp 4481 80
all 4482
imp 4483 80
= 345 363
imp 4485 80
all 4486
imp 4487 80
* 118 363
+ 4489 103
s 4490
* 4491 368
s 4492
= 160 4493
imp 4494 80
all 4495
imp 4496 80
* 1 4493
+ 4498 17
= 375 4499
imp 4500 80
all 4501
imp 4502 80
imp 4503 80
imp 4497 4504
imp 4505 80
* 4491 385
s 4507
= 7 4508
imp 4509 80
all 4510
imp 4511 80
* 1 4508
+ 4513 5
= 392 4514
imp 4515 80
all 4516
imp 4517 80
imp 4518 80
imp 4512 4519
imp 4520 80
= 19 834
imp 4522 80
all 4523
imp 4524 80
imp 4525 947
imp 4526 80
imp 4521 4527
imp 4506 4528
imp 4488 4529
imp 4484 4530
all 4531
all 4532
all 4533
all 4534
= 345 385
imp 4536 80
all 4537
imp 4538 80
* 118 385
+ 4540 103
s 4541
* 4542 375
s 4543
= 160 4544
imp 4545 80
all 4546
imp 4547 80
* 1 4544
+ 4549 17
= 547 4550
imp 4551 80
all 4552
imp 4553 80
imp 4554 80
imp 4548 4555
imp 4556 80
* 4542 392
s 4558
= 7 4559
imp 4560 80
all 4561
imp 4562 80
* 1 4559
+ 4564 5
= 368 4565
imp 4566 80
all 4567
imp 4568 80
imp 4569 80
imp 4563 4570
imp 4571 80
= 19 425
imp 4573 80
all 4574
imp 4575 80
imp 4576 947
imp 4577 80
imp 4572 4578
imp 4557 4579
imp 4539 4580
imp 4411 4581
all 4582
all 4583
all 4584
all 4585
s 420
+ 4587 1
= 4588 365
imp 4589 80
all 4590
imp 4591 80
= 160 362
imp 4593 80
all 4594
imp 4595 80
* 159 420
s 4597
= 7 4598
imp 4599 80
all 4600
imp 4601 80
* 1 4598
+ 4603 5
= 403 4604
imp 4605 80
all 4606
imp 4607 80
imp 4608 80
imp 4602 4609
imp 4610 80
= 7 4475
imp 4612 80
all 4613
imp 4614 80
imp 4611 4615
imp 4596 4616
all 4617
all 4618
= 4420 403
imp 4620 80
all 4621
imp 4622 80
= 8 4287
imp 4624 80
all 4625
imp 4626 80
imp 2470 4627
imp 4623 4628
imp 4619 4629
imp 4592 4630
imp 4586 4631
= 212 403
imp 4633 80
all 4634
imp 4635 80
= 345 392
imp 4637 80
all 4638
imp 4639 80
* 118 392
+ 4641 103
s 4642
* 4643 547
s 4644
= 160 4645
imp 4646 80
all 4647
imp 4648 80
* 1 4645
+ 4650 17
= 674 4651
imp 4652 80
all 4653
imp 4654 80
imp 4655 80
imp 4649 4656
imp 4657 80
* 4643 368
s 4659
= 7 4660
imp 4661 80
all 4662
imp 4663 80
* 1 4660
+ 4665 5
= 375 4666
imp 4667 80
all 4668
imp 4669 80
imp 4670 80
imp 4664 4671
imp 4672 80
= 19 420
imp 4674 80
all 4675
imp 4676 80
imp 4677 947
imp 4678 80
imp 4673 4679
imp 4658 4680
imp 4640 4681
imp 4636 4682
all 4683
all 4684
all 4685
all 4686
s 403
+ 4688 1
= 4689 785
imp 4690 80
all 4691
imp 4692 80
= 160 363
imp 4694 80
all 4695
imp 4696 80
* 159 403
s 4698
= 7 4699
imp 4700 80
all 4701
imp 4702 80
* 1 4699
+ 4704 5
= 410 4705
imp 4706 80
all 4707
imp 4708 80
imp 4709 80
imp 4703 4710
imp 4711 80
= 7 4587
imp 4713 80
all 4714
imp 4715 80
imp 4712 4716
imp 4697 4717
all 4718
all 4719
+ 1248 650
s 4721
* 4722 547
s 4723
= 212 4724
imp 4725 80
all 4726
imp 4727 80
* 1 4724
+ 4729 118
= 674 4730
imp 4731 80
all 4732
imp 4733 80
imp 4734 80
imp 4728 4735
imp 4736 80
* 4722 368
s 4738
= 345 4739
imp 4740 80
all 4741
imp 4742 80
* 1 4739
+ 4744 103
= 375 4745
imp 4746 80
all 4747
imp 4748 80
imp 4749 80
imp 4743 4750
imp 4751 80
* 651 362
s 4753
= 160 4754
imp 4755 80
all 4756
imp 4757 80
* 1 4754
+ 4759 17
= 363 4760
imp 4761 80
all 4762
imp 4763 80
imp 4764 80
imp 4758 4765
imp 4766 80
imp 4767 1313
imp 4768 80
imp 4769 80
imp 4752 4770
imp 4771 80
imp 4772 80
imp 4737 4773
imp 4774 80
imp 4775 80
all 4776
imp 4777 80
imp 4778 80
all 4779
imp 4780 80
imp 4781 80
all 4782
imp 4783 80
imp 4784 80
all 4785
imp 4786 80
= 8 4338
imp 4788 80
all 4789
imp 4790 80
imp 4787 4791
imp 4451 4792
imp 4720 4793
imp 4693 4794
imp 4687 4795
all 4796
= 212 410
imp 4798 80
all 4799
imp 4800 80
= 345 368
imp 4802 80
all 4803
imp 4804 80
* 118 368
+ 4806 103
s 4807
* 4808 674
s 4809
= 160 4810
imp 4811 80
all 4812
imp 4813 80
* 1 4810
+ 4815 17
= 681 4816
imp 4817 80
all 4818
imp 4819 80
imp 4820 80
imp 4814 4821
imp 4822 80
* 4808 375
s 4824
= 7 4825
imp 4826 80
all 4827
imp 4828 80
* 1 4825
+ 4830 5
= 547 4831
imp 4832 80
all 4833
imp 4834 80
imp 4835 80
imp 4829 4836
imp 4837 80
imp 4838 949
imp 4823 4839
imp 4805 4840
imp 4801 4841
all 4842
all 4843
all 4844
all 4845
s 410
+ 4847 1
= 4848 834
imp 4849 80
all 4850
imp 4851 80
= 160 385
imp 4853 80
all 4854
imp 4855 80
* 159 410
s 4857
= 7 4858
imp 4859 80
all 4860
imp 4861 80
* 1 4858
+ 4863 5
= 362 4864
imp 4865 80
all 4866
imp 4867 80
imp 4868 80
imp 4862 4869
imp 4870 80
= 7 4688
imp 4872 80
all 4873
imp 4874 80
imp 4871 4875
imp 4856 4876
all 4877
all 4878
+ 671 650
s 4880
* 4881 674
s 4882
= 212 4883
imp 4884 80
all 4885
imp 4886 80
* 1 4883
+ 4888 118
= 681 4889
imp 4890 80
all 4891
imp 4892 80
imp 4893 80
imp 4887 4894
imp 4895 80
* 4881 375
s 4897
= 345 4898
imp 4899 80
all 4900
imp 4901 80
* 1 4898
+ 4903 103
= 547 4904
imp 4905 80
all 4906
imp 4907 80
imp 4908 80
imp 4902 4909
imp 4910 80
* 651 363
s 4912
= 160 4913
imp 4914 80
all 4915
imp 4916 80
* 1 4913
+ 4918 17
= 385 4919
imp 4920 80
all 4921
imp 4922 80
imp 4923 80
imp 4917 4924
imp 4925 80
imp 4926 738
imp 4927 80
imp 4928 80
imp 4911 4929
imp 4930 80
imp 4931 80
imp 4896 4932
imp 4933 80
imp 4934 80
all 4935
imp 4936 80
imp 4937 80
all 4938
imp 4939 80
imp 4940 80
all 4941
imp 4942 80
imp 4943 80
all 4944
imp 4945 80
* 103 425
= 8 4947
imp 4948 80
all 4949
imp 4950 80
imp 4946 4951
imp 4596 4952
imp 4879 4953
imp 4852 4954
imp 4846 4955
all 4956
all 4957
= 345 375
imp 4959 80
all 4960
imp 4961 80
* 118 375
+ 4963 103
s 4964
* 4965 681
s 4966
= 160 4967
imp 4968 80
all 4969
imp 4970 80
* 1 4967
+ 4972 17
= 1399 4973
imp 4974 80
all 4975
imp 4976 80
imp 4977 80
imp 4971 4978
imp 4979 80
* 4965 547
s 4981
= 7 4982
imp 4983 80
all 4984
imp 4985 80
* 1 4982
+ 4987 5
= 674 4988
imp 4989 80
all 4990
imp 4991 80
imp 4992 80
imp 4986 4993
imp 4994 80
imp 4995 949
imp 4980 4996
imp 4962 4997
imp 904 4998
all 4999
all 5000
all 5001
all 5002
s 362
+ 5004 1
= 5005 118
imp 5006 80
all 5007
imp 5008 80
= 160 392
imp 5010 80
all 5011
imp 5012 80
* 159 362
s 5014
= 7 5015
imp 5016 80
all 5017
imp 5018 80
* 1 5015
+ 5020 5
= 363 5021
imp 5022 80
all 5023
imp 5024 80
imp 5025 80
imp 5019 5026
imp 5027 80
= 7 4847
imp 5029 80
all 5030
imp 5031 80
imp 5028 5032
imp 5013 5033
all 5034
all 5035
+ 1390 650
s 5037
* 5038 681
s 5039
= 212 5040
imp 5041 80
all 5042
imp 5043 80
* 1 5040
+ 5045 118
= 1399 5046
imp 5047 80
all 5048
imp 5049 80
imp 5050 80
imp 5044 5051
imp 5052 80
* 5038 547
s 5054
= 345 5055
imp 5056 80
all 5057
imp 5058 80
* 1 5055
+ 5060 103
= 674 5061
imp 5062 80
all 5063
imp 5064 80
imp 5065 80
imp 5059 5066
imp 5067 80
* 651 385
s 5069
= 160 5070
imp 5071 80
all 5072
imp 5073 80
* 1 5070
+ 5075 17
= 392 5076
imp 5077 80
all 5078
imp 5079 80
imp 5080 80
imp 5074 5081
imp 5082 80
imp 5083 2260
imp 5084 80
imp 5085 80
imp 5068 5086
imp 5087 80
imp 5088 80
imp 5053 5089
imp 5090 80
imp 5091 80
all 5092
imp 5093 80
imp 5094 80
all 5095
imp 5096 80
imp 5097 80
all 5098
imp 5099 80
imp 5100 80
all 5101
imp 5102 80
* 103 420
= 8 5104
imp 5105 80
all 5106
imp 5107 80
imp 5103 5108
imp 4697 5109
imp 5036 5110
imp 5009 5111
imp 5003 5112
all 5113
all 5114
all 5115
= 345 547
imp 5117 80
all 5118
imp 5119 80
* 118 547
+ 5121 103
s 5122
* 5123 1399
s 5124
= 160 5125
imp 5126 80
all 5127
imp 5128 80
* 1 5125
+ 5130 17
= 1495 5131
imp 5132 80
all 5133
imp 5134 80
imp 5135 80
imp 5129 5136
imp 5137 80
* 5123 674
s 5139
= 7 5140
imp 5141 80
all 5142
imp 5143 80
* 1 5140
+ 5145 5
= 681 5146
imp 5147 80
all 5148
imp 5149 80
imp 5150 80
imp 5144 5151
imp 5152 80
imp 5153 949
imp 5138 5154
imp 5120 5155
imp 904 5156
all 5157
all 5158
all 5159
all 5160
s 363
+ 5162 1
= 5163 118
imp 5164 80
all 5165
imp 5166 80
= 160 368
imp 5168 80
all 5169
imp 5170 80
* 159 363
s 5172
= 7 5173
imp 5174 80
all 5175
imp 5176 80
* 1 5173
+ 5178 5
= 385 5179
imp 5180 80
all 5181
imp 5182 80
imp 5183 80
imp 5177 5184
imp 5185 80
imp 5186 985
imp 5171 5187
all 5188
all 5189
+ 1486 650
s 5191
* 5192 1399
s 5193
= 212 5194
imp 5195 80
all 5196
imp 5197 80
* 1 5194
+ 5199 118
= 1495 5200
imp 5201 80
all 5202
imp 5203 80
imp 5204 80
imp 5198 5205
imp 5206 80
* 5192 674
s 5208
= 345 5209
imp 5210 80
all 5211
imp 5212 80
* 1 5209
+ 5214 103
= 681 5215
imp 5216 80
all 5217
imp 5218 80
imp 5219 80
imp 5213 5220
imp 5221 80
* 651 392
s 5223
= 160 5224
imp 5225 80
all 5226
imp 5227 80
* 1 5224
+ 5229 17
= 368 5230
imp 5231 80
all 5232
imp 5233 80
imp 5234 80
imp 5228 5235
imp 5236 80
imp 5237 852
imp 5238 80
imp 5239 80
imp 5222 5240
imp 5241 80
imp 5242 80
imp 5207 5243
imp 5244 80
imp 5245 80
all 5246
imp 5247 80
imp 5248 80
all 5249
imp 5250 80
imp 5251 80
all 5252
imp 5253 80
imp 5254 80
all 5255
imp 5256 80
imp 5257 1065
imp 4856 5258
imp 5190 5259
imp 5167 5260
imp 5161 5261
all 5262
all 5263
all 5264
all 5265
= 345 674
imp 5267 80
all 5268
imp 5269 80
* 118 674
+ 5271 103
s 5272
* 5273 1495
s 5274
= 160 5275
imp 5276 80
all 5277
imp 5278 80
* 1 5275
+ 5280 17
= 1584 5281
imp 5282 80
all 5283
imp 5284 80
imp 5285 80
imp 5279 5286
imp 5287 80
* 5273 681
s 5289
= 7 5290
imp 5291 80
all 5292
imp 5293 80
* 1 5290
+ 5295 5
= 1399 5296
imp 5297 80
all 5298
imp 5299 80
imp 5300 80
imp 5294 5301
imp 5302 80
imp 5303 949
imp 5288 5304
imp 5270 5305
imp 904 5306
all 5307
all 5308
all 5309
all 5310
s 385
+ 5312 1
= 5313 118
imp 5314 80
all 5315
imp 5316 80
= 160 375
imp 5318 80
all 5319
imp 5320 80
= 392 974
imp 5322 80
all 5323
imp 5324 80
imp 5325 80
imp 972 5326
imp 5327 80
imp 5328 985
imp 5321 5329
all 5330
all 5331
+ 1575 650
s 5333
* 5334 1495
s 5335
= 212 5336
imp 5337 80
all 5338
imp 5339 80
* 1 5336
+ 5341 118
= 1584 5342
imp 5343 80
all 5344
imp 5345 80
imp 5346 80
imp 5340 5347
imp 5348 80
* 5334 681
s 5350
= 345 5351
imp 5352 80
all 5353
imp 5354 80
* 1 5351
+ 5356 103
= 1399 5357
imp 5358 80
all 5359
imp 5360 80
imp 5361 80
imp 5355 5362
imp 5363 80
= 375 1033
imp 5365 80
all 5366
imp 5367 80
imp 5368 80
imp 1031 5369
imp 5370 80
imp 5371 852
imp 5372 80
imp 5373 80
imp 5364 5374
imp 5375 80
imp 5376 80
imp 5349 5377
imp 5378 80
imp 5379 80
all 5380
imp 5381 80
imp 5382 80
all 5383
imp 5384 80
imp 5385 80
all 5386
imp 5387 80
imp 5388 80
all 5389
imp 5390 80
imp 5391 1065
imp 5013 5392
imp 5332 5393
imp 5317 5394
imp 5311 5395
all 5396
all 5397
all 5398
all 5399
all 5400
= 345 681
imp 5402 80
all 5403
imp 5404 80
* 118 681
+ 5406 103
s 5407
* 5408 1584
s 5409
= 160 5410
imp 5411 80
all 5412
imp 5413 80
* 1 5410
+ 5415 17
= 1664 5416
imp 5417 80
all 5418
imp 5419 80
imp 5420 80
imp 5414 5421
imp 5422 80
* 5408 1399
s 5424
= 7 5425
imp 5426 80
all 5427
imp 5428 80
* 1 5425
+ 5430 5
= 1495 5431
imp 5432 80
all 5433
imp 5434 80
imp 5435 80
imp 5429 5436
imp 5437 80
imp 5438 949
imp 5423 5439
imp 5405 5440
imp 904 5441
all 5442
all 5443
all 5444
all 5445
s 392
+ 5447 1
= 5448 118
imp 5449 80
all 5450
imp 5451 80
= 160 547
imp 5453 80
all 5454
imp 5455 80
imp 5456 986
all 5457
all 5458
+ 2497 650
s 5460
* 5461 1584
s 5462
= 212 5463
imp 5464 80
all 5465
imp 5466 80
* 1 5463
+ 5468 118
= 1664 5469
imp 5470 80
all 5471
imp 5472 80
imp 5473 80
imp 5467 5474
imp 5475 80
* 5461 1399
s 5477
= 345 5478
imp 5479 80
all 5480
imp 5481 80
* 1 5478
+ 5483 103
= 1495 5484
imp 5485 80
all 5486
imp 5487 80
imp 5488 80
imp 5482 5489
imp 5490 80
imp 5491 1043
imp 5492 80
imp 5493 80
imp 5476 5494
imp 5495 80
imp 5496 80
all 5497
imp 5498 80
imp 5499 80
all 5500
imp 5501 80
imp 5502 80
all 5503
imp 5504 80
imp 5505 80
all 5506
imp 5507 80
imp 5508 1065
imp 5171 5509
imp 5459 5510
imp 5452 5511
imp 5446 5512
all 5513
all 5514
all 5515
all 5516
all 5517
all 5518
= 345 1399
imp 5520 80
all 5521
imp 5522 80
* 118 1399
+ 5524 103
s 5525
* 5526 1664
s 5527
= 160 5528
imp 5529 80
all 5530
imp 5531 80
* 1 5528
+ 5533 17
= 1742 5534
imp 5535 80
all 5536
imp 5537 80
imp 5538 80
imp 5532 5539
imp 5540 80
* 5526 1495
s 5542
= 7 5543
imp 5544 80
all 5545
imp 5546 80
* 1 5543
+ 5548 5
= 1584 5549
imp 5550 80
all 5551
imp 5552 80
imp 5553 80
imp 5547 5554
imp 5555 80
imp 5556 949
imp 5541 5557
imp 5523 5558
imp 904 5559
all 5560
all 5561
all 5562
all 5563
= 160 674
imp 5565 80
all 5566
imp 5567 80
imp 5568 986
all 5569
all 5570
* 403 1399
+ 5572 650
s 5573
* 5574 1664
s 5575
= 212 5576
imp 5577 80
all 5578
imp 5579 80
* 1 5576
+ 5581 118
= 1742 5582
imp 5583 80
all 5584
imp 5585 80
imp 5586 80
imp 5580 5587
imp 5588 80
* 5574 1495
s 5590
= 345 5591
imp 5592 80
all 5593
imp 5594 80
* 1 5591
+ 5596 103
= 1584 5597
imp 5598 80
all 5599
imp 5600 80
imp 5601 80
imp 5595 5602
imp 5603 80
imp 5604 1043
imp 5605 80
imp 5606 80
imp 5589 5607
imp 5608 80
imp 5609 80
all 5610
imp 5611 80
imp 5612 80
all 5613
imp 5614 80
imp 5615 80
all 5616
imp 5617 80
imp 5618 80
all 5619
imp 5620 80
imp 5621 1065
imp 5321 5622
imp 5571 5623
imp 962 5624
imp 5564 5625
all 5626
all 5627
all 5628
all 5629
all 5630
all 5631
all 5632
* 911 1742
s 5634
= 160 5635
imp 5636 80
all 5637
imp 5638 80
* 1 5635
+ 5640 17
= 1821 5641
imp 5642 80
all 5643
imp 5644 80
imp 5645 80
imp 5639 5646
imp 5647 80
* 911 1584
s 5649
= 7 5650
imp 5651 80
all 5652
imp 5653 80
* 1 5650
+ 5655 5
= 1664 5656
imp 5657 80
all 5658
imp 5659 80
imp 5660 80
imp 5654 5661
imp 5662 80
imp 5663 949
imp 5648 5664
imp 908 5665
imp 904 5666
all 5667
all 5668
all 5669
all 5670
* 995 1742
s 5672
= 212 5673
imp 5674 80
all 5675
imp 5676 80
* 1 5673
+ 5678 118
= 1821 5679
imp 5680 80
all 5681
imp 5682 80
imp 5683 80
imp 5677 5684
imp 5685 80
* 995 1584
s 5687
= 345 5688
imp 5689 80
all 5690
imp 5691 80
* 1 5688
+ 5693 103
= 1664 5694
imp 5695 80
all 5696
imp 5697 80
imp 5698 80
imp 5692 5699
imp 5700 80
imp 5701 1043
imp 5702 80
imp 5703 80
imp 5686 5704
imp 5705 80
imp 5706 80
all 5707
imp 5708 80
imp 5709 80
all 5710
imp 5711 80
imp 5712 80
all 5713
imp 5714 80
imp 5715 80
all 5716
imp 5717 80
imp 5718 1065
imp 993 5719
imp 989 5720
imp 962 5721
imp 5671 5722
all 5723
all 5724
all 5725
all 5726
all 5727
all 5728
all 5729
all 5730
* 911 1821
s 5732
= 160 5733
imp 5734 80
all 5735
imp 5736 80
* 1 5733
+ 5738 17
= 1893 5739
imp 5740 80
all 5741
imp 5742 80
imp 5743 80
imp 5737 5744
imp 5745 80
= 1742 934
imp 5747 80
all 5748
imp 5749 80
imp 5750 80
imp 932 5751
imp 5752 80
imp 5753 949
imp 5746 5754
imp 908 5755
imp 904 5756
all 5757
all 5758
all 5759
all 5760
* 995 1821
s 5762
= 212 5763
imp 5764 80
all 5765
imp 5766 80
* 1 5763
+ 5768 118
= 1893 5769
imp 5770 80
all 5771
imp 5772 80
imp 5773 80
imp 5767 5774
imp 5775 80
= 1742 1018
imp 5777 80
all 5778
imp 5779 80
imp 5780 80
imp 1016 5781
imp 5782 80
imp 5783 1043
imp 5784 80
imp 5785 80
imp 5776 5786
imp 5787 80
imp 5788 80
all 5789
imp 5790 80
imp 5791 80
all 5792
imp 5793 80
imp 5794 80
all 5795
imp 5796 80
imp 5797 80
all 5798
imp 5799 80
imp 5800 1065
imp 993 5801
imp 989 5802
imp 962 5803
imp 5761 5804
all 5805
all 5806
all 5807
all 5808
all 5809
all 5810
all 5811
all 5812
all 5813
* 911 1893
s 5815
= 160 5816
imp 5817 80
all 5818
imp 5819 80
* 1 5816
+ 5821 17
= 1950 5822
imp 5823 80
all 5824
imp 5825 80
imp 5826 80
imp 5820 5827
imp 5828 80
imp 5829 950
imp 908 5830
imp 904 5831
all 5832
all 5833
all 5834
all 5835
* 995 1893
s 5837
= 212 5838
imp 5839 80
all 5840
imp 5841 80
* 1 5838
+ 5843 118
= 1950 5844
imp 5845 80
all 5846
imp 5847 80
imp 5848 80
imp 5842 5849
imp 5850 80
imp 5851 1046
imp 5852 80
imp 5853 80
all 5854
imp 5855 80
imp 5856 80
all 5857
imp 5858 80
imp 5859 80
all 5860
imp 5861 80
imp 5862 80
all 5863
imp 5864 80
imp 5865 1065
imp 993 5866
imp 989 5867
imp 962 5868
imp 5836 5869
all 5870
all 5871
all 5872
all 5873
all 5874
all 5875
all 5876
all 5877
all 5878
all 5879
= 3595 919
imp 5881 80
all 5882
imp 5883 80
imp 5884 80
imp 917 5885
imp 5886 80
imp 5887 950
imp 908 5888
imp 904 5889
all 5890
all 5891
all 5892
all 5893
= 3595 1003
imp 5895 80
all 5896
imp 5897 80
imp 5898 80
imp 1001 5899
imp 5900 80
imp 5901 1046
imp 5902 80
imp 5903 80
all 5904
imp 5905 80
imp 5906 80
all 5907
imp 5908 80
imp 5909 80
all 5910
imp 5911 80
imp 5912 80
all 5913
imp 5914 80
imp 5915 1065
imp 993 5916
imp 989 5917
imp 962 5918
imp 5894 5919
all 5920
all 5921
all 5922
all 5923
all 5924
all 5925
all 5926
all 5927
all 5928
all 5929
all 5930
spec 1082 362 1218
spec 5931 410 5932
spec 5880 403 5933
spec 5814 420 5934
spec 5731 425 5935
spec 5633 834 5936
spec 5519 785 5937
spec 5401 365 5938
spec 5266 650 5939
spec 5116 213 5940
spec 4958 118 5941
spec 4797 103 5942
spec 4632 1 5943
mp 4535 5944 1218
mp 4480 5945 1218
mp 4474 5946 1218
mp 4411 5947 1218
mp 2212 5948 1218
mp 4322 4447 5949
mp 4286 4318 5950
= 4315 4220
= 4277 1
imp 5953 4298
spec 101 4315 1218
spec 5954 4220 5955
= 1 4226
= 4226 1
+ 51 103
* 5959 4219
+ 51 118
* 5961 4225
= 5962 1
+ 4219 4314
+ 4225 1
+ 1 4225
= 5965 5966
spec 15 4219 1218
spec 5967 4314 5968
* 51 4219
+ 5970 4314
* 51 4225
+ 5972 4276
+ 1 4276
= 5973 5974
spec 53 4219 1218
refl 5971
law 5977
subst 5975 5970 4219 5976 5978
* 5961 1
* 118 1
+ 52 5981
= 5980 5982
+ 51 5
* 5984 1
+ 52 56
= 5985 5986
all 5987
spec 77 51 1218
spec 5988 103 5989
spec 5983 4219 5990
subst 5963 5971 5964 5979 5991
subst 5963 5964 4315 5969 5992
* 1 4225
= 4226 5994
= 211 1
+ 103 51
+ 1 118
= 119 5998
spec 15 103 1218
spec 5999 51 6000
+ 118 51
= 1 6002
= 6002 1
+ 103 0
s 6005
+ 118 0
s 6007
= 6008 176
add0 103
law 6010
refl 6006
law 6012
subst 6009 6005 103 6011 6013
addS 103 0
law 6015
subst 6004 6006 234 6014 6016
refl 5997
law 6018
subst 6003 5997 234 6017 6019
subst 5996 5997 5959 6001 6020
refl 4220
law 6022
subst 5995 234 5959 6021 6023
subst 5958 5960 4315 5993 6024
subst 5957 4220 4315 6025 6023
mp 5952 5956 6026
mp 4282 5951 6027
mp 4234 4275 6028
intro 6029
mp 873 1218 1218
intro 6031
intro 6032
mp 2213 1218 6033
intro 6034
dne 6035
mp 873 6030 6036
intro 6037
mp 2212 1218 1218
intro 6039
intro 6040
mp 2213 1218 6041
intro 6042
dne 6043
mp 2212 6038 6044
intro 6045
mp 2214 1218 1218
intro 6047
intro 6048
mp 2216 1218 6049
intro 6050
dne 6051
mp 2214 6046 6052
intro 6053
mp 2145 1218 1218
intro 6055
intro 6056
mp 2216 1218 6057
intro 6058
dne 6059
mp 2145 6054 6060
intro 6061
mp 2217 6062 1218
mp 4230 1218 6063
intro 6064
gen 6065
mp 2219 1218 6066
intro 6067
dne 6068
mp 4224 1218 6069
intro 6070
gen 6071
mp 2222 4218 6072
intro 6073
dne 6074
intro 6075
intro 6076
gen 6077
intro 6078
gen 6079
mp 1243 2067 6080
intro 6081
intro 6082
intro 6083
gen 6084
gen 6085
gen 6086
gen 6087
gen 6088
gen 6089
gen 6090
gen 6091
gen 6092
gen 6093
gen 6094
mp 1217 1219 6095
intro 6096
= 25 4219
imp 6098 80
all 6099
imp 6100 80
= 104 4225
imp 6102 80
all 6103
imp 6104 80
= 119 4287
imp 6106 80
all 6107
imp 6108 80
= 4255 4338
imp 6110 80
all 6111
imp 6112 80
= 4302 365
imp 6114 80
all 6115
imp 6116 80
* 103 17
= 6118 0
imp 6119 80
imp 6117 6120
imp 6121 80
+ 137 139
+ 6123 1
= 6124 4338
imp 6125 80
all 6126
imp 6127 80
= 4255 6123
imp 6129 80
all 6130
imp 6131 80
* 213 103
+ 6133 137
= 4427 6134
imp 6135 80
all 6136
imp 6137 80
+ 6134 1
= 6139 5
imp 6140 80
all 6141
imp 6142 80
imp 6143 4435
imp 6138 6144
+ 365 1
= 6146 17
imp 6147 80
all 6148
imp 6149 80
= 6146 5
imp 6151 80
all 6152
imp 6153 80
imp 99 6154
imp 6150 6155
all 6156
spec 116 118 1218
spec 6157 437 6158
spec 6145 4287 6159
= 213 1
imp 6161 4435
spec 101 118 1218
spec 6162 437 6163
mp 438 6164 1218
mp 6132 6160 6165
* 365 17
* 365 5
+ 6167 6168
+ 6169 1
= 6170 4338
imp 6171 80
all 6172
imp 6173 80
= 6124 6169
imp 6175 80
all 6176
imp 6177 80
* 785 103
* 785 17
+ 6179 6180
= 6139 6181
imp 6182 80
all 6183
imp 6184 80
+ 6181 1
= 6186 5
imp 6187 80
all 6188
imp 6189 80
imp 6190 6143
imp 6185 6191
* 650 118
+ 6193 6133
+ 6194 1
= 6195 17
imp 6196 80
all 6197
imp 6198 80
= 6195 5
imp 6200 80
all 6201
imp 6202 80
imp 99 6203
imp 6199 6204
all 6205
* 650 5
* 650 1
+ 6207 6208
spec 116 437 1218
spec 6206 6209 6210
spec 6192 4287 6211
+ 139 1
= 6213 6168
imp 6214 80
all 6215
imp 6216 80
= 138 6167
imp 6218 80
all 6219
imp 6220 80
+ 6133 1
= 6222 6179
imp 6223 80
all 6224
imp 6225 80
= 138 5
imp 6227 80
all 6228
imp 6229 80
+ 6179 5
= 6139 6231
imp 6232 80
all 6233
imp 6234 80
imp 6230 6235
imp 6226 6236
+ 6193 1
* 834 118
= 6238 6239
imp 6240 80
all 6241
imp 6242 80
+ 6193 17
+ 6244 1
+ 6239 5
= 6245 6246
imp 6247 80
all 6248
imp 6249 80
imp 99 6250
imp 6243 6251
all 6252
* 365 213
+ 6254 1
= 6255 103
imp 6256 80
all 6257
imp 6258 80
+ 6254 17
+ 6260 1
= 6261 126
imp 6262 80
all 6263
imp 6264 80
imp 99 6265
imp 6259 6266
all 6267
all 6268
spec 135 139 1218
spec 6269 6207 6270
spec 6253 67 6271
spec 6237 6208 6272
= 25 17
imp 6274 80
all 6275
imp 6276 80
= 119 365
imp 6278 80
all 6279
imp 6280 80
= 4255 785
imp 6282 80
all 6283
imp 6284 80
* 785 5
= 6222 6286
imp 6287 80
all 6288
imp 6289 80
imp 112 6290
imp 6285 6291
= 4427 834
imp 6293 80
all 6294
imp 6295 80
* 650 17
+ 6297 1
* 834 5
= 6298 6299
imp 6300 80
all 6301
imp 6302 80
imp 99 6303
imp 6296 6304
all 6305
= 6146 103
imp 6307 80
all 6308
imp 6309 80
+ 6167 1
= 6311 139
imp 6312 80
all 6313
imp 6314 80
imp 99 6315
imp 6310 6316
all 6317
all 6318
spec 148 103 1218
spec 6319 650 6320
spec 6306 5 6321
spec 6292 5 6322
= 119 4301
imp 6324 80
all 6325
imp 6326 80
+ 213 118
= 4255 6328
imp 6329 80
all 6330
imp 6331 80
+ 6328 1
= 6333 5
imp 6334 80
all 6335
imp 6336 80
imp 6337 4263
imp 6332 6338
spec 4438 4239 4439
spec 6339 650 6340
+ 6007 1
= 6342 4301
imp 6343 80
all 6344
imp 6345 80
= 119 6007
imp 6347 80
all 6348
imp 6349 80
+ 213 0
= 4255 6351
imp 6352 80
all 6353
imp 6354 80
+ 6351 1
= 6356 5
imp 6357 80
all 6358
imp 6359 80
imp 6360 4263
imp 6355 6361
spec 4438 6005 4439
spec 6362 4239 6363
= 103 6005
= 118 1
imp 6366 4263
spec 101 103 1218
spec 6367 6005 6368
= 1 6007
refl 6005
law 6371
subst 6370 6005 103 6011 6372
mp 6365 6369 6373
mp 6350 6364 6374
= 4302 4301
imp 6376 80
all 6377
imp 6378 80
= 6356 6328
imp 6380 80
all 6381
imp 6382 80
imp 6337 6360
imp 6383 6384
+ 650 0
+ 6386 1
= 6387 17
imp 6388 80
all 6389
imp 6390 80
= 6387 5
imp 6392 80
all 6393
imp 6394 80
imp 99 6395
imp 6391 6396
all 6397
spec 116 6005 1218
spec 6398 4239 6399
spec 6385 4239 6400
= 2 103
imp 6402 80
all 6403
imp 6404 80
= 119 118
imp 6406 80
all 6407
imp 6408 80
= 4255 213
imp 6410 80
all 6411
imp 6412 80
+ 213 5
= 6356 6414
imp 6415 80
all 6416
imp 6417 80
imp 88 6418
imp 6413 6419
= 4427 650
imp 6421 80
all 6422
imp 6423 80
+ 650 17
+ 6425 1
+ 650 5
= 6426 6427
imp 6428 80
all 6429
imp 6430 80
imp 99 6431
imp 6424 6432
all 6433
+ 365 17
+ 6435 1
= 6436 126
imp 6437 80
all 6438
imp 6439 80
imp 99 6440
imp 6310 6441
all 6442
all 6443
spec 135 103 1218
spec 6444 103 6445
spec 6434 0 6446
spec 6420 17 6447
spec 83 103 1218
mp 6409 6448 6449
spec 88 17 1218
mp 6405 6450 6451
mp 6346 6401 6452
= 4239 4239
= 4301 1
imp 6455 6337
spec 101 4239 1218
spec 6456 4239 6457
refl 4239
law 6459
mp 6454 6458 6460
mp 6379 6453 6461
mp 6346 6375 6462
mp 6327 6341 6463
mp 6117 6464 1218
mp 6281 6323 6465
spec 83 5 1218
mp 6277 6466 6467
mp 6221 6273 6468
= 104 365
imp 6470 80
all 6471
imp 6472 80
= 119 785
imp 6474 80
all 6475
imp 6476 80
= 138 6286
imp 6478 80
all 6479
imp 6480 80
imp 99 6481
imp 6477 6482
= 4255 834
imp 6484 80
all 6485
imp 6486 80
* 213 17
+ 6488 1
= 6489 6299
imp 6490 80
all 6491
imp 6492 80
imp 99 6493
imp 6487 6494
all 6495
= 4427 103
imp 6497 80
all 6498
imp 6499 80
= 6298 139
imp 6501 80
all 6502
imp 6503 80
imp 99 6504
imp 6500 6505
all 6506
all 6507
spec 148 17 1218
spec 6508 650 6509
spec 6496 1 6510
spec 6483 1 6511
= 104 4301
imp 6513 80
all 6514
imp 6515 80
= 119 6328
imp 6517 80
all 6518
imp 6519 80
imp 6337 4252
imp 6520 6521
spec 4266 4239 4267
spec 6522 650 6523
+ 0 103
+ 6525 1
= 6526 4301
imp 6527 80
all 6528
imp 6529 80
= 104 6525
imp 6531 80
all 6532
imp 6533 80
+ 0 118
= 119 6535
imp 6536 80
all 6537
imp 6538 80
+ 6535 1
= 6540 5
imp 6541 80
all 6542
imp 6543 80
imp 6544 4252
imp 6539 6545
+ 0 17
spec 4266 6547 4267
spec 6546 4239 6548
= 17 6547
spec 4271 6547 4272
= 1 6525
spec 3 17 1218
refl 6547
law 6554
subst 6552 6547 17 6553 6555
mp 6550 6551 6556
mp 6534 6549 6557
= 6540 6328
imp 6559 80
all 6560
imp 6561 80
imp 6337 6544
imp 6562 6563
+ 0 213
+ 6565 1
= 6566 17
imp 6567 80
all 6568
imp 6569 80
= 6566 5
imp 6571 80
all 6572
imp 6573 80
imp 99 6574
imp 6570 6575
all 6576
spec 116 6547 1218
spec 6577 4239 6578
spec 6564 4239 6579
= 104 103
imp 6581 80
all 6582
imp 6583 80
= 2 118
imp 6585 80
all 6586
imp 6587 80
= 2 213
imp 6589 80
all 6590
imp 6591 80
= 6540 6414
imp 6593 80
all 6594
imp 6595 80
imp 4252 6596
imp 6592 6597
= 2 650
imp 6599 80
all 6600
imp 6601 80
+ 6547 1
= 6603 6427
imp 6604 80
all 6605
imp 6606 80
imp 99 6607
imp 6602 6608
all 6609
= 6603 126
imp 6611 80
all 6612
imp 6613 80
imp 99 6614
imp 6405 6615
all 6616
all 6617
spec 135 0 1218
spec 6618 103 6619
spec 6610 17 6620
spec 6598 17 6621
spec 88 103 1218
mp 6588 6622 6623
spec 83 17 1218
mp 6584 6624 6625
mp 6530 6580 6626
mp 6379 6627 6461
mp 6530 6558 6628
mp 6516 6524 6629
mp 6117 6630 1218
mp 6473 6512 6631
spec 83 1 1218
mp 83 6632 6633
mp 6217 6469 6634
mp 6178 6212 6635
= 6209 4287
= 6169 1
imp 6638 6190
spec 101 6209 1218
spec 6639 4287 6640
* 650 8
* 365 18
* 365 1
= 6643 6644
refl 6642
law 6646
subst 6645 8 785 1218 6647
* 1 650
* 5 650
+ 6649 6650
= 1 6643
= 6643 1
* 650 13
+ 5 17
* 365 6655
= 6656 1
+ 6208 6207
+ 6168 6167
= 6659 1
+ 6649 6207
* 5 365
+ 6662 6167
+ 6662 1
= 6663 6664
* 1 365
= 6644 6666
spec 63 650 1218
spec 6667 5 6668
refl 6661
law 6670
subst 6665 6207 6650 6669 6671
+ 1 6167
= 6659 6673
spec 6667 1 6668
refl 6658
law 6676
subst 6674 6208 6649 6675 6677
subst 6660 6661 6651 6672 6678
* 365 8
+ 6168 6644
= 6680 6681
* 785 8
* 785 1
+ 6286 6684
= 6683 6685
all 6686
spec 71 650 1218
spec 6687 1 6688
spec 6682 5 6689
subst 6657 6658 6651 6679 6690
= 25 42
spec 15 5 1218
spec 6692 1 6693
subst 6645 8 13 6694 6647
subst 6653 6654 6651 6691 6695
subst 6652 6642 6651 6696 6647
+ 6650 6649
* 17 365
+ 6699 1
+ 1 6699
= 6700 6701
spec 15 6650 1218
spec 6702 6649 6703
+ 6650 6208
+ 6699 6168
= 6706 6700
refl 6705
law 6708
subst 6707 6208 6649 6675 6709
+ 1 6168
= 6169 6711
refl 6209
law 6713
subst 6712 6207 6650 6669 6714
subst 6638 6705 6698 6710 6715
subst 6638 6698 6651 6704 6716
subst 6638 6651 6642 6697 6717
subst 6638 6642 4287 6648 6718
mp 6637 6641 6719
mp 6174 6636 6720
mp 6128 6166 6721
intro 6722
mp 840 1218 1218
intro 6724
intro 6725
mp 848 1218 6726
intro 6727
dne 6728
mp 838 6729 1218
mp 839 6723 6730
intro 6731
= 160 2435
imp 6733 80
all 6734
imp 6735 80
= 345 6
imp 6737 80
all 6738
imp 6739 80
imp 6740 112
spec 899 5 1218
spec 6741 785 6742
= 1139 410
imp 6744 80
all 6745
imp 6746 80
+ 402 1
= 6748 362
imp 6749 80
all 6750
imp 6751 80
* 402 420
s 6753
= 7 6754
imp 6755 80
all 6756
imp 6757 80
* 1 6754
+ 6759 5
= 403 6760
imp 6761 80
all 6762
imp 6763 80
imp 6764 80
imp 6758 6765
imp 6766 80
imp 6767 4615
imp 6752 6768
spec 4719 213 1218
spec 6769 5 6770
mp 6747 6771 1218
mp 1040 6772 1218
mp 6736 6743 6773
mp 838 6732 6774
intro 6775
mp 6119 1218 1218
intro 6777
intro 6778
mp 6121 1218 6779
intro 6780
dne 6781
mp 6119 6776 6782
intro 6783
mp 6117 1218 1218
intro 6785
intro 6786
mp 6121 1218 6787
intro 6788
dne 6789
mp 6117 6784 6790
intro 6791
* 410 362
+ 6793 365
s 6794
* 6795 392
s 6796
= 4420 6797
imp 6798 80
all 6799
imp 6800 80
* 1 6797
+ 6802 213
= 368 6803
imp 6804 80
all 6805
imp 6806 80
imp 6807 80
imp 6801 6808
imp 6809 80
* 6795 363
s 6811
= 7 6812
imp 6813 80
all 6814
imp 6815 80
* 1 6812
+ 6817 5
= 385 6818
imp 6819 80
all 6820
imp 6821 80
imp 6822 80
imp 6816 6823
imp 6824 80
+ 6414 1
= 6826 785
imp 6827 80
all 6828
imp 6829 80
= 5981 0
imp 6831 80
imp 6830 6832
imp 6833 80
imp 6825 6834
imp 6810 6835
imp 6752 6836
imp 4852 6837
= 5005 425
imp 6839 80
all 6840
imp 6841 80
= 958 363
imp 6843 80
all 6844
imp 6845 80
= 160 2149
imp 6847 80
all 6848
imp 6849 80
+ 2154 17
= 375 6851
imp 6852 80
all 6853
imp 6854 80
imp 6855 80
imp 6850 6856
imp 6857 80
= 7 2164
imp 6859 80
all 6860
imp 6861 80
+ 2169 5
= 392 6863
imp 6864 80
all 6865
imp 6866 80
imp 6867 80
imp 6862 6868
imp 6869 80
imp 6870 4527
imp 6858 6871
imp 6846 6872
imp 6842 6873
all 6874
= 5163 420
imp 6876 80
all 6877
imp 6878 80
+ 538 103
s 6880
* 6881 375
s 6882
= 160 6883
imp 6884 80
all 6885
imp 6886 80
* 1 6883
+ 6888 17
= 547 6889
imp 6890 80
all 6891
imp 6892 80
imp 6893 80
imp 6887 6894
imp 6895 80
* 6881 392
s 6897
= 7 6898
imp 6899 80
all 6900
imp 6901 80
* 1 6898
+ 6903 5
= 368 6904
imp 6905 80
all 6906
imp 6907 80
imp 6908 80
imp 6902 6909
imp 6910 80
imp 6911 4578
imp 6896 6912
imp 4539 6913
imp 6879 6914
all 6915
all 6916
spec 4686 420 1218
spec 6917 213 6918
spec 6875 103 6919
spec 6838 17 6920
mp 4693 6921 1218
mp 6747 6922 1218
mp 1010 6923 1218
mp 1025 6924 1218
mp 6122 6792 6925
intro 6926
mp 438 1218 1218
intro 6928
intro 6929
mp 850 1218 6930
intro 6931
dne 6932
mp 438 6927 6933
intro 6934
mp 849 1218 1218
intro 6936
intro 6937
mp 850 1218 6938
intro 6939
dne 6940
mp 849 6935 6941
intro 6942
mp 851 1218 1218
intro 6944
intro 6945
mp 1041 1218 6946
intro 6947
dne 6948
mp 851 6943 6949
intro 6950
mp 1040 1218 1218
intro 6952
intro 6953
mp 1041 1218 6954
intro 6955
dne 6956
mp 1040 6951 6957
intro 6958
mp 1042 1218 1218
intro 6960
intro 6961
mp 1044 1218 6962
intro 6963
dne 6964
mp 1042 6959 6965
intro 6966
mp 1025 1218 1218
intro 6968
intro 6969
mp 1044 1218 6970
intro 6971
dne 6972
mp 1025 6967 6973
intro 6974
mp 1045 1218 1218
intro 6976
intro 6977
mp 1047 1218 6978
intro 6979
dne 6980
mp 1045 6975 6981
intro 6982
mp 1010 1218 1218
intro 6984
intro 6985
mp 1047 1218 6986
intro 6987
dne 6988
mp 1010 6983 6989
intro 6990
mp 1048 6991 1218
mp 6113 1218 6992
intro 6993
gen 6994
mp 1050 1218 6995
intro 6996
dne 6997
mp 6109 1218 6998
intro 6999
gen 7000
mp 1053 1218 7001
intro 7002
dne 7003
mp 6105 1218 7004
intro 7005
gen 7006
mp 1056 1218 7007
intro 7008
dne 7009
mp 6101 1218 7010
intro 7011
gen 7012
mp 1059 1218 7013
intro 7014
dne 7015
intro 7016
intro 7017
intro 7018
intro 7019
intro 7020
gen 7021
gen 7022
gen 7023
gen 7024
gen 7025
gen 7026
gen 7027
gen 7028
gen 7029
gen 7030
gen 7031
gen 7032
gen 7033
mp 1083 6097 7034
intro 7035
+ 17 51
+ 7037 1
+ 5 51
= 7038 7039
imp 7040 80
all 7041
imp 7042 80
+ 118 5
+ 7044 1
= 7045 18
imp 7046 80
all 7047
imp 7048 80
= 119 17
imp 7050 80
all 7051
imp 7052 80
imp 7049 7053
all 7054
spec 157 5 1218
spec 7055 1 7056
spec 155 51 7057
= 160 7039
imp 7059 80
all 7060
imp 7061 80
= 7038 159
imp 7063 80
all 7064
imp 7065 80
+ 5997 1
= 7067 234
imp 7068 80
all 7069
imp 7070 80
= 345 5
imp 7072 80
all 7073
imp 7074 80
= 7067 5
imp 7076 80
all 7077
imp 7078 80
imp 7075 7079
imp 7071 7080
+ 1 51
+ 6002 1
= 7083 17
imp 7084 80
all 7085
imp 7086 80
= 7083 5
imp 7088 80
all 7089
imp 7090 80
imp 99 7091
imp 7087 7092
all 7093
spec 116 7039 1218
spec 7094 6 7095
spec 7081 7082 7096
= 7039 6
= 7037 1
imp 7099 7079
spec 101 7039 1218
spec 7100 6 7101
= 1 159
= 159 1
spec 6692 51 6693
= 1 7037
+ 5 0
s 7107
+ 17 0
s 7109
= 7110 176
add0 5
law 7112
refl 7108
law 7114
subst 7111 7107 5 7113 7115
addS 5 0
law 7117
subst 7099 7108 6 7116 7118
refl 7039
law 7120
subst 7106 7039 6 7119 7121
subst 7104 7039 5984 7105 7122
refl 6
law 7124
subst 7103 6 5984 7123 7125
subst 7099 5984 6 7126 7105
mp 7098 7102 7127
mp 7066 7097 7128
= 7 7039
imp 7130 80
all 7131
imp 7132 80
= 345 159
imp 7134 80
all 7135
imp 7136 80
imp 195 7075
imp 7137 7138
= 212 17
imp 7140 80
all 7141
imp 7142 80
= 212 5
imp 7144 80
all 7145
imp 7146 80
imp 99 7147
imp 7143 7148
all 7149
spec 116 6 1218
spec 7150 176 7151
spec 7139 7082 7152
mp 164 7153 1218
= 176 7082
= 6 1
imp 7156 195
spec 101 176 1218
spec 7157 7082 7158
= 1 7039
spec 15 1 1218
spec 14 51 7161
refl 7082
law 7163
subst 7160 7082 329 7162 7164
= 7039 1
+ 1 0
s 7167
= 7108 176
add0 1
law 7170
refl 7168
law 7172
subst 7169 7167 1 7171 7173
addS 1 0
law 7175
subst 7166 7168 176 7174 7176
subst 7160 7082 176 7177 7164
subst 7156 7082 329 7162 7178
subst 7156 329 7082 7165 7179
mp 7155 7159 7180
mp 7133 7154 7181
mp 7062 7129 7182
mp 7043 7058 7183
intro 7184
gen 7185
gen 7186
mp 900 7036 7187
intro 7188
imp 2324 2291
all 7190
imp 7191 80
imp 2320 7192
imp 7193 80
imp 7194 80
imp 344 7195
imp 7196 80
imp 7197 80
all 7198
imp 7199 80
imp 7200 80
all 7201
imp 7202 80
+ 6793 834
s 7204
* 7205 392
s 7206
= 212 7207
imp 7208 80
all 7209
imp 7210 80
* 1 7207
+ 7212 118
= 368 7213
imp 7214 80
all 7215
imp 7216 80
imp 7217 80
imp 7211 7218
imp 7219 80
* 7205 363
s 7221
= 345 7222
imp 7223 80
all 7224
imp 7225 80
* 1 7222
+ 7227 103
= 385 7228
imp 7229 80
all 7230
imp 7231 80
imp 7232 80
imp 7226 7233
imp 7234 80
* 2435 420
s 7236
= 160 7237
imp 7238 80
all 7239
imp 7240 80
* 1 7237
+ 7242 17
= 403 7243
imp 7244 80
all 7245
imp 7246 80
imp 7247 80
imp 7241 7248
imp 7249 80
= 25 425
imp 7251 80
all 7252
imp 7253 80
= 8 834
imp 7254 7255
+ 425 1
= 7257 17
imp 7258 80
all 7259
imp 7260 80
imp 7261 174
imp 7262 80
imp 7256 7263
imp 7264 80
imp 7265 439
imp 7266 80
imp 7267 80
imp 7250 7268
imp 7269 80
imp 7270 80
imp 7235 7271
imp 7272 80
imp 7273 80
imp 7220 7274
imp 7275 80
imp 7276 80
all 7277
imp 7278 80
imp 7279 80
all 7280
imp 7281 80
imp 7282 80
all 7283
imp 7284 80
imp 7285 80
all 7286
imp 7287 80
= 103 8
imp 7289 80
imp 7288 7290
imp 7291 80
imp 7292 80
imp 7203 7293
imp 7294 80
imp 7295 80
all 7296
imp 7297 80
imp 7298 80
all 7299
imp 7300 80
* 818 5
s 7302
= 212 7303
imp 7304 80
all 7305
imp 7306 80
* 1 7303
+ 7308 118
= 17 7309
imp 7310 80
all 7311
imp 7312 80
imp 7313 80
imp 7307 7314
imp 7315 80
= 7 834
imp 7317 80
all 7318
imp 7319 80
imp 7320 2131
all 7321
imp 7322 80
imp 7316 7323
imp 7324 80
imp 7325 80
imp 344 7326
imp 7327 80
imp 7328 80
all 7329
imp 7330 80
imp 7331 80
all 7332
imp 7333 80
+ 364 425
s 7335
* 7336 368
s 7337
= 212 7338
imp 7339 80
all 7340
imp 7341 80
* 1 7338
+ 7343 118
= 375 7344
imp 7345 80
all 7346
imp 7347 80
imp 7348 80
imp 7342 7349
imp 7350 80
* 7336 385
s 7352
= 345 7353
imp 7354 80
all 7355
imp 7356 80
* 1 7353
+ 7358 103
= 392 7359
imp 7360 80
all 7361
imp 7362 80
imp 7363 80
imp 7357 7364
imp 7365 80
* 4475 403
s 7367
= 160 7368
imp 7369 80
all 7370
imp 7371 80
* 1 7368
+ 7373 17
= 410 7374
imp 7375 80
all 7376
imp 7377 80
imp 7378 80
imp 7372 7379
imp 7380 80
imp 7381 442
imp 7382 80
imp 7383 80
imp 7366 7384
imp 7385 80
imp 7386 80
imp 7351 7387
imp 7388 80
imp 7389 80
all 7390
imp 7391 80
imp 7392 80
all 7393
imp 7394 80
imp 7395 80
all 7396
imp 7397 80
imp 7398 80
all 7399
imp 7400 80
= 118 8
imp 7402 80
imp 7401 7403
imp 7404 80
imp 7405 80
imp 7334 7406
imp 7407 80
imp 7408 80
all 7409
imp 7410 80
imp 7411 80
all 7412
imp 7413 80
* 651 103
s 7415
= 160 7416
imp 7417 80
all 7418
imp 7419 80
* 1 7416
+ 7421 17
= 118 7422
imp 7423 80
all 7424
imp 7425 80
imp 7426 80
imp 7420 7427
imp 7428 80
s 651
* 7430 103
s 7431
= 464 7432
imp 7433 80
all 7434
imp 7435 80
* 1 7432
+ 7437 18
= 118 7438
imp 7439 80
all 7440
imp 7441 80
imp 7442 80
imp 7436 7443
imp 7444 80
imp 7445 80
imp 7401 7446
imp 7447 80
imp 7448 80
imp 7429 7449
imp 7450 80
imp 7451 80
all 7452
imp 7453 80
imp 7454 80
all 7455
= 212 211
imp 7457 80
all 7458
imp 7459 80
spec 636 103 1218
spec 83 234 1218
mp 7460 7461 7462
* 2435 5
s 7464
= 212 7465
imp 7466 80
all 7467
imp 7468 80
* 1 7465
+ 7470 118
= 17 7471
imp 7472 80
all 7473
imp 7474 80
imp 7475 80
imp 7469 7476
imp 7477 80
= 7 425
imp 7479 80
all 7480
imp 7481 80
imp 7482 2388
all 7483
imp 7484 80
imp 7478 7485
imp 7486 80
imp 7487 80
imp 344 7488
imp 7489 80
imp 7490 80
all 7491
imp 7492 80
imp 7493 80
all 7494
imp 7495 80
+ 538 420
s 7497
* 7498 375
s 7499
= 212 7500
imp 7501 80
all 7502
imp 7503 80
* 1 7500
+ 7505 118
= 547 7506
imp 7507 80
all 7508
imp 7509 80
imp 7510 80
imp 7504 7511
imp 7512 80
* 7498 392
s 7514
= 345 7515
imp 7516 80
all 7517
imp 7518 80
* 1 7515
+ 7520 103
= 368 7521
imp 7522 80
all 7523
imp 7524 80
imp 7525 80
imp 7519 7526
imp 7527 80
* 4587 410
s 7529
= 160 7530
imp 7531 80
all 7532
imp 7533 80
* 1 7530
+ 7535 17
= 362 7536
imp 7537 80
all 7538
imp 7539 80
imp 7540 80
imp 7534 7541
imp 7542 80
imp 7543 604
imp 7544 80
imp 7545 80
imp 7528 7546
imp 7547 80
imp 7548 80
imp 7513 7549
imp 7550 80
imp 7551 80
all 7552
imp 7553 80
imp 7554 80
all 7555
imp 7556 80
imp 7557 80
all 7558
imp 7559 80
imp 7560 80
all 7561
imp 7562 80
= 213 8
imp 7564 80
imp 7563 7565
imp 7566 80
imp 7567 80
imp 7496 7568
imp 7569 80
imp 7570 80
all 7571
imp 7572 80
imp 7573 80
all 7574
imp 7575 80
* 4475 5
s 7577
= 212 7578
imp 7579 80
all 7580
imp 7581 80
* 1 7578
+ 7583 118
= 17 7584
imp 7585 80
all 7586
imp 7587 80
imp 7588 80
imp 7582 7589
imp 7590 80
= 7 420
imp 7592 80
all 7593
imp 7594 80
imp 7595 2593
all 7596
imp 7597 80
imp 7591 7598
imp 7599 80
imp 7600 80
imp 344 7601
imp 7602 80
imp 7603 80
all 7604
imp 7605 80
imp 7606 80
all 7607
imp 7608 80
+ 1248 403
s 7610
* 7611 547
s 7612
= 212 7613
imp 7614 80
all 7615
imp 7616 80
* 1 7613
+ 7618 118
= 674 7619
imp 7620 80
all 7621
imp 7622 80
imp 7623 80
imp 7617 7624
imp 7625 80
* 7611 368
s 7627
= 345 7628
imp 7629 80
all 7630
imp 7631 80
* 1 7628
+ 7633 103
= 375 7634
imp 7635 80
all 7636
imp 7637 80
imp 7638 80
imp 7632 7639
imp 7640 80
* 4688 362
s 7642
= 160 7643
imp 7644 80
all 7645
imp 7646 80
* 1 7643
+ 7648 17
= 363 7649
imp 7650 80
all 7651
imp 7652 80
imp 7653 80
imp 7647 7654
imp 7655 80
imp 7656 1313
imp 7657 80
imp 7658 80
imp 7641 7659
imp 7660 80
imp 7661 80
imp 7626 7662
imp 7663 80
imp 7664 80
all 7665
imp 7666 80
imp 7667 80
all 7668
imp 7669 80
imp 7670 80
all 7671
imp 7672 80
imp 7673 80
all 7674
imp 7675 80
= 650 8
imp 7677 80
imp 7676 7678
imp 7679 80
imp 7680 80
imp 7609 7681
imp 7682 80
imp 7683 80
all 7684
imp 7685 80
imp 7686 80
all 7687
imp 7688 80
= 4420 7465
imp 7690 80
all 7691
imp 7692 80
+ 7470 213
= 17 7694
imp 7695 80
all 7696
imp 7697 80
imp 7698 80
imp 7693 7699
imp 7700 80
imp 7701 7485
imp 7702 80
imp 7703 80
imp 344 7704
imp 7705 80
imp 7706 80
all 7707
imp 7708 80
imp 7709 80
all 7710
imp 7711 80
= 213 25
imp 7713 80
imp 7563 7714
imp 7715 80
imp 7716 80
imp 7712 7717
imp 7718 80
imp 7719 80
all 7720
imp 7721 80
spec 7687 5 1218
spec 7720 1 1218
= 213 337
imp 7725 80
all 7726
imp 7727 80
imp 7728 80
imp 335 7729
imp 7730 80
= 213 4382
imp 7732 80
all 7733
imp 7734 80
imp 7735 80
imp 4381 7736
imp 7737 80
= 785 302
imp 7739 80
all 7740
imp 7741 80
imp 7742 80
imp 300 7743
imp 7744 80
= 785 473
imp 7746 80
all 7747
imp 7748 80
imp 7749 80
imp 471 7750
imp 7751 80
imp 7752 80
imp 2280 7753
imp 7754 80
imp 7755 80
imp 7745 7756
imp 7757 80
imp 7758 80
all 7759
imp 7760 80
imp 7761 80
all 7762
imp 7763 80
imp 2324 7764
all 7765
imp 7766 80
imp 7738 7767
imp 7768 80
imp 7769 80
imp 7731 7770
imp 7771 80
imp 7772 80
all 7773
imp 7774 80
spec 7332 103 1218
* 51 103
s 7777
= 329 7778
imp 7779 80
all 7780
imp 7781 80
* 1 7778
+ 7783 0
= 118 7784
imp 7785 80
all 7786
imp 7787 80
imp 7788 80
imp 7782 7789
imp 7790 80
* 234 650
s 7792
= 160 7793
imp 7794 80
all 7795
imp 7796 80
* 1 7793
+ 7798 17
= 365 7799
imp 7800 80
all 7801
imp 7802 80
imp 7803 80
imp 7797 7804
imp 7805 80
* 465 650
s 7807
= 464 7808
imp 7809 80
all 7810
imp 7811 80
* 1 7808
+ 7813 18
= 365 7814
imp 7815 80
all 7816
imp 7817 80
imp 7818 80
imp 7812 7819
imp 7820 80
imp 7821 80
imp 758 7822
imp 7823 80
imp 7824 80
imp 7806 7825
imp 7826 80
imp 7827 80
all 7828
imp 7829 80
imp 7830 80
all 7831
imp 7832 80
imp 670 7833
all 7834
imp 7835 80
imp 7429 7836
imp 7837 80
imp 7838 80
imp 7791 7839
imp 7840 80
spec 7773 17 1218
mp 7791 1218 1218
mp 7429 1218 1218
= 7 818
imp 7845 80
all 7846
imp 7847 80
* 234 365
s 7849
= 160 7850
imp 7851 80
all 7852
imp 7853 80
* 1 7850
+ 7855 17
= 785 7856
imp 7857 80
all 7858
imp 7859 80
imp 7860 80
imp 7854 7861
imp 7862 80
* 465 365
s 7864
= 464 7865
imp 7866 80
all 7867
imp 7868 80
* 1 7865
+ 7870 18
= 785 7871
imp 7872 80
all 7873
imp 7874 80
imp 7875 80
imp 7869 7876
imp 7877 80
imp 7878 80
imp 2280 7879
imp 7880 80
imp 7881 80
imp 7863 7882
imp 7883 80
imp 7884 80
all 7885
imp 7886 80
imp 7887 80
all 7888
imp 7889 80
imp 7848 7890
spec 7891 1 1218
= 6146 402
imp 7893 80
all 7894
imp 7895 80
= 160 785
imp 7897 80
all 7898
imp 7899 80
+ 785 1
= 7901 5
imp 7902 80
all 7903
imp 7904 80
imp 7905 195
imp 7900 7906
= 345 17
imp 7908 80
all 7909
imp 7910 80
imp 99 7075
imp 7911 7912
all 7913
spec 116 176 1218
spec 7914 650 7915
spec 7907 651 7916
mp 670 7917 1218
spec 93 650 1218
mp 7896 7918 7919
mp 985 7892 7920
intro 7921
gen 7922
mp 7835 7844 7923
intro 7924
mp 7838 7843 7925
intro 7926
mp 7841 7842 7927
intro 7928
mp 7775 7776 7929
intro 7930
mp 7334 1218 7931
mp 7401 1218 1218
= 4420 7432
imp 7934 80
all 7935
imp 7936 80
+ 7437 213
= 118 7938
imp 7939 80
all 7940
imp 7941 80
imp 7942 80
imp 7937 7943
imp 7944 80
s 402
* 7946 118
s 7947
= 1139 7948
imp 7949 80
all 7950
imp 7951 80
* 1 7948
+ 7953 650
= 213 7954
imp 7955 80
all 7956
imp 7957 80
imp 7958 80
imp 7952 7959
imp 7960 80
= 7 7948
imp 7962 80
all 7963
imp 7964 80
+ 7953 5
= 213 7966
imp 7967 80
all 7968
imp 7969 80
imp 7970 80
imp 7965 7971
imp 7972 80
imp 7973 6161
imp 7961 7974
s 818
* 7976 213
s 7977
= 160 7978
imp 7979 80
all 7980
imp 7981 80
* 1 7978
+ 7983 17
= 650 7984
imp 7985 80
all 7986
imp 7987 80
imp 7988 80
imp 7982 7989
imp 7990 80
= 7 7978
imp 7992 80
all 7993
imp 7994 80
+ 7983 5
= 650 7996
imp 7997 80
all 7998
imp 7999 80
imp 8000 80
imp 7995 8001
imp 8002 80
imp 8003 95
imp 7991 8004
all 8005
= 7 7793
imp 8007 80
all 8008
imp 8009 80
+ 7798 5
= 365 8011
imp 8012 80
all 8013
imp 8014 80
imp 8015 80
imp 8010 8016
imp 8017 80
imp 8018 95
imp 7806 8019
all 8020
all 8021
= 785 314
imp 8023 80
all 8024
imp 8025 80
imp 8026 80
imp 313 8027
imp 8028 80
imp 8029 95
imp 7745 8030
all 8031
all 8032
all 8033
spec 327 103 1218
spec 8034 17 8035
spec 8022 214 8036
spec 8006 118 8037
spec 7975 8 8038
mp 7945 8039 1218
mp 7445 8040 1218
mp 7402 7933 8041
intro 8042
mp 7405 7932 8043
intro 8044
mp 7408 7724 8045
intro 8046
mp 7722 7723 8047
intro 8048
intro 8049
mp 7445 1218 1218
intro 8051
intro 8052
mp 7447 1218 8053
intro 8054
dne 8055
mp 7445 8050 8056
intro 8057
intro 7933
intro 8059
mp 7447 1218 8060
intro 8061
dne 8062
mp 7401 8058 8063
intro 8064
mp 7448 1218 1218
intro 8066
intro 8067
mp 7450 1218 8068
intro 8069
dne 8070
mp 7448 8065 8071
intro 8072
intro 7844
intro 8074
mp 7450 1218 8075
intro 8076
dne 8077
mp 7429 8073 8078
intro 8079
mp 7451 8080 1218
mp 7689 1218 8081
intro 8082
gen 8083
mp 7453 1218 8084
intro 8085
dne 8086
mp 7576 1218 8087
intro 8088
gen 8089
mp 7456 7463 8090
intro 8091
dne 8092
intro 8093
mp 637 1218 1218
intro 8095
intro 8096
mp 639 1218 8097
intro 8098
dne 8099
mp 637 8094 8100
intro 8101
mp 533 1218 1218
intro 8103
intro 8104
mp 639 1218 8105
intro 8106
dne 8107
mp 533 8102 8108
intro 8109
mp 640 1218 1218
intro 8111
intro 8112
mp 642 1218 8113
intro 8114
dne 8115
mp 640 8110 8116
intro 8117
mp 344 1218 1218
intro 8119
intro 8120
mp 642 1218 8121
intro 8122
dne 8123
mp 344 8118 8124
intro 8125
mp 643 8126 1218
mp 7414 1218 8127
intro 8128
gen 8129
mp 645 1218 8130
intro 8131
dne 8132
mp 7301 1218 8133
intro 8134
gen 8135
mp 648 1218 8136
intro 8137
dne 8138
intro 8139
gen 8140
gen 8141
gen 8142
gen 8143
gen 8144
gen 8145
gen 8146
gen 8147
gen 8148
gen 8149
gen 8150
mp 897 7189 8151
intro 8152
= 5 0
= 17 0
* 51 17
s 8156
= 212 8157
imp 8158 80
all 8159
imp 8160 80
* 1 8157
+ 8162 118
= 103 8163
imp 8164 80
all 8165
imp 8166 80
imp 8167 80
imp 8161 8168
imp 8169 80
= 7 8157
imp 8171 80
all 8172
imp 8173 80
+ 8162 5
= 103 8175
imp 8176 80
all 8177
imp 8178 80
imp 8179 80
imp 8174 8180
imp 8181 80
imp 8182 4270
imp 8170 8183
= 160 7778
imp 8185 80
all 8186
imp 8187 80
+ 7783 17
= 118 8189
imp 8190 80
all 8191
imp 8192 80
imp 8193 80
imp 8188 8194
imp 8195 80
= 7 7778
imp 8197 80
all 8198
imp 8199 80
+ 7783 5
= 118 8201
imp 8202 80
all 8203
imp 8204 80
imp 8205 80
imp 8200 8206
imp 8207 80
imp 8208 95
imp 8196 8209
all 8210
= 650 302
imp 8212 80
all 8213
imp 8214 80
imp 8215 80
imp 300 8216
imp 8217 80
= 650 314
imp 8219 80
all 8220
imp 8221 80
imp 8222 80
imp 313 8223
imp 8224 80
imp 8225 95
imp 8218 8226
all 8227
all 8228
all 8229
spec 327 5 1218
spec 8230 1 8231
spec 325 0 8232
spec 8211 17 8233
spec 8184 0 8234
mp 357 8235 1218
mp 344 8236 1218
intro 8237
mp 494 1218 1218
intro 8239
intro 8240
mp 496 1218 8241
intro 8242
dne 8243
mp 494 8238 8244
intro 8245
mp 357 1218 1218
intro 8247
intro 8248
mp 496 1218 8249
intro 8250
dne 8251
mp 357 8246 8252
intro 8253
mp 497 1218 1218
intro 8255
intro 8256
mp 499 1218 8257
intro 8258
dne 8259
mp 497 8254 8260
intro 8261
mp 499 1218 8121
intro 8263
dne 8264
mp 344 8262 8265
intro 8266
mp 500 8267 1218
mp 8155 1218 8268
intro 8269
gen 8270
mp 502 1218 8271
intro 8272
dne 8273
mp 8154 1218 8274
intro 8275
gen 8276
mp 505 1218 8277
intro 8278
dne 8279
intro 8280
gen 8281
gen 8282
gen 8283
gen 8284
gen 8285
gen 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 517 8153 8291
intro 8292
* 296 1
+ 8294 5
= 8295 213
imp 8296 80
all 8297
imp 8298 80
imp 8299 80
imp 313 8300
imp 8301 80
+ 8294 17
= 8303 213
imp 8304 80
all 8305
imp 8306 80
imp 8307 80
imp 300 8308
imp 8309 80
* 211 213
s 8311
= 345 8312
imp 8313 80
all 8314
imp 8315 80
* 8312 1
+ 8317 103
= 8318 650
imp 8319 80
all 8320
imp 8321 80
imp 8322 80
imp 8316 8323
imp 8324 80
= 7 8312
imp 8326 80
all 8327
imp 8328 80
+ 8317 5
= 8330 650
imp 8331 80
all 8332
imp 8333 80
imp 8334 80
imp 8329 8335
imp 8336 80
= 17 1
imp 8337 8338
imp 8325 8339
* 214 650
s 8341
= 160 8342
imp 8343 80
all 8344
imp 8345 80
* 8342 1
+ 8347 17
= 8348 365
imp 8349 80
all 8350
imp 8351 80
imp 8352 80
imp 8346 8353
imp 8354 80
= 7 8342
imp 8356 80
all 8357
imp 8358 80
+ 8347 5
= 8360 365
imp 8361 80
all 8362
imp 8363 80
imp 8364 80
imp 8359 8365
imp 8366 80
imp 8367 95
imp 8355 8368
all 8369
= 240 785
imp 8371 80
all 8372
imp 8373 80
imp 8374 80
imp 238 8375
imp 8376 80
= 252 785
imp 8378 80
all 8379
imp 8380 80
imp 8381 80
imp 251 8382
imp 8383 80
imp 8384 95
imp 8377 8385
all 8386
all 8387
spec 264 118 1218
spec 8388 266 8389
spec 8370 5 8390
spec 8340 1 8391
* 1 8312
+ 8393 5
= 650 8394
imp 8395 80
all 8396
imp 8397 80
imp 8398 80
imp 8329 8399
imp 8400 80
imp 8401 8337
* 1145 1
+ 8403 5
= 8404 365
imp 8405 80
all 8406
imp 8407 80
imp 8408 80
imp 1149 8409
imp 8410 80
imp 1158 8411
all 8412
= 785 273
imp 8414 80
all 8415
imp 8416 80
imp 8417 80
imp 271 8418
imp 8419 80
= 282 785
imp 8421 80
all 8422
imp 8423 80
imp 8424 80
imp 271 8425
imp 8426 80
imp 8420 8427
all 8428
all 8429
spec 293 118 1218
spec 8430 103 8431
spec 8413 17 8432
spec 8402 5 8433
mp 309 8434 1218
mp 8310 8392 8435
spec 8402 1 8433
mp 321 8437 1218
mp 8302 8436 8438
intro 8439
intro 8440
gen 8441
gen 8442
gen 8443
gen 8444
gen 8445
mp 328 8293 8446
intro 8447
mp 271 1218 1218
intro 8449
intro 8450
mp 279 1218 8451
intro 8452
dne 8453
mp 271 1218 8454
mp 277 1218 1218
intro 8456
intro 8457
mp 279 1218 8458
intro 8459
dne 8460
spec 8305 1 1218
* 296 5
+ 8463 17
= 8464 1
= 1 213
refl 118
law 8467
subst 8466 118 273 1218 8468
= 8464 42
= 8294 301
spec 63 267 1218
spec 8471 1 8472
refl 282
law 8474
subst 8470 281 272 8473 8475
subst 8465 273 118 8469 8476
mp 283 8462 8477
intro 8478
mp 8307 1218 8479
intro 8480
gen 8481
mp 276 8461 8482
intro 8483
dne 8484
mp 286 8455 8485
intro 8486
intro 8487
gen 8488
gen 8489
gen 8490
gen 8491
mp 294 8448 8492
intro 8493
imp 224 80
all 8495
= 103 17
+ 219 17
= 220 8498
+ 1 103
= 5998 8500
= 118 103
imp 8501 8502
+ 1 213
= 8504 13
= 213 5
imp 8505 8506
all 8507
spec 46 103 1218
spec 8508 17 8509
spec 8503 219 8510
* 214 17
+ 8512 118
= 8513 1
= 650 1
* 214 1
+ 8516 103
+ 8512 103
= 8517 8518
= 1 17
= 8 103
imp 8521 80
all 8522
imp 8523 80
imp 8524 8338
imp 112 8525
spec 202 5 1218
spec 8526 1 8527
= 345 214
imp 8529 80
all 8530
imp 8531 80
= 212 651
imp 8533 80
all 8534
imp 8535 80
* 214 5
+ 8537 103
= 8538 650
+ 8516 118
= 8540 650
imp 8541 187
imp 8539 8542
imp 8536 8543
= 4420 402
imp 8545 80
all 8546
imp 8547 80
+ 652 118
= 8549 365
* 651 1
+ 8551 213
= 8552 365
imp 8553 187
imp 8550 8554
imp 8548 8555
all 8556
= 1139 818
imp 8558 80
all 8559
imp 8560 80
+ 2306 213
= 8562 785
* 402 1
+ 8564 17
= 8565 785
imp 8566 187
imp 8563 8567
imp 8561 8568
all 8569
all 8570
= 212 2435
imp 8572 80
all 8573
imp 8574 80
+ 7302 103
= 8576 834
* 818 1
+ 8578 17
= 8579 834
imp 8580 187
imp 8577 8581
imp 8575 8582
all 8583
all 8584
all 8585
= 220 425
= 223 425
imp 8588 187
imp 8587 8589
imp 218 8590
all 8591
all 8592
all 8593
all 8594
spec 232 213 1218
spec 8595 118 8596
spec 8586 17 8597
spec 8571 103 8598
spec 8557 1 8599
spec 8544 5 8600
mp 8532 8601 1218
mp 224 8602 1218
mp 221 8603 1218
mp 99 8528 8604
= 4420 651
imp 8606 80
all 8607
imp 8608 80
= 8513 650
= 8517 650
imp 8611 8524
imp 8610 8612
imp 8609 8613
= 1139 402
imp 8615 80
all 8616
imp 8617 80
+ 652 213
= 8619 365
+ 8551 118
= 8621 365
imp 8622 187
imp 8620 8623
imp 8618 8624
all 8625
= 6748 818
imp 8627 80
all 8628
imp 8629 80
+ 2306 650
= 8631 785
imp 8632 8567
imp 8630 8633
all 8634
all 8635
spec 8586 103 8597
spec 8636 17 8637
spec 8626 5 8638
spec 8614 1 8639
mp 218 8640 1218
mp 221 8641 1218
mp 224 8642 1218
mp 187 8605 8643
refl 5
law 8645
subst 8520 5 1 8644 8646
subst 1374 1 5 8647 2018
refl 8498
law 8649
subst 8519 5 1 8648 8650
= 1 8538
refl 223
law 8653
subst 8652 223 213 1218 8654
subst 8515 223 8498 8651 8655
subst 8514 213 8498 8656 1218
mp 8499 8511 8657
mp 8497 1218 8658
intro 8659
gen 8660
mp 8496 1218 8661
intro 8662
dne 8663
mp 37 1218 8664
intro 8665
gen 8666
mp 243 1218 8667
intro 8668
dne 8669
intro 8670
mp 256 1218 1218
intro 8672
intro 8673
mp 258 1218 8674
intro 8675
dne 8676
mp 256 8671 8677
intro 8678
mp 251 1218 1218
intro 8680
intro 8681
mp 258 1218 8682
intro 8683
dne 8684
mp 251 8679 8685
intro 8686
mp 259 8687 1218
intro 8688
mp 244 1218 1218
intro 8690
intro 8691
mp 246 1218 8692
intro 8693
dne 8694
mp 244 8689 8695
intro 8696
mp 238 1218 1218
intro 8698
intro 8699
mp 246 1218 8700
intro 8701
dne 8702
mp 238 8697 8703
intro 8704
mp 247 8705 1218
intro 8706
intro 8707
gen 8708
gen 8709
gen 8710
gen 8711
mp 265 8494 8712
intro 8713
s 8513
+ 8715 1
= 8716 8513
imp 8717 80
all 8718
imp 8719 80
spec 172 220 1218
+ 8538 1
= 8722 8513
imp 8723 80
all 8724
imp 8725 80
= 8716 8538
imp 8727 80
all 8728
imp 8729 80
+ 7415 213
s 8731
+ 8732 1
* 651 17
+ 8734 118
= 8733 8735
imp 8736 80
all 8737
imp 8738 80
+ 8735 1
= 8740 5
imp 8741 80
all 8742
imp 8743 80
= 8733 5
imp 8745 80
all 8746
imp 8747 80
imp 8744 8748
imp 8739 8749
* 402 118
+ 8751 650
s 8752
+ 8753 1
= 8754 17
imp 8755 80
all 8756
imp 8757 80
= 8754 5
imp 8759 80
all 8760
imp 8761 80
imp 99 8762
imp 8758 8763
all 8764
s 220
spec 116 8766 1218
spec 8765 223 8767
spec 8750 220 8768
+ 8512 214
+ 8770 1
= 8771 8538
imp 8772 80
all 8773
imp 8774 80
= 8716 8770
imp 8776 80
all 8777
imp 8778 80
+ 7415 651
= 8733 8780
imp 8781 80
all 8782
imp 8783 80
+ 8780 1
= 8785 5
imp 8786 80
all 8787
imp 8788 80
imp 8789 8748
imp 8784 8790
+ 219 211
spec 8765 8792 8767
spec 8791 223 8793
+ 8512 211
+ 8795 1
= 8796 8770
imp 8797 80
all 8798
imp 8799 80
= 8716 8795
imp 8801 80
all 8802
imp 8803 80
+ 7415 214
= 8733 8805
imp 8806 80
all 8807
imp 8808 80
+ 8805 1
= 8810 5
imp 8811 80
all 8812
imp 8813 80
imp 8814 8748
imp 8809 8815
+ 219 234
spec 8765 8817 8767
spec 8816 8792 8818
= 8766 8817
= 8715 1
imp 8821 8748
spec 101 8766 1218
spec 8822 8817 8823
= 1 8795
addS 219 103
law 8826
refl 8817
law 8828
subst 8825 8817 8766 8827 8829
mp 8820 8824 8830
mp 8804 8819 8831
+ 8512 1
= 8833 8512
imp 8834 80
all 8835
imp 8836 80
+ 7415 1
= 8838 7415
imp 8839 80
all 8840
imp 8841 80
+ 7415 5
= 8810 8843
imp 8844 80
all 8845
imp 8846 80
imp 4424 8847
imp 8842 8848
+ 8751 1
= 8850 8751
imp 8851 80
all 8852
imp 8853 80
+ 8751 17
+ 8855 1
+ 8751 5
= 8856 8857
imp 8858 80
all 8859
imp 8860 80
imp 99 8861
imp 8854 8862
all 8863
* 818 213
+ 8865 1
= 8866 103
imp 8867 80
all 8868
imp 8869 80
+ 8865 17
+ 8871 1
= 8872 126
imp 8873 80
all 8874
imp 8875 80
imp 99 8876
imp 8870 8877
all 8878
all 8879
spec 135 219 1218
spec 8880 219 8881
spec 8864 234 8882
spec 8849 211 8883
spec 83 219 1218
mp 8837 8884 8885
mp 218 8886 1218
mp 8800 8832 8887
mp 8779 8794 8888
+ 8537 1
= 8890 8538
imp 8891 80
all 8892
imp 8893 80
= 8771 8537
imp 8895 80
all 8896
imp 8897 80
= 8785 8734
imp 8899 80
all 8900
imp 8901 80
+ 8734 1
= 8903 5
imp 8904 80
all 8905
imp 8906 80
imp 8907 8789
imp 8902 8908
+ 8751 402
+ 8910 1
= 8911 17
imp 8912 80
all 8913
imp 8914 80
= 8911 5
imp 8916 80
all 8917
imp 8918 80
imp 99 8919
imp 8915 8920
all 8921
spec 116 8792 1218
spec 8922 222 8923
spec 8909 223 8924
* 214 159
+ 8926 1
= 8927 8537
imp 8928 80
all 8929
imp 8930 80
= 8771 8926
imp 8932 80
all 8933
imp 8934 80
* 651 234
= 8785 8936
imp 8937 80
all 8938
imp 8939 80
+ 8936 1
= 8941 5
imp 8942 80
all 8943
imp 8944 80
imp 8945 8789
imp 8940 8946
* 211 6
spec 8922 8948 8923
spec 8947 222 8949
= 8792 8948
= 8770 1
imp 8952 8789
spec 101 8792 1218
spec 8953 8948 8954
= 1 8926
mulS 211 5
law 8957
refl 8948
law 8959
subst 8956 8948 8792 8958 8960
mp 8951 8955 8961
mp 8935 8950 8962
= 4420 214
imp 8964 80
all 8965
imp 8966 80
= 1139 651
imp 8968 80
all 8969
imp 8970 80
= 8941 652
imp 8972 80
all 8973
imp 8974 80
imp 7075 8975
imp 8971 8976
= 6748 402
imp 8978 80
all 8979
imp 8980 80
* 402 17
+ 8982 1
= 8983 2306
imp 8984 80
all 8985
imp 8986 80
imp 99 8987
imp 8981 8988
all 8989
= 958 103
imp 8991 80
all 8992
imp 8993 80
* 818 17
+ 8995 1
= 8996 139
imp 8997 80
all 8998
imp 8999 80
imp 99 9000
imp 8994 9001
all 9002
all 9003
spec 148 211 1218
spec 9004 211 9005
spec 8990 6 9006
spec 8977 1 9007
spec 83 211 1218
mp 8967 9008 9009
mp 195 9010 1218
mp 8931 8963 9011
mp 8898 8925 9012
= 223 223
spec 8892 17 1218
mp 9014 9015 8654
intro 9016
mp 8894 9013 9017
mp 8775 8889 9018
mp 8730 8769 9019
= 223 220
= 8538 1
imp 9022 8744
spec 101 223 1218
spec 9023 220 9024
= 1 8513
refl 220
law 9027
subst 9026 220 213 1218 9028
subst 9022 213 220 9029 1218
mp 9021 9025 9030
mp 8726 9020 9031
mp 8720 8721 9032
intro 9033
imp 187 80
spec 209 1 1218
spec 208 5 9036
mp 9035 9037 1218
mp 195 9034 9038
intro 9039
dne 9040
intro 9041
intro 9042
intro 9043
gen 9044
gen 9045
gen 9046
gen 9047
gen 9048
gen 9049
mp 233 8714 9050
intro 9051
imp 1374 80
spec 198 1 1218
spec 197 5 9054
imp 112 80
imp 9056 8524
spec 189 5 1218
spec 9057 1 9058
mp 183 9059 1218
mp 187 9055 9060
imp 8338 112
spec 101 5 1218
spec 9062 1 9063
subst 1374 1 5 1218 2018
mp 95 9064 9065
mp 99 1218 9066
intro 9067
mp 9053 9061 9068
intro 9069
gen 9070
gen 9071
mp 210 9052 9072
intro 9073
= 160 17
imp 9075 80
all 9076
imp 9077 80
spec 172 5 1218
spec 7150 1 7151
spec 7913 5 9080
imp 8338 80
imp 9082 7075
imp 112 9083
spec 198 5 1218
spec 9084 1 9085
mp 99 9086 1218
mp 191 9087 1218
mp 195 9081 9088
mp 187 9089 1218
mp 9078 9079 9090
intro 9091
dne 9092
intro 9093
intro 9094
gen 9095
gen 9096
mp 203 9074 9097
intro 9098
spec 181 1 1218
mp 175 9100 1218
= 212 103
imp 9102 80
all 9103
imp 9104 80
spec 9103 1 1218
+ 211 5
= 9107 1
= 1 103
= 1 124
refl 126
law 9111
subst 9110 126 17 1218 9112
refl 17
law 9114
subst 9109 17 126 9113 9115
= 9107 119
subst 8520 5 176 1218 8646
+ 51 8500
+ 103 176
+ 118 6
= 1 9121
= 9121 1
+ 103 329
+ 118 5984
= 9125 1
+ 51 104
+ 51 7044
= 9128 329
spec 5999 1 6000
refl 9127
law 9131
subst 9129 104 8500 9130 9132
+ 118 329
+ 51 119
= 9134 9135
+ 213 8
+ 5 4255
= 9137 9138
all 9139
spec 34 103 1218
spec 9140 51 9141
spec 9136 1 9142
subst 9126 9127 9119 9133 9143
= 9121 119
refl 9120
law 9146
subst 9145 176 329 7179 9147
subst 9123 9124 9119 9144 9148
subst 9122 9120 9119 9149 9147
+ 5959 1
+ 5961 5
= 9152 1
+ 5961 1
= 9154 9135
+ 5984 1
+ 51 8
= 9156 9157
all 9158
spec 23 51 1218
spec 9159 103 9160
spec 9155 1 9161
subst 9153 9127 9119 9133 9162
= 9107 13
refl 345
law 9165
subst 9164 234 5959 6021 9166
subst 9108 9151 9119 9163 9167
subst 9108 9119 9120 9150 9168
subst 9117 176 5 9118 9169
subst 9108 126 17 9116 9170
mp 7908 9106 9171
intro 9172
mp 9105 1218 9173
intro 9174
gen 9175
mp 179 9101 9176
intro 9177
dne 9178
mp 7911 1218 9179
intro 9180
= 103 104
subst 1374 1 0 1218 2018
= 1 6005
add0 17
law 9185
refl 7109
law 9187
subst 9184 7109 17 9186 9188
subst 9182 0 1 9183 9189
subst 4270 25 5 1218 9190
mp 37 1218 9191
intro 9192
dne 9193
mp 7911 1218 9194
intro 9195
mp 175 9181 9196
intro 9197
dne 9198
mp 7911 1218 9199
intro 9200
gen 9201
mp 98 1218 9202
intro 9203
dne 9204
intro 9205
intro 9206
gen 9207
gen 9208
mp 199 9099 9209
intro 9210
imp 195 80
= 8 159
imp 9213 80
all 9214
imp 9215 80
imp 9212 9216
all 9217
imp 189 9218
all 9219
imp 88 80
= 8 0
imp 9222 80
all 9223
imp 9224 80
imp 9221 9225
all 9226
ind 189
spec 88 1 1218
mp 88 1218 9229
intro 9230
dne 9231
intro 9232
gen 9233
mp 9227 9228 9234
= 25 234
imp 9236 80
all 9237
imp 9238 80
= 8 211
imp 9240 80
all 9241
imp 9242 80
spec 166 1 1218
spec 165 17 9244
imp 4252 80
= 8 118
imp 9247 80
all 9248
imp 9249 80
imp 9246 9250
spec 9251 1 1218
= 212 6
imp 9253 80
all 9254
imp 9255 80
imp 4252 9256
spec 166 17 1218
spec 9257 1 9258
mp 112 9259 1218
subst 7147 176 5 9118 9260
mp 7911 1218 9261
intro 9262
mp 9056 9252 9263
mp 8524 9245 9264
subst 9243 176 5 9118 9265
mp 9239 1218 9266
intro 9267
gen 9268
mp 179 9101 9269
intro 9270
dne 9271
mp 9216 1218 9272
intro 9273
= 8 234
imp 9275 80
all 9276
imp 9277 80
spec 88 6 1218
subst 9278 0 1 9183 9279
mp 9216 1218 9280
intro 9281
mp 175 9274 9282
intro 9283
dne 9284
intro 9285
gen 9286
intro 9287
gen 9288
mp 9220 9235 9289
mp 190 9211 9290
intro 9291
= 176 0
imp 9293 80
= 6 176
imp 9295 80
all 9296
imp 9297 80
imp 9294 9298
imp 181 9299
all 9300
imp 2042 80
= 0 176
imp 9303 80
all 9304
imp 9305 80
imp 9302 9306
ind 181
mp 2042 1218 2048
intro 9309
dne 9310
intro 9311
mp 9307 9308 9312
= 176 176
spec 9296 1 1218
refl 176
law 9316
mp 9314 9315 9317
intro 9318
intro 9319
intro 9320
gen 9321
mp 9301 9313 9322
mp 182 9292 9323
intro 9324
nz 1
law 9326
+ 5 176
= 9328 7107
+ 1 6
= 9330 7167
= 6 0
imp 9331 9332
+ 1 159
= 9334 13
= 159 5
imp 9335 9336
all 9337
spec 46 176 1218
spec 9338 0 9339
spec 9333 5 9340
+ 17 6
= 9342 1
+ 159 5
= 9344 1
= 1 7109
refl 7107
law 9347
subst 9346 7107 5 7113 9348
subst 9345 5 7107 9349 1218
+ 51 13
= 1 9344
+ 51 17
+ 9353 5
= 9354 1
+ 51 18
= 9356 329
refl 9157
law 9358
subst 9357 8 13 6694 9359
+ 9353 1
+ 51 25
= 9361 9362
spec 9159 5 9160
spec 9363 1 9364
subst 9355 9157 9351 9360 9365
= 9344 13
refl 7
law 9368
subst 9367 6 5984 7123 9369
subst 9345 9156 9351 9366 9370
subst 9352 7 9351 9371 9369
+ 5 329
+ 17 5984
= 9374 1
+ 17 329
= 9376 9362
+ 103 8
+ 5 104
= 9378 9379
all 9380
spec 34 5 1218
spec 9381 51 9382
spec 9377 1 9383
subst 9375 9157 9351 9360 9384
= 9342 25
refl 9328
law 9387
subst 9386 176 329 7179 9388
subst 9343 9373 9351 9385 9389
subst 9343 9351 7 9372 9390
subst 9343 7 7107 9350 9391
mp 9329 9341 9392
mp 9293 9327 9393
mp 80 1218 9394
intro 9395
gen 9396
mp 170 1218 9397
intro 9398
dne 9399
intro 9400
gen 9401
mp 173 9325 9402
intro 9403
spec 7135 1 1218
+ 234 5
= 9406 176
= 1 126
refl 25
law 9409
subst 9408 25 5 1218 9410
subst 8520 5 25 9411 8646
= 9406 1
+ 51 42
s 25
s 126
= 1 9416
= 9416 1
+ 42 51
+ 5 103
+ 9420 51
= 9421 1
+ 1 9353
= 9373 9157
spec 34 1 1218
spec 33 51 9425
spec 9424 17 9426
+ 1 7037
+ 5 5997
= 9429 8
= 104 8500
spec 15 17 1218
spec 9431 51 9432
refl 9428
law 9434
subst 9430 7037 9353 9433 9435
+ 9420 1
= 9437 9379
spec 23 1 1218
spec 22 17 9439
spec 9438 51 9440
subst 9422 9428 9423 9436 9441
subst 9422 9423 9414 9427 9442
s 42
= 1 9421
+ 42 0
s 9446
+ 9420 0
s 9448
= 9449 176
add0 42
law 9451
refl 9447
law 9453
subst 9450 9446 42 9452 9454
addS 42 0
law 9456
subst 9422 9447 9444 9455 9457
refl 9419
law 9459
subst 9445 9419 9444 9458 9460
= 9416 176
spec 9431 1 9432
refl 9415
law 9464
subst 9462 25 42 9463 9465
subst 9418 9444 9419 9461 9466
subst 9418 9419 9414 9443 9467
subst 9417 9415 9414 9468 9465
+ 5959 5
= 9470 1
+ 51 126
= 9472 329
refl 9362
law 9474
subst 9473 25 42 9463 9475
= 9151 9127
spec 9159 17 9160
spec 9477 1 9478
subst 9471 9362 9414 9476 9479
= 9406 13
= 234 1
= 1 5997
= 5997 1
= 6006 176
refl 7110
law 9486
subst 9485 7109 17 9186 9487
addS 17 0
law 9489
subst 9484 7110 159 9488 9490
refl 7037
law 9492
subst 9483 7037 159 9491 9493
subst 9482 7037 9353 9433 9494
refl 160
law 9496
subst 9481 159 9353 9495 9497
subst 9413 9361 9414 9480 9498
subst 9413 9414 9415 9469 9499
subst 9407 25 5 9412 9500
mp 161 9405 9501
intro 9502
mp 7137 1218 9503
intro 9504
gen 9505
mp 98 1218 9506
intro 9507
dne 9508
intro 9509
gen 9510
gen 9511
mp 167 9404 9512
intro 9513
spec 121 1 1218
+ 104 5
= 9516 18
= 7045 104
= 7044 103
imp 9518 9519
= 4357 8
= 4356 5
imp 9521 9522
all 9523
spec 40 104 1218
spec 9524 17 9525
spec 9520 5 9526
+ 7044 17
= 9528 1
+ 1 9420
+ 124 5
= 1 9531
= 9531 1
+ 17 118
+ 9534 5
= 9535 1
+ 5 8500
spec 9381 1 9382
spec 32 103 9538
+ 17 7044
= 9540 25
refl 9379
law 9542
subst 9541 104 8500 9130 9543
+ 9534 1
+ 17 119
= 9545 9546
= 150 9378
all 9548
spec 23 5 1218
spec 9549 103 9550
spec 9547 1 9551
subst 9536 9379 9537 9544 9552
subst 9536 9537 9530 9539 9553
= 9531 13
spec 5999 5 6000
refl 150
law 9557
subst 9555 126 9420 9556 9558
subst 9533 9437 9530 9554 9559
subst 9532 150 9530 9560 9558
+ 8500 5
+ 5 118
+ 9563 17
= 9564 1
+ 1 126
+ 5 124
= 9567 8
refl 9566
law 9569
subst 9568 126 9420 9556 9570
+ 9563 1
+ 5 119
= 9572 9573
spec 22 103 9439
spec 9574 5 9575
subst 9565 9566 9530 9571 9576
= 9528 42
refl 9516
law 9579
subst 9578 104 8500 9130 9580
subst 9529 9562 9530 9577 9581
subst 9529 9530 150 9561 9582
subst 9529 150 18 1218 9583
mp 9517 9527 9584
mp 105 9515 9585
intro 9586
mp 123 1218 9587
intro 9588
gen 9589
mp 153 1218 9590
intro 9591
dne 9592
intro 9593
gen 9594
gen 9595
gen 9596
mp 158 9514 9597
intro 9598
= 6222 137
imp 9600 80
all 9601
imp 9602 80
= 6238 6133
imp 9604 80
all 9605
imp 9606 80
+ 2030 5981
+ 6133 9608
= 9609 137
spec 9605 9608 1218
+ 1359 61
+ 6193 9612
* 1 103
= 9613 9614
= 1 6425
refl 6414
law 9617
subst 9616 6414 118 1218 9618
subst 8466 118 6414 9619 8468
* 6425 5
+ 1359 9621
+ 6193 9622
* 6425 1
= 9623 9624
= 1 7044
refl 104
law 9627
subst 9626 104 17 1218 9628
subst 9109 17 104 9629 9115
= 9623 1
* 1 213
+ 2030 1061
+ 9632 9633
+ 61 9634
* 6414 104
* 6425 7044
= 1 9637
= 9637 1
+ 5 213
* 9640 8500
+ 17 650
* 9642 9563
= 9643 1
+ 61 2030
+ 9632 1061
+ 9645 9646
* 5 17
+ 9648 1359
+ 6650 4219
+ 9649 9650
= 9651 1
+ 2030 9646
+ 61 9653
+ 1359 9650
+ 9648 9655
+ 9648 1
= 9656 9657
+ 6650 1
+ 1359 9659
+ 1359 1
+ 6650 9661
= 9660 9662
+ 1061 8
+ 1061 1
+ 5 9665
= 9664 9666
all 9667
spec 34 2030 1218
spec 9668 9632 9669
spec 9663 1061 9670
refl 9654
law 9672
subst 9658 9653 9634 9671 9673
+ 9649 1
+ 9648 9661
= 9675 9676
* 17 103
+ 9678 5
+ 9679 1
+ 9678 8
= 9680 9681
all 9682
spec 23 61 1218
spec 9683 2030 9684
spec 9677 9646 9685
subst 9652 9654 9635 9674 9686
* 5 8500
* 213 8500
+ 9688 9689
* 17 9563
* 650 9563
+ 9691 9692
= 9693 1
+ 9645 9689
+ 9649 9692
= 9696 9675
= 9692 1
* 213 1
+ 9699 6133
+ 6207 6193
= 9701 1
+ 9632 6133
+ 6650 6193
= 9704 9659
= 6208 6649
spec 63 213 1218
spec 9706 103 9707
refl 9703
law 9709
subst 9705 6133 1061 9708 9710
+ 1 6193
= 9701 9712
spec 9706 1 9707
refl 9700
law 9715
subst 9713 9699 9632 9714 9716
subst 9702 9703 9646 9711 9717
= 6642 6209
all 6682
spec 71 213 1218
spec 9720 1 9721
spec 9719 103 9722
subst 9698 9700 9646 9718 9723
refl 9695
law 9725
subst 9697 9689 9646 9724 9726
+ 1 9692
= 9693 9728
= 9691 1
+ 56 2030
+ 66 1359
+ 1 1359
= 9732 9733
* 1 17
= 67 9735
spec 63 5 1218
spec 9736 1 9737
refl 9731
law 9739
subst 9734 56 61 9738 9740
* 103 8
* 103 1
+ 139 9743
= 9742 9744
all 9745
spec 71 5 1218
spec 9746 1 9747
spec 69 103 9748
subst 9730 9731 9645 9741 9749
refl 9690
law 9751
subst 9729 9688 9645 9750 9752
subst 9694 9695 9647 9727 9753
* 9642 1
+ 67 6208
= 9755 9756
* 126 1
+ 9743 56
= 9758 9759
all 9760
spec 77 5 1218
spec 9761 213 9762
spec 9757 8500 9763
subst 9644 9690 9647 9754 9764
subst 9644 9647 9635 9687 9765
* 9640 104
* 9642 7044
= 9768 9755
refl 9767
law 9770
subst 9769 104 8500 9130 9771
* 1 7044
= 9637 9773
+ 1 650
= 4427 9775
spec 15 213 1218
spec 9776 5 9777
refl 9636
law 9779
subst 9774 6414 9640 9778 9780
subst 9639 9767 9641 9772 9781
subst 9639 9641 9635 9766 9782
subst 9638 9636 9635 9783 9780
+ 9632 2030
+ 61 9785
+ 1061 9786
+ 6650 1359
+ 9648 9788
+ 4219 9789
= 9790 1
+ 1061 9785
+ 61 9792
+ 4219 9788
+ 9648 9794
= 9795 9657
= 9794 1
+ 1061 2030
+ 9632 9798
+ 4219 1359
+ 6650 9800
= 9801 9659
+ 4219 1
+ 1 4219
= 9803 9804
spec 15 1061 1218
spec 9805 2030 9806
refl 9799
law 9808
subst 9802 9798 9633 9807 9809
+ 4219 9659
+ 6650 9803
= 9811 9812
+ 4225 8
+ 5 5965
= 9814 9815
all 9816
spec 34 1061 1218
spec 9817 9632 9818
spec 9813 2030 9819
subst 9797 9799 9634 9810 9820
refl 9793
law 9822
subst 9796 9792 9634 9821 9823
+ 4219 9657
+ 9648 9803
= 9825 9826
spec 9817 61 9818
spec 9827 9785 9828
subst 9791 9793 9635 9824 9829
* 6414 1
+ 2030 9831
+ 1061 9832
+ 4219 9622
= 9834 9803
= 9622 1
+ 61 9632
+ 2030 9837
+ 9648 6650
+ 1359 9839
= 9840 1
+ 2030 9632
+ 61 9842
+ 1359 6650
+ 9648 9844
= 9845 9657
= 9661 9733
spec 15 2030 1218
spec 9847 9632 9848
refl 9843
law 9850
subst 9846 9842 9785 9849 9851
+ 1359 9657
= 9853 9676
spec 9668 61 9669
spec 9854 9632 9855
subst 9841 9843 9786 9852 9856
= 9622 9661
= 9621 1
* 9640 1
* 9642 5
= 9861 1
+ 56 9699
+ 66 6207
= 9864 1
+ 61 9699
+ 9648 6207
= 9867 9657
refl 9866
law 9869
subst 9868 9699 9632 9714 9870
+ 1 6207
= 9864 9872
refl 9863
law 9874
subst 9873 56 61 9738 9875
subst 9865 9866 9837 9871 9876
spec 9757 1 9763
subst 9862 9863 9837 9877 9878
= 9621 61
refl 9831
law 9881
subst 9880 6414 9640 9778 9882
subst 9859 9860 9837 9879 9883
refl 9832
law 9885
subst 9858 9831 9837 9884 9886
subst 9836 9838 9786 9857 9887
refl 9833
law 9889
subst 9835 9832 9786 9888 9890
+ 1 9622
= 9623 9892
+ 6133 9832
refl 9894
law 9895
subst 9893 6133 1061 9708 9896
subst 9631 9833 9787 9891 9897
subst 9631 9787 9635 9830 9898
subst 9631 9635 9636 9784 9899
subst 9625 104 17 9630 9900
subst 9615 6414 118 9620 9901
mp 9610 9611 9902
intro 9903
mp 9607 1218 9904
intro 9905
gen 9906
mp 107 1218 9907
intro 9908
dne 9909
mp 9603 1218 9910
intro 9911
gen 9912
mp 122 1218 9913
intro 9914
dne 9915
intro 9916
intro 9917
gen 9918
gen 9919
gen 9920
gen 9921
mp 149 9599 9922
intro 9923
+ 213 103
+ 9925 1
= 9926 124
imp 9927 80
all 9928
imp 9929 80
+ 650 118
+ 9931 1
= 9932 9925
imp 9933 80
all 9934
imp 9935 80
+ 9925 8
= 9937 124
spec 9934 8 1218
+ 9931 18
= 9940 8500
= 9940 6426
= 9940 1
+ 103 213
+ 5 9944
+ 1 9945
+ 6414 104
+ 6425 7044
= 1 9948
= 9948 1
+ 9640 8500
+ 9642 9563
= 9952 1
+ 1 9944
+ 5 9954
spec 32 9944 9538
+ 213 8500
+ 5 9957
+ 650 9563
+ 17 9959
= 9960 25
= 9959 1
+ 1 9925
+ 5 9931
= 9964 8
spec 9776 103 9777
refl 9963
law 9967
subst 9965 9925 9944 9966 9968
+ 650 8
+ 5 4427
= 9970 9971
+ 365 8
+ 5 6146
= 9973 9974
all 9975
spec 34 213 1218
spec 9976 1 9977
spec 9972 103 9978
subst 9962 9963 9954 9969 9979
refl 9958
law 9981
subst 9961 9957 9954 9980 9982
+ 9642 1
+ 17 4427
= 9984 9985
spec 9549 213 9550
spec 9986 8500 9987
subst 9953 9958 9955 9983 9988
subst 9953 9955 9946 9956 9989
+ 9640 104
+ 9642 7044
= 9992 9984
refl 9991
law 9994
subst 9993 104 8500 9130 9995
+ 1 7044
= 9948 9997
refl 9947
law 9999
subst 9998 6414 9640 9778 10000
subst 9950 9991 9951 9996 10001
subst 9950 9951 9946 9990 10002
subst 9949 9947 9946 10003 10000
+ 9944 13
+ 118 650
+ 10006 6655
= 10007 1
+ 1 9640
+ 103 10009
+ 5 9642
+ 118 10011
= 10012 1
+ 103 9640
+ 1 10014
+ 118 9642
+ 5 10016
= 10017 8
+ 118 25
= 10019 9546
spec 9140 5 9141
spec 10020 213 10021
refl 10015
law 10023
subst 10018 10014 9945 10022 10024
+ 118 8
= 10026 9573
spec 9140 1 9141
spec 10027 9640 10028
subst 10013 10015 9946 10025 10029
+ 213 13
+ 103 10031
+ 650 6655
+ 118 10033
= 10034 119
= 10033 1
+ 1 6414
+ 5 6425
= 10038 8
refl 10037
law 10040
subst 10039 6414 9640 9778 10041
spec 9972 5 9978
subst 10036 10037 10009 10042 10043
refl 10032
law 10045
subst 10035 10031 10009 10044 10046
+ 10006 1
+ 118 4427
= 10048 10049
= 6826 9137
all 10051
spec 23 103 1218
spec 10052 213 10053
spec 10050 13 10054
subst 10008 10032 10010 10047 10055
subst 10008 10010 9946 10030 10056
+ 9944 8
+ 10006 18
= 10059 10048
refl 10058
law 10061
subst 10060 8 13 6694 10062
+ 1 18
= 9940 10064
refl 9937
law 10066
subst 10065 9925 9944 9966 10067
subst 9943 10058 10005 10063 10068
subst 9943 10005 9946 10057 10069
subst 9943 9946 9947 10004 10070
subst 9942 104 17 9630 10071
subst 9941 6414 118 9620 10072
mp 9938 9939 10073
intro 10074
mp 9936 1218 10075
intro 10076
gen 10077
mp 107 1218 10078
intro 10079
dne 10080
mp 9930 1218 10081
intro 10082
gen 10083
mp 122 1218 10084
intro 10085
dne 10086
intro 10087
intro 10088
gen 10089
gen 10090
gen 10091
gen 10092
mp 136 9924 10093
intro 10094
= 10026 17
spec 4353 8 1218
+ 213 18
= 10098 1
= 10098 13
= 1 118
= 1 4356
refl 7044
law 10103
subst 10102 7044 103 1218 10104
refl 103
law 10106
subst 10101 103 7044 10105 10107
+ 1 9563
+ 4356 5
= 1 10110
= 10110 1
+ 17 213
+ 10113 5
= 10114 1
+ 5 5998
spec 32 118 9538
+ 17 6414
= 10118 25
= 4255 8504
spec 15 118 1218
spec 10120 1 10121
refl 9573
law 10123
subst 10119 119 5998 10122 10124
+ 10113 1
+ 17 4255
= 10126 10127
spec 9549 118 9550
spec 10128 1 10129
subst 10115 9573 10116 10125 10130
subst 10115 10116 10109 10117 10131
= 10110 13
spec 10120 5 10121
refl 7045
law 10135
subst 10133 7044 9563 10134 10136
subst 10112 9572 10109 10132 10137
subst 10111 7045 10109 10138 10136
+ 118 13
+ 213 6655
= 10141 1
+ 5 4356
= 10143 8
refl 9997
law 10145
subst 10144 7044 9563 10134 10146
all 9972
spec 34 118 1218
spec 10148 1 10149
spec 9139 5 10150
subst 10142 9997 10109 10147 10151
= 10098 4255
refl 10026
law 10154
subst 10153 8 13 6694 10155
subst 10099 10140 10109 10152 10156
subst 10099 10109 7045 10139 10157
subst 10100 7044 103 10108 10158
subst 10099 104 17 9630 10159
mp 10096 10097 10160
intro 10161
mp 4355 1218 10162
intro 10163
gen 10164
mp 107 1218 10165
intro 10166
dne 10167
mp 7053 1218 10168
intro 10169
gen 10170
mp 107 1218 10171
intro 10172
dne 10173
intro 10174
intro 10175
gen 10176
gen 10177
gen 10178
mp 117 10095 10179
intro 10180
= 7107 1
spec 97 0 1218
= 7109 1
subst 10184 5 1 1218 7113
mp 10182 10183 10185
intro 10186
intro 10187
gen 10188
gen 10189
mp 102 10181 10190
intro 10191
= 7082 176
spec 91 51 1218
= 1 6
subst 10195 176 329 7179 9317
subst 7166 329 176 10196 7162
mp 10193 10194 10197
intro 10198
gen 10199
mp 94 10192 10200
intro 10201
spec 86 1 1218
spec 3 1 1218
mp 3 10203 10204
intro 10205
gen 10206
mp 89 10202 10207
intro 10208
= 7167 1
spec 81 0 1218
mp 10210 10211 7171
intro 10212
gen 10213
mp 84 10209 10214
intro 10215
* 4239 5
= 10217 1
* 1 18
* 5 4239
= 10220 1
+ 9735 61
+ 2030 9648
= 10223 1
+ 67 61
+ 139 9648
= 10226 6213
spec 63 1 1218
spec 62 5 10228
refl 10225
law 10230
subst 10227 61 56 10229 10231
+ 1 9648
= 10223 10233
spec 62 17 10228
refl 10222
law 10236
subst 10234 9735 67 10235 10237
subst 10224 10225 74 10232 10238
* 5 104
+ 2030 56
= 10240 10241
spec 71 1 1218
spec 70 17 10243
spec 10242 5 10244
subst 10221 10222 74 10239 10245
* 4239 1
* 1 4239
= 10247 10248
spec 63 18 1218
spec 10249 1 10250
subst 10218 10219 74 10246 10251
gen 10252
gen 10253
gen 10254
mp 78 10216 10255
intro 10256
* 17 9328
* 17 176
+ 66 10259
= 10258 10260
imp 69 10261
all 10262
* 5 7167
* 5 0
+ 56 10265
= 10264 10266
ind 69
* 17 7107
= 10269 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 10273 10274
* 17 0
= 1 10276
mul0 5
law 10278
refl 10265
law 10280
subst 10277 10265 0 10279 10281
refl 10272
law 10283
subst 10275 0 10265 10282 10284
= 1 10273
add0 56
law 10287
subst 10286 10272 56 10288 10284
subst 10271 10272 10266 10285 10289
= 10269 67
refl 10264
law 10292
subst 10291 7167 1 7171 10293
subst 10270 56 10266 10290 10294
mp 10267 10268 10295
* 103 9342
= 10297 1
* 17 9
* 103 463
= 10300 1
+ 65 17
* 103 18
+ 10303 103
= 10304 1
+ 68 17
+ 6118 139
+ 10307 103
= 10308 1
+ 67 17
+ 66 10310
+ 139 103
+ 6118 10312
+ 6118 1
= 10313 10314
* 103 6
= 1 10316
mulS 17 1
law 10318
refl 10259
law 10320
subst 10317 10259 10310 10319 10321
refl 10311
law 10323
subst 10315 10310 10259 10322 10324
+ 10307 1
+ 6118 6213
= 10326 10327
* 118 103
+ 10329 5
+ 10330 1
+ 10329 8
= 10331 10332
all 10333
spec 23 66 1218
spec 10334 67 10335
spec 10328 17 10336
subst 10309 10311 10260 10325 10337
= 10304 8500
refl 10302
law 10340
subst 10339 65 68 1218 10341
subst 10305 10306 10260 10338 10342
mulS 17 8
law 10344
subst 10301 10302 10260 10343 10345
= 10297 9743
addS 5 1
law 10348
refl 10258
law 10350
subst 10347 9328 9 10349 10351
subst 10298 10299 10260 10346 10352
intro 10353
gen 10354
mp 10263 10296 10355
gen 10356
gen 10357
mp 72 10257 10358
intro 10359
* 5 176
* 176 5
= 10361 10362
imp 62 10363
all 10364
* 1 0
= 10366 48
ind 62
= 10265 1
* 0 5
= 1 10370
spec 49 1 1218
refl 48
law 10373
subst 10371 48 0 10372 10374
mul0 1
law 10376
subst 10369 0 48 10375 10377
mp 10367 10368 10378
* 17 6
= 10380 1
+ 56 5
+ 66 17
= 10383 1
+ 61 5
* 6 17
= 1 10386
spec 59 1 1218
spec 58 5 10388
refl 10362
law 10390
subst 10387 10362 10385 10389 10391
= 10383 42
refl 10382
law 10394
subst 10393 56 61 1218 10395
subst 10384 10385 10362 10392 10396
mulS 5 1
law 10398
subst 10381 10382 10362 10397 10399
intro 10400
gen 10401
mp 10365 10379 10402
gen 10403
mp 64 10360 10404
intro 10405
* 6 176
+ 10361 176
= 10407 10408
imp 58 10409
all 10410
* 176 0
+ 10366 0
= 10412 10413
ind 58
* 6 0
= 10416 1
+ 10265 0
= 1 10418
add0 10366
law 10420
refl 10413
law 10422
subst 10419 10413 10366 10421 10423
= 1 10265
refl 10366
law 10426
subst 10425 10366 0 10377 10427
subst 2043 10366 10413 10424 10428
mul0 176
law 10430
subst 10417 0 10413 10429 10431
mp 10414 10415 10432
* 159 6
= 10434 1
+ 55 6
* 159 5
+ 10437 159
= 10438 1
+ 57 6
+ 66 5
+ 10441 159
= 10442 1
+ 57 5
s 10444
+ 10441 17
s 10446
= 10447 1
+ 10382 1
s 10449
+ 10383 5
s 10451
= 10452 1
+ 10382 176
+ 10383 6
= 10455 9330
= 1 10380
refl 10361
law 10458
subst 10457 10361 10382 10399 10459
refl 10454
law 10461
subst 10456 10382 10361 10460 10462
= 1 10455
addS 10382 1
law 10465
subst 10464 10454 10450 10466 10462
subst 10453 10454 10408 10463 10467
= 10447 176
+ 10441 1
+ 10274 5
= 10470 10471
+ 6118 5
+ 10473 1
+ 10314 5
= 10474 10475
all 10476
spec 29 56 1218
spec 10477 1 10478
spec 10472 5 10479
refl 10445
law 10481
subst 10469 10444 10449 10480 10482
subst 10448 10450 10408 10468 10483
addS 57 5
law 10485
subst 10443 10445 10408 10484 10486
= 10438 9334
refl 10436
law 10489
subst 10488 55 57 1218 10490
subst 10439 10440 10408 10487 10491
mulS 6 1
law 10493
subst 10435 10436 10408 10492 10494
intro 10495
gen 10496
mp 10411 10433 10497
gen 10498
mp 60 10406 10499
intro 10500
* 51 176
= 10502 176
imp 53 10503
all 10504
* 51 0
= 10506 0
ind 53
mul0 51
law 10509
mp 10507 10508 10510
* 51 6
= 10512 1
+ 52 51
+ 330 51
= 10515 1
+ 52 0
s 10517
+ 330 0
s 10519
= 10520 1
s 52
= 331 176
refl 10522
law 10524
subst 10523 52 1 1218 10525
= 10520 176
add0 52
law 10528
refl 10518
law 10530
subst 10527 10517 52 10529 10531
subst 10521 10522 176 10526 10532
addS 52 0
law 10534
subst 10516 10518 176 10533 10535
mulS 51 1
law 10537
subst 10513 10514 176 10536 10538
intro 10539
gen 10540
mp 10505 10511 10541
mp 54 10501 10542
intro 10543
* 0 176
= 10545 0
imp 49 10546
all 10547
* 0 0
= 10549 0
ind 49
mul0 0
law 10552
mp 10550 10551 10553
* 0 6
= 10555 1
+ 48 0
+ 10370 0
= 10558 1
add0 48
law 10560
subst 10559 48 0 1218 10561
mulS 0 1
law 10563
subst 10556 10557 0 10562 10564
intro 10565
gen 10566
mp 10548 10554 10567
mp 50 10544 10568
intro 10569
= 104 25
imp 10571 8497
= 119 8
= 118 5
imp 10573 10574
all 10575
spec 40 17 1218
spec 10576 5 10577
spec 10572 1 10578
= 126 1
= 9420 1
spec 14 5 7161
subst 10581 13 8 10582 1218
subst 10580 42 8 10583 9463
mp 36 10579 10584
intro 10585
gen 10586
gen 10587
gen 10588
mp 47 10570 10589
intro 10590
+ 17 176
= 10592 9328
imp 10593 37
imp 38 10594
all 10595
= 7107 7167
imp 10597 95
ind 38
subst 10184 7167 1 7171 1218
subst 8338 7107 1 10600 9349
intro 10601
mp 10598 10599 10602
= 9415 9
inj 25 8
law 10605
+ 103 6
= 10607 1
subst 10608 9328 9 10349 1218
= 1 10607
addS 17 1
law 10611
refl 10592
law 10613
subst 10610 10592 9415 10612 10614
subst 9418 10592 9 10609 10615
mp 10604 10606 10616
mp 36 1218 10617
intro 10618
intro 10619
gen 10620
mp 10596 10603 10621
gen 10622
gen 10623
mp 41 10591 10624
intro 10625
+ 103 18
= 10627 1
+ 4239 5
= 10629 1
+ 6655 1
+ 17 103
+ 10632 1
+ 17 104
= 10633 10634
spec 9549 17 9550
spec 10635 1 10636
= 10629 13
spec 9431 5 9432
refl 19
law 10640
subst 10638 18 6655 10639 10641
subst 10630 10631 31 10637 10642
= 1 10629
+ 103 25
= 4244 10645
= 7045 10026
all 10647
spec 23 17 1218
spec 10648 5 10649
spec 10646 1 10650
subst 10644 19 20 10651 10641
subst 10628 19 31 10643 10652
gen 10653
gen 10654
gen 10655
mp 35 10626 10656
intro 10657
+ 17 13
+ 126 17
= 1 10660
spec 10648 1 10649
spec 9548 5 10662
refl 26
law 10664
subst 10661 26 10659 10663 10665
= 10627 104
refl 20
law 10668
subst 10667 8 13 6694 10669
subst 10628 10659 26 10666 10670
subst 10630 20 26 10671 10651
gen 10672
gen 10673
gen 10674
mp 30 10658 10675
intro 10676
+ 18 176
+ 17 9328
= 10678 10679
imp 21 10680
all 10681
+ 8 0
+ 5 7167
= 10683 10684
ind 21
+ 18 0
= 10687 1
= 18 25
= 1 7107
refl 7167
law 10691
subst 10690 7167 1 7171 10692
refl 8
law 10694
subst 10689 1 7167 10693 10695
add0 8
law 10697
subst 10688 8 10684 10696 10698
mp 10685 10686 10699
+ 4239 6
= 10701 1
s 19
s 10629
= 10704 1
s 20
s 10627
= 10707 1
+ 17 9
+ 103 463
= 10710 104
= 1 9342
subst 10712 9328 9 10349 9388
refl 10709
law 10714
subst 10711 9 9328 10713 10715
= 1 10710
addS 17 8
law 10718
subst 10717 10709 10706 10719 10715
subst 10708 10709 10679 10716 10720
= 10704 176
refl 10703
law 10723
subst 10722 19 20 1218 10724
subst 10705 10706 10679 10721 10725
addS 18 1
law 10727
subst 10702 10703 10679 10726 10728
intro 10729
gen 10730
mp 10682 10700 10731
gen 10732
gen 10733
mp 24 10677 10734
intro 10735
+ 176 5
= 9328 10737
imp 14 10738
all 10739
= 7167 2
ind 14
+ 0 5
= 1 10743
refl 2
law 10745
subst 10744 2 1 10204 10746
subst 10182 1 2 10747 7171
mp 10741 10742 10748
= 463 1
s 13
+ 6 17
= 1 10752
spec 11 1 1218
spec 10 5 10754
refl 10737
law 10756
subst 10753 10737 10751 10755 10757
= 463 176
refl 9
law 10760
subst 10759 8 13 1218 10761
subst 10750 10751 10737 10758 10762
subst 9343 9 10737 10763 10349
intro 10764
gen 10765
mp 10740 10749 10766
gen 10767
mp 16 10736 10768
intro 10769
+ 6 176
s 9328
= 10771 10772
imp 10 10773
all 10774
+ 176 0
= 10776 7168
ind 10
+ 6 0
= 10779 1
subst 9295 1 7167 10693 9317
add0 176
law 10782
subst 10780 176 7168 10781 10783
mp 10777 10778 10784
+ 159 6
= 10786 1
s 7
s 9344
= 10789 1
s 9
s 463
= 10792 176
refl 10791
law 10794
subst 10793 9 9328 10713 10795
= 10789 176
refl 10788
law 10798
subst 10797 7 9 1218 10799
subst 10790 10791 10772 10796 10800
addS 6 1
law 10802
subst 10787 10788 10772 10801 10803
intro 10804
gen 10805
mp 10775 10785 10806
gen 10807
mp 12 10770 10808
intro 10809
+ 0 176
= 10811 176
imp 3 10812
all 10813
+ 0 0
= 10815 0
ind 3
add0 0
law 10818
mp 10816 10817 10819
+ 0 6
= 10821 1
s 2
s 10743
= 10824 176
refl 10823
law 10826
subst 10825 2 1 1218 10827
addS 0 1
law 10829
subst 10822 10823 176 10828 10830
intro 10831
gen 10832
mp 10814 10820 10833
mp 4 10810 10834"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n9) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((n13 + n14) + n15) = n10) → False)) → False) → (((n13 * n14) = 0) → False)) → False))))))))) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ n8)) → False)) → False))))) → (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n15) * n7))) → False)) → False) → (((∀ n22 : Nat, ((n6 = ((n22 * (Nat.succ ((Nat.succ n15) * n7))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, (((n20 + n22) = n8) → False)) → False) → ((n20 + n21) = n8)) → ((((∀ n22 : Nat, (((n8 + n22) = n20) → False)) → False) → (n21 = 0)) → False)) → False) → ((n17 = ((n18 * n20) + (n19 * n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((n12 + n13) = (n11 * (n10 * n8))) → False)) → False))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n9)) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n1))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ ((n11 * n4) + n12)) * n3))) + n14)))) → ((∃ n15 : Nat, (((n13 + n14) + n15) = n10)) ∧ ((n13 * n14) = 0)))))))))) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n9)) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ n8))))))) → (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n11 + n13) = n4)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n11) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n1))) + n18)))) ∧ (((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ ((n5 * n4) + n15)) * n3))) + n19)))) ∧ (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n15) * n7)))) ∧ (∃ n22 : Nat, (n6 = ((n22 * (Nat.succ ((Nat.succ n15) * n7))) + n20)))) ∧ ((((∃ n22 : Nat, ((n20 + n22) = n8)) → ((n20 + n21) = n8)) ∧ ((∃ n22 : Nat, ((n8 + n22) = n20)) → (n21 = 0))) ∧ (n17 = ((n18 * n20) + (n19 * n21))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → (∃ n13 : Nat, ((n12 + n13) = (n11 * (n10 * n8)))))))))))))))))))))) :=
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
